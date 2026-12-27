import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s33635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8633778871607937433624) (lf 57349) (lf 57349)) (node (lf 10847144912193109417990) (lf 102262635036730) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 1130534359360454692) (lf 40136939708425) (lf 40136939708425)) (node (lf 7583957040) (lf 828753601907441700) (lf 7583957040) (lf 7583957040))) (node (node (lf 352267) (lf 6863008536317934354460) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 126451891093576) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 134703462613062) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 7969876242132420296752) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 954857687056285740) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 1035947769116541018) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410684874907) (lf 101164465160204) (lf 120410684874907) (lf 120410684874907)) (lf 3277119)) (node (node (lf 1946370068) (lf 8412724202890844700724) (lf 1946370068) (lf 1946370068)) (node (lf 12953575601) (lf 134701180551188) (lf 12953575601) (lf 12953575601)) (node (lf 16577781959) (lf 12348375060) (lf 16577781959) (lf 16577781959)) (lf 1026919677798285323))) (node (node (node (lf 1138823) (lf 7084387477402337886232) (lf 1138823) (lf 1138823)) (node (lf 12416508041) (lf 1026922977675739194) (lf 12416508041) (lf 12416508041)) (node (lf 113813212455107) (lf 138000520839210) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 909818389160345638) (lf 2007219) (lf 2007219))) (node (node (lf 112710479126669) (lf 8412670146501176623132) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124835161333661712) (lf 1008918474770874444) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704933395) (lf 101164196724744) (lf 5704933395) (lf 5704933395)) (node (lf 3178765) (lf 108863999836230) (lf 3178765) (lf 3178765))) (node (node (lf 83417800140907063963435012) (lf 1053936878858616876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107974297) (lf 1130480481410842632) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 7010456379322219577356) (lf 1843297) (lf 1843297)) (lf 3293515)) (node (node (lf 15100780689) (lf 8855274924974350483510) (lf 15100780689) (lf 15100780689)) (node (lf 13624713411) (lf 138004682096660) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 909834881834975252) (lf 61030076801099) (lf 61030076801099)) (lf 1053944576446644282))) (node (node (node (lf 1409392645) (lf 8043735262827291246616) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 8634085138372831739968) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 134701986218032) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 7969903258232626429990) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 1053928082765594652) (lf 385035) (lf 385035)) (node (lf 3691421747) (lf 8855446078252865290324) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109380) (lf 792708306576998408) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162391) (lf 8781532989073698357310) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 8633941016587685855284) (lf 48929945346069) (lf 48929945346069)) (node (lf 34088820228122) (lf 1103489669972656136) (lf 34088820228122) (lf 34088820228122)) (node (lf 7181459523) (lf 972878683977744396) (lf 7181459523) (lf 7181459523)) (lf 3219847)) (node (node (lf 3422904355) (lf 918834387595395126) (lf 3422904355) (lf 3422904355)) (node (lf 97926090784102505085681668) (lf 1130525562327777302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726093) (lf 855785094336987158) (lf 15906726093) (lf 15906726093)) (lf 112159515148364))) (node (node (node (lf 581639) (lf 1026904285978066968) (lf 581639) (lf 581639)) (node (lf 129754184654988) (lf 116556286296136) (lf 129754184654988) (lf 129754184654988)) (node (lf 1695823) (lf 138004682702958) (lf 1695823) (lf 1695823)) (node (lf 2105581) (lf 909835981346619434) (lf 2105581) (lf 2105581))) (node (node (lf 3288473613) (lf 8633913990591875072044) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 15033368672) (lf 1482805) (lf 1482805)) (node (lf 15034163412) (lf 7305793433487435923464) (lf 15034163412) (lf 15034163412)) (node (lf 3211559) (lf 999910174259544138) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 918833288083767348) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405495) (lf 1130488178260787212) (lf 106115691405495) (lf 106115691405495)) (node (lf 55531914428452) (lf 909809593067159572) (lf 55531914428452) (lf 55531914428452)) (lf 810742499986800684)) (node (node (lf 125905692565667) (lf 8855446061760190873654) (lf 125905692565667) (lf 125905692565667)) (node (lf 43435608825923) (lf 1130494776941264932) (lf 43435608825923) (lf 43435608825923)) (node (lf 7449927759) (lf 7453232287984164061210) (lf 7449927759) (lf 7449927759)) (lf 123153356161035)))) (node (node (node (node (lf 548869) (lf 774702706844860440) (lf 548869) (lf 548869)) (node (lf 12282355879) (lf 918836586618650682) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852101) (lf 134702523793446) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177905) (lf 828759099465662500) (lf 16175177905) (lf 16175177905))) (node (node (lf 1663115) (lf 819740902141902876) (lf 1663115) (lf 1663115)) (node (lf 1071961176731410598) (lf 8043735291414593568844) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53331750395977) (lf 1130534361642156102) (lf 53331750395977) (lf 53331750395977)) (node (lf 3252619) (lf 972874282441506864) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 8265123224305089069100) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 1026943868396666976) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020317460381850) (lf 909804095509004300) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227973)) (node (node (lf 10537361549) (lf 1026919679140855860) (lf 10537361549) (lf 10537361549)) (node (lf 17248559289) (lf 134701985955860) (lf 17248559289) (lf 17248559289)) (node (lf 127008828350631) (lf 855780690384781332) (lf 127008828350631) (lf 127008828350631)) (lf 98965375615028))) (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (node (lf 11879620745) (lf 8855491099955487916090) (lf 11879620745) (lf 11879620745)) (node (lf 129206375243971) (lf 138001997414442) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023603) (lf 882806693175001126) (lf 2023603) (lf 2023603))) (node (node (lf 112711552835717) (lf 123155772080156) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460911) (lf 1035940072535146572) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 7305586267904576503816) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 999910180299456586) (lf 3293453) (lf 3293453))) (node (node (lf 30238650343447) (lf 7527091336166825705524) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 1130485978969063432) (lf 12953526453) (lf 12953526453)) (node (lf 6510329936) (lf 7453223273088327909388) (lf 6510329936) (lf 6510329936)) (lf 3244369)) (node (node (lf 15101075601) (lf 8043645207327418089526) (lf 15101075601) (lf 15101075601)) (node (lf 14161600707) (lf 1130494776001740822) (lf 14161600707) (lf 14161600707)) (node (lf 60480320978986) (lf 999910174259494932) (lf 60480320978986) (lf 60480320978986)) (lf 102263910498362))) (node (node (node (lf 4630683653) (lf 8855392002071987912728) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 8634112159970596012096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 43985633099844) (lf 1130534360165761072) (lf 43985633099844) (lf 43985633099844)) (node (lf 7986798647) (lf 101166881308714) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187979) (lf 8264952087519248678956) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 1035944470581657684) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 891813890416492552) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 8781541996272953114686) (lf 3293463) (lf 3293463))) (node (node (lf 12416393367) (lf 12080185396) (lf 12416393367) (lf 12416393367)) (node (lf 137451705688218) (lf 1103492968507588616) (lf 137451705688218) (lf 137451705688218)) (node (lf 15369789635) (lf 7453340366678639755276) (lf 15369789635) (lf 15369789635)) (lf 837753102903230488)) (node (node (lf 12013854883) (lf 8634031089679745056822) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 137999044395034) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177901) (lf 972878684648833046) (lf 16175177901) (lf 16175177901)) (lf 14630871130))) (node (node (node (lf 1630343) (lf 6641602571436743295004) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 15704342600) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1130514569895690302) (lf 7449747535) (lf 7449747535)) (node (lf 7986864191) (lf 1071967769371164714) (lf 7986864191) (lf 7986864191))) (node (node (lf 5436219409) (lf 954857684640268332) (lf 5436219409) (lf 5436219409)) (node (lf 29140413874196) (lf 131956831289446) (lf 29140413874196) (lf 29140413874196)) (node (lf 15034163352) (lf 891787498379329544) (lf 15034163352) (lf 15034163352)) (lf 3326247)) (node (node (lf 85232590957989897410068490) (lf 8412670159695316156468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299327662) (lf 1130494775330652172) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15906676901) (lf 90162772344852) (lf 15906676901) (lf 15906676901)) (lf 1035922481624170540)) (node (node (lf 15369347237) (lf 1035927977907241014) (lf 15369347237) (lf 15369347237)) (node (lf 12027628456416746422278) (lf 138001058660388) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 132507192090799) (lf 7453277323980437848090) (lf 132507192090799) (lf 132507192090799)) (lf 125353654681700)))) (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 119859250413626) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1103490771497566246) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1071957877390688292) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 7527136358968959959068) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 954875279242330188) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 134704670638160) (lf 53331750363153) (lf 53331750363153)) (node (lf 3318163) (lf 972881985465417790) (lf 3318163) (lf 3318163))) (node (node (lf 46732801122323) (lf 8634085127377715462188) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 8634112179761805312100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087631) (lf 1071933684510261260) (lf 6376087631) (lf 6376087631)) (lf 3211591)) (node (node (lf 6375596059) (lf 837769591081353270) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 138001460477972) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 108863999754260) (lf 135805189808295) (lf 135805189808295)) (lf 1026920779927552054))) (node (node (node (lf 1597587) (lf 10201137176) (lf 1597587) (lf 1597587)) (node (lf 1351817) (lf 105561169920064) (lf 1351817) (lf 1351817)) (node (lf 129207314800843) (lf 138003608223786) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859795) (lf 972878685722574886) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 8634058096983858167836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 119860995244116) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 7453223270889304653832) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 130854232637520) (lf 3244303) (lf 3244303))) (node (node (lf 100615582834835) (lf 8412535051706494795828) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 1103473177297993736) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17248821465) (lf 101164465340428) (lf 17248821465) (lf 17248821465)) (lf 3318163)) (node (node (lf 123158188490896) (lf 8855301946572114755638) (lf 123158188490896) (lf 123158188490896)) (node (lf 1613893) (lf 1130507970141470742) (lf 1613893) (lf 1613893)) (node (lf 131407546245323) (lf 7453178242589612261398) (lf 131407546245323) (lf 131407546245323)) (lf 1138760))) (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 954875276826345544) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 138001998348358) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121139288) (lf 12348686378) (lf 8121139288) (lf 8121139288))) (node (node (lf 1433739) (lf 100067101294636) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 123159932829786) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865737) (lf 999900281473581064) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 972881979022901310) (lf 3244315) (lf 3244315))) (node (node (lf 119309428007063) (lf 1035926877187407924) (lf 119309428007063) (lf 119309428007063)) (node (lf 35738356244535) (lf 1103500665089097736) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 7453367388276404027404) (lf 15504007331) (lf 15504007331)) (lf 810733704162213916)) (node (node (lf 55528894275619) (lf 123157516910646) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 1130511268944838682) (lf 125908377182341) (lf 125908377182341)) (node (lf 8855504637150434525356) (lf 909809593470238742) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 983051))) (node (node (node (lf 79791760533807327459983364) (lf 774704905868115996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 119854821228616) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1130512371275055172) (lf 6375989319) (lf 6375989319)) (node (lf 7919747134) (lf 101166881570864) (lf 7919747134) (lf 7919747134))) (node (node (lf 1187977) (lf 94566053642284) (lf 1187977) (lf 1187977)) (node (lf 134152566751396) (lf 16107110512) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232909905947) (lf 972852292208951304) (lf 52232909905947) (lf 52232909905947)) (lf 3260715)) (node (node (lf 120409073868947) (lf 119858847760436) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844192430) (lf 1130507969470382092) (lf 105015844192430) (lf 105015844192430)) (node (lf 65428391780423) (lf 891802890870751252) (lf 65428391780423) (lf 65428391780423)) (lf 94567329103916)) (node (node (lf 99517413499013) (lf 8043645209526441345082) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007486173379) (lf 1130512369127571492) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080995317913796782) (lf 972878684917268506) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1080992560946429963)))) (node (node (node (node (lf 1138821) (lf 810731503863889944) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 8486484160886587736122) (lf 1368229) (lf 1368229)) (node (lf 99739700883462732043010058) (lf 137999850012710) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 64877763379250) (lf 7453367401470543560740) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 81000834017453136196747268) (lf 8412634117704157593628) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11216124835161333678124) (lf 131955086458956) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 101553901350691461298454544) (lf 1130534363252768862) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227913) (lf 107764488208452) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465157) (lf 8634112148975479734316) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 1053968764695822438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034212570) (lf 6125012663782550487052) (lf 15034212570) (lf 15034212570)) (lf 3342663)) (node (node (lf 10537345169) (lf 8043618185729653817398) (lf 10537345169) (lf 10537345169)) (node (lf 5570650179) (lf 16442327060) (lf 5570650179) (lf 5570650179)) (node (lf 1974503) (lf 122058139484180) (lf 1974503) (lf 1974503)) (lf 981886982677020730))) (node (node (node (lf 872488965) (lf 8265060162915189489688) (lf 872488965) (lf 872488965)) (node (lf 1515657) (lf 8634031095177303195712) (lf 1515657) (lf 1515657)) (node (lf 8634058124478226456714) (lf 1103489672657010736) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007269) (lf 7453340380972290916390) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 8634112140179386712092) (lf 253969) (lf 253969)) (node (lf 16174817457) (lf 14228062292) (lf 16174817457) (lf 16174817457)) (node (lf 48384216547348) (lf 909801896485928968) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178773) (lf 7305793463174249873470) (lf 3178773) (lf 3178773))) (node (node (lf 100065759912070) (lf 8633913994989921583156) (lf 100065759912070) (lf 100065759912070)) (node (lf 34638576050203) (lf 1130500272620437512) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 882806691430170636) (lf 7181475939) (lf 7181475939)) (lf 3285391)) (node (node (lf 2885984291) (lf 100063611781174) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1130514567211335702) (lf 55530505183301) (lf 55530505183301)) (node (lf 1126029664987136202) (lf 101165136429078) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 1026932871938015243))) (node (node (node (lf 882795696314450053) (lf 8634058094784834912280) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 130304007577741) (lf 112158239719496) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713499443340) (lf 16845832272) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056379) (lf 909831583300042794) (lf 2056379) (lf 2056379))) (node (node (lf 1695919) (lf 837764093523214380) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 125359358771296) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 7453340364479616499720) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195173) (lf 891820483728162884) (lf 3195173) (lf 3195173))) (node (node (lf 972878684850667656) (lf 112162266251316) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592303) (lf 1103512759717183496) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 693636807732150292) (lf 1876069) (lf 1876069)) (lf 10470121500)) (node (node (lf 10773348923200854310916) (lf 8486484158687564480566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276495052932) (lf 137999044706330) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211047) (lf 6493992588950267789338) (lf 7584211047) (lf 7584211047)) (lf 119854821228555))) (node (node (node (lf 10268844169) (lf 8412526031313100505116) (lf 10268844169) (lf 10268844169)) (node (lf 7449468967) (lf 123153356161096) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1130522266879852612) (lf 14966972619) (lf 14966972619)) (node (lf 17248952513) (lf 7453340386469849055280) (lf 17248952513) (lf 17248952513))) (node (node (lf 1812111379) (lf 116559775957036) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 8634103167064992415834) (lf 34638307581975) (lf 34638307581975)) (node (lf 51683154083866) (lf 738667307118788620) (lf 51683154083866) (lf 51683154083866)) (lf 3244337)) (node (node (lf 8043618171440365453450) (lf 12080578612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362584112) (lf 137998105182220) (lf 4362584112) (lf 4362584112)) (node (lf 531485236082262054) (lf 91262283989012) (lf 531485236082262054) (lf 531485236082262054)) (lf 918833285130780683)) (node (node (lf 8412526040113556504708) (lf 8855301948771138011194) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457663250566) (lf 1103500666968145956) (lf 126457663250566) (lf 126457663250566)) (node (lf 1974385) (lf 7453376403172240179226) (lf 1974385) (lf 1974385)) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 90117) (lf 702645112806801432) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 8043699252721969889338) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 137999849701414) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194349) (lf 7453232293481722200100) (lf 16175194349) (lf 16175194349))) (node (node (lf 614411) (lf 7084369465202851627036) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1080992560946430024) (lf 12819226791) (lf 12819226791)) (node (lf 1071978770998051014) (lf 138001997496390) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3195139) (lf 7453376415266868084784) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 123156845821996) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 8855491117547673960538) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868874) (lf 855760899175251980) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3309887)) (node (node (lf 1946370060) (lf 8634085131775761973300) (lf 1946370060) (lf 1946370060)) (node (lf 141300197744817) (lf 137999849668628) (lf 141300197744817) (lf 141300197744817)) (node (lf 15503777959) (lf 104457765732372) (lf 15503777959) (lf 15503777959)) (lf 1053941275965161483))) (node (node (node (lf 1204359) (lf 7822257240352062128152) (lf 1204359) (lf 1204359)) (node (lf 1515687) (lf 8634112156672061128762) (lf 1515687) (lf 1515687)) (node (lf 120410416455883) (lf 16845832234) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 828759099599880230) (lf 2056439) (lf 2056439))) (node (node (lf 112711552868493) (lf 8486457122796149047324) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 8634103159368411021388) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 909801896485748744) (lf 6107586627) (lf 6107586627)) (node (lf 3195149) (lf 972886383511928902) (lf 3195149) (lf 3195149))) (node (node (lf 83418980732527781374738436) (lf 1080958476622889004) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526455) (lf 134699301371912) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018385) (lf 7453178237092054122508) (lf 53332690018385) (lf 53332690018385)) (lf 3342667)) (node (node (lf 15101075613) (lf 837769594302578742) (lf 15101075613) (lf 15101075613)) (node (lf 14161584323) (lf 1130488178931875862) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 909835981346619412) (lf 61030076604459) (lf 61030076604459)) (lf 1053944574500093963))) (node (node (node (lf 2483134469) (lf 8412670144302153367576) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1008911877701107776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 138000521101360) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 8191264187117543702566) (lf 8121147447) (lf 8121147447))) (node (node (lf 253959) (lf 1080949680529866780) (lf 253959) (lf 253959)) (node (lf 3959857203) (lf 1008922872817385556) (lf 3959857203) (lf 3959857203)) (node (lf 134154915848402) (lf 7969786148149640167432) (lf 134154915848402) (lf 134154915848402)) (node (lf 3211543) (lf 7453376422963449479230) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 864790092555223092) (lf 48929945346057) (lf 48929945346057)) (node (lf 32438948806682) (lf 1130511267736879112) (lf 32438948806682) (lf 32438948806682)) (node (lf 7181459491) (lf 999900281742016524) (lf 7181459491) (lf 7181459491)) (lf 702645114081869848)) (node (node (lf 6644129827) (lf 8043735279319965663286) (lf 6644129827) (lf 6644129827)) (node (lf 97926681079912863791333380) (lf 1130534358420930582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726061) (lf 891813891356016662) (lf 15906726061) (lf 15906726061)) (lf 14228217940))) (node (node (node (lf 1122439) (lf 8855491081263790243864) (lf 1122439) (lf 1122439)) (node (lf 129753983254668) (lf 14630469704) (lf 129753983254668) (lf 129753983254668)) (node (lf 5436465227) (lf 1130511271360757822) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 111056043720746) (lf 2007277) (lf 2007277))) (node (node (lf 5435957261) (lf 837764096744439852) (lf 5435957261) (lf 5435957261)) (node (lf 29140480991253) (lf 128658162139236) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159866671256) (lf 882780299124572168) (lf 123159866671256) (lf 123159866671256)) (lf 3227943)) (node (node (lf 85232590831888008332066826) (lf 116560312827956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 1103472078054785036) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778552356) (lf 738675003700232212) (lf 6778552356) (lf 6778552356)) (lf 94567328710700)) (node (node (lf 125906229436579) (lf 1008906380142968886) (lf 125906229436579) (lf 125906229436579)) (node (lf 56629748359235) (lf 137999715483684) (lf 56629748359235) (lf 56629748359235)) (node (lf 110620845065368920025317422) (lf 792718200034115610) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 123154631426144)))) (node (node (node (node (lf 286727) (lf 6862999526919656341528) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 116560715481146) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 138001058676774) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731837104) (lf 7010555471708161441828) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1155085) (lf 7084387479601361141788) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8265096220299510841420) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 138002265931850) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260675) (lf 8191327243009885143088) (lf 3260675) (lf 3260675))) (node (node (lf 945853788618670227) (lf 8486484153190006341676) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015642742935) (lf 1035951067651424352) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 76971182817292) (lf 1826911) (lf 1826911)) (lf 3260741)) (node (node (lf 10537353356) (lf 1035926878395613236) (lf 10537353356) (lf 10537353356)) (node (lf 17248559281) (lf 138000520839188) (lf 17248559281) (lf 17248559281)) (node (lf 135805726941383) (lf 909823886718533652) (lf 135805726941383) (lf 135805726941383)) (lf 837769595577647158))) (node (node (node (lf 1335435) (lf 8633941001194523066392) (lf 1335435) (lf 1335435)) (node (lf 1450149) (lf 1053944575440011322) (lf 1450149) (lf 1450149)) (node (lf 129207314784459) (lf 138002265882666) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056419) (lf 891813892429758502) (lf 2056419) (lf 2056419))) (node (node (lf 112711552966797) (lf 125354795368476) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607919) (lf 8855491109851092566092) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 7453160220494521352200) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 1071967774337515594) (lf 3326221) (lf 3326221))) (node (node (lf 84022336846697872777953286) (lf 7822239241346715402292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288703129) (lf 1130488177992351752) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510280784) (lf 828753600296828940) (lf 6510280784) (lf 6510280784)) (lf 3293521)) (node (node (lf 105563586494608) (lf 8412580088802280210486) (lf 105563586494608) (lf 105563586494608)) (node (lf 15235342531) (lf 137998775959574) (lf 15235342531) (lf 15235342531)) (node (lf 60480320782378) (lf 1071967769371164692) (lf 60480320782378) (lf 60480320782378)) (lf 105562176946240))) (node (node (node (lf 4630814725) (lf 954846691940007960) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1035933475465379904) (lf 1417261) (lf 1417261)) (node (lf 43985633099788) (lf 138001461477438) (lf 43985633099788) (lf 43985633099788)) (node (lf 16577781943) (lf 909823886718533674) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 8412526040109193527340) (lf 1187975) (lf 1187975)) (node (lf 3959840787) (lf 8855491114249139077204) (lf 3959840787) (lf 3959840787)) (node (lf 53332287332425) (lf 909828288926007304) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 909831583702794302) (lf 3326231) (lf 3326231))) (node (node (lf 14563877015) (lf 981883680853655604) (lf 14563877015) (lf 14563877015)) (node (lf 137451504287898) (lf 1130514566271811592) (lf 137451504287898) (lf 137451504287898)) (node (lf 15369789603) (lf 855760900383555596) (lf 15369789603) (lf 15369789603)) (lf 954846693215076376)) (node (node (lf 1017911383462019235) (lf 8855392018564662329398) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125908377247941) (lf 1130500273828397082) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 999900282413105174) (lf 15906676941) (lf 15906676941)) (lf 15033524320))) (node (node (node (lf 1122313) (lf 7527046286976412385308) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 983112) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 138001460625470) (lf 5302214727) (lf 5302214727)) (node (lf 7986733119) (lf 122052099571754) (lf 7986733119) (lf 7986733119))) (node (node (lf 9731940489) (lf 11543314476) (lf 9731940489) (lf 9731940489)) (node (lf 3557064724) (lf 15436021862) (lf 3557064724) (lf 3557064724)) (node (lf 123159866671256) (lf 7969885227341442498568) (lf 123159866671256) (lf 123159866671256)) (lf 3162411)) (node (node (lf 102814874558611) (lf 8486457135990288580660) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565935583414) (lf 137998104870924) (lf 105565935583414) (lf 105565935583414)) (node (lf 15369543845) (lf 792723697592205332) (lf 15369543845) (lf 15369543845)) (lf 1053936877918584843)) (node (node (lf 12148056197) (lf 1053942376416755766) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 1130507971080994852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994831) (lf 891813891624452122) (lf 131407411994831) (lf 131407411994831)) (lf 1053968763756265479)))) (node (node (node (node (lf 548883) (lf 8043591147639215128600) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 123157785346106) (lf 11879637157) (lf 11879637157)) (node (lf 58829979623499) (lf 1130512369261789222) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 7231979450987862016036) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 8265006121918684200988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 119860458373196) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553310987325458780586000) (lf 138003608223824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3350935) (lf 999903583229689918) (lf 3350935) (lf 3350935))) (node (node (lf 29139004497941) (lf 1008900882584829996) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 1035953266674679908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393756454942) (lf 5682272791614206427148) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227975)) (node (node (lf 4228112407) (lf 7527109351664846848054) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 138001997414420) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 111063023042580) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1053942377691824182))) (node (node (node (lf 1597603) (lf 7822338305145354944536) (lf 1597603) (lf 1597603)) (node (lf 12416589961) (lf 8633995066380284166208) (lf 12416589961) (lf 12416589961)) (node (lf 129207314768067) (lf 138004682096682) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 999900283486847014) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 8634085118581622439964) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132504104607917) (lf 123159530176596) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972369429) (lf 828753600028393480) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260687) (lf 999917876880851032) (lf 3260687) (lf 3260687))) (node (node (lf 819738705199775878) (lf 8633895980591412068404) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1531963) (lf 1130494775062216712) (lf 1531963) (lf 1531963)) (node (lf 140752589668568) (lf 909804095509184524) (lf 140752589668568) (lf 140752589668568)) (lf 3342687)) (node (node (lf 123158188458128) (lf 864791192066850870) (lf 123158188458128) (lf 123158188458128)) (node (lf 46734412128323) (lf 1130511268676403222) (lf 46734412128323) (lf 46734412128323)) (node (lf 9224444023324234498250) (lf 7453223278585886048278) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 119856096297032))) (node (node (node (lf 11074117765) (lf 128653061865496) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 13690830920) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 134703731900490) (lf 130305886871693) (lf 130305886871693)) (node (lf 991320) (lf 118759604551722) (lf 991320) (lf 991320))) (node (node (lf 1695883) (lf 8264961094718503436332) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 128657491050586) (lf 12148170899) (lf 12148170899)) (node (lf 48933972287513) (lf 1071957875511640072) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277083) (lf 1071961172301447230) (lf 3277083) (lf 3277083))) (node (node (lf 12416393353) (lf 1053941275965325364) (lf 12416393353) (lf 12416393353)) (node (lf 4362592315) (lf 1130522262853320712) (lf 4362592315) (lf 4362592315)) (node (lf 15772442819) (lf 7453376395475658784780) (lf 15772442819) (lf 15772442819)) (lf 837755301926486044)) (node (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 1130512368456482842) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 7969903249436533407766) (lf 1957999) (lf 1957999)) (lf 1138808))) (node (node (node (lf 9740205138888510980100) (lf 810733699665920028) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 1035951066443415624) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 134703328395332) (lf 7449731143) (lf 7449731143)) (node (lf 7919616062) (lf 972878686393663536) (lf 7919616062) (lf 7919616062))) (node (node (lf 1450129) (lf 8043699245025388494892) (lf 1450129) (lf 1450129)) (node (lf 134152768102564) (lf 8412724223781565628506) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232909840411) (lf 8191327221019652587528) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 837755303000948874) (lf 123157382692916) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1581121) (lf 1130512367516958732) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 909817289648668692) (lf 61029808136231) (lf 61029808136231)) (lf 819754097556504628)) (node (node (lf 125906229502117) (lf 8412580091001303466042) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263053914246) (lf 1130514568150859812) (lf 113263053914246) (lf 113263053914246)) (node (lf 1080995317913600174) (lf 999900282681540634) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 128650914381831)))) (node (node (node (node (lf 1204357) (lf 6863008534118911098904) (lf 1204357) (lf 1204357)) (node (lf 12416589991) (lf 8634058113476532584506) (lf 12416589991) (lf 12416589991)) (node (lf 99740291179273090748661770) (lf 1130525563401519142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 7453376408669798318116) (lf 2023669) (lf 2023669))) (node (node (lf 95117487743109) (lf 918820093944234012) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124826914795126800) (lf 13691191372) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 630578715964833800) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 972885284000301124) (lf 3260681) (lf 3260681))) (node (node (lf 46731190509573) (lf 8855473077860397006892) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 1080990362460094566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373646) (lf 693631311247785996) (lf 123160269373646) (lf 123160269373646)) (lf 3162443)) (node (node (lf 12953297049) (lf 8412553067204515938358) (lf 12953297049) (lf 12953297049)) (node (lf 6644392003) (lf 16844980244) (lf 6644392003) (lf 6644392003)) (node (lf 1974501) (lf 130854232637460) (lf 1974501) (lf 1974501)) (lf 1008908580441292858))) (node (node (node (lf 1409359877) (lf 8855355973274968883224) (lf 1409359877) (lf 1409359877)) (node (lf 828759099600830600) (lf 954868682172563520) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058123378647646346) (lf 1103490772168654896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007253) (lf 7969849215037097885734) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 8855473069064303984668) (lf 385041) (lf 385041)) (node (lf 132504104607889) (lf 8412697198885266473044) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734747664404) (lf 828759097586614280) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195157) (lf 7453367415764194721854) (lf 3195157) (lf 3195157))) (node (node (lf 100065692762246) (lf 837768494790950964) (lf 100065692762246) (lf 100065692762246)) (node (lf 32439015923739) (lf 134702523547656) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778806339) (lf 891813890684928012) (lf 6778806339) (lf 6778806339)) (lf 3342703)) (node (node (lf 2886000675) (lf 112162400469046) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 134700241387542) (lf 55531042054213) (lf 55531042054213)) (node (lf 1126030764498763978) (lf 909809593067323414) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1053954470104891403))) (node (node (node (lf 73735) (lf 981868289704280088) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 14227767368) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131049612) (lf 134704671424600) (lf 129756131049612) (lf 129756131049612)) (node (lf 2105595) (lf 104458973855786) (lf 2105595) (lf 2105595))) (node (node (lf 927837190414745734) (lf 7527109346167288709164) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 855758701360300040) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227941) (lf 7969885260326791331908) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 8265060178308352278580) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1130534357481406472) (lf 4228341815) (lf 4228341815)) (node (lf 55531981545509) (lf 82466190835732) (lf 55531981545509) (lf 55531981545509)) (lf 85770967646236)) (node (node (lf 11611185315) (lf 8634058111277509328950) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 1130525562596212762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960551) (lf 7453223280784909303834) (lf 7449960551) (lf 7449960551)) (lf 119856096542810))) (node (node (node (lf 684626317392527492) (lf 8486313007608072929308) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449600047) (lf 125352379449416) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1130525565414785092) (lf 16040714443) (lf 16040714443)) (node (lf 17248821441) (lf 855780691592855600) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812127763) (lf 8265096202707324796972) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161703) (lf 1026940569861783642) (lf 65425170161703) (lf 65425170161703)) (node (lf 51683154018330) (lf 747674506507747340) (lf 51683154018330) (lf 51683154018330)) (lf 3309873)) (node (node (lf 981886983751221386) (lf 8265123228703135580212) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 532528) (lf 1130525561656688652) (lf 532528) (lf 532528)) (node (lf 15504007367) (lf 101166210138132) (lf 15504007367) (lf 15504007367)) (lf 918833289358835764)) (node (node (lf 1368103) (lf 864793391090106426) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 1103503965503078436) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856716849) (lf 909811792493494298) (lf 62129856716849) (lf 62129856716849)) (lf 702645109585575960))))) (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 8633995063081749282874) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453641) (lf 1103478676869480486) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248952559) (lf 101166075953188) (lf 17248952559) (lf 17248952559))) (node (node (lf 1155211) (lf 7822239228152575868956) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 128650914381896) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 1103500669249847366) (lf 44535523156041) (lf 44535523156041)) (node (lf 3219847) (lf 909823887121399856) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 128654404042796) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1053962167626055770) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331868826) (lf 882782497342128140) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3350935)) (node (node (lf 15944663597068) (lf 1008905280631341108) (lf 15944663597068) (lf 15944663597068)) (node (lf 17248559295) (lf 16442015764) (lf 17248559295) (lf 17248559295)) (node (lf 131407143526599) (lf 111055640805396) (lf 131407143526599) (lf 131407143526599)) (lf 1080962874132037643))) (node (node (node (lf 1335431) (lf 8633913979596758794264) (lf 1335431) (lf 1335431)) (node (lf 1368201) (lf 8855473085556978401338) (lf 1368201) (lf 1368201)) (node (lf 129206509478091) (lf 138001460477994) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 7453277330577507614758) (lf 2023651) (lf 2023651))) (node (node (lf 95118293049477) (lf 8634031075386093895708) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 1026932873280389196) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586579) (lf 5682272789415183171592) (lf 6107586579) (lf 6107586579)) (node (lf 3244301) (lf 111063023091786) (lf 3244301) (lf 3244301))) (node (node (lf 83418980840616371454885892) (lf 7084369478396991160372) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115288719513) (lf 137997836255240) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332622901328) (lf 828752500785184780) (lf 53332622901328) (lf 53332622901328)) (lf 3178833)) (node (node (lf 12953264273) (lf 7527136373262611120182) (lf 12953264273) (lf 12953264273)) (node (lf 15235326147) (lf 1103472078725873686) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 111056043720724) (lf 58830516477995) (lf 58830516477995)) (lf 1053944576715079738))) (node (node (node (lf 4630618117) (lf 8486457120597125791768) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 8634103152771341254720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1130525564072607792) (lf 42336231399437) (lf 42336231399437)) (node (lf 974951) (lf 999890383050244134) (lf 974951) (lf 974951))) (node (node (lf 385055) (lf 6715425585324827770924) (lf 385055) (lf 385055)) (node (lf 3557187619) (lf 8634103163766457532500) (lf 3557187619) (lf 3557187619)) (node (lf 134154714497220) (lf 855785093397463048) (lf 134154714497220) (lf 134154714497220)) (node (lf 3227927) (lf 891817185193279550) (lf 3227927) (lf 3227927))) (node (node (lf 48929945329673) (lf 918833285130944564) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911276699) (lf 1103490769484300296) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 1071957875780075532) (lf 15504023779) (lf 15504023779)) (lf 810731505138958360)) (node (node (lf 11208532131) (lf 8265096208204882935862) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1130493676758532122) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177957) (lf 909828289865531414) (lf 16175177957) (lf 16175177957)) (lf 1026937272601968724))) (node (node (node (lf 1237127) (lf 1053925883742339096) (lf 1237127) (lf 1237127)) (node (lf 1062946280693858444) (lf 15033172040) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 1130512370872401982) (lf 5436465223) (lf 5436465223)) (node (lf 140754267570412) (lf 972888576092618794) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 3288473609) (lf 8633941012189639344172) (lf 3288473609) (lf 3288473609)) (node (lf 3557179428) (lf 15301804132) (lf 3557179428) (lf 3557179428)) (node (lf 123159866671256) (lf 7969876220142187741192) (lf 123159866671256) (lf 123159866671256)) (lf 3260711)) (node (node (lf 85232590957989897477251082) (lf 8043735278220454035508) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372719) (lf 1130493675819008012) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789637) (lf 792718200033984532) (lf 15369789637) (lf 15369789637)) (lf 918828887084204043)) (node (node (lf 12148121765) (lf 1026920778652483638) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 1103478676735262756) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192090855) (lf 855768595756826650) (lf 132507192090855) (lf 132507192090855)) (lf 1053967664244621323)))) (node (node (node (node (lf 155659) (lf 810731500642664472) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 8412670162993851039802) (lf 15503646887) (lf 15503646887)) (node (lf 48933166948361) (lf 1130507971215212582) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 909828290805055524) (lf 974947) (lf 974947))) (node (node (lf 42334217707533) (lf 7822257242551085383708) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622125) (lf 8634031101774372962380) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 1130525565817438282) (lf 62128917192781) (lf 62128917192781)) (node (lf 3285391) (lf 909831590682116158) (lf 3285391) (lf 3285391))) (node (node (lf 15944596496403) (lf 8634058105779951190060) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802505322663) (lf 1053965466160939104) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338139) (lf 972854491231715340) (lf 6510338139) (lf 6510338139)) (lf 3342661)) (node (node (lf 2080595991) (lf 1053941276905127988) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231119024) (lf 16443179028) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 135805726941351) (lf 104465953177620) (lf 135805726941351) (lf 135805726941351)) (lf 918834388870463542))) (node (node (node (lf 1597579) (lf 864774699392434200) (lf 1597579) (lf 1597579)) (node (lf 12416491657) (lf 1080966173204283450) (lf 12416491657) (lf 12416491657)) (node (lf 120410416439491) (lf 16844980266) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056403) (lf 909828290939273254) (lf 2056403) (lf 2056403))) (node (node (lf 6346382602072256233604) (lf 128653330300956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460909) (lf 1053954471044661324) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 828747002958528520) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 118759604551760) (lf 3162383) (lf 3162383))) (node (node (lf 10256524826167014998022) (lf 8043600170231632674868) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416622745) (lf 1103472077786349576) (lf 12416622745) (lf 12416622745)) (node (lf 15101321433) (lf 7453232280287582666764) (lf 15101321433) (lf 15101321433)) (lf 3342673)) (node (node (lf 123155772539024) (lf 8486367065097252634678) (lf 123155772539024) (lf 123155772539024)) (node (lf 14161633475) (lf 1130500273559961622) (lf 14161633475) (lf 14161633475)) (node (lf 58830449360938) (lf 693636808805924886) (lf 58830449360938) (lf 58830449360938)) (lf 112159514787912))) (node (node (node (lf 9463472261) (lf 119856968712216) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 1053947873974894656) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336164282380) (lf 134703329247300) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121139288) (lf 108863999754282) (lf 8121139288) (lf 8121139288))) (node (node (lf 1433745) (lf 8633886968994110799916) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 1053958869091172436) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 101164197216264) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 7969903271426765963326) (lf 3162395) (lf 3162395))) (node (node (lf 101715094462601) (lf 1008905279020531764) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078618) (lf 134699301863432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772475619) (lf 7969849200743446724620) (lf 15772475619) (lf 15772475619)) (lf 10201686040)) (node (node (lf 1351717) (lf 954863184614424630) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 138001058578458) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 7453340372176197894166) (lf 15906676909) (lf 15906676909)) (lf 15435874315))) (node (node (node (lf 40133852209157) (lf 7822194192156302082076) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228259887) (lf 1008926169741606984) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1130525565012131902) (lf 6375989323) (lf 6375989323)) (node (lf 7449862207) (lf 999917870841004074) (lf 7449862207) (lf 7449862207))) (node (node (lf 1187981) (lf 1008900880974020652) (lf 1187981) (lf 1187981)) (node (lf 1098979476296319140) (lf 131957099724906) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 909801896888844296) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 120407060603027) (lf 8634031088580233429044) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935583406) (lf 1130500272888872972) (lf 105565935583406) (lf 105565935583406)) (node (lf 9003074083391570215076) (lf 855774093314916372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1053936880133685292)) (node (node (lf 15369412773) (lf 1080963974181027894) (lf 15369412773) (lf 15369412773)) (node (lf 12027736546106405347334) (lf 1103489671851704356) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407411994799) (lf 909828290133966874) (lf 131407411994799) (lf 131407411994799)) (lf 1053968763756265483)))) (node (node (node (node (lf 548899) (lf 8412526029114077249560) (lf 548899) (lf 548899)) (node (lf 12416508069) (lf 12483231802) (lf 12416508069) (lf 12416508069)) (node (lf 58829979639883) (lf 1130514568285077542) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 7453340379872779288612) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 8412580074508629049372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446929) (lf 123158993305676) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901283135817486237712) (lf 138004682096720) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 891820490707484740) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 8634103141776224976940) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 1053967665184194660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 7453160222693544607756) (lf 123710025195727) (lf 123710025195727)) (lf 3260743)) (node (node (lf 6375596055) (lf 7822257256844736544822) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 134703730999316) (lf 5033746499) (lf 5033746499)) (node (lf 16175128805) (lf 12348686356) (lf 16175128805) (lf 16175128805)) (lf 102263910105146))) (node (node (node (lf 7158066364012550996100) (lf 112160387203096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515697) (lf 918839885153534016) (lf 1515697) (lf 1515697)) (node (lf 8043708269824413548682) (lf 138001058758704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 1071957877524906022) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 1008892086491807772) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030833297) (lf 128657088397396) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 7453232278088559411208) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 1071975470918910040) (lf 3293455) (lf 3293455))) (node (node (lf 83573018345606) (lf 819754096281436212) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638576115755) (lf 137997836435464) (lf 34638576115755) (lf 34638576115755)) (node (lf 1859683) (lf 828759097855049740) (lf 1859683) (lf 1859683)) (lf 3162479)) (node (node (lf 1335331) (lf 12214403126) (lf 1335331) (lf 1335331)) (node (lf 55530505150531) (lf 1130512368188047382) (lf 55530505150531) (lf 55530505150531)) (node (lf 1126030764565946594) (lf 828753600967917590) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 128652189450312))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (node (lf 24741830492172) (lf 1008918473160097864) (lf 24741830492172) (lf 24741830492172)) (node (lf 130305886822541) (lf 138002266783818) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056427) (lf 122058139484202) (lf 2056427) (lf 2056427))) (node (node (lf 1433735) (lf 8633895976193365557292) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 131956025983066) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 7231979435594699227144) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293467) (lf 8191327250706466537534) (lf 3293467) (lf 3293467))) (node (node (lf 14563877001) (lf 98964100153396) (lf 14563877001) (lf 14563877001)) (node (lf 35738356211743) (lf 1103503963624030216) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442787) (lf 909804095912099852) (lf 15772442787) (lf 15772442787)) (lf 85771235688476)) (node (node (lf 55528894275589) (lf 12214796342) (lf 55528894275589) (lf 55528894275589)) (node (lf 954875284410613892) (lf 1103492969715548186) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929895) (lf 8191264178321450680342) (lf 62129856929895) (lf 62129856929895)) (lf 1053962166686400519))) (node (node (node (lf 9740205143287027277830) (lf 7527082315773431414812) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468971) (lf 1053965465221333064) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 138001863278660) (lf 7449862223) (lf 7449862223)) (node (lf 7382745150) (lf 999900284157935664) (lf 7382745150) (lf 7382745150))) (node (node (lf 1204243) (lf 8412634126500250615852) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8634085152666482901082) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 675616911396077580) (lf 50033349713947) (lf 50033349713947)) (lf 3178801)) (node (node (lf 981870491076804746) (lf 125356405981236) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362584112) (lf 1130514566540247052) (lf 4362584112) (lf 4362584112)) (node (lf 65427854647335) (lf 90165322481684) (lf 65427854647335) (lf 65427854647335)) (lf 837768496066019380)) (node (node (lf 125905692565637) (lf 8486367067296275890234) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 134701180911652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317645164718) (lf 7453340374375221149722) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 128652189565034)))) (node (node (node (node (lf 1335429) (lf 7084369463003828371480) (lf 1335429) (lf 1335429)) (node (lf 11879637129) (lf 8855419042361449857082) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385855918090) (lf 1103512761730449446) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056437) (lf 909817290051633188) (lf 2056437) (lf 2056437))) (node (node (lf 112709673787525) (lf 116558702215196) (lf 112709673787525) (lf 112709673787525)) (node (lf 91882494649641645491191824) (lf 981896877006602316) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107603027) (lf 828739306377019400) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 1071964475802632260) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 1035922480349102124) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 1080992561483350122) (lf 106115288719541) (lf 106115288719541)) (node (lf 15034212558) (lf 6493947545257412608012) (lf 15034212558) (lf 15034212558)) (lf 3195211)) (node (node (lf 15100780697) (lf 8486340043499488362550) (lf 15100780697) (lf 15100780697)) (node (lf 3615931174303144902723) (lf 138003205521428) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 16108011748) (lf 909831583300042772) (lf 16108011748) (lf 16108011748)) (lf 1035930177937129530))) (node (node (node (lf 2483101701) (lf 918817894920978456) (lf 2483101701) (lf 2483101701)) (node (lf 58827026571307) (lf 12885884992) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058124478159274122) (lf 1130512369932877872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007221) (lf 7453376409769309945894) (lf 2007221) (lf 2007221))) (node (node (lf 647185) (lf 1035913684256079900) (lf 647185) (lf 647185)) (node (lf 8855301943827497320592) (lf 981901275053113428) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48384216432660) (lf 7231916385199915925512) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227925) (lf 882809985938522174) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 7822284277342989189172) (lf 1253401) (lf 1253401)) (node (lf 34088820293674) (lf 138001058430984) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181492323) (lf 909828289194442764) (lf 7181492323) (lf 7181492323)) (lf 3252619)) (node (node (lf 3422871587) (lf 8043699250522946633782) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 137998776270870) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177963) (lf 828759098526138390) (lf 16175177963) (lf 16175177963)) (lf 1053954472319729740))) (node (node (node (lf 188423) (lf 8634085116382599184408) (lf 188423) (lf 188423)) (node (lf 96768634421388) (lf 981901273039798344) (lf 96768634421388) (lf 96768634421388)) (node (lf 1062962225558880396) (lf 138003206307928) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 972881979022753834) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 8043618180232095678508) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 128657893703776) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 7969849198544423469064) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309861) (lf 972885277557784644) (lf 3309861) (lf 3309861))) (node (node (lf 50031738724379) (lf 8412634130898297126964) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 134699569807372) (lf 4228341807) (lf 4228341807)) (node (lf 6778798148) (lf 101165136265236) (lf 6778798148) (lf 6778798148)) (lf 85771236081692)) (node (node (lf 12148056227) (lf 981884782378696758) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839556) (lf 1130534358689366042) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449960527) (lf 747682203357724698) (lf 7449960527) (lf 7449960527)) (lf 123153356161031))) (node (node (node (lf 106507) (lf 8633886960198017777692) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1053968763756265544) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 1130534361507938372) (lf 14966972615) (lf 14966972615)) (node (lf 141303352131776) (lf 7969849220534656024624) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 3422773267) (lf 8412670155297269645356) (lf 3422773267) (lf 3422773267)) (node (lf 531458844581576742) (lf 8634112174264247173210) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033282596890) (lf 76968632680460) (lf 50033282596890) (lf 50033282596890)) (lf 3326257)) (node (node (lf 1286173) (lf 8634058110177997701172) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 1130534357749841932) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911047) (lf 909818389160312852) (lf 16040911047) (lf 16040911047)) (lf 954862086377865268)) (node (node (lf 10846928735012479320070) (lf 981886979388538938) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 1130525563267301412) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584202832) (lf 7969903251635556663322) (lf 7584202832) (lf 7584202832)) (lf 8412417942723020161048))))) (node (node (node (node (node (lf 286725) (lf 8633850929201975492632) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 8855355991966666555450) (lf 12282290339) (lf 12282290339)) (node (lf 48933166964745) (lf 1130500274633703462) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194289) (lf 909817289648717860) (lf 16175194289) (lf 16175194289))) (node (node (lf 1269899) (lf 100066027552796) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 131949449314376) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434569) (lf 1130525565549002822) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227907) (lf 8781560002974881234992) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 11543707692) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 8634103170363527299168) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331803290) (lf 891789696731086860) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3195205)) (node (node (lf 1946320908) (lf 8634103146174271488052) (lf 1946320908) (lf 1946320908)) (node (lf 12953526449) (lf 16844668948) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526567) (lf 101166881308692) (lf 131407143526567) (lf 131407143526567)) (lf 98965107179572))) (node (node (node (lf 1597575) (lf 837753101628162072) (lf 1597575) (lf 1597575)) (node (lf 12416589989) (lf 1035930176930496570) (lf 12416589989) (lf 12416589989)) (node (lf 120410282221763) (lf 138001863180330) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 855785095410728998) (lf 2023635) (lf 2023635))) (node (node (lf 112710479093893) (lf 954848890963263516) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030849709) (lf 8634112166567665778764) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 828744803935240200) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 972888582535184458) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 819754093060210740) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 1103464381204840456) (lf 12416639129) (lf 12416639129)) (node (lf 6510329944) (lf 7010501415318493364236) (lf 6510329944) (lf 6510329944)) (lf 3211601)) (node (node (lf 15101075609) (lf 7822284278442500816950) (lf 15101075609) (lf 15101075609)) (node (lf 13624729795) (lf 1130493676490096662) (lf 13624729795) (lf 13624729795)) (node (lf 60480320979018) (lf 972888576092618772) (lf 60480320979018) (lf 60480320979018)) (lf 102262634921991))) (node (node (node (lf 2483200005) (lf 8634031073187070640152) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 1026926276210622528) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 1103512762401538096) (lf 44535388872717) (lf 44535388872717)) (node (lf 974903) (lf 8191327237512327004198) (lf 974903) (lf 974903))) (node (node (lf 81605370723245044590002182) (lf 7527082324569524437036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 1026937271326900308) (lf 3557187603) (lf 3557187603)) (node (lf 134154915848388) (lf 882806691161735176) (lf 134154915848388) (lf 134154915848388)) (node (lf 3277079) (lf 7969885257028256448574) (lf 3277079) (lf 3277079))) (node (node (lf 10268893321) (lf 954862082686779444) (lf 10268893321) (lf 10268893321)) (node (lf 137451705688242) (lf 1130512367248523272) (lf 137451705688242) (lf 137451705688242)) (node (lf 15772459235) (lf 7231979437793722482700) (lf 15772459235) (lf 15772459235)) (lf 819738704393715736)) (node (node (lf 12013838499) (lf 8412670160794827784246) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1130494776270176282) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177933) (lf 101165136740374) (lf 16175177933) (lf 16175177933)) (lf 116557561659476))) (node (node (node (lf 1368199) (lf 1080947481506611224) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 15301640264) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1103492972131467326) (lf 6376005711) (lf 6376005711)) (node (lf 7986864223) (lf 999910174259494954) (lf 7986864223) (lf 7986864223))) (node (node (lf 5435957257) (lf 864785694508711980) (lf 5435957257) (lf 5435957257)) (node (lf 3557179412) (lf 128658296356966) (lf 3557179412) (lf 3557179412)) (node (lf 14564360344) (lf 7453376393276635529224) (lf 14564360344) (lf 14564360344)) (lf 3309863)) (node (node (lf 85232590957988797898440714) (lf 8265096207105371308084) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015911309487) (lf 1103473177566429196) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906676933) (lf 909811792090447892) (lf 15906676933) (lf 15906676933)) (lf 11543863340)) (node (node (lf 11611185285) (lf 8634112154473037873206) (lf 11611185285) (lf 11611185285)) (node (lf 56630151012419) (lf 1130500274499485732) (lf 56630151012419) (lf 56630151012419)) (node (lf 132507192090831) (lf 909811792090578970) (lf 132507192090831) (lf 132507192090831)) (lf 1080989262411497483)))) (node (node (node (node (lf 286731) (lf 7527082313574408159256) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 954865383637680186) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 1103489671985922086) (lf 48933703852041) (lf 48933703852041)) (node (lf 974931) (lf 972878685588357156) (lf 974931) (lf 974931))) (node (node (lf 42333143932933) (lf 837755300651417628) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737416605713) (lf 8855392030659290234956) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192777) (lf 1130534361910591562) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293443) (lf 104465953325118) (lf 3293443) (lf 3293443))) (node (node (lf 29139004465171) (lf 981879284820557868) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 1080987063925211232) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338079) (lf 999876089398591500) (lf 6510338079) (lf 6510338079)) (lf 3162439)) (node (node (lf 4228112411) (lf 1080962874669400116) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 16845832212) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 107764488110100) (lf 131407143297191) (lf 131407143297191)) (lf 12214951990))) (node (node (node (lf 1335443) (lf 954846689523990552) (lf 1335443) (lf 1335443)) (node (lf 1515685) (lf 12885491776) (lf 1515685) (lf 1515685)) (node (lf 129206509461699) (lf 138003205521450) (lf 129206509461699) (lf 129206509461699)) (node (lf 2056371) (lf 101166210482214) (lf 2056371) (lf 2056371))) (node (node (lf 7526974222789667537028) (lf 10469965852) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686381) (lf 1080976068808933452) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 7453178234893030866952) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 122058139484240) (lf 3211535) (lf 3211535))) (node (node (lf 10256632915856606773254) (lf 8264961099116549947444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526425) (lf 1130493675550572552) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 792710503452721164) (lf 17248821471) (lf 17248821471)) (lf 3244383)) (node (node (lf 123158188490904) (lf 8633941017687197483062) (lf 123158188490904) (lf 123158188490904)) (node (lf 8338874188302428700867) (lf 138001058545686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407546245347) (lf 828747003898052630) (lf 131407546245347) (lf 131407546245347)) (lf 589835))) (node (node (node (lf 11074084997) (lf 123155503644696) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 1080969471739166784) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633050636) (lf 134703463465030) (lf 43985633050636) (lf 43985633050636)) (node (lf 991350) (lf 111063023042602) (lf 991350) (lf 991350))) (node (node (lf 1695889) (lf 810742498980167724) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 1080980466855444564) (lf 12550840499) (lf 12550840499)) (node (lf 53332287332377) (lf 972878683709308936) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 8191264200311683235902) (lf 3195163) (lf 3195163))) (node (node (lf 119307280507017) (lf 1026919677798449204) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 137997836746760) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 8191210129628363997196) (lf 15504007363) (lf 15504007363)) (lf 981868290979348504)) (node (node (lf 29140078338083) (lf 119858981978166) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311429) (lf 1130507970409906202) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 7453367393773962166294) (lf 15906480301) (lf 15906480301)) (lf 1106040))) (node (node (node (lf 9739988966106397196292) (lf 8412490002516081475612) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 1080983764853276744) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1130534361105285182) (lf 7449731147) (lf 7449731147)) (node (lf 7919747166) (lf 909828291610361904) (lf 7919747166) (lf 7919747166))) (node (node (lf 11879456909) (lf 1026915279751938092) (lf 11879456909) (lf 11879456909)) (node (lf 134152768102578) (lf 15704457322) (lf 134152768102578) (lf 134152768102578)) (node (lf 52232909905995) (lf 8781559980984648679432) (lf 52232909905995) (lf 52232909905995)) (lf 3244331)) (node (node (lf 120409073885339) (lf 954862085102796852) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935550638) (lf 138001058463756) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892455) (lf 882795691481792532) (lf 1892455) (lf 1892455)) (lf 1080958476085461003)) (node (node (lf 15369281669) (lf 864793387868880954) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106338197510) (lf 1103490771363348516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080995317913796814) (lf 101165405175834) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1080992560946429959)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486313005409049673752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 8265123232001670463546) (lf 11208532105) (lf 11208532105)) (node (lf 58829979607107) (lf 134701315129382) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 7969849213937586257956) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 864776898415689756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 128656551526476) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298487312) (lf 1130534362850115672) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211529) (lf 909834889216999492) (lf 3211529) (lf 3211529))) (node (node (lf 46732801155093) (lf 1026915281094344748) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 8855491124144743727206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373646) (lf 6051225687487578062860) (lf 123160269373646) (lf 123160269373646)) (lf 3293511)) (node (node (lf 6375858207) (lf 102266795671606) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 138002265882644) (lf 5570617411) (lf 5570617411)) (node (lf 1892581) (lf 118759604551700) (lf 1892581) (lf 1892581)) (lf 12483387450))) (node (node (node (lf 1089541) (lf 8043699234030272217112) (lf 1089541) (lf 1089541)) (node (lf 1450121) (lf 116561118134336) (lf 1450121) (lf 1450121)) (node (lf 8634004080183119200394) (lf 1130507971886301232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224480056518695862450) (lf 7231979452087373643814) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 139275) (lf 1026906485001322524) (lf 139275) (lf 139275)) (node (lf 12953460881) (lf 131955623329876) (lf 12953460881) (lf 12953460881)) (node (lf 48384216547396) (lf 101164196904968) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326223) (lf 1071978769453793374) (lf 3326223) (lf 3326223))) (node (node (lf 819738705199775878) (lf 7822257255745224917044) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576115739) (lf 1103478674856214536) (lf 34638576115739) (lf 34638576115739)) (node (lf 6913040483) (lf 7453277316283856453644) (lf 6913040483) (lf 6913040483)) (lf 3244399)) (node (node (lf 2617548835) (lf 1008906378532159542) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 1103492969447112726) (lf 46734412161093) (lf 46734412161093)) (node (lf 1126030764565946570) (lf 7453232285785140805654) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 13691347020))) (node (node (node (lf 13221798021) (lf 10201530392) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1026932871938015304) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756131049668) (lf 16443179088) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056411) (lf 130854232637482) (lf 2056411) (lf 2056411))) (node (node (lf 1695879) (lf 819749698234925100) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 14630715482) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 7305766411889671651336) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326235) (lf 8781623061066245931070) (lf 3326235) (lf 3326235))) (node (node (lf 14564139161) (lf 7822338320538517733428) (lf 14564139161) (lf 14564139161)) (node (lf 4362592311) (lf 1130525561388253192) (lf 4362592311) (lf 4362592311)) (node (lf 8634112179769926238370) (lf 8781559983183671934988) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 954848892238331932)) (node (node (lf 10773132750418740527108) (lf 8265123229802647207990) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878448541828) (lf 1130514567479771162) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211051) (lf 738675004102967322) (lf 7584211051) (lf 7584211051)) (lf 119854821228551))) (node (node (node (lf 9731907717) (lf 8043591149838238384156) (lf 9731907717) (lf 9731907717)) (node (lf 4228243495) (lf 1080987063388209224) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1103500669115629636) (lf 13893198023) (lf 13893198023)) (node (lf 17248952545) (lf 7231979457584931782704) (lf 17248952545) (lf 17248952545))) (node (node (lf 1543675923) (lf 918828890037256236) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 1008926171352268890) (lf 34638307680295) (lf 34638307680295)) (node (lf 51683154083914) (lf 693631310173995020) (lf 51683154083914) (lf 51683154083914)) (lf 3211569)) (node (node (lf 981886983818403978) (lf 128654940913716) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 532542) (lf 134699570298892) (lf 532542) (lf 532542)) (node (lf 531485236082262086) (lf 999889283538255892) (lf 531485236082262086) (lf 531485236082262086)) (lf 98960878764043)) (node (node (lf 125906229436549) (lf 8633941019886220738618) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457193447558) (lf 137999715794980) (lf 126457193447558) (lf 126457193447558)) (node (lf 1076488969238724782) (lf 8191210137324945391642) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 131950724448368)))) (node (node (node (node (lf 1597573) (lf 819738703118647320) (lf 1597573) (lf 1597573)) (node (lf 1450151) (lf 8634085135074296856634) (lf 1450151) (lf 1450151)) (node (lf 99740291233317385788735498) (lf 1130534359494672422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 101166210170918) (lf 2007267) (lf 2007267))) (node (node (lf 95118293082253) (lf 8043735265026314502172) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124835161333678096) (lf 8634085144969901506636) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704933443) (lf 7453115184498247565320) (lf 5704933443) (lf 5704933443)) (node (lf 3326217) (lf 909835988728627270) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122309) (lf 8855491092258906521644) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416639157) (lf 1103458883646619656) (lf 12416639157) (lf 12416639157)) (node (lf 14967062734) (lf 828747003226963980) (lf 14967062734) (lf 14967062734)) (lf 3244363)) (node (node (lf 12953297041) (lf 8633913996089433210934) (lf 12953297041) (lf 12953297041)) (node (lf 13356277955) (lf 138003608223764) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 999903577189629972) (lf 1925227) (lf 1925227)) (lf 1053944574500093959))) (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (node (lf 58826892337187) (lf 981890279936835648) (lf 58826892337187) (lf 58826892337187)) (node (lf 1679437) (lf 1130514568956166192) (lf 1679437) (lf 1679437)) (node (lf 991351) (lf 909818389563260966) (lf 991351) (lf 991351))) (node (node (lf 253963) (lf 8855491083462813499420) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 8634085149367948017748) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 7453277314084833198088) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277077) (lf 7969876249829001691198) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 8265006135112823734324) (lf 13745439023113) (lf 13745439023113)) (node (lf 34088820293658) (lf 1130507969201946632) (lf 34088820293658) (lf 34088820293658)) (node (lf 6913024067) (lf 101164465651724) (lf 6913024067) (lf 6913024067)) (lf 3187075)) (node (node (lf 6644097059) (lf 8265060179407863906358) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021381) (lf 1130522263792844822) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906726117) (lf 7453277321781414592534) (lf 15906726117) (lf 15906726117)) (lf 1080976068271767563))) (node (node (node (lf 319495) (lf 8855446045267516456984) (lf 319495) (lf 319495)) (node (lf 129754184655012) (lf 1053958868151468104) (lf 129754184655012) (lf 129754184655012)) (node (lf 129756131000460) (lf 138003608961118) (lf 129756131000460) (lf 129756131000460)) (node (lf 2105589) (lf 1071961172301299754) (lf 2105589) (lf 2105589))) (node (node (lf 1140957193) (lf 8486340038001930223660) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 131956428636256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622493337) (lf 8781505937789120135176) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162407) (lf 972886377069412422) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 8633995059783214399540) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 137998104690700) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778798116) (lf 855766396733407252) (lf 6778798116) (lf 6778798116)) (lf 810742494416699399)) (node (node (lf 15369281699) (lf 8634085132875273601078) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1103473179177041956) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 828753601236353050) (lf 7449960495) (lf 7449960495)) (lf 123154362990688))) (node (node (node (lf 221195) (lf 810733702887145500) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1080990361923141704) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1130514570432561222) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 882802289357127728) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 8634031084182186917932) (lf 5570256915) (lf 5570256915)) (node (lf 531458844581576726) (lf 8855473103149164445786) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 122610245001371) (lf 792710503452540940) (lf 122610245001371) (lf 122610245001371)) (lf 3244351)) (node (node (lf 15944730714125) (lf 981883682867068980) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575609) (lf 137998775795732) (lf 12953575609) (lf 12953575609)) (node (lf 16040911015) (lf 96760244813844) (lf 16040911015) (lf 16040911015)) (lf 981883684142137396)) (node (node (lf 10847144907794593103878) (lf 1035930175722291258) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 1103512761596231716) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584202800) (lf 8191264180520473935898) (lf 7584202800) (lf 7584202800)) (lf 8486204919017992585240))))))
set_option maxRecDepth 524288 in
private def p33635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ec7f78b391f523fa45e581fd01f61b9434686c7025604fc5c54fef847230d27f5c24114493f961ca83ee9f7b3e6c3b48c07017e3fc46108ff501aa03647f28fbd1fdd3f960dd8fe504f2017c32b86551ed62f2c7fb81ff0ade15cc61e8f2f1fd630fc06385a30d5e1a1438e8fb7188a13cc20f838f07e93fde7b58bcb1fca09e402f86e30d121ac406381911f6e31127fac769180e02fc7cd8c21037602147f88fe504f2017c32c86570caa18bc315862306da0dc419182f51eba03b418b81fd01b63dac3718bcb0d121ac40638191188a11f423c8593187a30fc2b985a31446057c57e4ff3828e01ea7f8c08118413fbe7f2827900be031c35886890dc63fa402f8f7118413fa632c82f51fd13ef67d48fbc9fdb068c28d4feb8cae3dac5e581910a3e31127cdcf9b0cb23fa61b5837f18693f9e028807a9f371da405f8f9b18853f9632b865508de11cc7edcc3f1e5e30f27cdcc07184206ec13c805f05ea07f437186890d622db403e80e308d2031c7cd8f6b179606447ed8c449ed7021c7b54fdb80fa11a437086850e3a3edc23c847d187e30f42d18443072a106a7dbc6570a3d3e6e5d68fbd032a3e247cd8c448ed302fc32c82831f6e3e747d7876906da0dc4191830b041a30d41b9827501022dbc127865d0cb6182c48d85fb177a063410c8bd917ee3e240be8fda9237195448d85db123d1da605f8faf1f6e3e7414180670cb23db41b683710616083461a8b6f06e6195c127800b08c211a423a876901b606a428d8c928ed319543b685db0ed1002e040824f01c2002a7f1cf2f190d3f8607a80fb1ea22f227efcbd31e5e2f5a7eec06f000a04aa14ec29d018d3f6e07080431fb3024c14b8fd78d463f563a086f69f9b3f340634fd38e7a1b127e8c6c51f9f1cf43584fcd8d663f2e790812a9f6f08647db429d8d6a0a747e4c6910df53f1e7e28bdb032a2e8a7e2c18d03222f027e1c00907d5002e13786570caa0a5c7b486f500160174030868117562ed43758f2f048a168c5dc4fc180fe02045e44fbf81d203945a74fb78506021403380bf0cb20db41b8837306060c2c07680db1f523edc6118baf186a2f3413a818d00fe118402e8f6901d231627dccfb91f7609347decbcb031a2eb27ddcbc9031a2eaa7dccba7031a2f127dbcc3517d209346114fb58e7e1b027d9c06f1f63031c7b1cf630d293ebe1118c229f5b1ce43694f7d8cb20df4181836a817f02fc7c68c48817f3df405f865d1f570a2c12f4fa784d6017c32c80c71ed21ac41b9868906d61b8c17a81fc9f4b3dc41b982f506d53d5e7ab86de9f4306340954f7d9f4e0bd47d080bf04ae31247d28b5b01ca016c61982690cb23df41b68283183e2e847b8803b0dbe1a0434a806f18c204fc1828bc29f5306247c44fa78cb23df41b54fa5845a31827d1c73f0dbd3e8605f8f8d1f393e7e3a086ce9f3b19741304f9b8cb2195c28f851901b2068c1b64f9988f2147a7cbc73f0e1d3e56232806103223e4e06386b10d121c4c1f44f918d9e3e3e3a086ae9f1b19647c5c27f07020db205fc0bf18c13e2632c86571f0f021c0bb4f5d8c5e188c0328067062e3d7205fc0bf1ed93e0e340869500dd3db632c837f06d902fe32c8f6d019a034461980bf04fe31241268c01049e2df402980ad0506307c17a8305178606247c14f858d8e1ce43724f8397ba03ec0c6805f174208b45ad813f007603947c0c12b00de3dfe3608f578e7e1a527a5c7410d7502fe32c8f7d06d63d2c7be80bf18663d5c5e14f7d86fe31827bdc0d90a3d3d5e7bd80f501f63d5a78ac0891e293dee02e865906d60db417a8267050604bc60f86c9037607f47bcc6910dcd3dde29c85a69eeb1b9c06386910d693dae32c86571ed502fe05f8bdd031a2f0c6308f738cb20c147b6c37f06d502fe05f80b90cb2195c043817702fa06245d08b7d0082024c35186850dee031405c86591eda0db41b98381052e3122061c0c501863dc60dd81fc9edb195c06880d91eda3dbe28f8c989edb196432b819503222f0c5ee8f6b820205ea7b4c2971ecf031c7b2c6f51ec71cfc3564f618cae1954238846d1ebf32247978c8e9ebb196406a83709eb7196406683709eb313243264f579ea22f727aac6450ce13d4e0f68f2c9ea3196432b8f4f810e05ea7a6c47d0a3d3d2e1828c609e9319647a3c28706d93d1626b864c8143028422f4f438c8219327a0c63f0ce53cee31e8f3a9e7f0a2c1ba4f3d8992149a79dc2cd05dd3ce632286729e6f191c33942bb8cb20d22155c2bb0556036a79ac6030cc9155e01780310aad3cce2e583cb08ad3cc60e3834a9e5f022423b83a708793cb631e832905d93cae36f8f298e7e1bd21a5c65906953c9e06781ac9e4b01a41f9400180120014000846508060fa40968f238e2a3c8639c86c69e3f0fd478ec57b0b0218da78dc2cf05d93c6606980d700693c5e034847707e53c5623c843c9e27055c2754f1181e2051c0d54f0f8902036a786c463092d3c2e28685289e1303c40a381ac9e0f03c4782c0631e07055403d4f01819606c277fc70f0e7e1c9277ec2810be93bee5a584f316ad3be633d86649def01a41cf83f48ca3190c26d86509deb104c27b4ef38b9e1992778c41309f93bbe31f864e9ddb04240ba4eeb95be133455b4ee98c861942773c4a9095600d2772c2910c013b8e245848f1541) (ReplayFast.packedGroup 6 0x3fd405f85d91fdd3fd60748c189fdf02fc3b486550cae3cbc60984731fe21a34137865d0cb6407c14d86f50d023fbc7fa501f849a2f841178c0a94fb02fc3b48f6b0faa402c80c88b91f821a3432b8655203e3cbc53e9021849a2fcc1178c54a03f02fc2b981bb00be1a341378659203e408412286eb0dda1a0434286f50dc23dc417a836b06e60a642fd8c82a043176c05f501f817e15cc346826f0cba196c1268bf10462182c6418fbf08d217ec2ed901d8376017c32c86570caa2c0c5148feb02be1a0406386f50d620a7c34483730dc60dac80dc2f51ee1406632b8655178e2f5c2b98f2f17a5402e45c87d5017e197432d86550b4617643058aeca01315c43394ff58c162c0a7f7c6ad0dd6091412381b902be2f84063823101ca2cca7f5c6ad0dd6031c0af82489f9f320c45d8c9291733dac7e087d5017e1a3413787690cb2195c32a8c031792017c2b98c291e5e22ec7e78c2b186211bc0c884f3018e1ab435786b10d021a1434486f50e3a1b8c45c81fd1fd30bd41b583730bb20a7a45cc6550cae15cc6148f2f185611bc00a85db083d1fae02980ac8fab3dac05f868d04de1da432b865511723cbc45d87d5180630c45e48c2b08ea020c7e7805f117630c432c81910fd6031c7b486b106e61a241b586e305ea08027e7c06501ba03940708b351fde2daa3f5c8bb186213cc0c8808300be3dac12587eb018e037407280e1166a2dac7f990108fd7092c041805f0cb21abc35886850d121b3c38e86e3040207fc17a8011002a3d6c1b88163083203440be843f012202cc5b547d5917222ec7b580bf0d1a09bc3b487eb14fa168c6178bc70faa306a617c08100be06ec7cd8b11848a2bfe3708aa78e821bb23eac0bf0ed21a3445c87eb14fa168c237808104de197432b8655032213cc3ea890d04be08bc1188aa7018e1ac43448c0b0dc63e6a553c0e5167929f604088bb0caa195c7978f6b00ca2f5c60a8c8d032206ec23a8fa701ba03940708b4b1fde2dd2485c04d00f51fae04088bb0caa195c7978f6b04de1fac2fd829312162f5c60a8c8d0322017c7cd84751ee9246e7e786e29217195c32a85a31926242c02f891b0fa9242e2378c930102242c34486e31f363062485c6b1018e06445ec47eb91763dac137890b08de168c2f187370d121b8c3f58c1b0fdf017c7cd47eb8cae19543f785990fd629f457e47ef8cae19543f78b0314fb3e6c48dc4f3178d242e04088bb0caa195c7978f6b04de2f5c60a8c8d00be3e6c23a81910dc61a2435880c701d2322a45dc47d1f6d22e67b580bf0d1a1da432e865b0c56188c2c98c2f1172237c30588ba91bf09bc32b86550bf6403c149824115fa02047f88c1919062f647cd847320161b8a45dc6590caa3fac58b48b9985e1da47f886230c56164c7b580bf0d1a09bc32e865b11722f1c7cd86df0d021bd43058bd901d217ec7fb48b98cba30bc485825f039a07a446f80810ed23fc4311862b0b2602fc346826f0cb6182c45c891b117617ec60c81bb1f361b8434286ed0bae091245dc0851ed609bc32c86570caa22ec58b8aff144a027c7f980ab0bba3efc21c80d91fd1246e04086590cae322c8068c1501d217ec0dd8fa715fe057c51248b98cb2195c32a85a314fa288c57e8b1102ba158c45c83b901562a9a485c7690c4618ac2c980bf0cba196c305891a91bf1a3405f890b11be11a42398c829217019406e80e501c22c840a3807b003604d246fcf9d185e02043b48ff10c4618ac2c98f6b017e1a3413786590cae3fd406680cf06da237c0d4824f0a36242a7facf9d185e1da4311862b0b263dac34680bf0cba196c3058ff51236093c5b98b6116f217ec20288bb1fe62c8248dc6551232175c48d490b81022da45b08b7b20123e6a46fc26f0cb2195c32a890b11be24642eb8fe8a0071ab439f86a0985f30bc59a90031851405e02a80b0a007400c80ac4051859404e070825305354046042804d0159403e32c86550bae288a45dc6590cae2bfc512815d11753fce0328ff31fcf01340c54c2f817e30a42398f6b1f821da47f886230c56164c032868d04de197432d86590cae182c61680e90bf62bfc5128a7f1fd2100c1fe80cd185e309c0a78fe6a01b11bc2398c7ea0171a240af90048d271c6406386930d6d3f0e36f86e70d021a4434a87171f85400e3b48ff10c4618ac2c98f6b017e400c34650098dc60644803c689200b1ac406350038cba196c30590019f7e09bc32c86571f822f246148c2d166a11cc2fd8aff144a057c7ffc0c70d5a1ac434086890d2a1c4c7e1cfc300e53ff639e87129fd33dac32c836d06e20dcc17a829f0dea1a0435686df018e08047f44ffb80ca0c1409c4ff98dbe3e6a7fac0811fe2188c315859304de197432d860b1f7a3fd47cd86df0dc61a0434486f50d623fdc2fd8c8317b2324c2398191018d3fde32c8655162e2894120829a9feb020413786590caa30645e38c1b08d217ec0c88b17144a031c12086b51f920a6a7f8c05f00c2304a7dec08104de196432b86551f7a11a42fd8b1715fe2894120829b0dea1a0435686df018e3e6c7f4c15f178d3ef632b8c1919063e6c23986e70d221c5c1f583951f32322a7b9cf7318bd3e6e0dd81fe8d1b3e6c7de80dd0d1a01947f48fef809a3fca7f4cb3901ce310a346cfbd01723e6c05f8769180e09e402f8bad1842)) (q (ReplayFast.packedGroup 6 0x1062395c6551e051bee134826b18050a867f88f6b052e1be439e86e305421bec7b88c0a8df73fc460181fd036e08c45f142a1852e1be439e86e30d323fc47e082a11ee207f459a8c29000e405403942a1852e1bec398872b1fe219545e38c1316660a842fc85f308c212047b4819118350a8660c865708ca10147b384990322148460d829d8902146a14cc28b00160a1c32a86591e920dcc1b882f5041a0c2c2f885f70bf211fc2408219044a3efc14c82a10df21cf434386c5174e09a414e4ba780ba30c47f08195025d0a7602e82870caa17dc240847f08f6020414e8fc7032a3d446438b5717fa323407a81b9007a0e5400b42999f7e2eac1348299177a2ed437c8ba716521014030873d007a1a64039468188e211b43404fa78cb20c141b84f8f81d640425fbcbf71eb70a1c7b64f038bee16642f9429d8caa17c42fb85f908c20a725fbc28b00152fc60a9837f01e206aa5f0c2c305c917867e5805f0d661b9406385e104052efe0638f8f0dd92ece39f86ea8fab1f548138b6a96cb195c32a8c2b1e5e30a258bc373053d29fe48d8f7094931cf4371491997562e1c59a890b827e04aa46fc0e501c22c823eac253049e2f8a348c73d0d311a3602f90248d0b168c60a4681982a3cbc609429580ba1a42005c769017e196432b86550d1a09bc3ea800b052a30545d48ff501123cbc02e8c1308e61a0460180810d0a0dac17a8f6d01b210f40188f51178e063407d8691818e1ac4344c6890d8a04ba342c2950ed2002c60a80bf0d1a1f541bf86818caa195c7978c1308e62ea402e8ff504de19643178623062e0dac53e837301b2408c6018081018e1ab460c86810bf61bd414f42958faa02fc346826f0ed2195c32a862f0c46017c14a8f5d062e3d6c53e80d101b21a14797843d003e00c41c783a11ea2237c5da8bb3175611cc2b98f9b0dce1a4438b83eb08020ffc5948f03177d237e7e086550cae3cbc02f826f184631445e681bb08e615cc0c681ff0dc61a243588c590e6f03a40634685852a002c62a4295845e0a5400580bf0d1a195c32a82390d0a3cbc5f98b4b036e1cdc072805f04de322c2fd829b0dea1a0436f85db03fd1cde1268c2a8d0b08e405f868d0ed2197432d862b0c46164c3428bf1165e15cc3058bf70bf6101453f4685817e1a34005805f04de1da40db8685169622e48068c7f01ca07fc7e1840519151a1605f868d0faa1a1414a85db0d1a3efc0db87690c4618ac2c9805f017e09bc0ff86df0d021a5439b8b47007a01bc09f8b928fdb0e8422f4737817e11cc36f86810dea1cdc05f868d04de197432d860b169e17ec7fb8b348e6f022432b86551f8610142008c751eda0e8406c843c8d0b017c1378ba716522ed40db80e508e615cc0ff8fc3080a2ef214ac00b0faa02fc346826f0ed2196432b86550c5e188c46f836b062e0a543428ba917723cbc1178bb5174e15cc1268c2e8d0b1da434687d50016237c14a80810c4618bc32c836b062e0bd405f865d0cae1954315805d0e6e022479785930d0a08bc7b6825f17c20364126843d123200c47f78f51178d1a163b486230caa195c05f868d0016196446f836b05ea18bc3ea8317052a017439b8f2f010209bc0dd8f710dc21a143768245049a093c11c822f16ca2fc45978fa908e603947dc8fa68e6f02041378c1503763dc437086850dda0914126822f17e50a565d58c2b00ba19641b582f5017e09bc32b86550c56188c0448f2f0b26242c06c843d180630a401884730ae63d4452487ed04023eec37186890d621cdc06382950bc5242e32c836c91bf237c1bf8c2291bf002c1bf8c550ed21f541bf8a7d01b2034405f868d0cae195421e80311ea2302c311862b0caa195c79785930cba196c305826f0caa31442b98b1711be30ba005c00b06fe3fa4805890b037602fc2d1805f01061a3413786590caa0dac17a8f710dc21a143768245051e3bbc5264fe9817e242c2d1901d0016402c23780830d1a09bc7d3818d1f4a0934127822f178a3ea45b24fa58376017c32c82450dd61bb434086850dea1b847d282969f4f017c1378659018e1ab435886810d121bd43718f9b1fd23dc2485c0bf0d1a1f54041846f2016002c80e890b1f4e3f8402f826f0cb23db41bf80cd01b20dac19381ab02fa40ac7d48b6b04a640b2815c0830cae3eec5e480c70d5e1a14367816309e6147c618490b81ba03940708b3516d6018c0a9890a9f4f3e9c8158fba9f4f3e9c0db902d845e2f8a815cb871f1205f402f826f0cb20dfc7d4836b16d60bd402080930d421a8c34086850dbe1bdc10085d9053540a6117825ea03b002c80580bf0faa1a345d5808304de168c0dd8239045e2ca45d380e5049a30bc12285d91fdb1bb47ea829a80171f545d787690faa29f406c86590c4618bc18b836b001606340ca8657179a3fb462f400b8ed21f5432c86230c5e0c5c1b58373017e11bc3468c2300162dbc7d48bcd017e308c2d1900b08de020c346826f0cba196c3058c5901d217ec80e5027849a2d92805c7692016302a812c03b00dd408e32b818d032a2f1c60d8fed9fda3e22805c0bf0ed21a3460185a30cba1954117825f17c20934777892094fb196431786231eda0c5c1b848b9982a15cc63f47d58faa3dac05f87691f8222e4805901914fa30542ed8feea03f1d043514f679ece0a6a7f7c7690d1a) (ReplayFast.packedGroup 6 0x16c34e86c91fb911d623a8f609237246c10050278cae19641a989988e031ce43804f839f061ab2812c65904fe0dc2811cfd30da1407639886f2a017402c5ee501580ca04d2805c33918653fd60c7807f1fe91c2639e87088e331c1438c500385023fde30385f29feb0d7c0b08ff38e063fa639886d49fc3400c0634fa58d5e031a7c8c339018e3e440b04f6398420ce461b4f5b80b6037c7ad4f5d827e2e3a7adc09300e23d1634886a49e5b03ec0954f298cb209fc1b64be78102090a5e2c35306e92ec639c86f096231cb438286aa943f1bcc39886a8940b18fc7a248e1810a03bc12b87ea908f3e345e548019002044c08b88a49003211c08e88008f472f043368bc28f4310143cfc0c71ec601c23b6c6b5018d18765e78f6b17610a665d7828f9ed62f32146c2c305cd05de146828f053205dc30e46eb8b3217da35dcc4b04722cfa0bbc76d0d7630dc32b865902ee3ea40be8b71172201f4070804101261a8439f86eb16e201f461b8c2504d209140dd81b9181a2fac10a8c4a8d773dac32d865d0d761e843cf87a3071a3ea411782648f4318bc311865d06360c5410a832304be238235dc62f0c4619741b988e106820c6c3d0831486830dcc32a86590d760d024efc6eb1e520a5a3d1c6550cb21e8a472c5fb1451238632a865911c20d4c472482583762c447b8461d85320a3c14688250c3a2f1a412cbcf0cb6195432c89df104a23841a988e513ef0c8c1c648258cba20924efcbcf0cba1e7c412c25f042a2f323d1c6bb13ed1e7e32a86590f3e238230ec28f0532196c0fd861d06e61e8c1c6476d8cba195404282610ed91e8e1478bcb05322f3c136828d0f46209436f873f0dea0a5c0748bd893b72f744d7c66d17b51e8e3d1829906b62f3a3d1c28f051a197432a86592052238230ecbc7051e2f2c14c8bcf04da0a3432a86590c3a1e8c4fb8357104a1b8c39e86ef048e2f2230ec2990c3a2f1c1478bcb179e0a3431786230d760c4c19389af01ba03940d58ff3165526be35d82f504da0d4c4d7482580be20924d7c05f052e1be439e86e3104b3dc45e4461d978e2f3c31786230caa19645d1831b05f21aec4cf4299851e0a3430e8bcb05322f1c13580bd1f3a02140058fbb1eb63d7407680db08f62f5c5ec808301d23e945e447a1842a097a30ecfbb0c5e188c7b5861d1eda0c5c14c8c3485970df45e6428f851a3e34147862f0c460b2c5e787a1055a1aec11a8be68f430b2c5e7828f0c5e188c32a835306b6239446a832317cd1e7e1ad88d48d770d6c32a8353135d0b2e11a8f6b051e18bc3118655062a0b2c15686bb11a90b2e3178623062a0a3c32a82cb135e1aee1ad8c4a85970a3c1a98c4a851f18bc31186550cb2238415689f71f1a277c7b58235062a3fa2146c28f1f1a0a32147c28d05960a3c4ef434186ae267a147c62f0c46195432c8f6b046a0c544cf828f1fc227da147c6550cb21e843d286571436197415482b9056e28a40bb8fa901b6068c50f850d18be11e422d8c59091a2812146c2cb0c5e188c32a86591e5a2f147b58ff5051a30dc1a0828f13ed0d066108f6b175a30dc7fa86550cb20c8c4cf89db05f20854603428d9fea195432c87a50cae0a344fb8323065e267c515882502ee068c3288a1e851b3fd47b5862f0c46195432c828d051f0d5c1a0899e851b0a3c1468f6b0cb219543d1879f1762309435d824d181a2fac0dd822d04922cfc5c886ef1fde04fc39e869900dd3fd67b5862f0c46196c32a8659071a0c544fb8fe9933e3f861ab8c4a978b2f345e28bca9f970a7c2fc85ee978b2f24126822f17893cb67dd8f2d1eda2f32796cfbb1e923db461a46bb842a086c5f5824d186d187632c8fbb06e10b2e31786230caa0b2c1a786bb06860b241618bc91ed60d4c796861d042a3f8418d89ae8c3b3dac30e862f0c46195418a82ef12653cb631786230caa3f2c7f08f2d062a24ca7e5c61d0c5e19544a089af063e0bb25f3c21f06251aee35d8be7045e2f325f3cbc5049a2f2c4efc23517991aee1ad86ba93b70e1c7d487d516da09445f346bb9ed60cd41a7862f0c4619541a986bb039a276c10a831b135e0b947f049db9ed618bc311865b0caa0c544d7822b07191aee7b580870c3a195c31786230caa196431686bb062a276c4d781770346277c28684f90a4e127426484c313911aee31786550d760c7c79689ae8d773dac32a86bb12660b941268251046a3ea45b646bb8c5e188c1a0c22306350b2e19f834105960b2416186bb1fd23f2c5958bcd046608b45e5824d17893fa61258bcf167e3fa45b880eb031240427f4c251049e2fac1148c368d773fa45e78f6b17623ea45b88b9101be04fc7f7805b00de1a5c3a086bb010e195c32c8b91024205f40bb4fef80762e427f4c6591f763f2c1b68655179a3f86191832912653f2e7dd8f491eda3e3461a4fbb850e3ee613f800a9e933dac31786230cb20a2c00582871eda0dc418b8fa904321f5277dc2c906b60cfa5fec6bb0e821a5a5fbc2c3067d2f8e5e485a317ad1c8624e861885433bec59540bd85161964005828706e22fdc14c828b00160a1c31786230caa196417a831706da0dcc05e847f0afa17da05ecf6b1f821bec7f882a101ba02f407080e9185a1cac069847b09023efc60c8b7917b2324c6458c831ee20134058839509e61b9c21f87310e42))) (q (q (ReplayFast.packedGroup 6 0x36421e838f21292e9e362865906e20bd45d38bab1f4e308a836c05b191241b463e45718ae2186284bc0e718593bfe010904498f700e404b44f18ae63ffa17bc4f309e23bfc279802105ed13c601084f3191e30ac13a8475032201fc02d84f1018e039461f8f8d18f513c601084f3191e30ac13a86590d621cf437182f718d20dc417a84f1182a3db67c687689dff3eec6344c7b8cda31a2278c05b1ee10bde3368c8e8043195c32a84f100420224797847b087210f4643843f071e0e8463d803f08020bdc649472b8d221bba17bc07f00b6039c23282f704ce0a1c636818f20f10bde23280e70caa17cc2fb85f90ade125477f9016804313c464684f5004201fc02d8c9301ce118c3958267050a0a1c60d8c6d186206ec0c780c70d5e1ac43a0873d0dda1b8c1248f710b4a0bda395cf6d0e55424e14f8f2b1ee13e56231805b072a3e5280bc05b1f2b10141f54f6d89e2323464980d3019e11fc6438f9518da30c47b690a11f893db632c836d080a13c4646839508c6039c010807f00b6195480b83eb0ade17c42fc8f6d04d23114838c37d18bd3db623180c70d5a1abc39f87410e4a1bb47b65017991a118c073807f00b61c4c39e86b1018e09a47c68c449f2b13c423f8c87080a0e5406780d308c6039c010807f00b619540c78c3104e6031c35686af0d621cfc3a0873d0e4a1bb438983eb0ade17c42fc8f6d892a10fc20984410886091c63d8b7b0496405a63ac0e501be2db2278cf95050e099c06c80d109e6195c32a84f120fe31a4635843d071e424a278cf95050a0a0413380d901a213c42798191004201fc02d86570caa3db484b8f2f087210f421f838f0742426c2b785ef0bf242946218c8318ea03942389070a14b064403f805b01ce119c84980c718e21ab4205873f213f1c9424a509b832201fc84d8c43190631d4072847108023ffa84dc19100fe016c07384672126414c609509780b6322c60a80e708ce06ec0638f750d5e1ac43a0873d0dda1b8c12481fd0a7a0bda7b6cf9501aa3db27cac72b1f2a425c279819100fe1964230847b18d2426c64583712106039c17a80fb052a09a47c68c3ea12f13cc32b86550cb2425c2f985f71856022421e8c2d184a2d94013838f06da0aac8498c210afe1bea84bc47b18553e5684b90a704e6427c2798191004201fc02d86552106322c07d80e708ce031c35686af0d621cfc3a0873d0d2a1c9436786ed0e261b8c0b08f950bee15bc8528c7f0b1e305417c81bb04053e5664580e701a6033c23f8c7f080a415c7ca8242a14f13cc32b865518563db4044847b004e10f284fc06500423db4139909709e6064403f805b0caa322c0738467018e1ac439e87130dc6427c2fb856f214a31fc2c78f9b1829429623390a380b610141f6509f80fe13cc64580e70322016c23380c70d5e1d0437686cf0d5a1cfc392869500ca034c067847f18fe101482b82431f2a058407a8005212301c4835c13d0269415e02d90569f2b05f432e824b1f2a02b4059805508ad3e56645846716ea024428684929edb13cc8488b64804300847b68287213e31b27b6d09f18da3db462f4021804201fc32b865520d6022423d843d071e428c133828718d63e5483f50a3a0d6425e23d872aa0d700842798c69050e3db462a402189e6195c32a8339212e008401380d720d542867d38c5ea13f0ce4618509b98d20a1c84d509d81da036a84dcfa718a9425e19c909720f942662b78f74a12f0ce4848c4f30cae197432a8c2b011211ec21c843d071e0e8422f9091212b30b4849c07f1f2b039c2028f94a123099c13680db01de3082847c58f190542368228c30a117323c844c66d1919421e5e18c6f01f60ce40b4502f8cda40ba35bc6b7018d421619c905d8b4613d482e8248a1072f042798bb8a1034204139827518ca163c6375081984a30a42c7902aa0f740ac83d4f5f8cae19547af507f8cae19546328c6d1e5e13cc634507d96ca13cc618507b984a09d4637506f887a41bc1d08c628f473f0483d816901f61e8a83dd00b0672418283cc0c70d5a1cfc34a8072a0ef04fc096403780b600dc039505d8cd2417283ac17717c62f72839c5a3083d40ae139902aa0e3031c837c6ad0e7e1a5402d906d807e1004039506b887a30aa834d0370931419e7be8c5ea0cb1a44394458f8caa163a831c2730672004c00a8169082e09227ffc05b1ffd41863368c30a0bf3cbc646505d8386070430c505b8cce0cec30c500da01a32242358c8ea0b31ab40635057800e01ca82ad03104da3092829c1bb1ee93f7e32b865508da11c47ef4f659eca0a7a828c57d1879413e2028498a09b195c32a846d08e231a47978c64a097412c13c827b1819412e60f827718dd3f8e7f18c8ca08f15cc7cd50298ae640a217dc33b0cce411a17bc2fb05ee1862824c5a314353dd67ba81fea08f0e641cd86189fef19547fb50458cda30ca821c2011e560a7a820c23518bd40fe0dd83390496090a81ec357132d409e1ab902693e3195c32c89a906b627c281ac05b206940ee19c835ea0731a4437c43f3873e0fca03ac05b00e940de2908518a06b00f4037503380b63eca818c27304d230da7c1c05b1f05163e2c785f6a05f168c646502d80762e0a340c6570caa1a02815c27b186540a620083ea9fbb15fc2fb4f8180b63d8439886e703fa00440038f809ec3) (ReplayFast.packedGroup 6 0x16c61f88b91f7915c6358873d0e261ab439f8725080a195c7ca8573180e14642fd857098df087c01b802113fe11e406c86591f9e31bc634836d06fa3152637c0210902188c23e862b0b2600dc05f80d90caa19642d18a230ae631ba7e7c0370042120405f89ff04ea11e423080d900fe016c32c815f018e1ac439e87130dc642840dd85731f2a080c84d8c6893ff0084240803713fe3f3c3b48c249f9f0084240865b0cba27fc3058405006e02fc23e815b0c56188c2c98fce944b19648078a249f9f016c0358c21180615cc80049ff806e3e346124037804200dc07389ff18f13df617c85a3133d31e62858fce96f311f464149ff804200dc06f80e716f202140728c43185a0ce406e86570c56188c32a865907be410428d904703863df464a859308723064228852d0ae631e44ff504780ce09f406d5041804211e48204f7d8386322c64a85a31ef9410601b80e701ca00842408fff1916310c61683390b46087c7bec3df0c56188c32a86591efa306263cc407080231e201bc65700423e6401b50038816124a2c7c0890cae195421e83a1004e10e432e827d20da036a01bc0210cae00dc230851e84f70a142c741c38caa400a01bc27b04e6063c010807f00b6195c06386af0e821bb401b90410386419a820c0370042195c0e0851e9fbb19547ee503784fa3fda631c05b21310e5e0c7807f18c5070623e8481191100de13d827300fe063c02d80c70d5e1d043768037038607042e986b10e7a1c4c356873f0e4a1a5419c80210a16322c20290570492087c61f90470bf60fac24a83971de9408602d8fc5801201ca2b8c5210931070e19c827300fe41720e0c03707be09ec139807f031e016c06386af0e821bb40e08c151172414a0e0c5d30c460f7c3158593067209cc03f86550cb213d42d182491446070c0e08570806f008432a8fc5006e323c2408fdd850a3f727e2cfc504f609cc03f818f00b6031c35787410dda0ce48208c15187e06ec81082429f8b09ec139807f031e016c06386ad0e7e1c9401086570caa41c413e8037191e12042f9851b0bf2322c290904e806f09ec139807f031e016c06386af0e821bb4356873f0e4a1a5419c80210cae195432c9037080a3f1421f8413088600dc3d282470a3e092c067848101622df2838c0210caa410464784812005410613d827300fe063c02d80c70d5e1d0437686ad0e7e1c9419c8021206e195c7e284130492147c0dd8481183d40de32b851f1fff120464a4fc58cae101481b849284f7008413d86571f3109ee0108f6d1f8a3ffc13d818f004201fc02d8657018e1ab439f872520e24104834c657043e30b461085fb080a41a2838cfff20520082833cf4d18fd40a613d807f031e016c06386b10e7a1c4c32b8c2b180640a4820cf4d185140a62b98f9518593ffe0108f6d18653f1645d900c9f730be47c04f7384da09dc6034f6d8cae120428f4c6381f60bde17c82948043195c32a802105ee318c7978c8720823ee43ce8c6d1eda3dcc7e24f6d99323db413a847300fe016c0dd85731ee91e767dc807f031e0ce464c82752052195432b8f2f190e11cc3ce8c451ffe324c823c65b0cba195432c85fb0c16176c514479d8caa195c79790291932321c239827500b6031c356873f0d2a1ac439e87130dc6087c64c8275190e11cc02d862b0c46196460d8593037615cc101879d07d60bd417c8009178201c409e8138a0830bdc61850298caa195c7978c87080a324a631c2f718c63ee6072904118893df62c98eff8ae6288a631c2f7191a318c77f8c6c9edb306c83387689dff008417b800b0cb209fc838836c98c7008417b8c9908de01fc02d818f04f6031c35787410dda42146184ba78b42186217bc02118c63ee417b80e71eda31aa17bcba700420bdc6318fb9017e09d423a819100fe016c06386ad0d621cfc39e87250e263df43b4907f1dfe31aa7bec02108ea01fc0c88ba705ee318c7dc80bf04ea016c06386b10e7a1c4c356873f0e4a09f48538f7ca00f022402d86570caa101485185d5200d3df66358f7d18b1401e24a843f07d20e3c21d4fb98cda088c6304c638042401c8238c6301ca039c635827f1885318e01082f7200e411c04486570caa036421e83a1071e099c23a819100fe016c06386b10e7a1c4c7dc8021017e016c83f8c0d2052318a823c34f051219b47d35007a00e411c84ac0e501ce31ac7c68c42a08f2e9c01090070caa195c17b8f2f212a42a423a807f032202fc13a805b018e1ac439e86e3208e002c60650a98016319284ac02108ea01fc0c88ba7200e02fc13a805b018e1ac439e86e30e261ab439f87250caa195c17b8f2f212a429e32a86571e5e196477f90a598ca0db41be8c50a12b425464150a18cb231be6068c6f06d9426e17a8370a12b09d402d8659183231ac0dd857306e20bd4101500780420bdc5d3819100fe0ce43369006a0fb0e84836c0ef08bd401e80380e71929401e60f81bb04e6195432b8f2f011211d402d80c70d5a1abc39f87410d2a1bb41218fa7189241b412783a116fa114421d4eff80b6101477f4fa7846a318277fc0890cae195428683e909260e3c21f843a974f008477f8ba71eda3092637c37d181502fe05f8c6e974f3bfc0108475032201fc02d8c331806309413c8fa7212e401c5d34fa7804230cc601827920fa0bdc04486570caa)) (q (ReplayFast.packedGroup 6 0x1c7463e8c2518ca02fc797847d18d231b417dc5a3209e0bec50d4c7d873200dc83d807f00b6031c4fe80210cae195432c8c7d0cda410c19c8a1b0b46176c50c8583190e11e463f5043986211f461449fd873227f40c7904293fb00dc83d802100fe016c06389fd0d5e1d0438e905718da02fc23c8c69072a413a82bc399006e41ec03f805b018e1abc3a086cf0d5a1cfc34a89fd080a0084828833920a705a40028072a0a330c4356873f0e4a41a461949fd806e0e644fe90438436312a4fec4050042195c32c89fd208900de010807f00b6195c32a8659090211ec23f9029006e31946148c8718fe410619c827301fb286c06385a50cd61abc3a086cf01fa05a2814c18f032231b201bc07f00b600dc0639029208209cc6255041a052308a01bd02908f6101401b8c4aa053086c1cccf8d0731325e003806e9237246c0634c7184e23dc21ccc39918d6195c64b84610a3e195c32a902908ea3264239846f20be31c2814c4610385325e64b83991f6e008432b862b0c46195423e848108f23ffc5bc8c191916164c2b98afd0b4640a264bc399192e070c81f4c978732325c81fcc93204319b464a4fe58672286c07fc1690b4a19ac07ec0ff01fa186264bc0d9031e0e6403f805b08f611fc6458c19190609dc1f6c0c70d621cf43898fe50caa3f3a1ccc39907da11847db43ed87da30341cc86570a3e008403f847d090211e463280bf18d215cc1ca8f95209e1c443d1c7410e390fb61f6846108ca11a423181c31ebd0fb61cc865707da147a278c08908710fb60c78399004201fc02d847d090211e482580c70d5e1d0438e83ed1826305460f839520a10fb603f818f00b6031c35787410e3a1bb423c847d00420fb420281c118fe1e8c20e85a318510fb603f818f00b6031c35787410e3a1bb4356873f0d2a188c240862b08fa164c23c80d700420fb463f87a3204210621f6c07f031e016c06386af0e821b3c356873f0d2a008432b865907da0ce40b48a1901ea001407d857300e241ac5e143ed80fe063c2788c328733008403f805b0cae19541f68399201e325c6368c0d18ca06440348f2f18d2070c82580bf018e1abc3a0871d207e413a807c6570caa119c2318fe2992f0e641f681c3209631c482186550cae3cbc03f818f00b6031c35787410e3a0084807840f20ae4234829818f00fe008435787410d9e0ce40b480f500d2421c8208c96a0af01a403f818f00b640fe1c7801521320fd2807c6550cae3cbc35787410e3a1b3c356873f0d2a063c010807f00b640fc846833902ca05a40be800500e204f48298c6101e6403a5b9c05b018e1ab439f869500e6001c7ba42b5856a036a1cdc0f303590e661f6802100fe016c32b865508c22dcc6368c6503223cbc23f8c69209602fc06386af0e821b3c38e904f00260e641cd816920b63092827d07318492dce23083ed004201fc02d86570caa063c5b9904b018e1abc3a0871d18e23cbc63e904f20c2414e8399088a09f0fb402d802116e6118403f818f2096031c63890430d621cf437180d7071e00541fb856f03fd31f635787410dda1b3c0c7807f1ebe30cc8318c7ca087306c3368c1e98fb1abc3a0871d0d9e063c23080cf01a6008403f8f5f1866106419c843f0882110c0b28c7d16fa05f402a80aea07f1ab439f86952041403e1c381aa98e3321c3368c8896e7063c230807f08f611fc63f8c1304ee031c35787410d9e1bb438e87a30832418c61447a384ee033c069807f087e11042218c7116e60154614903f01610fb603f805b08ca101480781c320961e8c6368191018e1ac439e871307d91e8e80781c320961194010807f02b6016c32b862f0c4619540c780c70d5e1d043679043011210f401380310f4604ec09a81490625410e358873d0e261abc3a0871d07be1194010807f2086405c82788b90ae641468398c02a09f008420286570cb230cc4fec33913f9410e1ca908a87db0f7c1f483ed071e0e5451288b9191d403e202846500fe016c8078c6d181a064482180bf209615cc06386b10e7a1c4c1f6504381b2119403f805b0caa11ec63490431f9e3e52821c7130e7a1ac406382711849403e23283df00fe016c0c7900f2096120c06386b10e7a1c4c35787410d9e1ab439f87250d2a063c06780d3080a1194010807f00b6195c32a83e9071e0024009843b00e2058c21f813d02fa124c29081aca083052c09a500f88f6063c202846500fe016c01b80c7201309cc800c277180500de02d86af0d621d0439e86cf0e2600dc1f44fcf8ade181c2f84037831e008403f8013072a05a419c8c2a804300dc84a80209f8b031c7e8812c8ae3016c32a8659050e0db41b885f30bee0dcc17a85f90ade15f482890431825008601086570ae2147a7dec0c70d5a1ac439f873d0d2a1c4c7e283e898df0c2c1b84a299f1a31aa512c6570caa27fe044843c8ae300dc010847d090215c4632800b01b2196401b802108fa42942b8c037004212042b88c6b0016036432c80370ae231ac1b6837d18b115c601b8021090202fc23c84610a1601fc02d865b0cba195432c89ff04ea31bc30585710ed231a461b85a30bf628a40af80c70d621cf438990091f2915c601084810cb61974637860b006e02fc4ff8275080a11e423e846100fe056c02d862b0c46195432c85931f7a168c2b880c702be28942ec8a289f7b) (q (ReplayFast.packedGroup 6 0x3fbc0bb805b08c211ec23f8c69082e3192613c08702f6008c514c0f301b50bee01b81c30042120450e847f08f6118406982fb04e60204140805b0cae196406386ad0d621cfc39e86950d8a2de45148bd91ed605ec5de80f517d741dc5cd4b798042016c5e98f6b176a2e4c581c03b15fb04fc0374a298042016c32b865914522f5c7b5817b177203d483b8b9687db3dac0bd8bb901ea0bda17dc021212e0fb46168bc905f6021c57e80f3208d2bf60108bc91ed62eac5c3813f007605dc02d847b08fe30ac6148417882e163e202858f00e129fe7cb869487db070c84b802108f6120423f8c03185230ac50e827701061184140805b07d928a601081770826286250ec193032e2f047b58bda9433020c202805b0caa1a4c063856f0d5a17c439f85f9213d1a4e02d80830d263e5207ecc0d017e195c31586230caa164c632857315f90086010803781ce0394621823518b1008601b802101fa002a4f8c05b212503f607e80210caa11841438f02804303f423086570042413428f8c6c8e1f05f40d540218e1e0ce432c80210cae28423ccd02713e11bee32b86551fc51ad6193831281fb00dc3cc800b0f321bec07e8659050e0dc438782690d6a0bd403f8c1906162ef407d818d05291ad637d870f04d21e6432c828706e20bd41b6837301fa01fc02d86551ee21b9c36f87310e7e1ad437a80c7053e06442fc90410be51e6607e879900fe016c37d803720aa031c35787410d9e30b463580fd004201fc19c816901f22e6a342c685183d1e7602d80c70d621cf437186ad0e7e1bd432a8f7118c60d5c7e54799831e31aa387c0fd18591bee01b8c4301fb03f4232846908c6403c7b68f5e8ae30ce417c8998883b195c32a8fda81fb00dc07e800b006e196c32e80fd0c162de40108657083a1bec38785710cda41222b8c0fd20f601fc02d802116f200dc32d865d0c161074387818f018e1abc3a0871d0dda1b3c356873f0d2a056c32b86590ae11bee20e80370cb6197407e860b16f2008483d870f031e1bea387c6570caa02fc6328c250bf63cbc51446fb80fe016c06386af0e821c7437686cf0d5a1cfc34a80370cb6197407e860b16f200840ad86570cb21c3c23e86fa8e1f195c32c8c89185217ec19c8a1c8df71e6433685719ebe30cc80590630f3a28742458418883b00dc07e8b79186e30f4624841d1f6e31e220ec03708fa31e207ecb790cb203f41438371083a3f741819042883b00dc0b2841d0df615c220ec659050e0dc417a807f00b6120423f8c13190e09ac0c880c714fe30a20b2cc3d08fe09ec2b8870f184103f65bc8037004201fc02d86570caa19647b181651fba4154240847b08fe40a463f8c8718ca03f4614416596f23d8c32b9021206e2de47b19021004201fc02d86570caa28646328c0d1e5e09ac6348c25018e06ec3578c630e8217dc2f786cf0e3a034406685f91ece092c127824d16e22fac02980b1015a10fc0be841d0482059250ccb791ec6174c010807f00b6195c32a865904da031c35787410d9e2c0c19c8a1b02d200446138a190a7a3fda613c57d18c6304a581cb791ec609b48108c29160601a42be840b07ea0e7c6135021804201fc02d865501b2120423f90291826319413b80c70d5a1ac439f873d0dea1b8c810856f0be217e414f902705ea3dc461450219826016c7cd8c289ec7174c01b802100fe195c32a8659186e30f40c78f2f08fe30fc13d8c211ec6301c7b981bb1436318c2d28a191fef19142bb4c83989231e63368c4496f3101401086571dde29c2581c07f00b6031c358873d0dc61abc3a086cf0d5a1cfc37a8695004219546018c2516e601cc2b78005000e17bc0b481fd0bf20d4414f4a2998d2168c581479d804201fc02d90528e1f09c4603458f8d2a1cfc38783e8873314f42d44037873209f401b846105f61e748478a29017e11bc2c74a2988ea008463c87988f3b0bec230846b0b1f163c64542fb88c2119423484631ebe09ec2c78c7e806f00dc17d818f14510bee7c682fb006e0e6413e80210f3a423c6359021209d1e765bc879d190631ac3368798990732543cec47f19050bee7c68037073209f403f805b05f63fdc83d80c718d6416c1cc827d006e0bec7fb902085f700dc03f805b05f6410483d80c718d61abc3a0871d006e41041cc802100fe41443ce84791ffe31f464550418902324a17dc0370042016c17d8c6b006e408217dc07f0cae195432c847b191631ac8208c2c81fb0ce407e40378cae00dc17d8f8d206f147c81442fb9f1a00dc1cc903705f63f748278c6d11763192827c0210cae412628f87998cae195432c8c871862326479783392092323217dc07f00b600dc1cc827d206e420406386af0e821c7401086570caa19648278799184a02fc6328f2f05f631a281bc0370732008403f805b20ae40dc83d80c70d5e1d0438e905b184a02fc63e858f18d1416e35787410e3a195c28f879d804201fc64c8c310f3a31f46465037a06e0e6282bc037004201fc02d86570caa413c83d80c70d5e1d0438e8799184a02fc63e8c69011241ba3ccc037073209f4033802102b6195c32c80f301b61e64336900aa09f0e6413e8ff7006f3e3401b504388fe314263ec39520e527f632b8659142100de4fe8037031e40a423e8c64806f27f401b907b004201fc02d86570caa196406386af0e82) (ReplayFast.packedGroup 6 0x2f442008b731f86003c0ff43ed88f20fb2035c6550cae3cbc010805b08f6289401883a11ea22f445e58bd31f8200fc20080e500e61a5439f86ad018e11945ec4037804205dc01b84171ed61a4c01b84170cae070421c8f6b2056016c0358bb9172e30ac01d813f01023e0c063846108ea147c646406b806e105c32b81c108723dac815805b010601ac063846108da11bc7b7406b804205dc035805b0d5a1cfc34a84ef0b462c0c5c344ef8d5a1cfc34a805b16062e82035c685178500de01b8fdd006e178401b86570a3e070401b84ef1ed610e47b9805b00d6300c8168ba91706306c040813f0d023eca035c1c1006e01ac27780871ed610e432b865902f6008c0188f730f3a1e7c1fd890b0376020402d856f18c63e6c23686e717822e7c39882f9027e3d823cfcbb50f3e2e4a3cecb870f3e2eaa277cf730042195c5eb8bc70a3e00845e481bb01062f2c0728a1d17b63f7c3ce42fb89de1862035c0371fba00dc0358f6b0bc2070421c8f7305f63054485cbb9172e1e7e17c813f1f01178601086570a3e287221ccfa918e90bee1ca846b01063dcc32b8659010e05ec07a8f6b00b6031c35686af0d621cfc3a0873d0d2a1a0c36286e305f610e45d49077170510e632b8659010e05ec07a8f6b00b606ec00b803b16fe0be47b842fb9ed62e1c5d585e1180501ae01b802117ae3f740e080211796195c28f8021178e2f240dd846b010609b4072805b0caa28740638f750d5a1ac42b7873f0e7a17bc37a86e30bf20a7c1ab81fc806f0704010805b08c2120423f8037143a0bec7b586c700d631fc5da8b93010600ec09f8fb280d7070432c80d901a6195c17d817b005e3dac06b806b0afe10e2363d03120aa308221cc62f0c460844111831480d71964069865703820bec0bd80f51ed600842408a1d006e118402d8f7300d6020406386ad0e7e1a543638439182a2ee42f08b968d8f00dc60c8bbd1736178609f868c88730e5423081c11ee600842408a1d006e016c32c80d30cae0bec0bd8f6b01ea01ac04080c70d621cf4389840507d10bee0108481143a00dc23f846100b62f2c5eb8bd917a609b40418405072a3e4a0e0c02102ee016c32b86550cb20bec0e08bcf0c3a02fc043817b1fde00c45c8813f0872020413a85a318d23cbc21e8c6508c211e401b8c6b18da10140ca879e887330940e0c2fb0cae197432a81c10d8e09f42f08417011210e421e907d208d1b1e0e080210cae195432c89af0d8e0224797843d17a600c40bd46c7935e0bec82581c10cae105c28f8021143a242c36386fb8cda1bea363c6570cb2021c0bd80f51ed600840bb805b010611bc2d18c03170e2eac09f82f902561b1c39c86b3018e037c48ccfa916d5242e0108a1d0cae1964043817b01ea3dac02d8c331932242c04084750d8e1ce43598919018d26be0e086570a3e0bec0e080210cae19544d78089087a00c47a889da935f0bec1ef904b004205dc80683ed211a020481786570cb2021c0bd80f51ed6008450e8bc3183e0be414a891981be26ba2f0c6570cb2309a20bc02120e90d760408294838307041ae802102ee3ffc23c8c8b0b4630b21aec2fb207e070610f802106ba070450e82fb2096105a0e0c02102ee070445d84791852168c63f441781ce1184069805b0cae195432c84171ed605ec07a85e108223cbc5b28c13176a2e4c04082f9027e3f322f0c461004205dc02d806b0102031c358873d0d8a242c2d18c15177217845cb490b80b62f0c5d085e1183d01ae230805b00d630ac6018bab01060be40638fd11231105e01081770cae19545e98bdd1e5e2f8a1aec2fb082e087c17bc65901a6195c0bd80f51ed600840bb82f708f20d74349c19317862ee4342c5a317550d7681580e708c200840bb805b06ba163c04080c70d621cf4362868500b615cc5e18ba10bc30be4485435d81ce118402d8693191e30546158bb906ba2e5a17bcf6b07be1964069865702f603d407384610042287424182f70bc126be7d48b7c8bc3008450e902b00b632646188c1b17822e7c1aec08103760be409f85e085ef40ac073802102ee016c1ae858f0102031c35686b10e7e1cf43928713200e2f0c17b8c1e8b1f30cc2b98c0286bb40ac073805b208a02041ae441780422f740bb8be308f226ba1f6c02113b50d7606386b10e7a1c4c85142fb8042195c32c8281006e0bec5e78c6b010e05ec0118a29004218745c8813f1fde016c230847b08fe31a463283950b1d0bee0e182fb006e008432b865901a6118423d8481143a28641f68bd919163dac0bd8083177a03d4508835d082d28660108481143a11fc230803700b630a40408273018e1ab439f869516f10fb60108481143a11ec23080d305f600dc32b865907da30ac5eb808104e63dac0bd8bb901ea284420bc35b05290fb61f680210902287423080d701a600dc140805b0cae196420b8f6b02f600bc07a8a190ade3e54349871504e61ce45d58b870d8e41da50cc62f0c46084410d8314882f00842408a1d08c2033c0698037050219545e4827314321a4c21f8441088615bc5e88b610be2015415780b087db00842408a1d08f6118406980370cae196420b8c1518562f5c13b808107d9105e0108481143a11848048037050219547e7869285f700dc14080210cae196417d8bcf18d6021c0bd80231452008430e8b91027e))))) (q (q (q (ReplayFast.packedGroup 6 0x30c461684f3088623cc50187d506b608b418989bc81fb3dcc0c7807f00422ccc5a78b351672017c0748463067206ec06386af0e821b3c37682430496093c1268b21165e021402980ed164a02b407c817d02c1030e32b86550cb2267c4cc8413132503060108b5b0cda2d5a05fcfe1012d01ae31586230caa196403580c120ea063c8148c69181a309405f88bb0b46164c63280fd0ae6057c51140c181862f3c0608a1c81870304814406b804201ac061907501fe070c01b865702f6323c3368f4d191905ee317862302f5070e01080370c46030c315859301fe41d4317806b0636196419c81c3182a2ee464788b905f226720e1c0ff018641d4317862300d605ee18d817a838322041ab888a82f70ce411b80210caa19645998b291efa2d6a07fc0c320ea18bc311806b0636195c6128c2b18062eac61982f901fe3d3483040ff9866195c31586230caa196461485930b1e26744ec89e7066e13d43348ba6818718bc311806b0636030c5e78bd717922f1c5d182f902ee169432b865901822f6c4cb89cf0cd60cd417d40c380d6030c31786230636030407f817b0466312a0bdc0c10cb20ce44fe9083038205ec60a41c18cb2420c2798c1b02f70be44cb40ff8c5e188c18d80210cae19645998b29167e0a842b840c38c5e188c18d8c251856300c5d582f90cae030461884f3139d01ae061806b01fe41d20b2c2a901b503fe11b80210cae18ac31186550cb22ccc59f8b4b16b60ce42d18a1b054222ec2c98eff168d01ae0e1802100d605ec595406b8902008407f806b02f62d5a07fc02102f62d2a035c47f1fe21184061806b1f8203fc3a086af0e221b84063816502f7051c032862f0c4604e4119831282cb13cc23f8ff10902118403280210cae196c32c8b33167e2d3c5a38339072a059450b85330296406c09c40ff89e611fc240846101a603cc32d871d01fe051c0bd8c6b18ca0e5420c843f08862dc402680b11e0e0ab429981b282f71b3c27986570caa19647f240ff8dda1b3c279802116662cfc0dd833901fe09220b2c49107d1030e0108b350466308a035c06b04e609c4606406ba002309201bc237167d008601b8f8d00d6008411e803680d700dc06184ef1f523e740b28021006e13bc3b480c3010e0a0c0338f890cb20db41b8819f01b61204185806b175a065462240c3806e008432c828306e20c2c0358fc707da105a010c0370cae195432c80c3011200847b5817b006210f406c8a7c804300845e481c100422f2c5e380c3006e002c03580b9018a00dc32a8659050e11ec1b683710be60dcc17a85f913e1030e06181c1006e0bdc005427b8e721afa061c1c100422f1c5e5802117ae01ac05c80c5006e195432c841717920a1c1b6837106e60bd44f880c30bf21b9c2f985f10e6211fc2b7871717b23e545e940c18902070a035c037018201ac277823d88ea1da2035c0c10112195c32a865900d605ec018843d01b20a3a035c0c1038200dc0108bc7179609ac035800a818300dc06082cb1f1a10e2060c03704f61964141837106160a6420e8f8902fa13bc3b48fa91f3a178406081659e9202f2060c0c1006e00840bb8b8b18422db40b28c43007604fc11e84051eb517865d682691755107601b8021179209a44234299806e09ec32c828306da019c02d8657083a021c7c4817b01ea067c06d84610532031c040808318550a6601b865905060dc418182f500b61ac439e86c505323d740954299806e196414183710606008414c44ef9f1a00da20ec03704f619641418371060600845e6427b806e18bc311827b05963dac21c8f29204a0df418b42cb81ca00dc010884684f700dc13d826705963dac53e42cb8cb200dc133836d00422f1c13582cb17950bde01b8f6b050e29f213dc03704f63eec147cf6b14fa00da13dc02117ae2f1c13d846317b109ee0108bd7010600dc02d8659018e1ac420b8bc90e7a0a1c371901b06e1070601b80210c5e188c32c827f06da0dc41be828f062d00de010805b0cae195432c81c1006e2f3c61b861d010e3dac0bd8439006203d413d8c691e5e10f421d8c6508c211ec23c843f184a41ec05f8c6d0102065434280c684f7008401b861d179e2e4409f81c108723fbc0bb808305ee303461286c70b4602fc13d9033032a31b41f6c4811fb909ee230846b04f6319217bc083004200dc30e8bcf172204fc7c4817d038210e47f7868d0d2e1d043518c6b1f522dc42218094806f07040108657006e0bdc03386c708ea107432a86571e5e022420880210cb20fb47af8bd302f600c421e84790df50fb632a86570112016c32c84ef07da05ec21c803101ea10f421d846108f210fc64185e10d0a031c040807d12311a1602d86ad0d621cfc39e87250d8a1a145f58bbc8d0b1014340c5fb0929178602d8c3317862e8464a8081007604fc3d043ed8042016c5e58fc117ba039423980c70d621cf438983ed144a0e3c1d08bd108020fa2277c02100b63dac5e58fc117ba039423980c70d5a1cfc34a83ed144a00c41d08bd1007e1004848447588f63f7217bc657006e008417b841d9f32287217bc1c11ee6195432b80371e5e104401082f7083a2f4c60980e51ed61e7a17bc1c1006e3dcc03586550cae022432c847502f600c421e82f708f240fa23acf7300d61044010805b17ba2f2c5e3901908e603941f68a250742) (ReplayFast.packedGroup 6 0x3a0c1f6c06907f50d2613b805f00fe0d241cbc33903760924377873d0dc63dc21a4c277031e01fc2768dbb197203947c081431cca0e5c73380e506910e5e29684390a2d0d2613b8511072d0bee71c8e791bea396466c8dcd1a92017c135807f037603940c68039049e091437786ed0e7a1d0434c86af0dee01cc063829b090e3b2a10bc415042e0a866f08de91a46379c02f827700fa093c4124217882a0bec03f818f07da063c03f8277042e392c6df8339037603ec0b4821d8682092210bc277031e01fc10b83730542039410e841d1f02050c09f8e65069210e421ec52d0a3910e602f846108fa120448d8e610ae639a21a4c3490a0e2664194828d12590a860c7807f197232ac19c903b01f63fcc0b44217842e09dc02f818f00fe107407d82a1197234cc0728f81007204f40a18e650a5a06bc0be81631cc61b4436786cd0e7a1d0439f86990d5e1a8403980c7090a0252150c27700be063c03f83390541107613b805f00fe36ec68a83391ee2093c57f8246882f170c1304415882a378417c8db0882b01fc0c7833707db38947108db71a5a09b419c80fb049e05a4123834197621b4a19bc18f00fe017c13b82f91b7e32ac6dd8d1501ca0ce40dd8039049e092437786ed0e7a1d0434c86af0dee01cc063829b090e374217dcded1d1a05ec17d8e2c866b1cc4381421d84ee017c0c7903b043a3dc217dc27700be063c03f8e4f1b8a0ce407d82a19ee205a411ecfe90dcd0876371873d0dfd085e28389a906a60d244cc417b9c5a05de17c8dc4826b1c14391406b8e7e1b3201bc23d18aa00dc11e8c4a806f01ac7d4808302b618bc3118f6b047a0c540bb865b006e0e3410e8799082a104c09a86c7175e01740c9817b042e1f545f48b8f16de011c07080be82f700dc11e8c34826b01ac0ad862f0c463dac11e831502ee196c01b838d1f52197409a845b02f508f601b806b1ed6008411e8b4b18d230fc5dc8221045a3dcc02e8c1517e60be40db81fd0dce1cc43548fa91f122dd40be829980fa03841298043012508f611c8021167e08760418f8902fa3ea47b5802116722ca446f8b21164a09b402e81930082030c04986a30e821abc11e8b4e818700841278b34806f008401b821b043a2cf201bc06b1ed600843178623063600dc7d4815b02ee3dac06182370385030e1c38233018505ee0bd8798826b04d45d741c380422cf2061c799004219745998b4b16520be4209845b018505ee20980c2826b0be460540c381862692035c02100d604d45958221179904d60358021026a01ac11282990672070c035802102f60a8417d821516790bee0108b390cae197432c8b2f04be0bea150c02107da0a820bdc02116722d2c32d865d16b6182c0bd42999f5e01aa0e1c06b043a008410d8b3c826b2cfc1108c4a81fb04c4085407b977e0922035c06b179a008411c8b2a80d701ac03d40c18c8e186203dc0210d7501ae03f806b0042063c7b980fd01822d2c60a8c3f191e322c02f846901d217ec06386ad0e7e1bd409a829901e2018c03d4135962e30fa060c0fd00d6196c32e86570182182c2858f73031e01fc3178623026a0cdc2378335082e0c4c0e1841d0682302c62c841300be03a42fd823d0d5a1cfc3928f0d092a1484293851b080611f4628441d883a19644fc835b136110762fd8c58882f01ac07e81350042105c599806301e2054c03dc1ab1fce01ea20bc07f031e01ac7b980fd0182196c32e860b026a0cdc2378335082e08e402f846f004218bc31186591f7e2d3c06385fb0d621cf4389841d01da10e418d8b2905f20d4c4d0443980422d3c02f846f117605245a381b3072a15cc1f5852d08062d4a20ec021169e197432c8b2108b6110c1a98a06866b0cd461a40c386a6030a19bc33718c104d632d8f73031e01fc1b9838d026a11bc19a8417847200845998fbf169e017c06385fb1ec90bde27a861882f7008432a8659166a2d3c19c85a311c904d61b9802116b6312464a822d08c603a460082f7049a30ca060c02102f6030407e806b004204d43368b570472317a09acf73031e01fc010862f0c462d6c60f8c9900c6017c27981c30f32054c11682f50636300478881b702fa07f437387310daa058c07a81348183196c03580c107190cde010823916b50cd601082391671030607e823901810bee12688dc85ef307c02f8f688597017c0ff417b969608e462a40fd80d63dcc0c7807f01fa3054615805f03760ce40bd802116960134147829982a63152147c0f10487018c03d417b985630fc32e865904c22dd412780e104861bb43a086af018e322c22d88db090a236207fc6b3018d03f603586570cba03f407f8c0306720a3c240851b053205ec12f822d18150a666038c031832197432c826108b62da4221824f11b50a3e6018339051e306a07fc06b01fa3db407f423d88c61cda0bdc04d01e2018c808819d00f503fe02f8f73031e03fc0bd833903760a3c649846304790a3e27989fc847b03c403f8c4501d2031c35787410d9e1bb4121824b202205f45cf80f902c105ee61884f30472070a07fc6570cba1964130845b01fe0ce411e817b1886324c12784f311b908f632e82610cae19645b68b7b09e623743ea822d038718bc311865b06260e343cc417b8cae196422188db1406093c2798c4481ff197413086570c5e188c32c8c2116d6)) (q (ReplayFast.packedGroup 6 0x1841f443ef80c20fba101c05f0405080602f8200825f0174097412d80ba04b2095c05d025510660418418812b01f404a46df891a1122124c0810491107e041841e848f0204123416780fe059a343c73d0d0d1b6e39e86da8d7b1cf435e46dd8e7e416233fc73f0cfd1b6639f87348dab1cfc38d46d38e0a1cea367c7050e651b36382872c8d8f1c1438646c58e621b72341c7410d051b063a087068d1f1d0436c40178d1e005a345c68b002d1a1e34380168d071a0c00b467f8cfe005a35fc339031e09cc1af46bb80be31c2358c0fb00ba3e8221ac089086902d604280b48163021405842f18c7a0bc221bc089086d10ee044843a8b6b19542da421180ce0842261c63b0985141632b85048b7319542dc45078cae141a284c6570a11140e32b85028277019409d40af810a02ba056c085015902ce04280b28adb18e42b644c78c76131a260c63b0981131631d84c48b6f19542db45bb8caa16ea2d9c6550b650bbe31e82ee85e718f417942ed8c7a0bb21a6c65906990d1e32c83468d5f021c7764175810e05d20b9c08702e505e6043817887ef01a41fb43f980d20fe2351c63d1e351a661d38f168d270144783468580422d4a335c021169d18ae0108b468b4b00845a143f580422ce20ffc021164104ce0108b3e818f07fc063813286ab277c122413382720524746410d8b961992063c1ff0b4a19ac0638de91c4a392c69b807f031e09dc19c81bb04921bcc39886d50c5639bc03281490265031e351826d00ca02040638d671bc232bc691803b00be06ec072824f048a1bbc37686f30e7a1d0439886990dc61bdc354868d1ee20a5c049813d021a0d5409980310d09031e040826d00ca063c19c86b103760924377873d018e04cc09e81490d25031e1368081067206ec12486ed0e821abc377873d0dc61a1c02f818f006203d410e86b301ca031c7cd84610ade1aec0bf803b002e0f9c1fa8d528d7715bc2308d090072005c1f383f51b451ace651817f193d1ac60408d2d1afa093c07c817f048e0d040b0466b83fe19ac6f48e251c9609dc0dd8e6f00ca0524099801b01ea040c1a6861e8cd707fc33586a28d5b154c01a413780ca04da351c1390292393a335c08104da16940ff866b037604e409e81490d261cf43778249067237b2349c6991996364c346c0e50d191a261c486650b960ca40fc46858376017c04086ef0dda1cf43a086870d321b8c357801700e63e6c06383e30ade11841fa8df88c3f03b40428339043a05f405780ad035a06ac2e7867b0cca18f431d861f172a16e440089388cd707fc09c8669829238b209cc06502710cde0768085015e02b40d683370355196e0328147026518ae03f80f502c205fc6c545a58b4a07fa311c5cf04bd1876040833904921bcc39886a9043a001404945e1848a1bb437987410e621bdc354829701260dcc38745a580ca051c09c421d8102063c19c821d02c1163e7ea86ec866f19ec77941ff83fe0cdc20a45719c2a08b4746441584723a3219bc3371bd238947258dbf00fe063c19c80fb00be09dc0dd82f9082a0922288ce07045a393a20ec26d1c4237846db8d2d0102063c19c80fb049e091c37987310daa10740b04337842e0cdc277c2391c9d0fee2e78456866f09b419b8db105f206ec040805f1ee21b8c39e86ef048a09341f9cddb045a37b219bc1bb010209b419c82490dde1cf4371805f04da3dc411c817a8543063c02f82f91e59085e11c8e2c83ff085c1508e391cf237d472c8cd91b9a13bc19b8d9d01f603940dd807f04d6017c01d868d0d2a1cfc33f86df1fd6005c0ff8461071e0f9c761806900be0fcc1fd86950ade1cfc7fc43f380de00fc1f98eba866f0cdc277c13f1b390cde07d818d037601fc135805f066e13bc1224491804600c41fa433781da039403f80850496093470a8d9d00a61a34056869502fa1cfc36681628543085c19b8e251c4232d46f08db701020ce40c780fb092205a41508160869308bc70142a182fa016c040826d01da13d4377873d0d8a0d2472182a102590d2637687410d5e0d2227ac081010a092412381b904961fac70144ef8dde1cf4362812c8923039419c808104da1b44369873d0e721a643788249000e016c57e8d7c872f03ec0c780e506720204136839702d205840be84911c8613bc07682a089df063c072805b067209b479686c10e7e1a5402d80811ec21cc43798c9704910a8609e814305423902248c51105290e5e02d86d10e7a1b14796813f1af90cde02f8277072e0be46d88dbf195636ec03f818f01ca0ce40dd82490dde1bb4379873d0e821cc434c86af0daa031c230849109da0cdc6ea80e50a3614b46b08dd3028a1a3219bc0e5066d124603f816901f235821cbc277072e32bc6f48db101ca064c7c08475827e359a1cbc27700be01fc1cb818f04ee392c6dd8cb901ca3e0421cc13f1b090bee2988664854314b40d6421785f6085c1508e251c4232d46f08d2d04da020419c80e50072093c12386f30e621aa4049841d82fe35f21a4c0e500b609b419bc511018d0a8617c83371b61085e17d82a105f6085c03f818f069238947108cb51b6e34b4136833900b603ec1278247082b1a243774349831e01fc02f8277069232fc7258dbf1a6e0ce40dd80fb01be00e412486ef0dda1cf43a086870dc61abc00b8203018e0e3c1f3856f08c2) (q (ReplayFast.packedGroup 6 0x7c02a8fa308c238643f783910ade0fb470d433789de1e840298669004206ec1348c53066e364c0be879c8f4313bc706866981ca09a4126866889df03b40dd826906fe06ac0be879f09de1a547d18bb303fa092417a833306d513be07684ef03660394010868d00ea2e543328da50a62103c6d3479f837609a4391824d1ae61e7607c868d00761e6634a869717663d2c39cc2490e5b2f84090472381ca06ec1348669048a35cc37786910d1911d610b80c70e4611d40708c9f047234f223ac1bb01020d3c39c8475193d1c8e391879901d21cb46764799818e1c8c1a7872d069232c41178cca8e83096c058434986ee0d22396c0ed027a01341214723818e1c8c070872d0e82327a3b4c39107d51d060708d3d03162fc2396c72301d21cb4676473f872e16da396c0e90e7e093470e822d0e591cfe10b81bb04d209143778fd301721cfc0a381531b26371407c812c8e7f013406e82428e7b170c12f4475849e11d239dc18d01f604b239cc34f0e7208b469e824f0376020423a4739869e06ec1bb808106920d541278d288e6b09a47f682448e47085c063872319961cd4126822f19611cde2e086648e6b0dfc0dd8269048a1bbc52481fd05ea2a9c37b829b072e33b42fd8cee8e471cd4391472d849a1cb239ac24d04721cb2399c02f02060bbc0fc46b18d763e143584731850e036a391c0c70e46085a396c2311c191c8e0dd808106aa1c761a783768e370ccc1b983688e271a4403746e5873e0f62334c1b9007a1876122872b00dd15d602181b90126287c1224349810209340dc8354842f031c10b8e2d069e34b41a480e1049e02040dc847586ee0d5210bc217018e11d471643a3874a0e8c31b451180a6096c22a80b089df014c12d84ef016217044038291105513be029825b0162171c2e0886288eb0bd41828db71afa08e465a80e5027e00ec0378f7f0d61085e10b8e2c872f0a1c1b74217842e32d407280c706fe0e5c6be80f9007611d409e814900de36dc243c695031a12167da812c88eb0dfc07681ab02fa11d409c8db688eb00ec07c818d027e01bc34a86971f6a3d2c0958121082b0b04172439781ca09a401e824d0372091437786910db601bc0eb813d05c20cc2092c1d70db61bba063c037018e0e5c0928de91c9639e40dd827306720bd420a441d82fe13ba1f0c26b0633038402182530e25049601b80c7072e0c646f383e11a66107472c82f508ea049465c41bf9f621a32092c03901c2063c03f826b00be04943708f79203e1a743b680730a2202542428e62837b122c2244125831e09ac17a81fd040200440df81bd036e14446c2803901c201fc135805f090e3e94802901f1e963e7c348809502c2058c039806f028a2f8409284f5893a0edc25b44878ade00e4070846109ea1a5434b806b1e9605840b18be1024a127430c8575090d13d627a80728a2305fc6c244758a2203841358043036e094c0fe86e11f46407c37a8093052e05f41b98f10883b39641888dbb05ea09ac0c780fb0c3a07f41f9c6e51e4204ba18cc397037609ac1f08037018e0bd418c8d23049e09143778a490d750c660dd826b063209241228339049e35221f0c397006e031c17a841d07e60e5c01b80c708ea379c1f08cb88c3b06dc1178e0687c339640c7807f05ea361407c83e1036e381c1178e4e89eb11842b783e5090f0fe473043e19b0a00ec072826b00be07f43708f790d3a1db423080730d060e3c1f08f251cc111d61cb83f3006e031c0dd808104d6017c17a803701da11d466c8df518ce039435d86e11ef22924553869d048a092c1268e151b3a014c07c803b0d1a02c43418073027a04fc0a28dcd1d1a3b342439005032213d47674487871e11841f08f251d8511d617a803708ea03b40dd808104d6017c35d86e11ef23e8c5248aa70d3a1bd412482450672092c1268caf17aa376c0728d6700a600ec34680b100e604f40a28ded1bfa121c80281971bfe13d680a852d005e1a240d9448781da121c14f8373036614b46fd84671bfd121e2438dfa88eb06ec13586bb0dc23de45538249067232bc6d880e5032611d47b044ef81f208721f9c397006e031c17a83f3083b39e46f48e4b04e60ce40dd841584920c663778a4903f90c46188862906310fce277839704d600dc06382f503761aec3708aa704920914126841506720fca1cbc037018e0bd46f08e391c42389419c8273072e34b412780e1048e1bbc3788aa7203a1a4438086f70d521afc1b98e2d083a32d401c86e71c7e0a6c2458072883b34b40708e21049e378420e822d1e22380c0be81b90c390e5e71c8e211c4a00dc06382f5042e32d46f083971b6e19a46be8de10672063c38d80ed04e606ac27a83730de21c041af471b8076378407c83971b6e039402d818f04e60ce403f817d02c21b447cf86911f4a405403984610062041479285091c7a147c23884051c890d5613483548c3b09cc30e471380fa3f6205fc07d017d1c3e02f8f748e1b017c48d470780d23c7a382c26b13e11c0e0308fc2843b09cc10e46ff81ce400a37dc08318f91bce03e8f5a8ddb119480b46e780fa31ea371c271185d01ce02d807280df016c037407180b601c20b0c07f02c107f602f81fc812f01f404b409980fa0262122c0810489058e03f816282d301fc0b443eb80c20faa049c07d0125106e041841a87d3) (ReplayFast.packedGroup 6 0xd04199836905ea1ac2031c0c701e6031c031817b995e08cc6f6406391b2031c03181bb054205ec66c841d194505ee13885750ae209c40dd8339043a092407a86ef149205ec3f5865a8543022c0be817f0d660a8413881bb067209243778a4902f63c441c38d9282f708cc0bd86ba932f0bd409b406380c623640dd89971333336410e80f91945265e063823300c623644c9ce8d037624e610e80f91b250a861198e8c82a70ab47c7406382a605f446c82710376020402f806319b2327c19c818f010a09243778aa71fa63e9415084611956246e03280da80c7236413881bb0102017c06380631236352419c818f04921bbc5538fd31f4a0a842308d15028e036c15d8748923709c40dd8f8f049609143778fd3055a3c441198e8d05423712431c18f031a37320a9c17d02a62362151cfd30541054e06382710376017c4cb81ab018e0a04040815313260a8c66c893919dd0a8e1518f8e82a7031c7658ced1aaa246c19c8f1102a60964188817b0576218a4cbc2a5070e34f47c78cca932702046a48d5712730ce40c7846900f5246e6768f8f1aa9246606f803900dd242e13a900491cb171c33248df91be1a540378005000e087246fc33904e601ac5d988db0022092246ec38104fe22e246dc339031e058246cce2d117708d406348b986da222e1b7888185aa0d2a431c5b7133d211e2fa85f3105715342dc482587220fa20d2c5e701b5031e06381a51cdd201e0188f248fd70bd435d41a5818e069472747d587460f623d0c48106a91e7e23e83ec8f3b0a1c787479988fa0fe23a0c5470b711cb604981210d7a1a9221cc5bd0b71069606381a51bd9085e1cf81bf88fa3c92063c0c7037e085c21c8e248aeb09442ba44399c9637a469b8239197e362c21c813d027e3fec6df443982fe03e401c80df037609c403786950d2e2ecc7a582450492094439643e3888e025210bc21704d606fc06383e31bce348c0dd824f01c20914377901d0d221aa421c8caf007201cc3738735091637ea21cc22d17e2376c0be857487c706fc06381a51a6608e465c83e3027a10e47fd8dba8e730f541ec87238b96116a1f1c239197203841f1868d1b7517860a4813887c700e403786951f6a1cea10bcde1042e38820dfc0c7047206fc7128cbf1bd2392c3468dbf1b1604fc01d83e28a2304b4790868a87c701fc0c6837f01da021474280e704e2017c03786950a221b7406a85e0837f08e406383e31c4232e46c281bf1cc5121e066836c837f03946f3807f04d6017c04280ed090e1a346dd818d027e06fa346c1491ff5121e243846500d2398212dc25b0cc90f8e07683e28cd30e7c792461d80660f5a1f1c723027a18740dd82690472069465786690292055c6ed8d671b620f8c029803b0d1a03dc12586950d2e02b45d98f4b02fa1ce2395c2c9067d1c8e30e81bb04d208e406381a5195e0dfc0d5817d1ace3fec01d8db1027e03dc33487990d19187610b8de08bc3118423480db050e3a1a243c46108d2036c1438e6888eb12d40914355850e17d21a4c46108ca11a46738cef00d21cc219bca1f0125069619b8475042e09a40638349019a0d5409e81a5090d0d561aa81bb04d2187469e824f0bc22ecc122461d837609a41bf85110bc2342409f8ffb1a29178634a86a101ca093c01c86e701261cd4039817f091636921aac0e5037609a41aa826906fe121e2888695090d14460dd8fa3176613be0fe824905ea0ccc1b4448781ca1a3403780391a110d5669e824f007218721a4c33708ea085c1aa813d069204f40a4815707c6093c6848d1501f2121c3464485890a1a521f1c1bb04d2091437786910f390d5610b81bb08ea031c1f1833706aa34f21f1c0e504d2020412780390bc10d561bf818b03550d260dd82691a7a364c127868d0e5609121a0c1610682092219bc475042e031c19b83e3027a03b407280210376017c1348081069e364c09f81451b8a314c75383491c1a014c1aa81b30a4214b42988ea51d5219940c8846704b6144436e80b109de3a5a1aac05301da02041b9838506aa199412580b10b961ccc80a44ef8e4a10fc37f43e3827a03b4072805f04d202041bf81b307c63fec391805309dd1c8e0768021007604fc0a28bb71ba614b42988dd11baa19940c884670a22373c802840b0aef1a4403944ef81da00845ca8d610286369c2988da50cca1d0421f8b950a4200840c681431b4e14b42988da90cca119c22a86dd1b421c9437f43e3827a06ec13483e30d2a3e8c5d981fd048a0bd41268d73027e04e46d943e3827a03941a784ef01f200ec09f80730e460f8c1268ffb1b650f8e0dd805f04d2020437182450e6a1bbc524868703fa14fc1f186490bf615da391c3491c3913be07281bb1ae63694126803d0dc61cd4039856f0bf6102c2028dab1b42368c23f8ef6866f0cdc39184ef00a619a407681bb04d2364c07c868d00761a5434b8bb31e960914124824b015a05f4396472389de014c072837f0292055c3cf8f790d3a1c8a3cfc66901da03940dd805f04d202040fe82f50f3a1a5434b8bb31e960914124824b066602b41b4817d050e1e7c07c803b0e591e7e6b08dab031a1b742348da48f3b0394391c68d00ea369c2078da489df19a4706866901da03940dd805f04d202040a4879f0e4635cc6d9817d049603e4346803b031a02b434a867f0dba)))) (q (q (ReplayFast.packedGroup 6 0x9740e683290c9e190c5f087728e9f1f4c3c587498c86193a3a3c08505662ea23a2c2c10e891a2616082e68ca31f4c344878b065e0ca43a48775058219443a9874582260b9a328c749034619443cd46898ea20ca4197824b176e2e440448085003200ac043838706fe1d643a282410e8e1d3c5e38bbf0e862ebc31d821503f21a245e1821d01221ef23a7c08502ba0ce43a78d03049e36223a3c24104960224042801900561dcc3a38793022608745e381f90f220ce40e98bbc8e8b0dfc1c380190496021401587450ee61d1c0898b8519fa35fc04882530f1a1a246b44745810a021c5e5815d17821d3c67e82530e891d3e3a1874b0e9e044c3bf47458e8a360c6b482f9042a35e25e5cd1b1b5a378c6f282f904a6377410a8dd69793074c5f04bc7810a021c67b824f04a235941138d629787344c68c82f91a412f060428d2f02fe35fa5dfc085010e09441268d1c977b349c1278e0a97730224042845a976f03440448371006d2eae26687408efb104c2d34757899e2e1a3a8c085010e062a3a5c089010e2eaa3a2cbb706fe357a3a1c7430ea21d1408e874a8ea30454089877c8e871d0c3a881170ead2ede6ad83391ab12ed608e82e69763045c25c4baf810a021c68b8dd7049e37625d6c1cd17c12eae253850897531724130434384820d0a5cdc2c917352e9e29c855e974712742868ef4974318f43324b9f837619fa5cdc15d067d2e5e28684f8972b00e40388f450dcd2e4e1a88376972300a409d4b8b899a3ba25c3c49d09712e0e6cb8df102fe35025bfc05501612df62ed8f5496f7090419e4b79836e075a5bace9b08163ab25b9cd950816363a5b8c47f07f12dbe027824296db127427c4b6b8a7215825b4c0db16cb021c1a54b6185220dd25adcd0d028633d25abc0ed1a15031e2d180c696a700e42218094969f1c4c3524b4b9e8a024a23ac04908e92d1e2e085b4968703940374b3f80ba3f1259ec18d02c2408c0964b39837209445f34b358a9e2cce3258636965f033c06685f296570ac42e78b29814609822c7c269052e163c5f34b2584d206e41268244964317ec14f4b17820204ea4fec47713f92c0e048844e95ff0d3c1a34afd84b203bc0584a7d8482175c72f4a2386c2287616a8346943714dc30c4a198a6e157a50bc32b05dd28462eb8670940f129c2604a038b7a19924fec3a707d927e632b866493e301f404083dd83a609521e9c3d3003e0f724f3c45107b9277e02a845107420f524edc6330ad9276625384c2939f0b3c1a549bd894e13124d8c1f305e126be16782f093530cac17949a5879613124d0c63f1eb1267e0f682f2933319ec29949938cee199249cc3cb0ad9237e26485328b57175c2d548dd8a8e16ca46cc34f069922ee215850290c705bc28244fb8a1a13ea3f6c63f0c991fae33c86648e8312e4307864c8e6b152c2a48034856b129c28142a7854e0ad2380c1a101b51bc608e81848d6718ec33246b18106020432d46ad855a0e3232dc5390b59187e24e84fc8b17021484e458580aa02ba2b8c4f10fda27fa29fd01f0e2113be1f58a7f00e512162a685b2883b013405743e58202196a1d5c10102e50da60a3901486bf173c22e434981c601142238096843b16fc3a040c7849a06e439a4021818e008410e43418aaa1ab20bbc5850b1618da031c4ed0a3d00860638349018e018c46c836911ba08d40dd8e8d068204f401082351d1a05dc0dd80f3035605f449c4177837609c419c82490de21c040c7837306be0aec17a81771b2604dc07c801b0c3d0da60638369046a332a1b4c237018d0a8e1d583a90c6d0a8604082731f2101ee0408273067201ea119caa70491018e0638063043b08d4727412b9eae0b2a05dc2f901ee1aec7c2812a80c7018c05d80c701ce08d4752417b871619920a9c01b202902ee063817b018e237446c80c700c6037405d8153132623640dd80c700c6037405d8153046626620a9c21d199605f415082a31e22054c1b48d48854706ec1f28d3d1f1e092c12286ef1d1a0a8c6e2421d82fa087411983e599b232ac17c86b080c7018c45d8e4e87670b341764063818e2374031439d88d211947558e9f0afa0fb2031c063018e0d2611a8dec867700e4205844700e20bfe7a28094843b0e1c093c1490355018e03188d9018e0874093833b031e09c40dd8d9d00760bfc037433b91b2018c13881bb0102017c19d834904920ce46a4803900de1a5434b8fa30dba407c7a587ef1b3a01ac1ce434984e2020402f86ef154e1a445248fa500de01d43f78461007e00e41f2856f1aa23bdc6a9433b818e2364031821d07663a341d9812706760d221f3c5c10b710cee13881bb206a0bfe34a8fa317661aec3f782490c920cec17f43b384e206ec040805f0672237c124817d0dde2a9c470869114923e9481a806f00ea1fbc230803f07ca15bc70c8ef71c350e7607c817f0cfe058c04a81230a7e0f9c25183b307390da60dd83419a7a10746c9421d84e206ec1a08dcd0672237c124817d0dde1a4481a806f1b6600e410e434184e2218c7c082f91d1a03ec1a08349844e38521a0c485206908764708d1480c72364063806302f603cc11b821d19561a34665421d99960d04359821c86830df40c6827f068202141a48cec868309c40dd808100be40143b68a49203a13ba10ec38104fe09c40dd818d01f6) (ReplayFast.packedGroup 6 0x345c4c14d1d80ae0f6268cc50d1795345e24e878e9a2b04740c34d138a1a3cda5bacb75199d2e5e24e8b9699df11ec6314ced8bae2fc2673c65b12e933661568264997f31fc5774bab823a2eaa65cceef159932d67778aee996304743444caf879e32ae0fa856c9947132464fc4bd193304744564c978c2a0b9a64ac1a709cd324e2ec8f54991f0acc6314c8d839a0baa645ceef1619322608e82ea990f07a42b64c8382b6060263fc4cd0fd931f626584cd150931ee1dd8b6a98f3132c2668a6a98eb047425e4bf786a62fda638c4b918df185c1734c6d8b5a14e44c44c61899613344aa4c31899a133c40c457781ce15da149c26905250a860c782a080f7063c03d4c2f87721e4a590c0e9164102ee0c980ba8e0b03943824c2981f230ba5bcc04318512cf602f8c308f63175c3d846e383221b8a4f8c03d16f10f8e07183e291bb09fc51447f181f62cf219dc0e306751bee23586fa8de700e437947e788c631820a7c101029d1efe194899e8dcf037c3734779859e0d1a3bbc5bf11b916ae05780550b551dbe2e485bd0b8e1dbc06780b301621e0400f843a8edf17242de85c709e210dc3c0801f01690f761ee85bd0ef216fc3f387770b861dbc0e987be8fcb014c0fc47bf80fa020412a876e8f7716641f647b989e210dc25387af874213123c1c57309dd1e060b7876b8a0a1ac631a834a8b57007c4de843a87bb1de43bb807d010216ac3f8876b0b8a0f743f245ab8eee1de42d58083010216643e6853d0b5916ae2d586b1087e174404180810b5a14f463646b18b9a172435887e68ed71fc42e4876a8ef31ddc2d5808300fa1e043d7476582de31922d5c08301021d942df85c50b961eec2d587be8ecb1d943dc85c70b821f9c3f28083010216aa3b2c9f10eca170c2e787788ecb1d942e087828f0b0b5418947838d621daa3bcc6b10f751dde3bc808300fa1ddc3c187810f0931b62cb87cc8f03122c22547798ef2172c2e087808f0716f42e287818f061ac43c04c6b81ca13ba634c635062d1c0e167834c89df13bc3814c67877a2daa5a5c03916951076075841c90db21ac43783bd10d931962538504874718dc1d185510069318e33c860a98c30e4c220841898bf0d2c1b84c598afa20aa5a5c0df169601ba5f5c47917d530562e08553085216ca5a1c677182917c601d8b428bdf17bc06c85f098ab1a3c3704c5380aa02b2360c409088e0114071846507222ef43888ffd0d821ca41e084cf09253146028824298970b0430c4baf8ae62eba624c189015d311637082ca988713fc0ba4c3f89be06aa61eceb71d52168c72a4c37832a04b236dc253036e09ac18c8c3706e61a9436d8a4916f207f417082f5066130de1298092986b08bc1784c3385220dea618c08103761a0a617c04102fe048a616c5c7132530ae31884c49853094c04b4c2785ea1c32367c6b70d9e144a612c5d906ae3d52611cca11b2210146ca4c21880a3ab260fc1bb0e1d306e0e982ea8fdf09c43f74c19881e3a8260ac5c90cc9304e31c810c981b18441734c078b2e0f623e7ceef0f9d300e13b8fb8980319e43e44bfd80723eca5f9c4011d312fc631f866e97d713fc28d4be98b9e02ac22f4bc1836e2f025f1c39508312f7624e84b697b7074c2b14bd997aa3322277c015000e13ba5ebc3bb09792f56202840b1d2914fe29f809497a717343324bd18bb219ba5e7c0d70a390fce1f98202979b33446e5813f1b312f2e1ab8f36978f2ff40374bc38b9a07cc4edc9db05d92f06135870e8e071c0c1654bbf85aa0d320a7c14f20292ef61c883ff07d12ede0db8baf84f20b2a2bbc4930aee1ca25d4c04d01d6090a5c2c01f004e00b40198ee7098120ae23f83ec902b0a0c63747fd88a21f6e1d084348dc713cc0b446d380ba06543b642938ae6020c2d181bb0e1e0b2c37186e905261b4c2f147d38fa61f6c3fe811711411f6e089811d10851f4e40a8879022a25a23e5c091030d1f2632c86648f8f0eec3e1c5390ab90c861908f3a8f7b0ee42ae47b78c1a193a3d8c78f0f2f184c2d347938a6e15723c8c2d305e11e3e28684f68f1b173c05582608f170d5c1bb4767811220aa3aece1f1c5a168c71a46518ca20f6a3acc0850b9a07cc1314651810a0ab40f2825c8a2f0794179412b825601ca1edc7970a2e068c3c7878d0ca2034c06887710eba0f6c3ba87f70eb21f6c3a5877306e217cc3c587f48eb31dc40d1875d059205743ac83430fe91d663ba8089043a17042dc854d0b390f6e0448085010e1f04048876704821fd410e83db0eb21f6a1edc7e90f820344042802d00321d2c3e383db06e20ef41ad8d468ecf0214698475982ba347a3a6c2c906b62dea391c2531a61145e32887930e46145c3e587c30a4e133c0cd874c8a2f034c04280870e961d9c28b8d431be6395419c824f1d260e0473a47238f261944391874b0f221d62391c7230eb11e4606980870f92145c3c847238ca2021401680190ece1f0c3d887230f6e02441db83d51a711e4e04480870a16141c3c9479b891617f23c9c7c90a1a1f2a3c8c15d1be51c8e0448085005a006439183d908b11c8e04480850e451e363a4878e8ee7022410e8085005a00642e087728f170d6c53e4753877a15723a7c5b90b7616f42fa46518fa619443a787530ecd1dfe08b82e68eeb171c5dc477387b211723a9c2ad010a)) (q (ReplayFast.packedGroup 6 0x171c2e2895d10f202442e385c512ba10444ad408f8f0202fc2e48411066617142e388691196023c46340bf8b3602fa43ac41513911bae15c838c817f1bac05f8963156a23e47778874817f166c05f49318c960c5a3fdc4d114c904962808636817f04945778125017e1bac57287810ff522a64f188ab12251fee43f886d10e11d0608b87fa824b02fc09285ad8cee1ad2092c7810ca6133445440bf824a1bac05f85ad0e8224c249fc679149924c658a8921124b074c6444741823a2eac3a084c91aa22b722eec2b918c516b63758125017e04742ee85ad1193306c46c45ad8b5a047434489e48b5b047420888c9144616b460d88e68b5b0b542d688d98f8e23c2464c11d1192291c641889c91930b5420889170b5b047417582e70c2a16b4128824d0de20dd43afc15b11b117763758125017e046e08e8c0c817f25dc05f811b0ebe17743b048c58bb6262a2eecc7f0d6a25342ee892e8ebf24c44a789890bbb1344774411b8cee19e408d8925127e2e2c4a1411b8822295c32d8f770ed6056c2ee8935119e0d5c08d45dd8bba1d7c1ab892e8ebf133433685268bbb046c4628b8b119102fe05f85dd0ebe1d863e389548ebf31fc4b986b5934214ca2eec9890c7e352452b4379841a1ad205fc6770cf202fc4a18c7f127d02fe33b82d50846104452b865b1eee1dac1a3815b069e02fc08d88ce817f0b541a38367069e09d433b843f017e046e0c1824f06f102fe1a787610ebe23245b485dd1e82060c0c080dd0a1e046c05f4a57931231fc4c0495f83a60b92449c5d30b4d04960928cb90b3604943758892816b014c05a48939dde25bc4808875958e21b60e98ba68ea7224c4ab41258f020494456859b0dd61e04092887508221d4c4af886c81830b04060495f8822226c46688b690db21bc43687c28ea71e0444c87529157074c20a489990fa2334455487d9132074c60d8653096a2daa3a9c78110d61d4c4374875882221a443e88750b2a25a443d4875882221f443a8879119b0ef432d844d04a2319a092c59b0dd604944668411023a24144af8091089a0ef4571495f98362a8a466c41112be2334048844d076e254a092c59b024929064b4891c824b04943758eef148204743e58c1b15492916641876a948323dc3a989169467047432682eb09a2074c52b48ef8c9a0b9c268861709760ef447741258b3604924a8c4d112a125a629e85db0b4d256e22683b7129d023e047865a824b1044673833312ea256c047c3bd1eee09d42268c670122023c0dc81251671256e4ba89418f8e251249ec1d3077a158a44ec2d506c20d323c2c64b0f092256466898712be0ef4048844c9123014c057471d858236c2375c7810e3a22746b387810e3a1bac4488eef14760dee6e6837b057e0a2c6d982e49123224449e489392d214e43de89469123373416a878b12551c766b387811ba21c7444988911159224e6b387810dd625045198a410cee36b431c8a45077a328c299489188222b746d686210c720d1c1a78891023a237c58a8aad077a3cfc6d34891930e257c1de82af1b4d1c766e88d670f021bac4ad871d1122224c6d686390ea6225238ec8a91b5a188438e834692b7359c4ad8dad0ed618e40ad8dbf0de2022c6c548df8cee237c3a04dbf882236fc3f684d11291256e6b387810dd6256a6e8cd670f021bac290895b9ba2256a375c679056636ac12f826100a602bc06686ea9ba30abc6434dcd86960d1c0ad834f03060de4045828b04c1256e6b38781082237344ad8b0711662a7c4c18dcf877a36ee08e8c6e92b722a44ad811d05d60b9c0e682bf04c60d2c045815b0de1256e4c08dbb12b5373665f8d670f02104463f8dcd116e36ec44d4dcd9b9a291c6dd8a349b9b36fc08e8181030e056c04582bb04c237161a78f3e9b7f26244b08dbb877a11346dd8b6a8ea714e43a94dbb839a022c1314db7855e36ce0e6825e9b6307341724dad8cee1f226d5c47b0c1536a625781710a09369e226808b04ca07342b14c6f98de12ea6d2c4890891368e1de84b69b43196416a8b349b3b0e9c23b84369acf1e040654c8783d2097a594c3a1190d222e0ba888a8197032c06b80891ace19dc3e48621068e36145944d8986ae19ca496cee91259359e0658d891ace0aec1a582d506de03340d84d678196359c6c4c6590cf20acc12f826119de096c4ff86210062186e0ba834a819702242118d8901963c0430d4d8b855e098230dc08908461dac0b884271b15032e33b85330f92188430d83471652019403380cb01aa06ac1b78157062d2ca61538b29050e182a6ccc2a7006a02a41304d8b854e097c13080a903b600d26c4c4230cb21fac310834706c61bae3758c8e96530a9c59480da9b0b11ec6904d838b2616726becee7098535e60448d738f5e00d26b3c1b102ea033c01889fe9acb0f342624d6186460c426afc3cd08bd31b6636898c9ab7345c4c24af598fe2bd26acc3530679355e7a7818a9aab133456c485990b218fc26a864c97632ec443240d7804e035a6a9c28b06f5354633b85329a933d642994d4782b6187a693c98f1a4e26126a1c64706ae19c206bc0d713fd34de26887ec9a6319dc29984c9097134be2668adc92673ba44994d2d991631fc694cd171609349e3d8897e981b30343274d2382b60d325b9cb7319413486157860a9a3f135c52d497d92fa) (q (ReplayFast.packedGroup 6 0x17243b2818110e222dc0e986b483033bbc047811903020a9c31d8c010b92171c47b841113b223c41dc8a2311ae0dec26f874510110dee6d28912854f023c08c8eef10da06020c1c61f0ac1060625385050c7630042e385c50b92056c48b8aa50122060c4308aa50822276453d84df0301060e089818483032c24244844a8233166c0478765054e129c28283dd0f0e1f4c1bd88c908221d9425385050eb610fc0ad83330232244c0e984a70d6904667bb865b04ea060c0c081190986131426483b10a562dac07181d31672287c04b437b811e1d9415384a70a0a0f743c388c90fa60a9c1ee841106f628d44738091089a0ee4518437b811e129c3b28da906f61f4c15383dd082217744898aa1012211341dc8a788bbb129c2ee47d387ba2b923d5c11303011e1e0ad84110f0e233a3adc5c70a7219dc3ad85328f0f21fc4c48c6d0306094435a475b89be06ac07988930c150dee1bd84370066009c00f8d78877f137c261437b8cee033c61f8532866f024430f844c854f0f7419b8423084e023c6d4876501120efc1bd8a470f560a9a1bdc08906f622dc3ad82a7854e1f4a1dfc5c90f0e250c1df887e8fa717243a9476f85aa0d9c1a3437b8b920dea3a9c25f039a2e9a1dfcd9905b6373219bc5c9011e18ec6d684a71b521d941df83dd066e291c6db86b596d6187e1d884c4866f129c20883370bba278c20a8357039a3eac1ba45dd898613242938ae51eee19b41bb433788220b5419b8dcd12d222f22d5c96916150cde16a84a70c7619643258da10c6e10dc2a880cf066e3c621eec08f0c7e193426489d88747192c1d143bf88223bbc43c43378b56098c25380cb80ae1312047c08f019632e2171c5c9191d032e2cd80cb011e3bbc2088f770bb61664564411b86de0d1a065c08f1dde2b1a05fcee903a62352047c0cb0cc2023c2e384f105c6172406c843b0066007c2e281f907420e3c018876f07ba3cbc20883370c3e14cc26486b5023602fc0d38801077e241208dc5dd02351ad63f68b148c3f1ad44c643378ea6023c06586610b921dbc2e285c705c613c429980d9087600cc00f81f907420e3c01883dd1e5e10443e98c95066602fc0be819d0316056c19b88cd077e045c30f8836866f187c19b47d3811e032c330876f0b8a171c17184f10a66132406c843b0062104442c81a3034e1f4c3f6888a90b302fc0c5815b0c3e1fb457d45dd9a8e062a171c08f0196171c2e285c908220b8c462897d1a2e244454f893d160d0b8e04782e28b5b14e462588d2866f0cdc47942e38b32177208dc6b51609032e047811b01960b8c42c849d0cee16b44c688c10a6606742648bb090b32c14458819d10b1231657a8b0485c7023c06584111a59032e2cd808f05c6046c06588c50cee14cc26487ed118e1274464819d119621b4445811710c1232e48b88f1077612da464c87110da22da463c90f10da2bea462c2e30cee104429984c90fda21e64c48599118a3dda065c2e30cee023c43c8d2108f615c405580ca90f319dc6c284f08bbb10442ee841118fe25a456d486f82b60d2a435c5db0f0b191433742e38b360b8a3b0c3b709962f72333c20d0f090b8e3b0808f082221bc463849d05c621e429c8f7709ee187c333886a85c7127431f88c90a72303417187ec919335543f648c78822231c487886d10f1231e31f88c70a7230343f684b305c7186425a82e316d5231e63f8af290df231c6ad849d0c7e345c4c085390c320afc43748c792f631fc4bf489991720aea3b0c11b011e22643b0824b0666104477788c716120cdc55048c78496231c68b83371539231e57d8ba3154922660478761113226244b0897f130a12746308da2913331fc4b94761819612e6157878c8237166c08d808f0ec222644bb43bf83a635d46b88d6f1aee119c03083bf05d2185c16382c509721a0c3888bbc913304742088899160a12746948d311619226608e84111132237c60d890d1a2e244244cc8df11311d86047817d019610ec01884f101b211ec3b0489995f2345c5834895877a12ea43ec15b0575046e2cd811a8bbb25a45858d171601046e08d817d0bba032c3a9811d011e21f433b85330992222c43688d891172e1c57d487d823a232420888799612345c57d486981da02b208dc11b0ea5177604784f1087611ec01885dd01b205f405f4761991e02fa3a9c75310d21d844ba4869882216544b4898a8ea7023c20888690a721f1c31f8753129621be6a3834a90d718640ad82bf069521a620889750b2a1fb44b489508ea70afc30c849d129502fe0ba888b0575023e04780bf0b8e17243c08753151a229447f80910ed6056c0c147539dde1d4c05f808f0b8a2b1c43685c912011d4e05f85c7011e17143a9896c811f02fc2088781011e22b42e385c50b9221a444a811d18362412434caa3130e21bc48a408f882221a443588cd017e17142e3878110f2023c43488b70822226243cc86b011e21a4437c0911a2921ae434808f017e1e0443585c50b8e21f444d486b811e21a405f85c70b8a2494552863f146521a6047886910d621bc1998411066f0ef47bb865b0bbe319c226844903aa2ce4071833690df21a44358dcf011d21ae05f85c90b8e1e04047886b023a2912434c0bf0b92171c3c0808f0b8a21bc47a8917023a18fc477408f811e02fc3c0841110d223342e3894090d3) (ReplayFast.packedGroup 6 0x253e153891e929718e44a5494d8fda135c5288a5d0eb6297a4a5c5451665247e03387ec8ff72c145be8b008f5f2bdc24e8ac2897712ec56143cf879e25544c284cb12dd0f3e1e7865b98c2258a1e7c94d09a2259a013c5cb004e0a9c3c0816f0a3a0f3c211850909360ec40338653096e2ae21e7c42308ad019e32d8c791a3e2ae2013c0d70f0e0e24013856b0ea218e42e580d7079e0f1c3c38659033605ec0cf8385048608ec0338765920a0d1a047c08f0cb72acc3fd8ae081af1e1c2cd867c811f31e449e8ab8804f146404780d70f0e19f42e5819f070a115c2e585490ada165c2f7822b0432009c01684210512036a06bc519011e1e1c33e85cb08be021405380d7120a0e141a340d781ae115a2b4c54b03be15b2047c2a70b96023c22b42a78ad20f441e482a7059e1d4417881e30f9e247a153c569054e129c3b2816f0a1211e43d742a7854e15a41e589731292253c4ac865b12a61d6c4a549499292135c4bc45d58a7a17542d4456991aa15a24a7c50d12e115a626384e90b36253c262863512a2131c26482a70ad20bc4329898d12fe25842098d2692a318e432c8665033619f24a7c59b0f0e19f40cd894189d2131a49fc087057524f626d84d71061247e4828035122b05ac1a5490d909e137453241bd837a2bda482c2db05ba00d247ac8df0c9923ce4298413106923be0c580ed0365237e32189d091b313a426042a7854e2356253876502de2326284886b88f214723d7c3cb074210da3adc41310b106f65878aa114f2104c0de437b88261ec2153c2a707961ebc1bd875b10d6232446a88d9091a122453748d9915a2b5246ac3cb152523262868859082623241e58a9890d721ac56b48cd89b214aa435c50d10b221ac209859515511d6e1bd82a707961ebc5568b05150a1434244852886f70a9c1e587af06f61d6c465c7ed09ae298a45ec5db15fe3d523adc85908261fb426b8a5286f718fc1bd42a7917a3bbc3d7875b054e2b5456985d71526231e24685fc854f0a9c799475b8c7217142ca8c0116022c145be834f143a1d6a45eceef0f5e0a9c45e850d1e66231c42c8413155e23262eb866f0cea183c1a7887d09f1231e5768f0b091a2ab245ec50d0c7219642e285951e66199445e885910d6104c55448bd8a1a2c6449f8645179619cc4f5834f05aa0d340ad88bd09f123162448ee0917f348c27c48bd893613121bcc64b06f11ebe5688add0f5e0a9c7998adf152a22ce2eb84130896169c1a78613057622c60ad8ef0915b175c2fe48a988260d1c1a7844a911717642fe47af8f5e3bbc57b47af854e3ccc64587af082621d67778aa08f5f3bbc2ca85aa854f0a9c23c851a854f0b8415347878c72172c3e444fd9dde2b0a153c2a70eca104442c843b9dde2b5a153c1190eca0a9c3c38a23082213f421d82c10b960f2c3d78db10ad913f64f084fd13ad1ebe31889a489fb175c22585a7069e184c27e82ba8f0f1d9431c86590cfa19942e5843b88760eb43d7444b8bae169c3068670854f0464153844b0f0e21d465f8911116624945834875959623fc56281d31116288c43a488b986628e212ac2550116062a225c78708960ec4153888b112631f41d88c9e9127297c5028acc91172afc6dd88b288971e1c153811908222b74445844b18fe230408e8892914b0d3c5df4893830e24140488a9688972b2c47f8a8d114a1234048844a91170a9c3c38ab50b96326445681870116117a41bc2910bfd1e3e1488601891a18023c3c781054e2b7477784111a522b3236fc1d314310a9e77786df106e0ec415346df9dde04643c3876508222c3441b83b107961e3c36f8a96906f26f43c3478f9556247c45f85dd15051e1e41b83b102323bbc3c3841111161e3c4868bdb15f11e3e3c7861315c624140e9856091170ec44888bdb160d20de08c8add106e130456984c90a1a1494576848f14d120de2088ad309361e3a3c3c78707961fce1d0843a8f0f104456e878709e211845698aed12421fcc556848d0a1a1e3c27d844b1cd6183c252808d01220a84339478795a613142e580d70112104424d86310ada117c0298ee71e6213f60ad84fc8e8b14343394119823232d22eec48916050dee1bd864c87bb22ac4f5437b89ae29a2153cb1517b6248208cc08f0232035c15383dd087600cc018801f075a35e2153c119054e10ec1d083ad098a023a153ceef12f20a9c25c82a7011e1d142e38eef0232035c04485dd0c6a12a44ff80d90f0e3b9c1bd811a8eb727741ab8a3e86f712a44ff847b0c6a126c797841106f621bc27e88368bbb1d142ee859b0eb614e43e988a90306074c4738d1911ad1f4e4ee88ab121d1d6e57d8b09148e34644f245dd8c76196420882d50eb6166c2ee87d30a72290443cc1d3030520de4b48b008fa725a458945dd8c96154431b42a7811e3bbc08c87d3106e177415384c490b314343c784fb0c1e056c19b8672906f10444368599148120062868ae08fa73bbc2cd8ae486f718c4313837a8eb7171c06b808905aa0d2c0b5875b1dce1e1e0538d5e8eb702246b28d728e8b18ec35ac5c71801196e24485248bbb18d4255861a87bb171c31d8dac86f7083c2c94337869e0aea153c5c708a2362a0c0c633068d0466047863b0822129c3b28119180217242e38eef030221fc4b08337119d0606777808f094e046431d8c010b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6a17bc2cf05ed196e2d582ec81ab0ef406a45ad803e256a2d0c92303a6263a27ac1a3004d095632389d481af033c28f40d58776296205fc49d1571009e05f802715b2035405f80270fda135c53340d589ea02fe06a82bf059e02fc06b898312be244206bc0d50c6a095432d80d7017e035416a88f484ab1c843818255017e035416a85a10ec223ec46989090c8612742d647618fba1ec2390c2550a7202fc06a82d5059e0afc49789670c861684390897a817f035431a87d3017e196e26484c2817f035432d87610ff60b5415f80bf05c91fee3b0865b12421f4c06a86350f011d8632d80d5059e1d844c647d38cb6035416a82cf04aa1c0c266896d139222ac47f476185aa24ca32dc65b01ae14e406a82d50c6a1d8443c88cb11491d8606b80d5059e25243f6465b8cb6035c06a82d510da1fec452465b81ae0354167865b0fd916862d080d481af241c06b82550a72035431a887881af0354167897881ab1d8456e87611206216406a80d70fa61fb242cc76115c11f661a788be8e07194c12a40d7923e095206ac76112e60bbc194870301ae0bbc31f82f1122a193426484c30952035206bc76112e6035c381876110b21f6455948598fda1c0a3efc3c509891c0e3b089850ec2095417882ef0fbe2d9438147618ec221f444988590a1a22cc465c4d711d522ce31f81d30ce60d3c1a682e5115b056c454c61709f11f4e26481d30fa62daa452cee911a1224e43e82f7129121f63f6876090bb0c8c375c6790dd5216642c88d511961d8242cc7610c7e0c8432684cd15611fee26688f88f03074c172861503051d863c087608fa70ec4263476184aa235456b40d583ba07ac18f80d48e070cb40f581dd1dce186627484c28b5707740f5803484ab095427ac02715c9095612a891309ea26140e98ba71619095648385ab157213d438182bf05aa0f743e98b9702b6127429c861910b21d8432385a304aa24d2381caef157213d42d5834b02b62e5c436897e8b4318d42d044f5859e18f4381885d09ea0d2c0ad887d161e1ad43fd487d961a244c3f0c5d70fc121763818b0d1572290c3c589e310ba07345b583bb14f121be2e3845e8e071c0c167832905dd1c0e55c8703059e2b5c4378b9690c7056c5cb485d863e1a8a381c16f0e060d3c427c37714790f761ee898c8fa71f4c4bf47e1974e17fc126850e8fbb074c5b584b505d51f6626a884e8faf171c3e447b1915627123d7c50b0ce51e06286834706960d3c0ad86730c1f183c27c47618a1a19d45cb834f10f91d6e08b82ea84ab074c12a45df8a7218622d5c16f0d6216860b788c910c51656053818a8a8713e430b82e48a83074c293c2e50c2a157a287c5390b51023608b8688804f009c04684f5859e0c860b7834a85ef30d417742a78822115a088c31f05dd035e19682ee811b02341678f5301ae0a9c17b8ab305ee0c840888b0d153e29d469784f4864329b469b8af682230bdc04682cf0642044469b8aa0822334dc20988a9022216aa190ca550696056c4a842f7854e023419082f7112615042878413140a2a42287c7b112d228145648595159d0c861908c7d0a1e1fb4582450f98fa1fb4542876115590c86190850f09961fb456b43218a1a0c84265852686432e8c63f8a5885ef2af452e8a8909ae3ba417b8321138515063ad8a508a1f31fc53840d5859e2d9401a80d509770dbc3bc449f80aa062a17bca5d1082122446641cf8bae350a0dec2bf1b61009e013808d0b3605bc0e7889d0f02142c0de844d02de2bbc24f82f70a1e270224fc9ed066e3cda226cb0d161e278c17bc6470bae19ba0dec08d039e1e0428580270b3606f40b7889d054e0bdc266852685ef113424f8ced1dd60bda24fc50f159511365468ced151d06f6046816f0b36073c44e81bd089a1e042858ced0c7e193426a819b10b911364f08ee909aa066c42f41bd811a0a9c2cd8abf158206f43c041cf9dde1134013808d0b361e04285849f149a293c2eb8675069e073a24fc50b094212ec24f850f891a14a224fc9c106ae127a25dcbcb13d912860b78880893f2ab42eb8674889b3bbc521808d0b362c3c586816f0f02142c2eb8bcb0cea22944f1444988f210da17bcee91395073e0b782ba837b175c2858bf082c3122c772411f891a22b2088c595161d0236013808d054e0f3c088896112aa25bc27a897e8223023401382a7037a0f3c088892d023e13d47748926823f3ba44944111811a0a9c0de83cf1dd224aa046c1bd004e0a9c4a6811118fe058453889dd160a1f5c3ec890f153a132c1db8489058212dc25e844f0a4a1124309849f0942047c046846d0a1e0b940e782510d0e16a42ef900482c32e5c0b0876117462a120b0caad13822164323850d05820bdc2d0866e82230a9c4a6817d066622cc4f18aa114f21f843ee87af15ee2c343fd82c1076e191c77a86190826113425d81910a861504020811102c23eb434548b3929e13446978a5514da104c459896914ee1654539494f9dd226fc4db84f513ad253627e894d14ba281455e494d929a254a0dec027129e06f23fdcaa10f5e2bdc7788b0c837b0a9c4ac87fb0379256e0c580ed01611fee16a865906960d1c0ad834f172e2a7453887fb076e132c4a5849b096d06f65508a7915ee2c3420983b70b5616540de4959957a2b0c4a9cacd0eb62a424a8c49d1de1) (ReplayFast.packedGroup 6 0x211c2db4bcf827e36325e5c08711012ef612087228ce70d6c339474f81a60344044874e939f021c4e74bb193fa116a5d5c49b0c26060a5d1c3cb185624e25c5c031095a2e1e0b9850896fb09fc06d4b79884614542814b6b8a8e00c416e8985043a0d2c23d817108692da6044821c967b17341e88caa96671cf413180ef015d2ca62a581e112710b1e0f2825e821f0b1c08782e696430a1c2da435588f60d52585c0f116dd2c1e2028bee96031d1c1ed4af98c76139c0d384e095ab1014642485181ce0394620483fa0720a7a408c61505c91ede56a883f096a204408b88570c7221443db855c94ff29fc4eb48118c7a25e431e84d5102120fe56a863b107e2ae257bc40d081e31ca57ac27904d6311a579c1b715c709ac1654adf845e2cea29fc0e313ae110c29f4add842208ea56dc19302592b667778ae092fb039c4be4ad7888615da56acad30c7a3bbc0ce89790c762ae408e88ae95a718ec0334ad18c7218ec3724acb914e045c43f4ac78c8e0d6c3384ac58a9a16d2481c3290dd50c6e52f831a8ea70a2c3a9461d862e240c80a401d803a1872560c0f103592afe2058e80956b0f2c260496d890225b2559c48108f212121d1c8d507452a2602d8a88858b0b141734a8980ba01846544025806600ac012801d0ec927d6544903492a3137c26340b1809a02c2496c92d074200da092c659024a0d2a29dc54d12a10ed6129801500121b8480f868f12fe076429d83b50ab90ece18f83b28bcb179424248a58c4e22924d6c9f506b626b23c1c4730f052ac606f807295571434307866e95471fa43b881d30f112a7e01683d6953300e40494a97827a405254ac4790fb52a4e2768174951f09a47b44a8d849e09a414b43a5874a0f5a545c56b14652a2681c8296950b00e40384a838c8626d253bc17314e3006c5384a758062006c2e085bf07ad29ce040807f1a35163e0dc824d0b1d29561388a5494e300c41eb4a6f810209a41268f6894db09a414f4a698ade06dc1654a678d8e1aaa52fc1012029297607881b294af0e842244a55967a3112529c66104bd29162e4825e948310ac2844a3f8a2a14ca51cc463092928ce02b81f8945f11e421a4a27855a1cf245aceef11690c7618e8f3a944b015c3d84a1f84d631aa340c0e90d0128161c9804b0d15278602d907893bb160c77b46fd8d9a1bf24ebc46b072a0fa24e8c1011885272e1c28664939338c417c8e90938b039403949bf8a9a26124dbc4110b6526960cd81729323073450c498d8c66189418b49898b9a30ac2b64987830226162e185b4930709bc59049518b7a25421afc0ab06bd26062e78cae9273172c49c497f81c22de236dc0df0db50e76231839c92fb102c01f8070856301bc00382ca854b0ac415280da92f718ec2738c5a92eb04ec4b8c2d305dd25b61408a2892cf365c667813f1b910f867398e0f1a820f84718445d810a022422e496382620c5a075c08701a222e449f40b181d602c24aec54b03be081c16b81ca862b18cc312831492b3081c0e5483f907e137452d48798c7e21e22c6c58d0c6d206e1a9881a8217241408548cd87a22332085cee7021600d226dc1f712290fd626d8a8a83ff28dc2688a2e817b0fd405e81fe92a70f2425484c492a317942da4487890e06ca391ce490e46381249ece531ce6093c6a047b1811224f219fc353067d05b60b687b0929f147428340c3850216d205ec0c301790f8e02283e2929b0b3c1774949820204da381cad70e062bba49ec3a1006904b607b812c92670acc132492f91f2233a496ca25006d24ae1d68434838b131426386270c6a12ac77384df038a24a680a83168c0f151c303492790022b5a490c2870bed247e1a9837691df33cc7368e8b0e0a391a085cd7d02d6042c0a588ee922b0b4417748d38c96235431b48299052234a488c3531321243e01d8070921b0e7c1684909927a2432481c31711ff041431b48f9927609044c648e991da133447442d185a20b4c01a48cd8792233246ac2d711a923d6478891309962402303c6070b69235616c803491a727ec1ad89b2919b1e4417882d10069232e51585db144d22fe055845a9167333c5a58d40914b18d4189486d86a640f2414c35706a6268a12ac63f04a91f5e06781b28ed70b6418941998332036a303c5470b8616e423d81e904be181c3b5407b837601ea310c4890c411ec625785048ed7097c2cb8efc89eb151c2e185b509ea1dac0b782bb050e22e2310c3b709963b7227ac5470b8616d42dc80890c7213d4310876b8ed6170c05582630ad6117a3b5c5470b8616e42da847b165210d23b0c36301b51886250816f0ed60aec5e7879c89eb170c32a8ef88943027c158826085ef28dc26a8828822313d43d884c9004e0bdc16a84a1022219dc2e388a50a6504467778aef1dde241c31082f705aa0442310c86d0ec10c8655c885709a629aa17bc7b10992009c17b86770b8e1f5c2998621064222961a5818908b615c42108f1485ef3bbc17b480589a2137441f47e191f2135440243dd839a0ec42b142f785ee0f743f088e71246073c46b47e187ba1d8445587e113d91ec632987b0912712a402b83d690fb18d426148798c8a2baa3d8c2f712f21ec442ccba715dd1fee2e882fa8fbb03341b747d3850608ea3d8c1d3120d1d864c787e1119d0f761ee89208e430e7c1fb47038826)) (q (ReplayFast.packedGroup 6 0x343a0a4c00f19ea052417c8d03043605dc2b78221047a0bd468082a119fe0df41b742a1843633b411081770ade1c9c67e423d84fe33fc67e8ced0e4d088601884611e4905de01883f6829300c41fb880708fa343c0078cf508c206546858cf1043611dc684808300ba1db47bc856f0b06080467d4007800e01ca093c9c5000f001c0fe40638da229240dd82f903f9003e01881271a22018c2c88d010292003c0938d11050a33ec0bb8cfd0d760bd409c4177801e049c688828519f6017c0808cf7050e340c67e833903760a0467f8ced0442036403f821b01ea00c43708a49154e3e7c802824902d211ac2cf82a080c7003c0938d11050a33ec67e81bb050233fc67682871a0603640808cf7020a040c10d8b5f16ba15bc0bb8d0700c608f41654127801e049c67f827d19fa33ec1f686e1092215bc3f7449187da1b84007812719fe09f467d8cfd0376311c00780d909210fb60808cf7001e049c67f827f1a0633f419c827d19f606ec11080d9043603d40188aa71f3e09240b4859f0b460a8627689ff1a11049e0938d070b1a33ec00780d90062082c1f641278b1a33ec4f98c9b00b6040467b800f0506340c67e833919da033407a8473054205f42c78373024e34022c7cced0b1e323a2c6ccb919da088402f810119ee01fc10d9005001e03640188f251a0e15cc387870d05ea3182110c00f01b203340808cf7020a040c0188023005206440c78d0f1a061e744f988dd0506344464d8cff19f6088468384951a1508865af8b5d0e0d0536684856f13f903fe60f8783193501ee7fe89d6801f003c681868d1a01003e0808cf701ea053407f8fad001e120423d8be71a1d003e07f8fad029a0c1c0808cf7044233ec082810316be2d74007856f02ee341c67e8063831e086c07a803103760ce439387ef02d211ac37084ed1a122a9c4ff859f0491003e07f8fad029a0c1c0808cf7031e088467d80f50062163433680631a1201ec78a8cfd09da003a031c031029a19b44158d07060e040467b807f0436063c1108cfb00be163435b8135072a17dc2cf8063083d19b60a68307020233dc1108cfb006204142c680ff1f5a03d4687866d17cf3424371833919f919b667b807b0a0a27fa03dc05f0b3e01ec67e45919056341a2c6c82b1a0e16262328d0a81ff0534183810119ee063c1108cfb00be01fc082810304362d7c5ae80ff0b1211942318d071a1205dc4fe4589820233dc0c7807f0436088467d805f060e03fc014802308c20fae5ab80da829b0534183ccf11a15053668883070cda1624018879f1a0e34041108cfb0ae6017c0808cf700fe086c0c790050d223ff42c68139027a053462583eb193516361108cfb0ae6040467b807f0436063c613458988e611bc5f343078ade34440808cf7031e088467d821b19fa32e43934221860e0414081802f16be2d7410882211a0e16242c8863684432d745af8105020600bc10885871a22088464d8d0b0607087c635421b84ce1634688802f1a1a086c2bf82108437343410d8cff04da0c0a2c6cca31a1904be0978f2313ad161e2c3858c9a1b33ec1388cfc99e706540c88cf519ee0404645cc8b202933c60738ce487d701c400483ea99db03946724ce78cd2341a181c3031a0533964f98c9a8cdb19b46874cbf8752131265cc47308de341c34c8d08994709bc651421b84363402657c6691a0932ae07389e0995303cc48d4ca3843e33fa110c2211a010fce67f8203846a3402007c33902d100360c9805d05f20034802829514920044101400d801a003c1f94c9f8bf603a4133828319f633f40958cf90fde3cac4e848ff820623fa5f3cd0913fa341a4fac13719e91c6e134824d13ea1c6c5f34c998bf60a6a647cd01042a33e2645c1491a01320e5ab846508c611a46838d091a2215f44fe4c7f829640521f2c1b704d603a4240847b1a1e3424041846500c2307c4eb87171ffa3de480281fd032a064417a8cf507ca33da63ecc1f19fe03a401e80730d2a3e5c6358d1108f6275c6844c7381e22d5c64d8c1f007a31b60738072983f101420183fd193634343498d0493a3093414d4307860e3402181c3031a011c9e0408c1e82571254095470f8ae611cc7fe8a4907d600545d7449581d209e42028782845b09ac38781bb19f904ae64d822d1a01000e001800f025508ce21f82331a06063c0c98cf719ea27440d08bea846711e405c80c516be2d743d0892113960db42fc859f0666125467e82330e4d17862f08d0098d733fc13780e9080a1e0c633ccfb18c7088c6804c6182723404625c14d02a2326c2038d0c988f2ebc68349f3847234024d6c9ad19ca101476e49ad87fa100467849ab85922dea163c5c9055e0b1a4cdc99b13560d6c4f9499b86ae0d4c4cd499d935a0d5c1a9899c972b28ec44b811d12852b5656a8c909623037c5ca49e780aa18e431d89e69473110451c85a30e4e1e8c20d4a39888228e2568c0e7081e1264832807091472c4424a487b80aa2b4240ec01307d11ffe3ff88a3022e21ea40dc81b103931161dc8b028a37146c4a780da9887041c0b9491186ae24423bec53d0ef930362e58c0c8f4b09040448085010e02446998d1b082605743d24c0d87961172600c74716ca009c319874f8a761d3a5f8c085082d253e0698089010e253a5f7c251049e35aa3b3c5c30ecd19464e78650908f) (ReplayFast.packedGroup 6 0x8e2df80228a3f309446b44ef808a0f04533809489230d0421c441f80d22432151c2a31e49106606681aa87e725141de894687db1ffc1f68115023a205a1f6c845022625aa1f5c0ed01650fa602a87d487cb21b451b43df819206c21d2c2410ba90df65b584f50c350db639a81f303f90d7615183f6860f19dc14a43038b72098c23d87fc85430cb4179429b8b86098a14ac655140506962f481a4850f173c1324285850a227c0898964850b045408b887684fb022423c80da84e319841c641439b8e365409f8ccc8283259c0a08d5d028a329a0a0c14302823282124c8331072133441e423d935a102c67542338dd61672116c54d0a8e1672110c07d04d2093c7b3421b8b7a1ddc1d285b2842b1a8434a86f50dce2ac4245829a840709c439341fd8b9a15b20f8c679174106fe35e812283270ec4208835e82ef170c2dc414d88560f9a09dc1f105e104d62e085cf004d049e32c86b280db173c45f406390360d5c1ad8820807f119c071844309e6058c36b8fad026a1a9c20c8009012900f62f785f508f616e200ac08f1b2d003621280078b821212001cc671a02000c135823519fd000e0018c8318ce27cc64d800d19f206dc00180dd019a001c01e86951f4607f417a80151766080c67f871b19f900560068cf9036e00f434a8fa303fa000c06e89f31936016c00a81770db900f60068cf913e6326c01e8003019e2d5c0af814919ce3412006c22f1a01001e0018007000603744f98c9b00b6018c67a8d03032605dc8028a490dba1a54067813b1a0a003467d82f918061c34093803f0ade01b40a48ef71a0d00360318cf51a06064c4f98c9b00b6000c06e81770dba1a5409d8d051a0208540068cf88277000c4f98c9b02be2d5a094c52d17d5003600180cf001900fe5ab8002801b31cc4ee8d06800f03cc67f4003800e341c001800d08fa33cc687400d800e341c1f98c6319f6000c0068cf50326340c0c68cf7010e01a40ca8d0f0f3a344468585fb19fa09ac676803f0d3a3f244e88d01045e33e2006cc6319f6003409d82f5007e1a547d186bb19f900fe68580071a0e27cc64d815f195d000e6858129000e341c1f98c6319f609ac4f98c9b19da06fc682803f081627840018083029906fe0038d07073e001c6838f250252001c68383f318c633ec67684771a12020c1fb856f0459057e01f840b18d904a665c8d11000e341c03ac57d16e1018e0068c8a802b0bd4006813d025227d2003cd0b19fa318c67d89f319360fcc135846519da1014277856f092a34441ef8007001a06ec00a8d03050e01d40df8cf51236021c0448cf71a120e5463f892100c6167c377871f0492057c20f41bf96be2d740ca8d0f0f4204be3028f3480eb318c67d808108ca27cc64d840507e609ac676805b1f7900566318cfb0376020423289f3193610141f9826b19da016c006812f0dba401434a8a4900ea07f409e82f9002904be4f98c9b080a0fcc6318cfb04d633b4006819319ea04bc0fe8fa30d2a2a5c03a412f832633d417a85e0800b04bc4eb80050e321a7c0a4416984960a6a0a4c40518d904ae0db803d18da0764362869c81ff04f409b40d788ca0ff43b440079a0e33ec0038cf901ae344424a8ce4800f09ac0308cf108c204ac688847b090234246878083072a307c7c9800d032a33d44f98c9b13ae1c5c38c8f790d3e01d4003813d132d035e14583e518fa326a031c26b19da00343488a4900ea049c09e899716b5008e2a3856c802b405467a400f873e3162006c1491a0e1624011802902d2343c00680ff1a22120406d8b5701fe34440bb81691a1e0c1c06b8cfb0292341c0078cf500ba086c011802913e625b460f8c9b19fe3ef400a87170e323de434f8127025201d200ac1491a0e035c67d8c1f0052008c07f8d1102d2343c4b68cff13e6326c50f856f001e33d410d805d001a0c1c0bb8fbd0326340c3d086030902036c0318cf70062275c1f48d09002a13fc119843481ff342c0a48d0701ae33ec183821b13e603fa006c0d719f60524683800f19ea086c18381bf1a2215cc0068d0304fe33fc64f8d0a837f035c67d800f19ea086c07a82871a0633f40c982f906b9035e0b48d0f01ae33f41428d110102086c13e8cff19da003c67a805d0506340c0c986b7026a3dec0318cf70292341c27684ff0df6342206bc1691a1e018c67b8109020e003c67a821b01ea008c014802f16be2d7418381bf1a22161c0bb84810422036c17a82950326340c06b851d02e206a41b641bf9a16089464d81490606341a0b4cc67060e05a40bbc08119f905a60078cf504360654680806319ee041c07a8b3f052a04f417a82f91a060dfc61a833080c7018c0df8d11004600a41408307145206fc688800f19ea063403f81491a0e017410d846108f61adc6848d0b0e320e5460f83e880c7003c67a8c6319f605a417c8d0305ea33fc031815b0062006c011802906e2241462f416999fe018c0a48d07004600a40b48cff19da05da0b4c46108ca0faa031cced037e34446318cfb001e33d40c681491a0e086c07a80d9050e340c67e82f90672018c0bb816908e213b428f8d0e837f0c1c0a48d0708e6318c67d8573001e33d40c6807f00ba086c3b686b71ef21c645d7801507dd05de0078cf500fe063407a821b052905260bb81490b0633ea0a4c00f19ea00c40a48195037e))) (q (q (ReplayFast.packedGroup 6 0x5963e781648ecb1f3c3b242a58f9e0a92482c7cf122923fe3e7896c83331f3c0cc410b8f9e042a3d8c7cf0f6107163e781c489b71f3c26d47618f9e1d82168c7cf05a123363e788cc91db1f3c48248e58f9e35e2470c7cf145123763e788dc8b171f3c2c547018f9e1c023cec7cf0f390aae3e782aa81b71f3c06d40358f9e00d246fc7cf1dcd23562e38ba0901b047408a880c91a307346a98286917f2a1c52c887d117e29e2462ca8714622d8447848bf891a3b72153cbdd07620a9a45dc63d1de5227e2e780ab04c51d4e3a985fe911b104c7bb449180ce193204ec7cf148205c445d842b0b7a12442db879d013a116a0c0c18102ed1e862e0842b029a16dc2a687a0910f22ec318814c9107120428e487d94c2035453d43418f9e0d0232dc7cf0cb521de2e1866489830f14260486d91fe4052434c391078121160f98264908317042ea483190fa0bba359c6790d65208e14a8026904321f4178481b8bb6143a40cc4ed0869205e17886350989204e2e686b2850f02ac14340b9817201c2405c9c91b91201e262863505dd200e2e48ba08c870d2c15d863305aa0e5c4c2461f894e1aba2eeca171352201c16985dd0b571f3c2d545dd865e145c50b86350fbe066c40184df0c86202c5848aa5122e29ec45b861f0bb9202e50b86350fbe0cbc28b819b1006137c457890714d62a6c4098ae08c870cbc28b8a170c6a1f7c0cd880309be3cec405864311be274c4da89bb11a2221c409c4891889202e7ac8802900f0cac79d8650900721f450b47ff8432360a3fec0d906e11cb622186e6883b10741fdc3fb1f1d1ae635c8d3f01d234d235cc0e101c639c20ffc1ff14791a6e77384c4895f12bc25680348d17175c76b44cd88d217ec24c43ab82ee11ec4c2438f945a247c5274299979e3312114c13f0531071e1a28c428377046415a40ff89a2133447640bb99262472049c6990b2501be5f7800280cb1454283405f9b2a01bc4a68093075637bc03282e11e760bcc1778b9105a602ec73888e1042634fc7288e2f008205fc0dd805f01fe0e3c2d540ff81f201fc345827b01fe048205dc2f303ca3cec17782d3012604dc09e82f31b2a01bc4a683ab1bde03e417081c71a7e3944020817f01c2093c396409381260bcc0f281c681270bcc6ca8dc7129a024c73882131ca238bc1148f8b01763a3a114c229028517c633d838c812734fc6ca806f129a0b84728809302fe37bc0b9810705dd024e12780e11b2a01046e380f701261a9435e8121027a2c2c0a141c780de02de029886880df0bcc11882ef05a60bcc0be8d9505c2333402d803b038e371c0a180f702421ae413d869b00de17c405b80df0f9e39c469f8213010a394471787ff0b55071e79d8b1705de0b4c79d80ff1e762e440328d951bde03e403f803b00b60bbc16982f3038e05f417081210d721ff406f80e51a7e39c40298213006a38bc72887ff871e2e7a3fecd9505c200ec0be8def01f22f1c09047f9810209a480240099d6a383c7568ea3001238c23f7c635095212ac2d582f08fab242442b8a6b09b22b823e6c45b18a6115a03cc07904750a8e15185928f572ad431889388f0725fc7eb90128eff006454f476d88f610d23b4c15d1df51b3e02b856b0dc907063b481c088db01fc279846d0d9d076e0ed81e700691da61a9835b11050a161428841023a204a381c7690e06202a3b4c113022a24da39ac15d0f551cae3958acb022a044c4b7472b9096200c08e881886a30d4439544d585861dfa1fac4d507e91c0e381888d022e1fe2381c11d0226208a13bca71170d09ce13b82731c3d05e608381788d3b165c58440698d32316431985bb09be268403446738c762392034c6991e4a11f40698069056a18d4570869d124e359448288d5142a275412a86728d3b1c0c5358a9b124e23121d1c1310745161e2c3869c8e67109c5c5472781c22a32340c4690d011c6e2358be2817b3e7405e471783463002387c32d0a2d1c3606f8a8485670acc522470780722ac237dc14714b91b862e489328bcb16f42f2447380fa29ca1cec46107390a4e23982928b23006c39943218b220c8236bc5c719dd16161cf8cbe83f71a6422d416981da16120a4c0ed1891010e1278a988013010c0048d40808706dc5d78fa30d2a010c0a48ccf03ae08dc7394009836e2ebc37487190ae6035c74d8a490df209e40e681fb0dae3a9c22880091ce608ec07485fb02d202c236bc1b7175e1ba438c85730df61b8403083951f2a333c36b8ba88df706dc5d786e90e3215cc03e80830f9a350475385971d5a035c74d86ed80aa0e8422883d68daf051c6cb8dc9008e03dc34140098ae62edc7d186950dda00240a486d68ddb15cc5db86e90e321bb436bc237199d0e0e1c186648da3189c634423d847a26b4203840307fe338a11ec23d0da210342048ce88da33b642078ce0847b08f476d46c597b23a82153c2a709ed1ade2e486b28d3b1a74013420f841e072a2a2c54512711a9e1068d608d3b173c3e4468d8c722f4a336c5cf0d6517de2e48ef88bd318ec4c9423d847a3b7a2f0c5cd055a321a1dac3b51636176c58e43b58bae176458c429980fa016c06f8bfc83af06dc02f8253008601f437083b5203e1a3c3418299021e075a2eac67b17411646402883109aa296a2c7c23b0b1b0a0c1084589837629522c3c5c10f91) (ReplayFast.packedGroup 6 0x120c49b817301b6099c02f86b905260084195849519a232b4502846c892b1254429432b865632ca149c293142f3bbc42b42938eba30f424a8cbb1992334c6658cb7140a0a4a24ac405092a04fc6e1458d920607742cc858c940b06440ca8ca48dfb1bf424b49cf82b2236449c84d900ae273a166c20d0599273e18e82ef07b618bc168865b0baa0f242e843db939e0f6a46cc80702b11e962ce82190599136617981590bba236427487d509b224dc2ee81ad019207ac482839f0f29136610c84d902b207ac2ee81ad0192241446c839f006207dc27487d5057217e41b982f5144605cc3ca87a491b305642ee81ad019207dc46c43138a3208f418944d99dde29ac77784d890771224247883a89b31364577415986520bcc11881589407022421484aa83e31cc42dd415983e218f40ac88ef8cf20a520acc32905e60564351c1ed0b3912566c88d87092a366a105c5c10aa616e20acc8ef065207c418e81590d4608ec105857f158a0dc61b88270928f170c66c415983e20c742cb81eb128e056449b49478a9a0f4c1ec83a107cd05660ac84e703e208f43dac6990a9a1ed2477c329128d1ed62be85ba8f671a6436246219dc62abc5678621161d1e567518c21199d0cae71584051c5d00f601e85b486272594759430584f23bf401e85531e3109e62da85b701120d020f8c1f106520bca0f8c32b16160ca43ca832b062607941908305043207c42e3860307d6050413c47a59e4e1474282896511dd07c6189832b06421a140f847958656139a3b1cabf1d110cae195880d02b30cac0d384e102b109e615c85f906e609e20accf3b02b11d563da87ad0f2a1d8c3aa87a50f6528060338b7493ff380469582511c3d27d63fe83f885f33a4c6e582f91c6525d65b883ae8d3b2b341db8aac86270c4c65a415992ea0562278c8c114562e6c582445f88be13c21e3c5cb078e276a335c3f101b50c4e777869c8563039413582970df21a4452482b0860b3cec4b842cd859a192c18982cd0c960c12315c03b0072000a2c7c58f0719136634e832909b1169633585a507fa18aa4d3cb6f05e5136626c880d84620bca26cc4d90cf6070c5d08939101a1b1434c89a708b217442cb8b71076a27cc669840b1d39269e04281f7098920362b3894d1e7617441ed865a8d8b1b144068bf31999196e1e2865a89b317744d38ae109b2215a4f9ceb11d4a168c72849ef83ee130a4e1c9c3199a100c66449c3880e30624d3c3290bba13a42ae856f0bba269c7518c21199e2ea41188225046e35047078e311ce626c60db81d715c5269e34c857d1d4e3ad42d18e52928f08ac179469d8d3a0c844a349958bae176c574494794d60ca4273855d0b2e251c55c48fd941a090447e49478f8e2b9234ec1a70d3920fe12089008d3b0cac41f8a6b128e2b0c3e3869c928f2bc42708067091e3ab248cc489155d20fe19584e100ce157213cceb5199e39cc7188d4104f2039441f8918901b2f541fe8cc68abb0ed440644b7896e184c2ae48cd8c520bba442cba3181a0f2c2e5895308be014c34d8b29015a033c4ff8f32867f269c44289951386057419f487397460f2c59481f50d351d66073807083e70f2c4de413b8eb207cc09d89b112a60f44168465b8cb60bba1eec3dd05e51ec65f487b100d9206e120881a901b17bc75a479189d6316a15bc80d056e21ca1b6c4190b1507f64a384c483c707b40f1413b8f220db40fe86330275196e31a865a9047196441144cd81d21332021c0df0085078e466875103c5210632a88408fbf12a43ef49098cba098a181c3030b6908560718214800b101400248fb88c628e236dc0390db50886070822091eb0214484403f832200fa474c5c316651d960418a048c0f170c30340ff81fe23d21b6c75906d9136e49f876489af136c17940ff91d203fc26b88fa8bbb0ca44cf85dc92e325c409b48cd8ea22332151c6270545278611a828693bb315416549d387760ee441947ef8fde1f7c4dd40a7814e01621eec3dd100d212626884dd109127460f582f2939318d43ef865a8b5716ac179465b9aca0b42255c32d120907de1948635095612a432d41e3902e13140fb81e2938b0cb44a647eb82d600d22e2c5c50c721faa4ddc2f303d62412458c8b10695264e4c9825e83c7078c46f49b582b60612150c1ed0541210e26e84d1108526a625589a8876707b41d949ad85aa22f24d4c1ef03be00d24cbc365062121162e6884493272244130485d86c2217218bc9bd14ee3192182c305062d25b646f863686cf0d9c06d4305859a0c1417743cd8986237c1e684c687d3115c1f4845a92c70b644b1466786c20c8c333496b891a2c0a1adc35b1a25259e3278a0114622e4c4dc496594c6143453249478ea21fba4a2c7510fde130a49cc3290a2d24de3278a6a92673bbc53547538bae1d4a48ac5eb0bda036a488c36b136a3a44488835b13dd024e049848490471adc31d882291270cbc356464f9506193a0d5c0cf03551f3e61f81b0888b11143e78443088234e23e7ce97088e34f2222cd3f1d4a111474c47419042131c44984c2854718c431a82a2856f20343a04165856e059234dc7cf0d3512be3e784ae8fdf1f3c3f741db8f9e076a1d1c7cf07450db63e7836c84fb1f3c13e41a58f9e0692486c7cf14491cc63e7873092131f3c5be48d38f9e234a28dc7cf0a35)) (q (ReplayFast.packedGroup 6 0x1252255c0b509b20bcc010867d0e1e0a841b584d1006e18f42ce84ab0efe19942e885eb0bda0662255c021095510e62a9843885030a0415e44d9804202d42748945011e2444406802106d6207c40144d185e602244dd83a10042125404489bb0742201c27044ab92ce08c436244958fc2259a0f8c99515ce176457640b5816a27140f8449187a6125219fc33f0fd910861dd899b0f2626721e3ccdf1d82102c76943518bae2b3a164c82903ff174c14940b58a2e02d20eec4e100ce14644938ed481ab266c1f2833f17ad02d60ee859b03ba02d4010836b03e2274431e80d50eea30b40ff85c70956195c01b8eef084215c44148f8f0265082e31e830683bb07c405a802113a207740ff8eef041607b41e3882905da12ac15f87f50f522dec3b8420b83e202d40ee81ff0592008424841ff83fe27445018773041612aa164c02103e207741a88eef10520b2477782f3039a21621a8c9d1140615341f341dd933e035601080d51336077477782c883bb00844b381f113a2035405a81ff05e6077426883510fd234dc3e244d189b213443f684f089b328344508abb0ed2271a268c4d115c9124677783b510523d542364351892212aa19fc82909a20f9206ac1f1016a07fc01080d512ce3bbc41587c315dd07fe26f883081ab07c42d5883113a200844b382f301aa0bbc31a82d30f2903560e684d90abe18540ff84d101aa158a0ffc021067e00840ff8a0b0e920d4455e815d114d16ae01081f1016a259c26f84c905e6073426cc7ed1056158a236ceef076a292c6a189e8859328844f28b15059211b2248c031086612bc5c340b585e607ac0f681dd039a008405a8967092220a431f85ab09b21e9439980291209136626c84f118f62b0c4e68abd06b6283a2d5c2f30c7e12440108829016a07b44b3836b07a616ac03383b79d7e0edc72e463f8d3a0bcc0f581f10c7e280c21c863305dd18fe2488021105202d434e82f303d607b40e6836b0fbe14d42a989050abe1fa2248c63f016a12423efc1ed07a616640108967087227f4118831c8d3b008417981ed12ce02d40f581dd06d63bbc41488390b961a741778829057e0b4c3ef842c8d3b0f4c7718ebd1cb60ede34e882b076e23f241cc0211dde20a417981ed12ce02d41b581f110720f4c2d586211d7a20ee4158ae4907307ac50185c107ce154c5dc8904876f0edc1dd8aa490570ee41dd8a908fbf1e9426c87c709e11ee63a68b148f2b2e1c0448433095516ae05a84e088db28845bd8916885b20e448041799dc611b205ac02106d60bcc177863505a620ac41483df0b561f7c21680b502f2249c28c8df71b3e353c0bf88ae885b1f7c3ca8b87085a1ee2415c9a1106112ee7a1899c8527095433841f183e20a4a20cc23105d90a4e1498021083212ea3fec64f14620d5c4dc429380420a4c415836b06423bbc3fe45a39d9a39742d18ed690732b345bd8a0e90570a4c273481f9dde20a239bc6550e6d193626e864c85270a4c41848039da233742028ec68527008426482f305de201c0e681ed05a60ec409b836b0ca620a414c82928ffb20a47484329865233723f0c23104791efe41589fd0b6d1eb62c881368f2b00c43ca440199ba100476347a58e66253c01a479588662e1a3bbc1951be51d8e0a0881e8bbb14642ee46e58a323bbc2ee465b8aa609e478c85f48ca310a41f3462d8aa616ea304c8c90a0917764938eb28bab0ef456745cb92462c74516874d13d916360448085088a1eb214cc2991b81117e32b865d0caa00dc496845e8aff10a410e44f1916e2bec510876913c9136627889ea80bf017c4f544d7880a370a246c48d09ae10342078e7e89af33042048cbc891b1d8c66143db89d6272417843299da2102c75f431d863a05660ac840108163b1218ecebd19aa101475c412b8fc22404269880880430ca4095802105e6066c585412b89b204aa166c7510cb504ae095832907b60c74010812b0652066c0d187d50b3a0b344e8865113de1b943ca893687b715ac17943b3928a0f4a095c48d076612341948bc307b6135c2a4812b0cc207b42b6412b8042131c0d180670d0a12342bf848d00420ca45e183db09ae007c01984c70346019c2ac858d03da165c4ed858f15fa087c6678ead1c1e394c6a08e3104a204aa2c6c0210652131c0d18a008aff172c5d044958c9e22fa246c021098e066c190831d0b3a0ca41668b75126d11b65438a59091a29e218ec0210336125418e86790b3615fc410846d098515fe010859b063a19e40cd832107a61a1446a431d863a1366010819b092b00840d184e8863b0c7433c83290042201c0cd81a3011e1a145d08609071a18f414a8803004e3cec2cc89f4863b08f418e893680430ca4010446d8c5a12a402b867307ad056666b83fd19b500860ac85dd004207c607889a6804318f401088ef03e10a4e2b1886083e307c4179422d8afe08ea0f8c8d913a2056401081f103da1e943288905073e07dc49b41f1845a19542ee84e9108219ec2ea81a905e60c744a687bf0efe29d40ee822b121a0e343fe81f083ef270c3ca40bd9076217c2458838815b1a645b8877680430084179405f918228ac3b48b048043056449c831d07b607dc26189cf12060ae40f5893909b206a405680bd02b2177418e83db0b1a17a43018971120a23641cf8a89074200c4290852d129a) (q (ReplayFast.packedGroup 6 0x27a206ac9e50f16291a053ceef149a26cc473874d13f5001e2ce80b50472001a02fc5d71559001e00380a700be07941788629135e02d40108eef105218cc3a8823504460974052841f03fe164a053c007035e017c05a832d004218f411a822f04461d444d782f10c5e029c4a289c90ff6132431481b30ba6194c0eb40a792ce0dac1e98eef10520b4c31a8751014e107c15040a78ea201546ab81a116f2036c144857d0541001e01080b5000e07944d7896706d6017c12581fd0ade0b8411a8223050e3bbc414883b19aa384c71b8e7713e206dc13589dc800f017c0d78021000e07f405a832d046a08bc111863d135e0bc43178eef1052259c1b58751063a15f414480d5014e0b441f8870081ab259c2e882fb0229001e02f81fd016a0cb40108235045e26bc06a84e7047a15f434c8007022b0dac08a882910760ca475e840f19a90456246836b067e0ca41e3884905ee04ac2fd8ee481ab193c0ee405f816a0cb4010822f0446017c06a811503822cbc3e741c1902e0bc431486330b2606ac3344115804202d411789af022a088c16481c083af20a414941c1836618a417841b38a9a1ed42c941159342017a06ac0b5065a139c02fc0b5044608bc11a8021065a208402f89af12ce035408a405f935e15bc1788635057e0b4c0d986231dde259c06a836b00be07040eb8699170d075e7778240836718cc4b380d506d615bc2e087730366099405482d103ae30542be81c083af107c14c41b38b8206cc2dc405f8762017c39983d900aa0c8471d8e7d1c2e26c46a641b392ce03541b581d7100a06ca0ebce3b1cfa385c13581b70596075c6a686ed065106ce09581b310ce2d8441641b389a627343c58a3a835f02d411c80b500420cb411a822f044609dc0d989af011e13ac342867d06d6259c0d7817d17423bbc4148e3b1cfa385c66e86db1a9a115419441b38cfa18f40d78587128a0a1c33e863d0e6e06cc1ed4277816a0cb4179808f09d60f4c24886530c4220ec76e4133826609da179c0b5065a0bcc05a8021065a06ba179c4e912890bbe4fe84390f7d0bb61ef89c8859b0f94210899a82b315540ac41c1859a070420042cd9d7233542038ebe83673bbc06880d30365017e02f87c309e10a8627382998642200a120c05f09e21f1c21641c1881a0ffc66b411587a609044b340d583820f9408a80d484830dac12084e706423afa120c83b0482210c3f6424193a60ee426e87490ca627020f5ca210482245a0acc4d104f1045608a806282671fcc52b8316816b2534099863d02b202d4616862f05dd02d609980b50c7a056418382f303da07940ce87ad03d600841b58eef10520a84403874105de256c34982bf02b60a64413886506862022150c3d312ce139c19083b682b3056435182f282b325340ac41dd8ffa23120acc2ef016a04cc0ce8159075106ce2f981dc82b30b4c010836b026e05640d9839f0b0615f4403832109ce202c316836b1dde20a44f5868b13d905661698137005a165c319862900420dac09980b50a2e0bcc11882190ffe0a847778159059a1fbc19084e710161d8a166c0210c7a17444fc85310765056601080b51dde20a428b82d3026e007c016896706d63d3c4ad87ef02b20a64190884b17ba216a150c02d0bd617b438041e381b20dba099c94d016a04cc1d441dd86d61fd43b887a90fee20a453e413383ba04cc010836b0b32166c4b382a1058e0b3477781e307620e7c226880d075e232c3c9891d16321d344f441e383ba0d7c2e382c7004204cc1668eef0542166c4b3859906d6201c22681e307ba0eec22b83a71d720c741768573044a38da1eecacd0bb62b220f1cec11cbe0eec0f1435f83ba0b1c0108133059a3bbc150859b12ce16641b5835f073e0f4c1798231075e0f7458985db16290ebe7648ed3080a337a1afceef100e1134415879305db1f0c58c42cd803e00c42de82788543008440f41e3959a20fc50741dd816a0a840998c1503c60a842cb80b5004204cc60a8eef06d6259c41481dd03660e7c1af880700ce138422685a31d7e0eec56641dd804202d409982a1182a3bbc41489670cfa0dac31e81dd059a0e8401b8ef30b96019c27085a31da2123c58641dd8a9e007c0168033100e0bb41d784af03b90bb621381dc85430a841cf8807073e00841b5806709c2259c77788290c423b42150c2ed026602d422981e380423bbc1b588290b3a0ed40f182a109d6023c76b44538a9e114c10c82f285db04cc176862c88a723342c942ed816a0e8420c81330b3a0e842a988070b2e0bb43ff82f285db18a417684e1092904ce05a813307531d444dd413382660e7c40383a9036600841b58eef105213640ee441983da008a0d9c089074e26ea099c02106d612ac09980370366171c20c444d944227943dc89168503154c32841b380420dac0998037016a12ac0be863d0cfa22ec39b8ba11dde2cbc414828108a611542e581b3027a0bbc179863505a6355c281850b12ce08c4226848f1cb639ec6a58cdb049e2d2a0d9c0210365114e05a82ef0c6a18cc3a883af137504ce25581330c7a0bbc317812e883318145d04133816a02244dd8eef084e00c420c802106d620a433e8133174110662298d56826718bc20c813289b3220c28144d18bde0d042d780d10cb512ae01084d109560dac01b863d025d125601083b38766) (ReplayFast.packedGroup 6 0xb641e288e51512071472a8e511c9a32dc72780051b7107161018a8f1c4506be63f8a71038902de19181a306c202dc0fc8a8b003640540b986d1098a139c1908b8301c90696119836504020c8c0d4838101b606942ce81af1752090c028801b085a405477786d1098a139c19081fe835f080411983650352036c1918381034a167411d81af04420b8c2408d5084430e04191823b06ca06a42ce81a3016e26641fa879906521b142638321127a23aa0d7c59d0cf6139c57c86730bee0ca40d786d1098906be2c88c7e834b08942ce82b304660d841b282010cf60e040d481a3044216740d280db13320fd413e85151dde3e1c1f881ae844308cc1b0830d06120e0410081a9034619ec19184e70a5a2be41ae859d0bf230b414a85f707d604cc35c8f87044108ce191831704660a4e15c859c8467080433d89f684430c8c1b982090432036c777846104660a4c1108e091a6a0a5e128890685270c3c213422195120dac11042338e46241a110ca6f04423492100c32309d21f54149817d04660c642ce856f0c96083416b80e5864638c41b982f5070239cc135820114921be40728ba916160f82072ce311ce609ac667823b01ca0a5c12587e512790c661b2817d06460dcc15c819f1ce6036c2678ccf17522c2c6a08e0f063209a472944cf88c239cc2fc836106e6394c072805b02fa0bd4040870504d229b471886f70dea205480f86dd1b92010c0c68d41031237c2119c323098208ca149cac10faa13a419184cf09d21f5479383f9052627646cb84d19dde1caa267c3231ca60c8c1068e3106e60bd435d8a490df20e6c0d680ed1ce61c9c6a044c186460c5a178cb7305e10ade15b8a5a83fb314426241af916e288457d81fd035e05746f344bb89c219f440944af8c622cf446f44ab87962622254c3cb12a112864fe872108ad12560f283cb004607bc0e24491839a008a246c0b5132e00f2153c49d054d11b61e58ba30ad207bc34d42f785ee1eac4d48ab488ab159461544538bae047c2ff87c10516173c1ee430581860c12226c901023a21c221cc1d30eb5064e3e181930b4d10b636b845880df000c03782531afd0c5604280190056021c551877103f235a46b1806f06720e046b64271862a0c4413885b8885321c40898808884f21b42ab901484e3087c13841a58b7a036c0d28dab0b6d108624f84c4883f067c06d44198c6218d430e440d8776255a200cd6502150ffe1e984e10382019c0bc8edc87eb171c06d86d70f990ece25483b282f305e45878919150d0fc61fa83f107ea28641ff88f7077223c21fac3f50f2624721ffc1d30ab625843de895487eb2f6c3c9898a87e32a041dc8aa887cb0b544ac43df922a2d1a18ec65506390f76042826087b7195443b43c7846e08c414343c58cd6076a18bc20d0c960c5a1dbc5c30ece245404942b384320aca1d9c3c5182a10a44ba43af974e25da1d4c36501b50b5e01782d7040e24a21d3c7b308ad0e3e7a28706871b105c115829a85e3363c6c38d811b2a364c6cd83690bf60bc21b5c36b0eee36ba1b5c18d0322372a1b4c0e901ca33321afc4a10ec109261fa82488687252409b82dd069903be0f180ee863f0afc0e6831e813b10ac0bb81810c62027219fc34707562cac3b0432d937e17b408d4329803a28ca18fc3471b8a1cf218ec54d11a50c6e1a78744814f16f405343178d4e1dac80a42fb87ee1b12107c551041d0bde25484c085e71d440cc421580720852002c19500090bc61c988fa813b02743d0888685df05f4381428582fa0a12077c0ef11e90bb6474820b0036007c4de82ed0c66186a176c177075610d2099c4a7026626f2169c5c3130a245401e42d18cf2208a155c2ab0ec20e32166c6c50b190b2e16a831b06990b262e989b685430c9415042c78036355a107c2d7041d0a8611d8299828e3582149c5191d663a8c7568ccf080a2592144c3691ac109de2df86550c723be2132c1a9034909065c183e0841723a402a829a83ff070474d40938a9a024a0fecaa515f6104c58a41f38d5e0d2a0f6caa11522133c41e41eb8c6216ca0f2c1f311090776064824283af174c33a41c1907621f205ac2090079001e0038f3b016906ce2ea8aae835f07ac58a412b8c62154c1eb84c4822b24045488091114d03560378d6881770a2448d40a7834a16d203cc07901b5018e2ec8836800f0c7c003859b0042029c0d78007016a20a419680630b32259c26e84ba814f0ddc00382c70176001c1058021035e029a05dc0bb004206bc777882906ed02ee01081af01763bbc0038a4d01aa0b1c47340d5905226cc4d589fa817700840d7881f0176008442740bb817602d419687ed0992251404740bb804206bc00380bb12ce16647778829025603546178114817702d419687d50176001c2de82ef036600840d780b512ce0dac19682cd09d608e440141b3804202d411782ed05e106be05a822f135d04ae1bb8a3481771664003c007004202ec777812b149e27b41da8d42825700840d780bb1dde20a409541af859e2bfc05d80210257001c649846c800f165c00340bb804204ac05d813b9dde0e3a05dc021016a04ac7778829000e165c20c8235036602ec09d81ae817706cc41485470b7e02ec42289df0b7102ee5b080ba835f2d840d741b39052324c52541af8a3e2472095c00703da26ba08aca4b0f16))))) (q (q (q (ReplayFast.packedGroup 6 0x38b421f87da80f735ec06680cf0b1634ac0788cb300f60814348870d027e05146da80c51c610176061807b0c6a13b4282822d00f601740be8e1f0102071c7138273018638cc0cb82191c5e030c7198467040a00e4655405d9c5e030c719807b01da34ac02e85231c6203146da80f31c4603c46598205048a06d437940c5820631fa02ec0f101da34ac0618e33042a031402e821f1c56080471642159c5e08140618e3308ce03b469580f11966144c119872e818701ec31986291812302c0788cb3018604f44368db5036b04fc6bd40c3842a38a406480cf019a2384711858b1a5603c465982051c5e06d421f84431c5a0e840618ddf048a1bcc0bf8d7a842b0334067858b1a5603c465980c911c2388c1228e2f088e0a1a03dc07b045906d6102821480f701ec06480cf019a238471180f1196608140da8215848a2c4203dc0c9019e01ec06688e11c4603c4659807d00b6142c1028e2f01ba10fc22184471c5a38a41d08a570186167c6ef82151c6a11a413785fb036a1c3434a86d90dba178c0c78f38836b03c465981b51c6205146bd4215887e01ec71784431c5a111c71483a10186377c52b859f0192033c06688e11c4603c465985b11c3e09a41278299048e2ecc10a42999812302c19983391c4e272c7a341b580f6033c21e407b819e3024605807b1c5601d41fc82a31e3901ee06680cf1c66162c695807b1c5a06d406680cf0b1634ac0798e23048a0334067858b1a5603c46598287840a0e3c373407b9c5e03cc71180cd019e162c69580f119660814122872d00f61a92122c24f1c3d08060788cb3007238bc23382050aee06d60798e2301e232cc03e80611c5e119c10280dd019e10fc2238e291c3e0e8413484370b3e06d43778aa7203a1a447d286d30e1a06446da813d14be377a0dac24f04d201841228b25036a38044868233040206440ca8ddf020236d2119c6910e0d08b60768d2a80bb38bc7198467040a0374067807d046636d402e81950dba1c942498447045908ce7178e3308ce081406e80cf019a03240788ca91966388c01c80730aee1a7c22386cd1c5213340078e34843f32cc01c8e2f08ce2b5c102c205019e087c116c6691c51087e717840b043303c4659420581e20caa0a7cddf029e36d20c9c539032501b613e806c82bb05bc321410d86a60862004c607021a0f1c004410d83d22782004c009033a166c09e815d015605f4125810d0956070c25d8067116504362b58be8801300240198031003e1ec2004c1e90156173422d8205177208b423b847b17d20f2c31c8287121204342988321046a087c004422d8b9a18e42b889f90a5e05b414a8262840b166c0ae87d7015618e433e85871de6121c22f409d89ea02720e4cbe1039a0dd41458a448263143468b82c90cdd04ae32b80588237325c2d440d5833a2ea2061c4ff145d02d610281c9023501be03780d4815b020448540799dde27b2016c4ed0a3100a65b480070caa01644ae80288057059403c4029864600642cd8597015a16fc2a38a23091a02d401e813106ca0874061819b0542229414c8173121a1824119401589d6005200cc0070caa069c02c81a70052001c5118019005a068c5b48f8b17e200ac3ba874f07ae3bbc31884c50f521d0c18a402b944600a40d18b690032001c0d38f8b00560d9419181f90596170411680890b7600645b4802d03ba0f5c095874305e108b606983230bea077411642cb81a6022442342719dde2962014c1a70646001c32a80590052022480a827085671134467409d8a8e260431c809d130a05dc2bf84db11da0d541a5833f065a1abc18e420b8b9a151c27a80230606053410542b186f20b2a154c64705f9077600c81dc852f0c04198429583ea078401a42858c5601c2120c061010611ac802423398fe131c033831284430d2c31981768433175c225867509e62fda101c1d30405082633d8c128407001c49a420181c21fe20ffc46308821bfa0f7c34505bd077e7da8f9708e2207461b41058282405400d8031020a130c1ec41c58b0a0fda0d7ccad1bde10146f541a59a7632742028d3e80b33bbc1918005035e0164273832103461cac6cb40598646001431c8059026606bc0d281a903f906be19184e90faa165c2cd81af0bba15742a3814c834b0c8c0028059038a17840d18495034a077c0f7856b0d35069619185970b36068c1f5823b055206940ff4059844a01620ffc5ef076a395c70882971a89071619184e90faa0bdc2cd81af82f23ab202cc00500b20c84329832109ce083410483230b3615740d2c5470b7e00f20aec2ad03d20a1a02cc15d034600142f08207043e0694184830d0c7208645d183eb00b215941e8896c80b3016434d41a5864617c40aec32309d21f544ec86e48267189c20c40e59dde249a05bceef10e100160d2820d04660d84100832306e6068c0d48381000a2ea4585824318a2006c80a81730da213142738321048100161198365040206a406d83810646069432582d7041a15bc1b9823b016e092c00280e50da2130c0a08321199e39cc1588e3081cb0d8433d832314be40540828a3f09860c846f88d9701ca0bbc0ae8284800b0c8c1198381034a192c16b820d040206a42b7823b016e0edc0f3824b06ca036c23081a306c219ec1b982f509ce14b457c866d11be096c35c81331f0e11cc0d7893106d6) (ReplayFast.packedGroup 6 0x15e0c68d7b01ee38ac0088e2d00ae1b0c7e98f9f0482058c13384f31c66162c2408e3504ea387a02bc18d1af600fc096404f82fa1072026c7a3005a1f9a008ce2f00d600fc0088e29009a32cc4be869101ce016c02b804f1b6a01ec6ef807f0102064471984790879020623280890072401413380db08f638d40568e1e809f119402b804f007e0044714804d196625f434a8fb50d22039c02d8039186e38cc2968beb04fa377c133807f031a4012027cd7b01ea03dc06e404d809e34ac02b8039009a3c12027cd7b009e015c03d8db5025238cc6bd80f7002238a401f8e2f00d60ff42328c370d961c64412401180ae35ec01f80111a561a647158e2f0026038c0bf8ddf0d2632cc19582850d2a01ec6da81df025238ca03dc10118fd0046717803908a22dfc02a80af07420f543768559096235ec03d8cb3007605f434c8e2b0496022401f840501ce01c434b8f4b0d1e048c07a8011052a0764700407b8d26015e718807b1c5d013e6ef817f0025011601c81470089010e53f8070802702f471180811966004c0278d7b008603e46ef80f71b6a00fc02b82450de5015e6598057010e38bc6048c0b0656103c1cf86cf1c620fdc52f8b17097e0e8a05ec22b009f013c040cd7b008603dc6da80130072051c628404f809e32cc01f8b4a809f022c4ff40439c5e010c718804f00f724cc201806b8d3238aa027c0431c62004c71780e31af6010401f8e2d0886025435286ab0d7a1b34091804f196601ac20184cb1c563c3411b800f1c4617ec71a406b802600fc6bd80411c5e38c47168443009e32cc02884b1011614fc715839f0e71013e20780de808738bc0718d7b008200fc0218cb3009e38b45a78b52809f010c34c808080871a4c009c0431c5e35ec020808b007e38a419d83e319661a9435e801307fa10247158e3100d61a6409184590962017c0aa80bc802738bc71483e30d4a1af401f833b196635ec020804f1c62004c258806b024201ec715805f02aa138a03dc3e30d4a1c247fe86a1088e01f4030839101ae0f0c33f81d1143101ae6bd80f701f2053a009c3e30d4a1af4071804100f6004c091404f87c61a9435e80e3096a11d4009807a808738bc0718d7b008200fc0218e31009e38a420484b507c601ec3528013037d013e0218e310bf238bc0718d7b0082013c1cf806b1c5a110c23180950d561b3424b85990a461e7c719406b809e16644fe404f808638bc0a98e2a8087010c717808b009e38ac34c8e2d08861a4c34c803f08b2055441a404f8bf238bc6bd804108ca01ac714844707fa013a035c693008717e471780e31af6010401f8cb3067638a4035870d01be1a5434f843f08861b3471680890d3238ac23284990a42052c7198beb152a377c27680428297038c2328499007e077c6da8c7f0202052a035ce2f007e32cc19d8e290bf2038c6048c0b06561a641cf8e2d073a2d4c22186ab0d9a125c29087210b0215ec034c39f09c213a425f80690c6d010e6bd817f01f21a5434b806b203e058c6bd817f0322063c7198e2708f22374021414b888638b404484471c520e8421f80e31af6377c0bf80f9008200fc01c8c0b0a4212240998cb30de601c412586950d2e01ac7a58c290242071c0a58e310966148c71984f704fa11240b1816704ce167c0c782c317c215d419e41c7807240540d6801b12b504ce0a380c50df5017e099839f00be01441ec85970e41017e7178133073e1a6471681b51966039c6bd803b0a4200fc02f8f0d0e261ca202fc1331c5e0e7c34c8e2d036a051462c8e350e423c9406c80390bf217ec71181c703fe0f4c10e8eef00bd07fe0fd85cf192a0af20e3c39f00aa301a0dac43f08860f5402a8d2a828b38bc6598e31081e24ca099c1451c521484717813319660554273419792fa41940ff41459c5238bc2908197036a06747148e2f1c6210246bd84b50d3238b4220814514a106d67148e2f1c6210246bd84b5007e20ba0cbc1331965054e0a98e308087387c0218e2281bf1c3406f82fe826700fc4be869f0d9a07fc0994153880624ca0a2c3fb08b104ce34c8e2c820723cc42640c5800e016409c40c3928213aa022c153048500fe717803f027a2ea4040803f027a2ea465980451c5201762058932808b04f46048c0b1af604fc0a28db51c62031409c81331e3a1c8201fc0451c5200fc02e409784fe0e041b7405d9b6a04f401c8c51036a32ca01fc0451c5200fc02e8081865624ca02ec13d0072314201fcd7b1a5604f452f8ddf02fe405407a80451c52085c34c8e33007e38b2027c0e311460252022cd2b01c604f401c8447008a0ff42058e2b196608c412182371c02007c711825312fe31643548e351f9209bc64c40459a56111c02283b1009e025c02e8081011238b422c83930782001c3bd81171af502066598447008a04f4040815f0aee1a5c290901f07c605f41cd405d809e32cc69586c700b9025e0278cb31c4634ac11984470d4a0914373404f9a56025c00f804f0186380206ecc7f1b69030e223804501c604f411b8e2312fe1a9435587090d9a1a0471a8c591c5611943608869092638c4258852109c5025e09e80390485020623484671c6a23fc719407b888e13ba02ec69f0e0d00e606780cd0b1603cc6958e23048a01ec35280cd019e162c69580f1196600e402e8e2f01ba0d2439680971c52)) (q (ReplayFast.packedGroup 6 0xbd402781a30dd6019403384eb028239cc667830b00021c14729406583460142027c00b0b3601940278051827a13a4037404f80ca04f42cc800b003a01440e18059038a17dc04380850e961dd43aa804f00ef3bbc457406f820a131a032c13d00ca0c8409e84e71b2d01962cc813d0e560fb415b86410c99014631d8b8d0036068c268401d827a014400e863b09a22e3200ec0510b3624dc580813d0016070c2cc82b90cf20dcc2fc806f035201dc0a080650a5a0da42fb8143179a119c04081c50d8a314c0d2807d003a099c14f8fc90da6135c653401d85720fd400e832915b902062688b7318460f4c77b847f01f101de0e180c480df2c0409e800b038601bc062814080df04f427440659b0e36f409f8cba80a304f400581c30b32166c15c8679034604e40a084eb018619cc073801d0652163a009c013003718ec00d40138b3624dc37581c30b320ae433c89cb0b8e1724009858f0066007417d401380260ca417d401b80ce1e42005c13d175203c4628886f046204f45d486e101e2090c00f8c510036166c0058937044a0ae421b80511dde019403788cf11ee245c21483b91b1d01be391806f022623e2032c8c110e22ef4447405197521b8415c837302fa068c06184c70101006e09e800b04622ea411282b906e6033c628801b02fa068c06184c7011e0f8200dc0cf0486006c06c8ba9057210b433c8ac102e601446d58065088a02c2028c2b906e1002e5d482b9051e014403b842d001611ec0ee812b1752014422282c70161002e37581dd0572002c02c407785720a3c03b81dd044a03f41d480bb062103f62cc828f00360894490828881633bbc05840f98b8e182a07bc08901a2034c42340df8066170c2aa80de81eb23b41a540e78cf21ada06fc5b50eda16e2058c0df11350206058844501020f82071cb8d171e1992070ceef120d037e41e8961153a1cd450440938c96024a06ec0070129017e02f81890355035e003833081ab0dd45f0828b1b65031e2868674807f2da401f40bd820e07ba05cc55507c902b616c80fc814f03440534099981a21ca04aceef131d00362f5800c810718d40f94081849207b203fc54d02b101ee5b287eb069501c619186ac807f00fc105406b86a6293a034c809119e045c4804061971a04ba02fc18906d9016e20885a6809b013446b4057919e24041598c6e80ab15242b6404f834a06bc0bf8c22809b080c4f240498bae064a023c915137d0116395800280871404357404183d2082a01fc54702ee07840fa8b6b086600d201cc3630575004e019801f03f1004629383ae800338bc0088e2d000238a40098cb3007e25f40cb86950d2e148436a804d0fce14347194001807238bc0008013196630246058721126616042bd840f00d238c201cc001001e0e7c0098011007e00e4390805f1e4a051400684df0eba214a01cc041002632cc71780111c5a00040078e3508de35ec01d8521007e010c2fc8ad11c6200e423e839f088606d469584df056a015410d8102808738bc0008013007e017c49981450082137c24588548083004c000803f00be20d426f8144807319a400040138002004c0088e2d1c5e003c11882371c6a380471180e90bf6031c70f40139af638a402480111c5a0e4c7178441002638c425a840907821c2c13d803f007220bc528814708b236d407b804f08e900e62638013802235ec01f803902aa1a4c5d48d2b088a11640038013101e05f40bf811d1bbe20cc30f81fc800338ac0088e2d1af600fc717800113ae1c6434f8041196600ec3ac4041808205f40098d2b000203540214001800201141954043808205f40098d2b010a38bc0008c0b008e039c0214047802238b471589d70e321a7c020817d002634ac04280011af600fc605890f008704cc6594041800238ac0088e2d1af600fc71780411e1232cc195803b01ce010a020c0010a42011471780111c5a38ac2358cb3065600447168d7b007e00ec073819700e238a434f86cd092610fc22181691a55000602b80011af636d407b80111c5a38ac1ca846b00c2020c02d89d7008e1b0c3d1901f0e36106c276807b1c6613cc6ef806b02fa0624695804101321a0c11f8e1e80d705d400d8f0700d501ee71580111c5a0e542358db50002016c1f780470d861e8c20d853d0b3e1c6c27686c9066a407c7cf856f13ae01fc70f808100f6025471380ad1bbe05d47c38031803600c426d40ad86e6174c35f86490af102562408920810305f404a8ddf0102068c14e409582fa35ec043818911fe34ac711804101c20252040ce1f1af603dc01f87f111b60ccc7a38e2680ff38ac0088e2d072a11ac6da800100b60fbc02386c30f46106c2ed8e3480f700e40d8852d00d738bc2018e30808f00447168e2b1b6a00041ca846b00ae35ec07b8061010600fc61b873b15b638cc6ef8e2704623804023806b08361c7c34381b91c3d01ae01c80870f3a00443ae405b9af603dc0088e2d072a11ac01f80390e221c543d18f21083630dc39d8adb1c66377c71380870f3a1d7202bcdb51c5600447168d7b007e32cc01d832b00ae275a000cdb5000238ba02bc7150e323c8434f80b90259000621f8d7b01ee00447168e2b072a0184041803f0072110c2208d2b1c5201540b48b7f029205f46ef818d00ae039c0748cb31c461a4c12b8e311c3e380400081b90a21) (q (ReplayFast.packedGroup 6 0x27520ffceef142907f6777897883f73bbc4fd41f99dde290a0fbceef152107d677789c083e73bbc47b41ef9dde25820f6ceef153507a67778a3483c33bbc4a141df9dde24ea0eeceef12690766777896e83a33bbc4d941c99dde27320e3ceef12010716777892283873bbc47341c19dde278a0dfceef141106e677788e2836f3bbc51641b59dde268a0d7ceef141d06ae77787a883533bbc3d341a59dde235a0cbceef112d0656777888e83273bbc46741919dde21fa0c7ceef111106363ec8f3683133bbc088878715c9021677780848233046404a416d82da10ea095c4a70875049632a812b075605dc495812502ed03662a680d9019a0f7a0afc5d708261e5c778415789ca057a09cc6550272055a0bfc9bd0875039e01b80e682f7117434d4175884a179c24141738a0610ea0b4cc65087500de01b865d02cf0ab412f40378462070c32b865503d20dfc01b8f2f1266059c37685a482cf0ab47ce41638b8e19e409641618a1a183c3a240c397960b5432c80c31295057e11e893282bb222c062415997c2073444f412f9dde28f2007c00f025d055e007831c82ab003c1ed4153801e23ba0a8c00f07d1053e0078736829b003c5a1414b801e161a0a3c00f070505160078306824b003c0924143801e36b20a0c00f0d6904fe0078ef8827b003c3e44139801e2cd209bc00f04b504ce007817a825b003c332412b801e18da089c979022622ba094c2d5007d048e5e2824d1ab104662eb8976820f0d4c0e441038f3624ca07ec20d0c960b5415840f1877224ca074c6110ce102ce2e985d9016501ee1dd893280eb16fc23640738aaa00bc06a814d02e9014661585490a960f4403d404980920442007c05118ae24cc00784030812313c0398c4c801f003c11c897b001e08e40aa8c5a80a308e4007c00f00a224cc03a8407081e320203ac0e900a3040c028800f801e03f432f866300ea182a028c0f1190a18ec270852d00a103c64998051080a3244296863b126610142708c9081d31edc591405180a2003c07e865f0cc6182c31d893300ea041c07880e915a9041e02881038c762d4459d80e982ae139a028c65f099214cc569403b9dde293a007c9330076040c31c800f169a2cc40288b4101d22cb42ce81b70ade2b8c4d886e9163e1c6443d89e7168a2d24232839507dd03a60078ade80a3003c56f800f169a0ff45a286390b3a15f45ac84690ade10245a8803b01d2040c59880fd0c7608ec596810700a22c9c0ca8b550a5a3c4a007c03b020603f431c8851001e305c08c8af7192216742b78c57045e041c5fa8bbb15e63e8c34a9035027e2e6208cc00f023232042038c91024608bc62b41238c7216742b78103182e03f4428803b0c762fd45798fa30d2a40d409e84e6823318e431d83d30206305c01d8663073e21ec68e8bb116ee2fd42b789b0801f00ec08186390c76102c2028119181e30441e9887b0d9e003c21f8b6717be307413785fb0f050466202840b023208bc626863b0d9e313a08cc03b04d6103c205810301fa18e411d859d023204a45f68bf910f6003c10b810716c62ffc5fd8ba5170211a40ca8228823315bc202840f081603f4428863b15e63e8c34a9035027a04642738c76823304f431d807309ce3212039c63b0c720f4c33181188077040c07e86390c76310459b8c0510a200ec34a8fa31266102c2028c3918761b3c007859d17ca2bd4534403b81fa048c039803b1711048e07e815f187218e431d8663080a0f4c61d811990f607ea081c1030232160c111812282532c1c5fa412381e224ca090ceef122504661118b3a820f18ec0a884e6820b0d4456641038c72167207ec0fd0206198c34c810503f621ec22b41058c7218ec1e98235189a24cc11a840b18ad040e11a8c4f046a24cc2028c5681c73bbc07140fd846a08dc59d40f9945a175c51540f198ae10146274059800e0162071c19d10ad037e3af874481b302241f340d585b60d2a067ca2103a624ea062ceef15d501561e48054818712bc0f0820e80a301445e0401780a2005a05dcaf11866241a059cac515d502c61f983b9081900160038004814b230c2eb88c080cb0e94032409f90221582042ca190b322baa041c611057e020657f8a1080ff0584499407d86a60352037cbb5063e3222032c59715d501864b0887f0122233a028ceef0fa100fe01f837c809f01fc0bb401d813e0294055815d02d61cf402380df00fe0c1200dc659041100561d580138b860d7a005c74701ed000e00186ed121a0a6a001c5c30e7e0602000c13d000613a409e80010006166c42e86590cf2002c0d68f27158200540768673002629c409b814080272e1450387bb086a07dc22282708017006c2cd867905a2161c1e9808f1d363bbc0e04003827a000432c885d001606a40d1859b0a420ae433c83730bf2166400985c70b92180c05980030b3619e409e81c5027200740a0852d0232120c155877f0599007662881fd137a020a001c6b909a20f4c6c38d951b36000c6c7898308d2111c37e40138bd2182c26880608017068c33c85bd0bd213440714001857200040058019160216f433c82650c15002e09e800b0002004c01480150caa04f402c81dd00a1004e09e800b002a004c0788c51128100562688014801719e400086550b7a068c09e801b0cc9000615c83730bf204f42cd800b003a) (ReplayFast.packedGroup 6 0xc013841f0026066401c80d5009200d428e816c8093127c7f387bb02ad00e613d8285053100960e186df03c1007603c8095043e105200ac1210dbe25ca009c75102de04ac14c80d508420a14085400380060d3c00981a300130ddc0974003943a004c0d180390cb2053400a816f0006080c00e8cb50bae0024115849b077e04bc25184a50c2e080406b8357129a324c28782a903fa16240ea8414803b004c0d18659029a005450e8779003a080438e81fc8007004c0d18039002a05ac0758659029a00241158347004a18d415f82d504aa177c65a801d0006032c34d4039868e00540b7801303460b5401c849d146e1e2c0e4403980120b3c0fe801505aa0afc0b7815b045600e465a853905ca3bc40e6889f018207d201cc013059e07f415f8015034619640a68db1003b170c075801d0535005600a82ba8043080c09781cf0401005632c80130d6200541df81a3000e062c2618ba90a6204f409b8259069622e414b87d2802b0054055818a802b0d3c00981a3002a09240098009034608ac1de8246802b220400981a3034203ac004822b0696078c3198731130a0912009c0150026173c0a584b90cfa0e2c1ee804c8027021400a816f0026227412a8021069e00e43d780308073008400a816f0026067c00480890ec211e40b482248043004c00a816f069a18d401c4013802a05bc009834d0c6a0a64435829e8027004c00a8cb502de0d2c31a86290c660b5414c84111b3a22641cb89690506164c0624013802a05bc1108155057602241438085002619f200ac085040617e400a814b00da19f200ac0090456005465a85d70042223443a4021812232d200ac5f90092170c1a580f7057602cc31982d5069e0054063802080932b640428071019e052c33e808500e2033c05585cf0cb20124012814704c10126004822b02b602140388cb5019e021c06d804901d314345b68ab681b7066c13740cf996a080c048c37b03d901c60ad807102b60d3c0b040718302104427d40398072067c14c827d053d01b60a5838b0f1901360b78039033e01b406d828f006100262cb804d0b3613d465a8009018a07c43be81ec80bb32d406281f1073101362cd85e10cb20134346852f0cf901360b7803102da0a7c0448631075a173407a8295093e15b2018c16f0539008611d81f88037069c00cc0210062068c026801900c201c40108a2300b9006600381fd0062006411b801a803300640188a1700420c8c000809103e217bc6cd40919446001c01082eb051a06e42cb80ce8037008400d40198cf6053c00381fd003200c40d1804d004201c63448187034a02440fa404d800e0644010804d032a288c11a404d80420a32018c67b006200640388361069e001c0fe803700420a3417380f901d100c6018800703fa00dc010868905ce0bac10a8079057e18440e68081047d006e17582e7009a006c0da4061800e07f202ec28d037206fc3e581948063001c01082ad006201740d1819100c2061a02ec2ad00ba00843448021051a0bac2cb822b009a306c33381b880630e04003802103560e1c0188b8f00b100c600382b90356046415681a3133201740b2800d004200c414781730256139a08cc05d000e0ae40d58165001a0ab4010827f0982068c018c119057600c45494119823208560da82e68357008410a893f051a06aa11bc0210d1108d6344818e80bb0a4c15c82b300ba09dc0f8405d856a08d475882370ace334c02e8e9c856b3e9c09f42b38bde19542df813282271f0c1154021834e285c0d1802102250ac619181dc855f22ac0c742ab9b1204ba11cc007047207bc2a081f2845304c468b8645082217940624119823208a2152c12b02e50a8e26989328543123c499429f8a0a10ea14ec50708750a66284843a851f108c21d4289885610ea143c43108750a16219843a84ff145421d417182e210ea0b7c16f087509ee256843a84eb195c21d407596d201d2066c5530765011e3b380468003001c000400b8b86002a053c0cd014d081e1d38932816b081c05a427396ca0cfa04ecb69013909c64c8822a84d722f40624253935a08b2114c229196a09ac65a82290b2e094a137c4e9079909ae2cf811907320312134c73d07560a92049c20d0125099e300897280c7018c0624265906e174c562425b890a031203ec07d0329095e45581f484a7143c115424f838e03fc15341b585860b040da424d83de074c0f9417b91220bb2039c073015211440bd424b891224ca0c2c34f05aa0d2c1ba815b032e086c0c2424986ee28da123c37703d109163e18cb4810b0abc522859b039a0214115424394320312120cba7045508fe39e8cb4806f19e42e48037025906ee29c823f1265039628581bb01c908fe3de81ec847b05640fe423b8f16070211cc7bd126508ce2cb822a8463166c2a0822a845b165c06241059dde0412115ceef15c902ce77780b281f33bbc07c41139dde044a067ceef019d0196777806480c33bbc03040bb9dde02ea08aceef0229029677780a480d73bbc035404d9dde0132034ceef00d10116777804480af3bbc02b42299dde24ba112ceef07fd088e7778452843f3bbc2d041799dde05e20d9ceef03650876777835084373bbc5ca40bf9dde02fa10cceef1001085e77787c0842b3bbc3c4420f9dde1f8a104ceef0fed08167778ab884073bbc57842019dde)))) (q (q (ReplayFast.packedGroup 6 0x1f74001801d0012170c07b822b00821cf44c981cd00a60a04476832d0485010601f80ef004100fe0108009012e105a010c00300120e342e180f700420d1c16e8987030211ec15d85c3008e2a4c77e8289132500861a382dd0576060404d8a93050a23b2004c02105aa0d1c1a78008803b018401f8041003a094c65a4041803a32d4170859b00da01ba00ec2e10b360274094801c807f166c1708041196a007416a80c304d500760fe8021013a00fc314801c8043008465a406f956e28dc0e781c880db000c0fe806d023a1a24173807903a2020c0378cb480e3045c1518c7080bb32d4062805d017e09444da406d831e1e2c0cb4069865e006202ac50b053901461508078809b0714150812080932f24115403981662b1a01ac1a7142d00ce00785bf002500be0ca811d035d00762a38125037a082a00ac209118e083a009c659003a04fc0098015009200e40ad8070803b003c0178547003a004c00a804900660744323813103f2001c0f0808d01c500ce012801d00661e2c03c4033801e02ac018c59700c500be32c8003004e04fc65a8025003a0082012c59b001d007600780030b36288c0634015801e00540e68003003a15b41e88ba312b61964001800f002a073402a8031003a15b41e88ba3002605ac0688027027e00d447680b5039500763198050802b001c32c8015027e00e40ad80130432150c0fe4015802a049c007859b0cfa0f2c2548455014215b45b7822f040d0056093800f0b3619f40938013001e000c018859b12a600544ad88ed02b605ac02880d1196a07b40af8202802b0f4429884c6801f02ac001822b0182003c00a801d0026001c012802f006615044b940339756086427c815b093e3cf4263402f8456074c12689730a1a092c29440258006001c00e80130182009c055822b009200bc01280910ac2074c0264025803a0124003800f045601a4058401d8006034c060801d004d005606980030182009c00a801d8b7a031a00ac0d30182004c10c801504aa0aac10040158006030401380150026086407e8093069e075a00ac015039a090c1154015818a03040078003004e08ac00380150b7a004c012801d009212743228a1b005e2e5c15f80de805f030411580ab010e25ca012c02f00661554068401d845602ac06980eb03fa237c3c04015803a1d4416d8014803b02ac115800301a6001c0608027018a00945b28015006602e426d834f16c2007200ac00301a6001c06280c1001e02ac115806d11be009400a809514321e3c12640958f020252036c007000608ac0628537001e01b410f81b30ac101b606980c50182003c11580ab0dbe07840f7829104cd003e060806d01a603040a581350cfa004c0018027005a035425081750182034c0a5867d0006009c32c80a70aaa003c5a340a78006030401380d5019a034c0a581350cfa00c41e6840109d218c405382f281ab034c060814b0cfa000c29d802681a7288c100822b015622ac03040cf8336285a036c13500d903264b98c3103b1030600181a3019202b40608145018d03260648007000608ac0a180d3022200c405580d5019e000c018811101aa031436f80aa81a7196409f80d303c1035606c800d0e01034e11585410155034613c85b908f62062067c0630129032606081450346000c063c0bb025d030600180c102de031c31a829f053216b422440c782de0d2a060c1ed045632d4055806103a60b9430b82bf116102fe2ed8645066e19c2056c661000617040c440ab80060382034c00305c212c4009849d010e07cc44a8da300d2067407f40918a6a18340984049800619640e3800703b202ac55b8091018a012409f8a37015a08ac0e9841503920b5457f800316c2071a056c22d0123000c0e380ab156e196432285d9012204fc41b8a368157000c0e3800703b2004c0a1859b09fa08ac28680ab115a257a024c003004e153400984fd0a1a000c0138049082216cc2e9866f0cea2aac323834f02b62efc0e44049802613f42868048812313f4009850d17a101b60368039000604f4026867d0b3608ac0488003027a19f42cd822b00da013400980ab015a143412740ad8006009c09e867d000600c42cd822b002610e450b8595093a08a431885350682030405682008157000c00981c712be0afc308831b069901b609e804d0006004c0ad806d0cfa166c11580910156071c4af850d115102ae03880128123048427e808783a601ec04f406d82b6004c03684fd00e308645b6406d8282056c00980e90026143400180271446056c03681c90c8e19bc27d85d30bb2104412d406d90c6004a026c007002607644b9804d027a19f44318038802705bc009404d800e25cc0ec804d02b62e5c0b7404d8b3608ac00381d90026127402681ef000e07641e78da2809b001c4b9850d03b20f3c1534039809a000c32c812d00da22741b9802700720354009817d06660e140cd813307120d341a186330b6617ac24082110432372c73a8e931be60be407d826d1fe901b60018027085e11dc1c2819b069a136c31a849f1fce10840ab404d8006009c01c8031083d012605f84f680631964075813f0e2e03dc01340138cb2004c04480c901a2034c0758031027e146a009c659025a004c358852f053d004e32c812d0006009c01c8013050e00c414c848103d500e61a582bb0c662c82009c41f0cfa) (ReplayFast.packedGroup 6 0x1474559848113e632d200cc00100060c8c008864b011200641068963134a21ac0b44019802209d402c40118646004200bc5970005004610c802d1d5d0016001859717720c8c008800509d21f5462e401180062ee410683230026192c4b18017000e0ab41158011039a188a00bc00d01b200ac14081da802708ac07080070a8207f2004c5990007000400480e701c2000c2cd80088007001c001801b0012031465a822b000219142ed866f103603940ff4009800607c400d8cb5018a002429e80010432142c02d82a48013000c0f887850189000e00485bf0005002600080090caa1aca007c51d001d0026004800100ea1672007c28905490026004800f034e00240bc80c51116080a007c0c50032003c10140098b3608ac06285370002039c11c40038b7a1672000c00703fa004c0048a23002e000c00084fd116a32c40e04001804a32d400480231446000412a80210106088c2eb82050cde047428682e9039a007a012c0030012008c51180010016170c12a80b30cde081403b850d023a323400f402381c2004c01281cd03a608ac0018001040a008c2fc8077023a165c02e4023802e000c01183b100ce31d403b4025840a000c64480768027004c0ff401780360022009c003058608145da8076801f176401e4003801e000c0ff800f02b22eb400481a30026066c00085f9142e135427e8105118e07da009c00f144e0022007c0090036003c0128017196a004c00085f9001e019402640258b2e057400040178026000400780090b7e00a400b82a1004a31e42954025800200e40e4401780720702009c02703fd003e01f8032800300241018037001e004c0138001002e071c02481ae802f000400b80130012045c06740018002002400382b1001e004c013800703be00241018037005e064a00bc203000e003c00980270002002401b80170326077c012832503ba00be3a68153196900960038203001e005c4b981d90012285c0648757097a09d42e28163016208aa00bc00100120c8c0078013004e0852009c0070012000400b800900020cbc00980090406003c272808f173a058a00bc32f09a1004e0048203006e0fac003800103fa0cbc0038009040600dc00784d1008a023c6388114801f000403480088003080c2cc800f018a09c4000400f8b36080a000c0090406000450b81a70012080c2cd822b000e003c0ec8037038e074c03384e11c1d003e0098067001d004e1018009000200d2007c2030b3600ec1154009801e080c0128009038601840098197146e005c6dd892519120ec4248822a801301841708013004a086c007828d001207ea012c01300c200c4012801d005d0096009803100c2009464480428067149c115403180c207340198031007f08ac0e980e08063004c00b8061039a00cc1708023076200c402b403380c2005c009801d0b8601f40308025023a005c63783b1004600fa012c025001e00ca01dc07b096d005e097800f002600ec0208061196a011c2eb811d05d6013c1a9835903522ed46dd810f058a046c30a804b0b4e0e4c3b280171f5a407459c86110de21b8c337404f8ce218445da4047996a0654052835317ee0434225867502b6104402a4043986602da020c00f001230cc070403b996a003c10e8025001228dc41b81c68067002461981c6804b06bc48f8a36802700cc05581ff123e00cc055800f0026009451b81c303d207ec00381e109aa285c01d8cb5023e06740fc403b82aa067433e4033825e00940208033007632d2020c02500260a441ba835300fe06fa01dc5d7106d004e00780c7000e08f40038013001e009401d81b90082004c07c883703f5010600981b9002607ec03185c104c900ee00981df008e004c46881fa802702b40094025801e0374007803b156e00940db806b06ed0096013807101c5003e00381fd025e00940078be10586048c0704025808200940ff4041808208146dd8076801f003c020804300a600740278a1280a7041c097404f8b3631e425b822a80870074027812e801f04bc003800f03b2010c0e3801d009f041c0d74043801e001c0ec859b045601045ed400f800e07f4097891f0b3608ac020804f001e014c02181b880a7166c115867702aa0912021c59b0085013e02080071b76027c0ca81d3003a015a021cbdb045501060218041146d01262cd8048808f2f840ff40438082010c00381c704620762021c01d0082247c0d740418b3600fe03d822a805f2f8401782ea807b05e42fe40278066000c0134021800601da00ac015042d007e00e801b000e0074010801f055a0b54319801d007a09a416d86350006097c3308043007e02f444981ac807f0a64224829e803f010400f8003007e010c057825c808703b412e4041855a007201fc01d0b9e059a01ec5cf11da02a413140218042007401b8202804300745138cb5003a02045118254803b0214004c009003a105c14d82270012007420b80210ede0a6c2e180f7007a03cc1698213131900f6004801d0536008416a834b000604040f38040803b00240108a1d0b86000c045803f1e760074054809b02f6264c1458184803b000c004802105aa0d2c3b78a1d0b8603dc00e86590082042409c803d0c4a05240518367084a017c0d883bf02a1010616a834b0ede170c07b8341009e00f40218138807f008416a834b064e017a010c03f0042)) (q (ReplayFast.packedGroup 4 0x4ba002c00306a604ba001c01b000a000c0038ad906b60802003c00703fd000e00180010012003465a800b07620f2c089400b82fe0002004c00f0016002400182030b2e0042007c0010256066c30c400b800608cc004800b03da05e4078844f0ac6022c3e181cd128e32d2005c27500060004336800b001b0034007400b800204ac65a8539030607341568a52800f00240018001004e001c00585cf1772005465a85cf0002005c2a2822b0ea6080a00bccb5004e073412081e5000100562e7854d02ee09cc14088ed00e6357a005c015000e000c2a68177137e174c0058001004e0bb40028255000219bc3388219069e04ac1428347019623b200accb5000e00140048203000209542eb80150cde142c10c82a502d205c400f84111eee08ac4a98294800f00140018007002e006411940178012001c00b822b000a07f407081d30ac60ec400084c5098e05fc24d8635099208640c680510a4900660008973038204840e98bdb0abe0ec430984c502fe18d410c818c8023001c115800500320384008825703dd0066003822b12e6070445581208023001c115800501c200441578190802308ac078896a800b288c00280110b8632d42e780030b2e06ec1154011800e000c2cb822b03fa15040704005801200140bc8323000600040088019054a) (q (ReplayFast.packedGroup 1 0x4ec06288790bb2000400286708003001c2ec80010006007408181be800300040048099000f001c05d859b0013004c001801d000e247c0ff40078006) (ReplayFast.packedGroup 0 0x48597000600242cd8007003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33635 : (runProg 6 (evenMask 217) (s33635,get4 s33635 0) p33635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h74 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4747,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z942 u20 20),(R (R Z5530 u100 100) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z6400,Z1822,Z1822⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7491 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4952,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5700 u100 100) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R Z6634 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,Z7708,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),(R Z5275 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,(R Z5830 u124 124),Z1368,Z1368⟩,⟨Z2339,(R (R Z6891 u28 28) u74 74),Z2339,Z2339⟩,Z3610⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5397,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1640 80),(R Z6114 u74 74),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2647 116),(R (R (R Z7108 u28 28) u74 74) u85 85),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1004 84),(R Z5575 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1898,(R Z6452 u85 85),Z1898,Z1898⟩,⟨(R u121 Z2953 121),(R Z7572 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z288,Z5015,Z288,Z288⟩,⟨(R Z1208 u20 20),(R Z5736 u124 124),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2093 57),(R (R Z6738 u28 28) u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3372,(R (R Z7749 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z461,(R Z5308 u124 124),Z461,Z461⟩,⟨Z1423,Z5956,Z1423,Z1423⟩,⟨Z2454,Z6923,Z2454,Z2454⟩,Z3668⟩,⟨⟨(R u80 Z799 80),Z5428,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1692 65),(R Z6168 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,(R Z7146 u74 74),Z2731,Z2731⟩,Z4406⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z5634,Z1032,Z1032⟩,⟨Z1925,(R Z6514 u104 104),Z1925,Z1925⟩,⟨(R u57 Z3020 57),Z7619,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5052 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),Z5771,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u110 110),(R Z6834 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3422,Z7775,Z3422,Z3422⟩⟩,⟨⟨Z550,Z5348,Z550,Z550⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5998,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2524 57),(R Z6997 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3868⟩,⟨⟨(R u1 Z828 1),(R Z5462 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1734,Z6224,Z1734,Z1734⟩,⟨(R u126 Z2806 126),(R Z7248 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4892 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5670 u100 100) u124 124),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z1977,(R Z6568 u28 28),Z1977,Z1977⟩,⟨(R u126 Z3201 126),(R Z7667 u85 85),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z337 7),Z5231,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,(R (R (R Z5800 u43 43) u107 107) u124 124),Z1288,Z1288⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6856,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3500,(R Z7834 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z620,(R Z5371 u124 124),Z620,Z620⟩,⟨Z1580,Z6040,Z1580,Z1580⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7047 u74 74),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4190⟩,⟨⟨Z897,Z5491,Z897,Z897⟩,⟨Z1766,Z6352,Z1766,Z1766⟩,⟨(R u63 Z2842 63),Z7326,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4667 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4782 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z948 84),(R Z5540 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1829,(R Z6410 u28 28),Z1829,Z1829⟩,⟨(R u116 Z2917 116),(R Z7512 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4964 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1177 u85 85),Z5709,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2041,Z6652,Z2041,Z2041⟩,⟨Z3322,(R Z7723 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),Z5285,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5841 u124 124),Z1378,Z1378⟩,⟨(R Z2346 u110 110),(R Z6895 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3635⟩,⟨⟨(R u80 Z680 80),(R Z5406 u124 124),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1651 80),(R Z6126 u74 74),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2655,(R Z7119 u74 74),Z2655,Z2655⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4829 u43 43) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),Z5581,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1903,(R Z6468 u85 85),Z1903,Z1903⟩,⟨(R u121 Z2957 121),(R Z7589 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z292,(R (R Z5022 u43 43) u107 107),Z292,Z292⟩,⟨(R u84 Z1213 84),(R Z5745 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2117 121),Z6757,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,(R Z7756 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z499,Z5316,Z499,Z499⟩,⟨(R u84 Z1431 84),Z5964,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6953,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z3691⟩,⟨⟨(R u80 Z804 80),Z5435,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1700 65),Z6184,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7160 u74 74),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4865,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,Z5643,Z1049,Z1049⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6532,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),(R (R Z7633 u28 28) u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z318 71),Z5201,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5781 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z6841 u28 28),Z2242,Z2242⟩,⟨Z3428,Z7781,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z578 80),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6006,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u121 Z2541 121),Z7003,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3996⟩,⟨⟨(R u65 Z851 65),Z5469,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,(R Z6248 u85 85),Z1746,Z1746⟩,⟨(R u126 Z2813 126),(R Z7253 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4592 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5676 u43 43) u100 100) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6580,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z3229 63),(R Z7677 u85 85),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5248 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5808 u43 43) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),(R Z6864 u104 104),(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,Z3506⟩,⟨⟨Z625,Z5376,Z625,Z625⟩,⟨(R Z1600 u79 79),Z6052,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u116 Z2599 116),(R (R Z7083 u74 74) u85 85),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4236⟩,⟨⟨(R u84 Z903 84),(R Z5501 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1787 u43 43),(R Z6364 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2855,Z7347,Z2855,Z2855⟩,(R Z4688 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4790 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R (R Z5551 u43 43) u107 107),Z969,Z969⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z7530 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z267,Z4980,Z267,Z267⟩,⟨Z1197,(R Z5715 u124 124),Z1197,Z1197⟩,⟨Z2048,(R Z6674 u104 104),Z2048,Z2048⟩,⟨Z3326,(R Z7737 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z450,Z5294,Z450,Z450⟩,⟨Z1388,Z5853,Z1388,Z1388⟩,⟨(R u63 Z2415 63),(R Z6900 u74 74),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R Z5419 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z6136 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R (R Z7130 u28 28) u74 74),Z2659,Z2659⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4840 u43 43) u100 100) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5596 u100 100) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1911,(R Z6484 u85 85),Z1911,Z1911⟩,⟨(R u121 Z2961 121),(R Z7593 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,Z5032,Z296,Z296⟩,⟨Z1222,(R (R Z5753 u43 43) u107 107),Z1222,Z1222⟩,⟨Z2136,Z6800,Z2136,Z2136⟩,⟨Z3385,(R (R Z7762 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z522,Z5321,Z522,Z522⟩,⟨(R Z1443 u124 124),Z5978,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u80 Z2499 80),(R (R Z6972 u28 28) u85 85),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3756⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z5440,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨Z2748,Z7182,Z2748,Z2748⟩,(R (R (R Z4480 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4870 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5653 u100 100),Z1082,Z1082⟩,⟨Z1957,(R Z6544 u28 28),Z1957,Z1957⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R Z7647 u28 28) u85 85) u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5213 u43 43) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R (R Z5789 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2256,(R Z6845 u28 28),Z2256,Z2256⟩,⟨Z3445,(R Z7787 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z582,(R Z5358 u100 100),Z582,Z582⟩,⟨Z1554,Z6014,Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z7010,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4060⟩,⟨⟨Z873,(R (R Z5474 u43 43) u107 107),Z873,Z873⟩,⟨Z1758,Z6264,Z1758,Z1758⟩,⟨Z2821,(R Z7278 u104 104),Z2821,Z2821⟩,(R (R (R Z4615 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4935 u124 124),Z163,Z163⟩,⟨(R u7 Z1141 7),(R (R Z5685 u100 100) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6604,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z7692 u28 28) u104 104),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5256 u100 100) u124 124),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R (R Z5814 u43 43) u107 107) u124 124),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2308,(R Z6874 u104 104),Z2308,Z2308⟩,Z3522⟩,⟨⟨Z644,(R (R Z5382 u43 43) u107 107),Z644,Z644⟩,⟨(R (R Z1605 u79 79) u127 127),Z6068,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2630,(R Z7088 u74 74),Z2630,Z2630⟩,(R Z4248 u124 124)⟩,⟨⟨Z907,Z5513,Z907,Z907⟩,⟨Z1803,Z6376,Z1803,Z1803⟩,⟨(R Z2873 u127 127),(R Z7358 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4797 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5561,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1893,(R Z6432 u104 104),Z1893,Z1893⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7540,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z272,Z5006,Z272,Z272⟩,⟨(R Z1204 u20 20),(R (R Z5722 u43 43) u107 107),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2055,Z6708,Z2055,Z2055⟩,⟨Z3353,(R (R Z7743 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z457,Z5303,Z457,Z457⟩,⟨Z1392,(R Z5864 u124 124),Z1392,Z1392⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6919,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3651⟩,⟨⟨(R u80 Z795 80),Z5423,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u1 Z1677 1),(R (R Z6150 u74 74) u104 104),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7134 u28 28) u74 74),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4392⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4852,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5613,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1921,Z6502,Z1921,Z1921⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7599,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z5047,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1226 84),(R (R (R Z5759 u43 43) u107 107) u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6823 u85 85),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3412,Z7769,Z3412,Z3412⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z5336,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1461,Z5988,Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z6993 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3823⟩,⟨⟨(R u1 Z817 1),(R (R Z5452 u100 100) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z6212,Z1724,Z1724⟩,⟨(R Z2770 u85 85),(R (R Z7228 u28 28) u85 85),(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z4531⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4879,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1118,(R (R Z5661 u100 100) u124 124),Z1118,Z1118⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6552 u28 28) u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7654 u85 85),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5223 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5796 u43 43) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2260,Z6850,Z2260,Z2260⟩,⟨Z3489,(R Z7798 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z596 u74 74),(R (R Z5364 u43 43) u107 107),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u63 Z1562 63),Z6026,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2560,(R Z7037 u74 74),Z2560,Z2560⟩,(R (R Z4088 u43 43) u107 107)⟩,⟨⟨(R Z887 u20 20),Z5483,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u100 100),(R Z6276 u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2830 63),Z7309,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4946,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1148 7),(R (R Z5691 u100 100) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6616,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3305 126),Z7699,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5268 u43 43) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z5824,Z1358,Z1358⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6887 u74 74),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3547⟩,⟨⟨Z650,(R (R (R Z5388 u43 43) u107 107) u124 124),Z650,Z650⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R Z6084 u104 104),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z7095 u74 74) u85 85),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4271⟩,⟨⟨Z915,Z5518,Z915,Z915⟩,⟨(R (R Z1816 u100 100) u107 107),Z6386,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2878,Z7377,Z2878,Z2878⟩,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4749 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5534,Z943,Z943⟩,⟨Z1823,(R Z6404 u85 85),Z1823,Z1823⟩,⟨(R u116 Z2905 116),Z7495,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4953,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5702 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2024 u104 104),(R Z6636 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3319,Z7712,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5278 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z5832,Z1372,Z1372⟩,⟨(R Z2342 u110 110),(R Z6892 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3611⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5399,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1641,(R Z6120 u74 74),Z1641,Z1641⟩,⟨(R u116 Z2649 116),(R (R Z7109 u74 74) u85 85),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4299⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5577,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1899,(R (R Z6456 u28 28) u85 85),Z1899,Z1899⟩,⟨(R u121 Z2954 121),(R Z7578 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z289,Z5016,Z289,Z289⟩,⟨(R u84 Z1209 84),Z5739,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2100 57),(R Z6742 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3373,(R Z7750 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z462,(R Z5310 u124 124),Z462,Z462⟩,⟨(R u84 Z1425 84),(R Z5958 u74 74),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2459,Z6926,Z2459,Z2459⟩,Z3670⟩,⟨⟨(R u80 Z800 80),(R Z5429 u124 124),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1694 65),Z6172,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z7152 u74 74),Z2735,Z2735⟩,Z4407⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5636 u124 124),Z1044,Z1044⟩,⟨Z1928,(R Z6516 u104 104),Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z7620,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z5054 u124 124),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u57 Z1242 57),(R Z5772 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6835,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3424,Z7776,Z3424,Z3424⟩⟩,⟨⟨Z555,(R Z5350 u124 124),Z555,Z555⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6000,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2525 57),(R Z6998 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3976⟩,⟨⟨(R u1 Z830 1),Z5465,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1735,Z6232,Z1735,Z1735⟩,⟨(R u126 Z2807 126),(R Z7250 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4556 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R (R Z5672 u43 43) u100 100) u107 107),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u7 Z1981 7),Z6572,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R (R Z7673 u85 85) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5233 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1296,(R (R Z5803 u43 43) u107 107),Z1296,Z1296⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6858 u104 104),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3501⟩,⟨⟨Z621,(R (R Z5373 u43 43) u107 107),Z621,Z621⟩,⟨Z1581,Z6046,Z1581,Z1581⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7054 u74 74),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4208 u100 100)⟩,⟨⟨Z899,(R Z5492 u124 124),Z899,Z899⟩,⟨Z1768,(R Z6356 u85 85),Z1768,Z1768⟩,⟨Z2848,(R Z7332 u85 85),Z2848,Z2848⟩,(R Z4668 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4785,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z950 84),(R (R Z5542 u43 43) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1831,(R Z6412 u28 28),Z1831,Z1831⟩,⟨(R Z2928 u104 104),Z7513,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z247,Z4966,Z247,Z247⟩,⟨Z1182,Z5710,Z1182,Z1182⟩,⟨Z2042,(R Z6656 u104 104),Z2042,Z2042⟩,⟨Z3323,Z7727,Z3323,Z3323⟩⟩,⟨⟨(R Z436 u74 74),Z5287,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1384,(R Z5845 u124 124),Z1384,Z1384⟩,⟨Z2401,(R (R Z6896 u74 74) u104 104),Z2401,Z2401⟩,Z3637⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5410 u124 124),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u80 Z1652 80),(R Z6128 u74 74),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2656,(R Z7122 u74 74),Z2656,Z2656⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4834,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5582 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1905,(R Z6472 u85 85),Z1905,Z1905⟩,⟨(R u121 Z2958 121),(R Z7590 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z293,(R (R Z5023 u43 43) u107 107),Z293,Z293⟩,⟨Z1217,Z5747,Z1217,Z1217⟩,⟨(R u121 Z2119 121),Z6758,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,(R Z7758 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z514,Z5317,Z514,Z514⟩,⟨Z1432,Z5968,Z1432,Z1432⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z6961 u28 28),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z3694⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z5437,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u65 Z1701 65),(R Z6188 u85 85),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7162 u74 74),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4866 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5645 u124 124),Z1076,Z1076⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6536 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),(R Z7637 u85 85),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),Z5202,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1254 57),Z5783,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2253,(R Z6842 u28 28),Z2253,Z2253⟩,⟨Z3430,(R Z7782 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z579 80),(R Z5355 u100 100),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R Z1498 u85 85) u94 94),Z6008,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u121 Z2542 121),(R Z7004 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4012⟩,⟨⟨(R Z859 u85 85),Z5470,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1755,Z6252,Z1755,Z1755⟩,⟨(R u126 Z2815 126),(R Z7254 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4596 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,Z4926,Z141,Z141⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5678 u43 43) u100 100) u107 107) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z6584 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3230 63),(R (R Z7679 u85 85) u104 104),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5249 u43 43) u100 100) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5809 u43 43) u107 107) u124 124),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6865,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3517⟩,⟨⟨Z631,Z5377,Z631,Z631⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z6056 u85 85),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u116 Z2602 116),(R Z7084 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4239⟩,⟨⟨(R u84 Z904 84),(R Z5504 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,Z6368,Z1788,Z1788⟩,⟨Z2863,(R Z7355 u28 28),Z2863,Z2863⟩,Z4693⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4791,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),(R (R Z5552 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1879,Z6424,Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z7531,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,Z4984,Z268,Z268⟩,⟨Z1198,(R (R Z5717 u43 43) u107 107),Z1198,Z1198⟩,⟨Z2052,(R Z6680 u104 104),Z2052,Z2052⟩,⟨Z3328,(R Z7738 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z452,(R Z5296 u124 124),Z452,Z452⟩,⟨Z1389,(R Z5855 u124 124),Z1389,Z1389⟩,⟨(R Z2423 u43 43),Z6901,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3645⟩,⟨⟨(R u7 Z722 7),Z5420,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z6144 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R (R Z7131 u28 28) u74 74),Z2665,Z2665⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4849,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1013 84),Z5604,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1914,(R Z6492 u85 85),Z1914,Z1914⟩,⟨(R u121 Z2962 121),(R Z7594 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,Z5038,Z297,Z297⟩,⟨Z1223,(R (R Z5754 u43 43) u107 107),Z1223,Z1223⟩,⟨Z2140,(R Z6808 u28 28),Z2140,Z2140⟩,⟨Z3386,(R Z7763 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z540 u79 79),Z5323,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1447,Z5980,Z1447,Z1447⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6976 u85 85),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3757⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z5441 u124 124),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1717,Z6204,Z1717,Z1717⟩,⟨Z2766,Z7209,Z2766,Z2766⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4872 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R (R Z5654 u43 43) u100 100) u107 107),Z1088,Z1088⟩,⟨Z1960,(R Z6546 u28 28),Z1960,Z1960⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7648 u28 28) u85 85),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z326 71),Z5215,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R (R Z5792 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2257,(R Z6847 u28 28),Z2257,Z2257⟩,⟨Z3446,(R Z7790 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u80 Z589 80),(R Z5359 u100 100),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u63 Z1557 63),Z6016,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2550 121),Z7016,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4068⟩,⟨⟨Z882,(R (R Z5475 u43 43) u107 107),Z882,Z882⟩,⟨(R Z1759 u100 100),Z6268,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,Z7279,Z2825,Z2825⟩,(R (R (R Z4616 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4940 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1143 7),(R Z5688 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z6610 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7693 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5260,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5817,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2310,Z6878,Z2310,Z2310⟩,Z3524⟩,⟨⟨(R Z646 u79 79),(R (R Z5383 u43 43) u107 107),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1606,Z6076,Z1606,Z1606⟩,⟨Z2632,(R Z7089 u74 74),Z2632,Z2632⟩,Z4256⟩,⟨⟨Z908,Z5515,Z908,Z908⟩,⟨(R (R Z1813 u100 100) u107 107),Z6380,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2875 u127 127),(R Z7359 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4713 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1001 84),Z5562,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1894,Z6440,Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z7546,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z285,(R Z5010 u124 124),Z285,Z285⟩,⟨(R Z1205 u20 20),(R (R (R Z5723 u43 43) u107 107) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,(R Z6713 u74 74),Z2083,Z2083⟩,⟨Z3355,(R Z7744 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z458,Z5304,Z458,Z458⟩,⟨Z1393,(R Z5866 u124 124),Z1393,Z1393⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6920 u85 85),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3661⟩,⟨⟨(R u80 Z796 80),Z5425,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u1 Z1678 1),(R (R Z6152 u74 74) u104 104),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7136 u28 28) u74 74),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4396⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4856,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),(R Z5615 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1922,Z6506,Z1922,Z1922⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7601,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z5048,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1228,Z5762,Z1228,Z1228⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6829 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3413,Z7770,Z3413,Z3413⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z5338 u124 124),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1464,(R Z5990 u28 28),Z1464,Z1464⟩,⟨(R u57 Z2515 57),(R Z6994 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3825⟩,⟨⟨(R u1 Z823 1),(R (R Z5455 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z6214 u104 104),Z1726,Z1726⟩,⟨(R Z2771 u85 85),(R Z7232 u85 85),(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z4539⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4881 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R (R (R Z5663 u43 43) u100 100) u107 107),Z1121,Z1121⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6554 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3195 126),(R (R Z7655 u85 85) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5224,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1279 121),(R (R Z5797 u43 43) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,(R Z6851 u104 104),Z2261,Z2261⟩,⟨Z3491,Z7799,Z3491,Z3491⟩⟩,⟨⟨Z599,Z5366,Z599,Z599⟩,⟨(R u63 Z1566 63),Z6028,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2570,(R (R Z7041 u74 74) u85 85),Z2570,Z2570⟩,(R Z4114 u124 124)⟩,⟨⟨(R u84 Z891 84),Z5484,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,Z6284,Z1763,Z1763⟩,⟨(R u63 Z2836 63),Z7314,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4947,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1149 7),(R (R Z5696 u100 100) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6620,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3306 126),(R Z7700 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5270,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1359,(R Z5826 u124 124),Z1359,Z1359⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6888 u74 74),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨(R Z651 u79 79),Z5390,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6092,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2642 116),(R (R Z7097 u28 28) u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4272⟩,⟨⟨Z917,(R Z5519 u124 124),Z917,Z917⟩,⟨(R Z1817 u107 107),Z6390,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2888,(R Z7383 u104 104),Z2888,Z2888⟩,(R Z4739 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4775 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z944 84),Z5538,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1825,Z6406,Z1825,Z1825⟩,⟨(R u116 Z2909 116),(R (R Z7502 u28 28) u85 85),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4956,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5703 u100 100) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2031,Z6638,Z2031,Z2031⟩,⟨Z3320,(R Z7718 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5281 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5833 u124 124),Z1373,Z1373⟩,⟨(R Z2344 u110 110),(R Z6893 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3613⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5401 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1642 80),(R (R Z6122 u74 74) u85 85),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2651,(R (R Z7112 u74 74) u85 85),Z2651,Z2651⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4822,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5578,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1900,(R Z6460 u85 85),Z1900,Z1900⟩,⟨(R u121 Z2955 121),Z7582,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z290,Z5017,Z290,Z290⟩,⟨Z1210,(R Z5741 u124 124),Z1210,Z1210⟩,⟨(R u57 Z2102 57),Z6748,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3375,(R (R Z7754 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z465,Z5314,Z465,Z465⟩,⟨Z1426,(R Z5960 u74 74),Z1426,Z1426⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6949 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3689⟩,⟨⟨(R u80 Z801 80),Z5432,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u65 Z1695 65),Z6178,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,(R (R Z7158 u74 74) u104 104),Z2738,Z2738⟩,Z4408⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z5639,Z1046,Z1046⟩,⟨Z1931,Z6524,Z1931,Z1931⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7624 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),Z5193,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1244 57),Z5775,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6839 u28 28),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3425,(R Z7777 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z561,(R Z5352 u100 100),Z561,Z561⟩,⟨Z1485,Z6002,Z1485,Z1485⟩,⟨(R u121 Z2535 121),(R Z7000 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3988⟩,⟨⟨(R u65 Z840 65),Z5466,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z6240,Z1743,Z1743⟩,⟨(R u126 Z2809 126),(R Z7251 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4568⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4899 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5673 u43 43) u100 100) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),Z6576,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7674 u85 85),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z5243,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5805 u43 43) u107 107) u124 124),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2291 u107 107) u124 124),Z6859,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3503⟩,⟨⟨Z623,Z5374,Z623,Z623⟩,⟨Z1584,Z6048,Z1584,Z1584⟩,⟨(R u116 Z2589 116),(R Z7057 u74 74),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4211⟩,⟨⟨(R u84 Z901 84),(R Z5497 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1771,Z6358,Z1771,Z1771⟩,⟨Z2852,(R Z7334 u85 85),Z2852,Z2852⟩,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4787 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z952 84),Z5545,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1833,Z6416,Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R Z7525 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z263,Z4969,Z263,Z263⟩,⟨Z1184,Z5713,Z1184,Z1184⟩,⟨Z2044,Z6664,Z2044,Z2044⟩,⟨Z3324,(R Z7735 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z441,Z5288,Z441,Z441⟩,⟨Z1385,(R Z5848 u124 124),Z1385,Z1385⟩,⟨(R u63 Z2404 63),(R Z6897 u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3641⟩,⟨⟨(R u7 Z716 7),(R Z5413 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u94 94),(R (R Z6130 u28 28) u74 74),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2657,(R (R Z7128 u28 28) u74 74),Z2657,Z2657⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4836 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1010 84),(R Z5584 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1908,(R (R Z6476 u85 85) u104 104),Z1908,Z1908⟩,⟨(R u121 Z2959 121),(R Z7591 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z294,(R (R Z5025 u43 43) u107 107),Z294,Z294⟩,⟨(R u84 Z1219 84),(R Z5748 u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),(R Z6769 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R (R Z7759 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z515 u43 43),Z5319,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1434 84),Z5974,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u80 Z2487 80),Z6965,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3696⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z5438,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u65 Z1703 65),Z6192,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7176 u85 85),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4868 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R Z5648 u124 124),Z1077,Z1077⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6538 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R Z7645 u28 28) u85 85),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z321 71),Z5204,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),(R Z5784 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,(R (R Z6843 u28 28) u104 104),Z2254,Z2254⟩,⟨Z3441,Z7783,Z3441,Z3441⟩⟩,⟨⟨Z580,(R Z5356 u100 100),Z580,Z580⟩,⟨(R Z1499 u85 85),(R Z6010 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2544 121),Z7005,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z4016 u43 43) u107 107)⟩,⟨⟨Z864,(R Z5471 u124 124),Z864,Z864⟩,⟨Z1756,(R Z6256 u28 28),Z1756,Z1756⟩,⟨(R u126 Z2816 126),Z7259,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4603 u43 43) u107 107)⟩⟩,⟨⟨⟨Z156,Z4927,Z156,Z156⟩,⟨(R u7 Z1137 7),(R Z5680 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6592,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z3231 63),(R Z7682 u85 85),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5251 u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1336 u94 94),(R (R Z5811 u43 43) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2295,(R Z6869 u104 104),Z2295,Z2295⟩,Z3519⟩,⟨⟨Z632,Z5378,Z632,Z632⟩,⟨(R (R Z1603 u79 79) u127 127),Z6060,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2611,(R Z7086 u74 74),Z2611,Z2611⟩,Z4240⟩,⟨⟨(R u84 Z905 84),(R Z5506 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1790 u43 43),Z6370,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2864,(R Z7356 u28 28),Z2864,Z2864⟩,Z4695⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4793,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),(R (R (R Z5557 u43 43) u107 107) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1885,Z6428,Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z7533,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,Z4985,Z269,Z269⟩,⟨Z1202,(R (R Z5718 u43 43) u107 107),Z1202,Z1202⟩,⟨Z2053,(R Z6688 u104 104),Z2053,Z2053⟩,⟨Z3351,(R Z7741 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z453,Z5299,Z453,Z453⟩,⟨Z1390,(R Z5858 u124 124),Z1390,Z1390⟩,⟨Z2429,Z6911,Z2429,Z2429⟩,Z3647⟩,⟨⟨(R u7 Z723 7),Z5421,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z6146 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2693 116),(R (R (R Z7132 u28 28) u74 74) u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4850 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5606 u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1919,(R Z6496 u28 28),Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R Z7596 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,(R Z5040 u124 124),Z298,Z298⟩,⟨Z1224,(R (R Z5757 u43 43) u107 107),Z1224,Z1224⟩,⟨Z2151,Z6812,Z2151,Z2151⟩,⟨Z3388,(R Z7765 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z5325 u124 124),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1458,(R Z5984 u85 85),Z1458,Z1458⟩,⟨Z2507,(R Z6982 u28 28),Z2507,Z2507⟩,Z3818⟩,⟨⟨Z811,(R (R (R Z5445 u43 43) u100 100) u107 107),Z811,Z811⟩,⟨Z1718,Z6208,Z1718,Z1718⟩,⟨(R Z2767 u85 85),(R Z7217 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4873 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5656 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1969,(R Z6548 u28 28),Z1969,Z1969⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7649 u28 28) u85 85),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z5218,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R (R Z5793 u43 43) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,Z6848,Z2258,Z2258⟩,⟨Z3447,Z7791,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z5361 u100 100) u124 124),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1559,Z6018,Z1559,Z1559⟩,⟨(R u121 Z2551 121),(R Z7022 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4076 u100 100)⟩,⟨⟨Z884,(R (R (R Z5479 u43 43) u107 107) u124 124),Z884,Z884⟩,⟨(R Z1760 u100 100),Z6270,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2826,Z7280,Z2826,Z2826⟩,Z4633⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4941,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1145 7),(R Z5689 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z6612 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7694 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z387,Z5262,Z387,Z387⟩,⟨Z1341,Z5819,Z1341,Z1341⟩,⟨Z2313,(R Z6884 u74 74),Z2313,Z2313⟩,Z3545⟩,⟨⟨(R Z647 u79 79),(R (R Z5384 u43 43) u107 107),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6080,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2633,(R (R Z7090 u74 74) u104 104),Z2633,Z2633⟩,Z4260⟩,⟨⟨Z909,Z5516,Z909,Z909⟩,⟨(R Z1814 u100 100),(R Z6382 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2876 u127 127),Z7364,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4716 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1002 84),Z5563,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1895,Z6446,Z1895,Z1895⟩,⟨(R u121 Z2950 121),(R Z7552 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z286,(R (R Z5012 u43 43) u107 107),Z286,Z286⟩,⟨Z1206,(R Z5730 u124 124),Z1206,Z1206⟩,⟨(R u57 Z2089 57),(R Z6721 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,(R Z7747 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z5305 u124 124),Z459,Z459⟩,⟨Z1421,(R Z5869 u124 124),Z1421,Z1421⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6921,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,Z3663⟩,⟨⟨(R u80 Z797 80),Z5426,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1680 u161 161),(R Z6156 u74 74),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),(R Z7139 u74 74),(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩,Z4402⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4857 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,(R (R (R Z5623 u43 43) u107 107) u124 124),Z1027,Z1027⟩,⟨Z1923,Z6508,Z1923,Z1923⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7612,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5049 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1232,(R Z5766 u124 124),Z1232,Z1232⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6831,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3415,(R Z7771 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z546,Z5342,Z546,Z546⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5992 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),(R Z6995 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3854⟩,⟨⟨(R u1 Z825 1),Z5456,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,(R Z6216 u104 104),Z1729,Z1729⟩,⟨(R u126 Z2800 126),(R Z7238 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4540⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5664 u100 100),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R Z1975 u110 110),(R Z6556 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),(R Z7656 u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z334,Z5227,Z334,Z334⟩,⟨(R u121 Z1280 121),(R (R Z5798 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,Z6852,Z2262,Z2262⟩,⟨Z3495,(R Z7808 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z609,Z5367,Z609,Z609⟩,⟨(R u63 Z1568 63),(R Z6030 u74 74),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7043 u28 28) u74 74),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4116 u124 124)⟩,⟨⟨(R u84 Z892 84),(R Z5486 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1764 u100 100),Z6292,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u63 Z2839 63),(R Z7320 u85 85),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4665 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4948,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5698 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z6628,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7701,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),Z5271,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5828,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6889 u74 74) u85 85),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3551⟩,⟨⟨Z652,Z5393,Z652,Z652⟩,⟨Z1637,Z6100,Z1637,Z1637⟩,⟨(R u116 Z2645 116),(R Z7101 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4276⟩,⟨⟨(R Z938 u20 20),(R Z5524 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1819,Z6392,Z1819,Z1819⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7384,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),Z5539,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1827,Z6408,Z1827,Z1827⟩,⟨(R u116 Z2911 116),(R Z7506 u85 85),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4957 u43 43) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5705 u100 100) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2036,Z6644,Z2036,Z2036⟩,⟨Z3321,Z7722,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5283 u43 43) u107 107) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5839,Z1375,Z1375⟩,⟨(R Z2345 u110 110),(R Z6894 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3633⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5404,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1649 80),(R (R Z6124 u74 74) u85 85),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2652,(R (R Z7118 u28 28) u74 74),Z2652,Z2652⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4824 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1007 84),(R Z5579 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1902,(R Z6464 u85 85),Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R Z7588 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z291,(R Z5019 u124 124),Z291,Z291⟩,⟨Z1212,Z5743,Z1212,Z1212⟩,⟨(R u121 Z2115 121),(R Z6754 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,(R Z7755 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z493,(R Z5315 u100 100),Z493,Z493⟩,⟨(R u84 Z1428 84),Z5962,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6950,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3690⟩,⟨⟨(R u80 Z803 80),Z5433,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1698 65),Z6180,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7159 u74 74),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4413 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,(R Z5641 u124 124),Z1047,Z1047⟩,⟨Z1937,Z6530,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7627,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z5197,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R Z5777 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6840 u28 28),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3427,Z7778,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z577 80),(R Z5353 u100 100),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6004,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u121 Z2538 121),Z7001,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3992⟩,⟨⟨(R u65 Z845 65),Z5467,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z6244,Z1744,Z1744⟩,⟨(R u126 Z2812 126),(R (R Z7252 u28 28) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4901 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R (R Z5674 u43 43) u100 100) u107 107),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6578,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z3228 63),(R Z7675 u85 85),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5245 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5807 u43 43) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z6863,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,Z3505⟩,⟨⟨Z624,Z5375,Z624,Z624⟩,⟨Z1590,Z6050,Z1590,Z1590⟩,⟨(R u116 Z2598 116),(R Z7062 u74 74),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z4220 u43 43) u107 107)⟩,⟨⟨(R u84 Z902 84),Z5499,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1777,Z6360,Z1777,Z1777⟩,⟨Z2854,(R Z7337 u85 85),Z2854,Z2854⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4788,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R Z5549 u124 124),Z958,Z958⟩,⟨Z1836,Z6418,Z1836,Z1836⟩,⟨(R u57 Z2940 57),(R Z7527 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z265,(R Z4977 u124 124),Z265,Z265⟩,⟨Z1196,Z5714,Z1196,Z1196⟩,⟨Z2047,Z6672,Z2047,Z2047⟩,⟨Z3325,(R (R Z7736 u28 28) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z446,(R Z5290 u124 124),Z446,Z446⟩,⟨Z1387,(R Z5850 u124 124),Z1387,Z1387⟩,⟨(R u63 Z2411 63),(R Z6898 u74 74),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3642⟩,⟨⟨(R u7 Z719 7),(R Z5415 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R (R Z6132 u28 28) u74 74),Z1659,Z1659⟩,⟨Z2658,(R (R Z7129 u28 28) u74 74),Z2658,Z2658⟩,(R (R Z4336 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4839 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1909,(R Z6480 u85 85),Z1909,Z1909⟩,⟨(R u121 Z2960 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z295,(R (R (R Z5027 u43 43) u107 107) u124 124),Z295,Z295⟩,⟨(R u84 Z1221 84),(R Z5750 u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2128 121),Z6773,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R (R Z7760 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z519 u43 43),Z5320,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1437 84),Z5976,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u80 Z2490 80),(R Z6971 u85 85),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3753⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z5439,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1706,(R Z6196 u28 28),Z1706,Z1706⟩,⟨Z2746,(R Z7178 u28 28),Z2746,Z2746⟩,(R (R (R Z4479 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4869 u43 43) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z5650 u124 124),Z1079,Z1079⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6542 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7646 u28 28) u85 85),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5206 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),(R Z5786 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2255,(R Z6844 u28 28),Z2255,Z2255⟩,⟨Z3443,Z7784,Z3443,Z3443⟩⟩,⟨⟨Z581,(R Z5357 u100 100),Z581,Z581⟩,⟨Z1553,(R Z6012 u104 104),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z7006,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4020⟩,⟨⟨Z869,(R (R Z5473 u43 43) u107 107),Z869,Z869⟩,⟨Z1757,Z6260,Z1757,Z1757⟩,⟨(R u126 Z2818 126),Z7266,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4614 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4931,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),(R Z5684 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6600,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7691 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5252 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R (R Z5812 u43 43) u107 107) u124 124),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2306,Z6873,Z2306,Z2306⟩,Z3521⟩,⟨⟨Z635,(R Z5380 u124 124),Z635,Z635⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6064 u28 28),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2613,(R Z7087 u74 74),Z2613,Z2613⟩,Z4243⟩,⟨⟨(R u84 Z906 84),(R Z5509 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1791 u43 43),Z6374,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2872 u127 127),(R (R Z7357 u28 28) u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4709⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z999 84),Z5559,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1888,(R Z6430 u104 104),Z1888,Z1888⟩,⟨(R u57 Z2947 57),Z7535,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z270,(R Z4989 u124 124),Z270,Z270⟩,⟨(R Z1203 u20 20),(R (R Z5721 u43 43) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2054,Z6700,Z2054,Z2054⟩,⟨Z3352,(R Z7742 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z456,(R Z5301 u124 124),Z456,Z456⟩,⟨Z1391,Z5863,Z1391,Z1391⟩,⟨(R (R Z2449 u79 79) u107 107),Z6918,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3649⟩,⟨⟨(R u7 Z725 7),(R (R Z5422 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R Z6148 u74 74),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7133 u28 28) u74 74),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R (R Z4388 u43 43) u107 107)⟩⟩,⟨⟨⟨Z35,Z4851,Z35,Z35⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5608 u43 43) u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1920,Z6500,Z1920,Z1920⟩,⟨(R u121 Z2964 121),Z7597,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5045 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1225 84),(R (R Z5758 u43 43) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6819 u28 28) u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3390,(R Z7767 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z543 u107 107),Z5330,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1459,Z5986,Z1459,Z1459⟩,⟨(R u57 Z2509 57),Z6986,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3821⟩,⟨⟨(R u1 Z814 1),(R Z5447 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z6210,Z1723,Z1723⟩,⟨(R Z2769 u85 85),Z7221,(R Z2769 u85 85),(R Z2769 u85 85)⟩,(R (R Z4520 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4874 u43 43) u107 107) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5657 u100 100),Z1114,Z1114⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6550 u28 28) u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7651 u28 28) u85 85),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5220 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5794 u43 43) u107 107) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z6849,Z2259,Z2259⟩,⟨Z3449,Z7793,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z591 80),Z5363,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u63 Z1560 63),Z6020,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2556,Z7026,Z2556,Z2556⟩,Z4084⟩,⟨⟨(R Z885 u20 20),Z5481,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1761 u100 100),Z6272,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2827 63),(R Z7308 u85 85),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4641 u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4944,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1146 7),(R Z5690 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6614,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3304 126),Z7697,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5266 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1352,(R Z5821 u124 124),Z1352,Z1352⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6885 u74 74),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3546⟩,⟨⟨(R Z649 u79 79),(R (R Z5386 u43 43) u107 107),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z6082 u104 104),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7092 u74 74),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R Z4267 u100 100)⟩,⟨⟨Z910,Z5517,Z910,Z910⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6384 u104 104),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2877 u127 127),Z7367,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4724 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4811 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5568,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1897,Z6448,Z1897,Z1897⟩,⟨(R u121 Z2951 121),(R (R Z7568 u28 28) u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z287,Z5013,Z287,Z287⟩,⟨(R Z1207 u20 20),Z5734,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2091 57),Z6725,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3359,(R Z7748 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z460,Z5307,Z460,Z460⟩,⟨(R u84 Z1422 84),Z5954,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z6922 u28 28),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z3665⟩,⟨⟨(R u80 Z798 80),Z5427,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1689 65),(R Z6160 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,(R Z7142 u74 74),Z2719,Z2719⟩,Z4405⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4859 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R Z5630 u124 124),Z1030,Z1030⟩,⟨Z1924,Z6512,Z1924,Z1924⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7618 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z308 7),Z5051,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,Z5770,Z1235,Z1235⟩,⟨Z2164,Z6833,Z2164,Z2164⟩,⟨Z3417,Z7772,Z3417,Z3417⟩⟩,⟨⟨Z548,Z5345,Z548,Z548⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5996,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2521 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3866⟩,⟨⟨(R u1 Z827 1),Z5457,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1732,Z6220,Z1732,Z1732⟩,⟨(R u126 Z2803 126),Z7242,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4543⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5668 u100 100),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6560 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z3200 126),(R Z7659 u85 85),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z335 7),Z5230,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,(R (R Z5799 u43 43) u107 107),Z1282,Z1282⟩,⟨Z2281,Z6855,Z2281,Z2281⟩,⟨Z3498,(R Z7823 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z615,Z5369,Z615,Z615⟩,⟨Z1574,(R Z6032 u74 74),Z1574,Z1574⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7044 u74 74),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4189⟩,⟨⟨(R u84 Z894 84),Z5490,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,Z6350,Z1765,Z1765⟩,⟨(R u63 Z2840 63),(R Z7322 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4950 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5699 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z6632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3317,(R Z7707 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z405 1),Z5273,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5829,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2336,(R Z6890 u74 74),Z2336,Z2336⟩,Z3609⟩,⟨⟨Z657,(R Z5395 u124 124),Z657,Z657⟩,⟨(R u80 Z1638 80),(R Z6104 u74 74),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2646 116),(R (R Z7107 u74 74) u85 85),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4284⟩,⟨⟨(R Z940 u20 20),(R Z5527 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1820,Z6398,Z1820,Z1820⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7385,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,Z4746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33635 ok33635)
