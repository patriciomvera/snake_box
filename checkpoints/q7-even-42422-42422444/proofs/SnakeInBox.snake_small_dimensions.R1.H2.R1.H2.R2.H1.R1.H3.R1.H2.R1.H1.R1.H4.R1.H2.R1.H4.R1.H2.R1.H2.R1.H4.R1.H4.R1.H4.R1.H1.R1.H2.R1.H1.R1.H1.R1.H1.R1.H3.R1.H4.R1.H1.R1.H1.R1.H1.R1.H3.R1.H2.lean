import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28498 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102261695397899) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 123158187999296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130305886871749) (lf 7305577260705321746440) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007261) (lf 7969849215037097885734) (lf 2007261) (lf 2007261))) (node (node (lf 1663115) (lf 810733701544968220) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 9150503900445091135552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330671253) (lf 7969885227341442498568) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162411) (lf 8191246185913173721150) (lf 3162411) (lf 3162411))) (node (node (lf 14295408787) (lf 8265060171711282511912) (lf 14295408787) (lf 14295408787)) (node (lf 3557187621) (lf 1080987063388242016) (lf 3557187621) (lf 3557187621)) (node (lf 6913040483) (lf 7453367388276404027404) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 12819095707) (lf 1035922479409578028) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 134705745002532) (lf 14161633475) (lf 14161633475)) (node (lf 62129856716849) (lf 7453223280784909303834) (lf 62129856716849) (lf 62129856716849)) (lf 774711497837576203))) (node (node (node (lf 1335435) (lf 1035940071326973963) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 14227898452) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898083468) (lf 7674539163777948139528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3482023) (lf 8191327237512327004198) (lf 3482023) (lf 3482023))) (node (node (lf 139275) (lf 864776896133988380) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 1008918473160179788) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 1044957168468213768) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178809) (lf 1044943978355015748) (lf 3178809) (lf 3178809))) (node (node (lf 10256777031044682629126) (lf 92366091092008) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 171531867521064) (lf 1117024657037197418) (lf 171531867521064) (lf 171531867521064)) (node (lf 135805726957799) (lf 7453160227091591118868) (lf 135805726957799) (lf 135805726957799)) (lf 3506539)) (node (node (lf 1581201) (lf 837768493851426868) (lf 1581201) (lf 1581201)) (node (lf 116561454579844) (lf 134705745051690) (lf 116561454579844) (lf 116561454579844)) (node (lf 1085498367919587504) (lf 8781505947684724785178) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 954857688062918700))) (node (node (node (lf 9463472261) (lf 126452897726550) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 15435874404) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965261) (lf 8191102041038283653128) (lf 7583965261) (lf 7583965261)) (node (lf 3293455) (lf 7674755355251759988778) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 1080949679992897564) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 1080980466318360660) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122060556353690) (lf 7453160222693544607756) (lf 122060556353690) (lf 122060556353690)) (node (lf 3211591) (lf 8781623065464292442182) (lf 3211591) (lf 3211591))) (node (node (lf 10404224881745549475850) (lf 105564659515436) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 102816283967642) (lf 1103512759717183496) (lf 102816283967642) (lf 102816283967642)) (node (lf 136905372803303) (lf 7674755343157132083220) (lf 136905372803303) (lf 136905372803303)) (lf 3449251)) (node (node (lf 12013887651) (lf 954862083760619572) (lf 12013887651) (lf 12013887651)) (node (lf 5973270597) (lf 1103512763341062206) (lf 5973270597) (lf 5973270597)) (node (lf 2023603) (lf 7969741127546529169444) (lf 2023603) (lf 2023603)) (lf 1008905281637974068))) (node (node (node (lf 1237127) (lf 126450951569419) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 8855392020763685584954) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 8781442887394336833544) (lf 5704933395) (lf 5704933395)) (node (lf 3375389) (lf 8191246178216592326704) (lf 3375389) (lf 3375389))) (node (node (lf 1204243) (lf 9150395800859894513704) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 123152013983830) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332690001951) (lf 7010528436916257636364) (lf 53332690001951) (lf 53332690001951)) (lf 3244369)) (node (node (lf 86322065875085) (lf 9150503889449974857772) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 1103500665894404116) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906480301) (lf 7453340372176197894166) (lf 15906480301) (lf 15906480301)) (lf 3473791)) (node (node (lf 99517145063557) (lf 98963160858676) (lf 99517145063557) (lf 99517145063557)) (node (lf 12175328513094792527882) (lf 134705745363024) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 7674755351953225105444) (lf 8121147479) (lf 8121147479)) (lf 15033171979)))) (node (node (node (node (lf 286739) (lf 105558888153099) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 131954281152576) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 6272568599774962565128) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449862207) (lf 7969876236634862157862) (lf 7449862207) (lf 7449862207))) (node (node (lf 81000833945388945089052676) (lf 116558702215196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 9150539929242110165056) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 7674755336560062316552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309867) (lf 7969903271426765963326) (lf 3309867) (lf 3309867))) (node (node (lf 14295474325) (lf 954855486690852904) (lf 14295474325) (lf 14295474325)) (node (lf 99517816152213) (lf 9150621011627589025888) (lf 99517816152213) (lf 99517816152213)) (node (lf 15504007331) (lf 7969885229540465754124) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 14966841503) (lf 102266661453876) (lf 14966841503) (lf 14966841503)) (node (lf 6778560579) (lf 1103492970520854566) (lf 6778560579) (lf 6778560579)) (node (lf 202317723467824) (lf 8191102050933888303130) (lf 202317723467824) (lf 202317723467824)) (lf 11275427880))) (node (node (node (lf 1597603) (lf 116557292945492) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 136353669906516) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449747535) (lf 7231862342004387381256) (lf 7449747535) (lf 7449747535)) (node (lf 3227913) (lf 7969786166841337839658) (lf 3227913) (lf 3227913))) (node (node (lf 81605370723245044590002182) (lf 918820093004709916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1008918473831350348) (lf 16040452267) (lf 16040452267)) (node (lf 8120901717) (lf 6124985642184786214924) (lf 8120901717) (lf 8120901717)) (node (lf 3309881) (lf 8191327254005001420868) (lf 3309881) (lf 3309881))) (node (node (lf 1777815) (lf 8855473075661373751336) (lf 1777815) (lf 1777815)) (node (lf 32439015923739) (lf 1103472077786349576) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108608413863) (lf 7674584206371291693076) (lf 128108608413863) (lf 128108608413863)) (lf 3375473)) (node (node (lf 1008911880251736208) (lf 864790091615698996) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5839052867) (lf 1103492971191943216) (lf 5839052867) (lf 5839052867)) (node (lf 958563) (lf 7969885237237047148570) (lf 958563) (lf 958563)) (lf 94564711235595))) (node (node (node (lf 10000375941) (lf 123152013983755) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 15435907174) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298487312) (lf 7231889363602151653384) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227925) (lf 8781559999676346351658) (lf 3227925) (lf 3227925))) (node (node (lf 5435957257) (lf 94569274638376) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 8855446078252865290324) (lf 132503030849709) (lf 132503030849709)) (node (lf 1843421) (lf 7010456379322219577356) (lf 1843421) (lf 1843421)) (node (lf 3408201) (lf 1044953874765119568) (lf 3408201) (lf 3408201))) (node (node (lf 12550643867) (lf 123156845821996) (lf 12550643867) (lf 12550643867)) (node (lf 4362592287) (lf 1103473177566429196) (lf 4362592287) (lf 4362592287)) (node (lf 136355549880550) (lf 7453178242589612261398) (lf 136355549880550) (lf 136355549880550)) (lf 3219847)) (node (node (lf 55528357404707) (lf 9150539922645040398388) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973270537) (lf 1103503967650562116) (lf 5973270537) (lf 5973270537)) (node (lf 1108019663920054450) (lf 7969786163542802956324) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 98963160465419))) (node (node (node (lf 9740061023700435124228) (lf 136348502524010) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351104630041640972) (lf 1008908578226700346) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728707) (lf 7674701293364533772296) (lf 1728707) (lf 1728707)) (node (lf 3490077) (lf 7969930285327948841008) (lf 3490077) (lf 3490077))) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 1117015860944044118) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1843297) (lf 7674611223571009454092) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 990878240020267148) (lf 8486457131592242069548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 1103490770423824406) (lf 4765294659) (lf 4765294659)) (node (lf 7584211051) (lf 7453367393773962166294) (lf 7584211051) (lf 7584211051)) (lf 10470121500)) (node (node (lf 774711505958748292) (lf 1116991671688314932) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388921925) (lf 134705745428568) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 1044953871812329508) (lf 16712130791) (lf 16712130791)) (lf 1138788)))) (node (node (node (node (lf 1138821) (lf 105560230330379) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 123158993305676) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 7453160220494521352200) (lf 130306155323533) (lf 130306155323533)) (node (lf 3162371) (lf 8191246172719034187814) (lf 3162371) (lf 3162371))) (node (node (lf 112711552868493) (lf 126454307012636) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 1008911876761583680) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 8781559980984648679432) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522861) (lf 1044949475510583358) (lf 3522861) (lf 3522861))) (node (node (lf 99516339626117) (lf 1008898681950879784) (lf 99516339626117) (lf 99516339626117)) (node (lf 134152566636692) (lf 126450951569508) (lf 134152566636692) (lf 134152566636692)) (node (lf 1603345245796859940) (lf 7969903243938975268876) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3359079)) (node (node (lf 1843359) (lf 12080300084) (lf 1843359) (lf 1843359)) (node (lf 6778626117) (lf 1103512761730449446) (lf 6778626117) (lf 6778626117)) (node (lf 132507192074449) (lf 7453250302382673575962) (lf 132507192074449) (lf 132507192074449)) (lf 92368037249064))) (node (node (node (lf 1409359877) (lf 116554944118795) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289417) (lf 868438) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989319) (lf 7969732104954111623176) (lf 6375989319) (lf 6375989319)) (node (lf 3195149) (lf 7969849217236121141290) (lf 3195149) (lf 3195149))) (node (node (lf 1433745) (lf 9150539909450900865052) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1117004865827799116) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 7231790286609372577804) (lf 16711885013) (lf 16711885013)) (node (lf 3522875) (lf 7969903275824812474438) (lf 3522875) (lf 3522875))) (node (node (lf 14563844233) (lf 7527082324569524437036) (lf 14563844233) (lf 14563844233)) (node (lf 1414162721943142426) (lf 1103486371437723656) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143297191) (lf 6494019607249497178132) (lf 131407143297191) (lf 131407143297191)) (lf 3482023)) (node (node (lf 2886000675) (lf 8265060178308352278580) (lf 2886000675) (lf 2886000675)) (node (lf 56630151012419) (lf 1103512762401538096) (lf 56630151012419) (lf 56630151012419)) (node (lf 811059) (lf 8191264180520473935898) (lf 811059) (lf 811059)) (lf 12080701492))) (node (node (node (lf 13221666949) (lf 126452897726564) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 16643981418) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131956429430988) (lf 7969759126551875895304) (lf 131956429430988) (lf 131956429430988)) (node (lf 3227927) (lf 7969849220534656024624) (lf 3227927) (lf 3227927))) (node (node (lf 11879456909) (lf 774711501998358568) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766697) (lf 1080980466318475348) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101305045) (lf 8781343810401557757964) (lf 15101305045) (lf 15101305045)) (node (lf 3195211) (lf 1071984269159415896) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 131952938975276) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 1103500665357533196) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136355549880488) (lf 6494019608349008805910) (lf 136355549880488) (lf 136355549880488)) (lf 3441021)) (node (node (lf 55528894341157) (lf 98963160743988) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352457) (lf 1103500669249847366) (lf 5973352457) (lf 5973352457)) (node (lf 958549) (lf 7969849213937586257956) (lf 958549) (lf 958549)) (lf 12886007872))) (node (node (node (lf 1138699) (lf 7822194192156302082076) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 1116994970223149114) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972254741) (lf 7453367386077380771848) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227941) (lf 7453367415764194721854) (lf 3227941) (lf 3227941))) (node (node (lf 14161207443) (lf 126455112319016) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 136347495727190) (lf 1466419) (lf 1466419)) (node (lf 123710025179345) (lf 7674638245168773726220) (lf 123710025179345) (lf 123710025179345)) (lf 3408215)) (node (node (lf 4228112407) (lf 94564711579692) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 1103490770692259866) (lf 6644359235) (lf 6644359235)) (node (lf 7449960551) (lf 7969885235038023893014) (lf 7449960551) (lf 7449960551)) (lf 1008892087498440732)) (node (node (lf 10846892702916925472774) (lf 123157785346106) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1495239061920104516) (lf 5534653800828964536328) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905775456473) (lf 7453277330577507614758) (lf 136905775456473) (lf 136905775456473)) (lf 16107233392)))) (node (node (node (node (lf 1204359) (lf 1008918473160097803) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 131955086458956) (lf 26940786647049) (lf 26940786647049)) (node (lf 8117504253868195217548) (lf 6272586614173472079880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3252619) (lf 1044946175365038118) (lf 3252619) (lf 3252619))) (node (node (lf 7526974222789667537028) (lf 837755299309240348) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 8265096220299510841420) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 8781587002582412951560) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260721) (lf 8781623061066245931070) (lf 3260721) (lf 3260721))) (node (node (lf 1252017190627065862) (lf 1116985074618384424) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8120705065) (lf 136347495776356) (lf 8120705065) (lf 8120705065)) (node (lf 13208400242012121219110) (lf 7969930265536739541004) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359083)) (node (node (lf 1843357) (lf 12080463924) (lf 1843357) (lf 1843357)) (node (lf 117111747289221) (lf 909820591069544490) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507057856689) (lf 8191147086930162090010) (lf 132507057856689) (lf 132507057856689)) (lf 92368305733672))) (node (node (node (lf 2483134469) (lf 116555346771979) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 126458870415456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465229) (lf 7305658325498614562824) (lf 5436465229) (lf 5436465229)) (node (lf 3162383) (lf 7453376411968333201450) (lf 3162383) (lf 3162383))) (node (node (lf 1433735) (lf 1008892085552283676) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 1008922871206690900) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832722075) (lf 7969660049559096819724) (lf 14832722075) (lf 14832722075)) (node (lf 3350935) (lf 1044949476047454278) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 810742497637990444) (lf 32437673631771) (lf 32437673631771)) (node (lf 855786745484361882) (lf 1103496267042521096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8781695141208057757862) (lf 7453340371076686266388) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3252619)) (node (node (lf 15235063971) (lf 8855355988668131672116) (lf 15235063971) (lf 15235063971)) (node (lf 126457193447558) (lf 1103492972131467326) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007251) (lf 1044953871141240858) (lf 2007251) (lf 2007251)) (lf 954862086109429812))) (node (node (node (lf 188423) (lf 131948912345099) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 864793390150582330) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131956429430928) (lf 7674638242969750470664) (lf 131956429430928) (lf 131956429430928)) (node (lf 3195163) (lf 7969876242132420296752) (lf 3195163) (lf 3195163))) (node (node (lf 14026940553) (lf 810740297675210792) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607917) (lf 9150621005030519259220) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832803997) (lf 7969732107153134878732) (lf 14832803997) (lf 14832803997)) (lf 3440973)) (node (node (lf 1279038238836817932) (lf 7822338316140471222316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565935485086) (lf 1103489670777962516) (lf 105565935485086) (lf 105565935485086)) (node (lf 1630363545428901930) (lf 7969786155846221561878) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359103)) (node (node (lf 99517145063587) (lf 1008905279691817012) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 1103496271471706186) (lf 1663051) (lf 1663051)) (node (lf 2007221) (lf 7453376408669798318116) (lf 2007221) (lf 2007221)) (lf 14228217940))) (node (node (node (lf 614411) (lf 7527082315773431414812) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 7822338327135587500096) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308434414017740820) (lf 1044942874816839688) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227943) (lf 8781532989073698357310) (lf 3227943) (lf 3227943))) (node (node (lf 10182836931262867980292) (lf 837761896781660200) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 136347495776342) (lf 12148170899) (lf 12148170899)) (node (lf 15101305041) (lf 7453340366678639755276) (lf 15101305041) (lf 15101305041)) (lf 3318163)) (node (node (lf 1302679) (lf 9150593961442522431532) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 1103489671851704356) (lf 15235326147) (lf 15235326147)) (node (lf 16108085422) (lf 8191291199919214952470) (lf 16108085422) (lf 16108085422)) (lf 85770967531548)) (node (node (lf 96218610196643) (lf 136351925076026) (lf 96218610196643) (lf 96218610196643)) (node (lf 1495239061920055308) (lf 7305541231908302716936) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1121531563521933528) (lf 1044931881713664038) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 16644137080))))) (node (node (node (node (node (lf 286725) (lf 1080966172666970123) (lf 286725) (lf 286725)) (node (lf 1035920284480454790) (lf 12885721152) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 7453151213295266594824) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941725) (lf 7305793449980110340134) (lf 1941725) (lf 1941725))) (node (node (lf 1155085) (lf 810733701947621404) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 8265096213702441074752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 8191246156226359771144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195179) (lf 1044943977952362558) (lf 3195179) (lf 3195179))) (node (node (lf 99516339626131) (lf 918826689671823400) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187605) (lf 1117015860944076896) (lf 3557187605) (lf 3557187605)) (node (lf 7181475939) (lf 7969876222341210996748) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 14966579355) (lf 8855473077860397006892) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1103478676869480486) (lf 15235375299) (lf 15235375299)) (node (lf 202317723713616) (lf 7010510430214329516058) (lf 202317723713616) (lf 202317723713616)) (lf 774711504212951080))) (node (node (node (lf 1597579) (lf 112157300195339) (lf 1597579) (lf 1597579)) (node (lf 128104447402149) (lf 126458065109076) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465227) (lf 7969687068957837836296) (lf 5436465227) (lf 5436465227)) (node (lf 3383707) (lf 1044953871946547238) (lf 3383707) (lf 3383707))) (node (node (lf 253969) (lf 864776897073512476) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 112157300277324) (lf 16040468655) (lf 16040468655)) (node (lf 8120901719) (lf 5534689831825006821388) (lf 8120901719) (lf 8120901719)) (node (lf 3211577) (lf 7969930296323065118788) (lf 3211577) (lf 3211577))) (node (node (lf 86871553228934) (lf 1080956277062664232) (lf 86871553228934) (lf 86871553228934)) (node (lf 1405189058732654632) (lf 1103458883646619656) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 131407277777095) (lf 7453178241490100633620) (lf 131407277777095) (lf 131407277777095)) (lf 3539307)) (node (node (lf 1843345) (lf 7822284277342989189172) (lf 1843345) (lf 1843345)) (node (lf 954875284410613892) (lf 1103489672657010736) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1085498367919390896) (lf 7453367395972985421850) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 954857684640038923))) (node (node (node (lf 10000343173) (lf 126450683002891) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 868452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 1044926382142177288) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326223) (lf 7969903260431649685546) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 1116978477548732444) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 1117009263874195540) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122060556288154) (lf 8781325796003048243212) (lf 122060556288154) (lf 122060556288154)) (node (lf 3227975) (lf 1044957172628963398) (lf 3227975) (lf 3227975))) (node (node (lf 10404224882845061103626) (lf 112161729380396) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855786745484361882) (lf 666609718516678668) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 132506789404841) (lf 7969903248337021779988) (lf 132506789404841) (lf 132506789404841)) (lf 3473785)) (node (node (lf 15235113123) (lf 8486457135990288580660) (lf 15235113123) (lf 15235113123)) (node (lf 4765294601) (lf 1103490773510832196) (lf 4765294601) (lf 4765294601)) (node (lf 1859795) (lf 7453250307880231714852) (lf 1859795) (lf 1859795)) (lf 98965107015732))) (node (node (node (lf 1368199) (lf 1117019159478976523) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 9150539925943575281722) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 7231979435594699227144) (lf 1745107) (lf 1745107)) (node (lf 3391773) (lf 7674755358550294872112) (lf 3391773) (lf 3391773))) (node (node (lf 1543675923) (lf 102265856147496) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 1035951066443415638) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376054863) (lf 7231889365801174908940) (lf 6376054863) (lf 6376054863)) (lf 3342673)) (node (node (lf 10537312397) (lf 954857684774584364) (lf 10537312397) (lf 10537312397)) (node (lf 12953575601) (lf 1103503964429336596) (lf 12953575601) (lf 12953575601)) (node (lf 131957301805228) (lf 7969849206241004863510) (lf 131957301805228) (lf 131957301805228)) (lf 3506559)) (node (node (lf 99517413499013) (lf 1080962874132430900) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980291) (lf 1071971068376105040) (lf 13758980291) (lf 13758980291)) (node (lf 974951) (lf 1044946175230820388) (lf 974951) (lf 974951)) (lf 15033524320)))) (node (node (node (node (lf 548883) (lf 1008911876090232843) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 136352327729216) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 6493929528659879837704) (lf 130306155323589) (lf 130306155323589)) (node (lf 210014640652382) (lf 7453376409769309945894) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 81000834017446539126980612) (lf 10469687324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 105559827857472) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 7969903241739952013320) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3375405) (lf 1044946176975650878) (lf 3375405) (lf 3375405))) (node (node (lf 12147925125) (lf 954855487093506088) (lf 12147925125) (lf 12147925125)) (node (lf 134152566751396) (lf 1080987063388291168) (lf 134152566751396) (lf 134152566751396)) (node (lf 1603345245797105732) (lf 8191246158425383026700) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3457381)) (node (node (lf 1302685) (lf 105565196386356) (lf 1302685) (lf 1302685)) (node (lf 46734412128323) (lf 1103496269055787046) (lf 46734412128323) (lf 46734412128323)) (node (lf 132507192107241) (lf 7010528444612839030810) (lf 132507192107241) (lf 132507192107241)) (lf 954855489039663144))) (node (node (node (lf 7158066364012550996100) (lf 116554004594699) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 15033172054) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302214727) (lf 7305649318299359805448) (lf 5302214727) (lf 5302214727)) (node (lf 3260681) (lf 7231979454286396899370) (lf 3260681) (lf 3260681))) (node (node (lf 1187979) (lf 9150503880653881835548) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 9150593979034708475980) (lf 12819226791) (lf 12819226791)) (node (lf 8120967257) (lf 6272559594774731063308) (lf 8120967257) (lf 8120967257)) (node (lf 3359035) (lf 1044953873959813188) (lf 3359035) (lf 3359035))) (node (node (lf 14563860617) (lf 1080956277062713384) (lf 14563860617) (lf 14563860617)) (node (lf 1414164371814629418) (lf 1103473177297993736) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407143526599) (lf 7969732111551181389844) (lf 131407143526599) (lf 131407143526599)) (lf 3408241)) (node (node (lf 1335331) (lf 9150449850652492824628) (lf 1335331) (lf 1335331)) (node (lf 6912860231) (lf 1103496269726875696) (lf 6912860231) (lf 6912860231)) (node (lf 974947) (lf 8191246166121964421146) (lf 974947) (lf 974947)) (lf 94567328940076))) (node (node (node (lf 11074117765) (lf 1035951066443415563) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 131956831289446) (lf 102816082665643) (lf 102816082665643)) (node (lf 132506252353741) (lf 7305676339897124077576) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293461) (lf 1044953872214982698) (lf 3293461) (lf 3293461))) (node (node (lf 5436219409) (lf 7822194198753371848744) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783081) (lf 9150593983432754987092) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810645) (lf 7305604284502109274124) (lf 1810645) (lf 1810645)) (node (lf 3457353) (lf 8781623070961850581072) (lf 3457353) (lf 3457353))) (node (node (lf 12550660251) (lf 11543543852) (lf 12550660251) (lf 12550660251)) (node (lf 11732417495893935505438) (lf 1103489670241091596) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117024664621465768) (lf 7453223278585886048278) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3375485)) (node (node (lf 29140078370853) (lf 1008905279020646452) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973352517) (lf 134705745264708) (lf 5973352517) (lf 5973352517)) (node (lf 2007157) (lf 7231979450987862016036) (lf 2007157) (lf 2007157)) (lf 1116991671687872519))) (node (node (node (lf 11342520453) (lf 92369446043676) (lf 11342520453) (lf 11342520453)) (node (lf 97318390292645) (lf 9150593969139103825978) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 7969849198544423469064) (lf 1728659) (lf 1728659)) (node (lf 3522845) (lf 8191327243009885143088) (lf 3522845) (lf 3522845))) (node (node (lf 10403094675) (lf 11274993704) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 126450683117654) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1585320401457315920) (lf 7969759128750899150860) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473749)) (node (node (lf 1302559) (lf 954857686116761644) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1103492969447112726) (lf 5033730115) (lf 5033730115)) (node (lf 7584211047) (lf 7674728322658879438870) (lf 7584211047) (lf 7584211047)) (lf 918820090991050763)) (node (node (lf 810740302977712260) (lf 9150666023434607001652) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388921869) (lf 1103512765085892696) (lf 44535388921869) (lf 44535388921869)) (node (lf 16645021926) (lf 7453250308979743342630) (lf 16645021926) (lf 16645021926)) (lf 15436144742)))) (node (node (node (node (lf 1204357) (lf 1080969471201902603) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 13691027532) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 7969669054559328321544) (lf 121509793800333) (lf 121509793800333)) (node (lf 3187075) (lf 7674755353052736733222) (lf 3187075) (lf 3187075))) (node (node (lf 112711552835717) (lf 10469851164) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 9150593972437638709312) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 7969930263337716285448) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178801) (lf 8781587032269226901566) (lf 3178801) (lf 3178801))) (node (node (lf 117110136348821) (lf 92365688324136) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362510377) (lf 1080990361923141732) (lf 4362510377) (lf 4362510377)) (node (lf 1892455) (lf 8191264172823892541452) (lf 1892455) (lf 1892455)) (lf 3408231)) (node (node (lf 15101075615) (lf 123157382692916) (lf 15101075615) (lf 15101075615)) (node (lf 6778691653) (lf 855777395541000234) (lf 6778691653) (lf 6778691653)) (node (lf 132507192074417) (lf 7674611231267590848538) (lf 132507192074417) (lf 132507192074417)) (lf 92365687947275))) (node (node (node (lf 2483101701) (lf 1035944471588290644) (lf 2483101701) (lf 2483101701)) (node (lf 792726454291169416) (lf 16107044950) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731143) (lf 6272640657369000624136) (lf 7449731143) (lf 7449731143)) (node (lf 3244301) (lf 8781505956480817807402) (lf 3244301) (lf 3244301))) (node (node (lf 1302667) (lf 85769021210652) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 1035940071595622476) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950553) (lf 7305577262904345001996) (lf 16711950553) (lf 16711950553)) (node (lf 3211583) (lf 8781560015069509140550) (lf 3211583) (lf 3211583))) (node (node (lf 1777801) (lf 7822230229749414133804) (lf 1777801) (lf 1777801)) (node (lf 105015911276715) (lf 1103489669972656136) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805189808295) (lf 7453250299084138692628) (lf 135805189808295) (lf 135805189808295)) (lf 3506545)) (node (node (lf 11208532131) (lf 918833286741590068) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 1103489673596534846) (lf 56630687948871) (lf 56630687948871)) (node (lf 13651122103079349665842) (lf 1044946174559731738) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 12080021515))) (node (node (node (lf 13221798021) (lf 126450683117579) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 136355548954736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123159329734800) (lf 7231916385199915925512) (lf 123159329734800) (lf 123159329734800)) (node (lf 3277079) (lf 7305793455477668479024) (lf 3277079) (lf 3277079))) (node (node (lf 14026940557) (lf 9150359772062875484200) (lf 14026940557) (lf 14026940557)) (node (lf 97318390276241) (lf 1117009263874310228) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101305037) (lf 7305649320498383061004) (lf 15101305037) (lf 15101305037)) (lf 3244363)) (node (node (lf 15944730714125) (lf 136350985551916) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935583406) (lf 134705744805900) (lf 105565935583406) (lf 105565935583406)) (node (lf 61030076604459) (lf 7453250300183650320406) (lf 61030076604459) (lf 61030076604459)) (lf 3473789)) (node (node (lf 88253503491431971867082756) (lf 1080962874132316212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477229061658427460) (lf 1103503967784779846) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 958517) (lf 7305793448880598712356) (lf 958517) (lf 958517)) (lf 12885426187))) (node (node (node (lf 106507) (lf 774704904928591900) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 9150620990736868098106) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308436063486623812) (lf 7674728314962298044424) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3309861) (lf 7674728344649111994430) (lf 3309861) (lf 3309861))) (node (node (lf 12013756563) (lf 11275157544) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 126450951569494) (lf 3959857203) (lf 3959857203)) (node (lf 15101321433) (lf 7969786150348663422988) (lf 15101321433) (lf 15101321433)) (lf 3424599)) (node (node (lf 6375596055) (lf 94565114232876) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1103492969715548186) (lf 13356277955) (lf 13356277955)) (node (lf 110620845065368920025317422) (lf 7674755344256643710998) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1008892084880637963)) (node (node (lf 88859811084653856798556166) (lf 12483067962) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12248998395249496195084) (lf 5682227753418909384712) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1121531563521933528) (lf 7674638259462424887334) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 16107044875)))) (node (node (node (node (lf 1335431) (lf 1008918476045942860) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 136353133035596) (lf 2751766537) (lf 2751766537)) (node (lf 8707800064226900869260) (lf 6493947543058389352456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3293443) (lf 8781559997477323096102) (lf 3293443) (lf 3293443))) (node (node (lf 7527046280383705464964) (lf 837755299711893532) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 954875277900152908) (lf 7449600047) (lf 7449600047)) (node (lf 5973401685) (lf 8191327221019652587528) (lf 5973401685) (lf 5973401685)) (node (lf 3309873) (lf 1071984267414585406) (lf 3309873) (lf 3309873))) (node (node (lf 10256777031044682629126) (lf 1008898682219397160) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 171528109326376) (lf 1117024657037197412) (lf 171528109326376) (lf 171528109326376)) (node (lf 13208400238163494748198) (lf 8191327223218675843084) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391851)) (node (node (lf 12953297041) (lf 131953475846196) (lf 12953297041) (lf 12953297041)) (node (lf 116561924366530) (lf 1103492970789290026) (lf 116561924366530) (lf 116561924366530)) (node (lf 132507057660081) (lf 7305766421785276301338) (lf 132507057660081) (lf 132507057660081)) (lf 1080956278606266408))) (node (node (node (lf 4630618117) (lf 1117009264881107028) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915957384) (lf 15033253984) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62127843434573) (lf 7453232278088559411208) (lf 62127843434573) (lf 62127843434573)) (node (lf 3211535) (lf 7674737340853250474026) (lf 3211535) (lf 3211535))) (node (node (lf 1433759) (lf 8855446047466539712540) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 116554944135252) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966939803) (lf 8191020978444014092300) (lf 14966939803) (lf 14966939803)) (node (lf 3408193) (lf 8781587036667273412678) (lf 3408193) (lf 3408193))) (node (node (lf 32437673615379) (lf 8486313016404165951532) (lf 32437673615379) (lf 32437673615379)) (node (lf 104466155454634) (lf 1103500665089097736) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076843046387410583718) (lf 7453367392674450538516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375481)) (node (node (lf 11476983971) (lf 9150503893848021368884) (lf 11476983971) (lf 11476983971)) (node (lf 15436669062) (lf 936853183950094398) (lf 15436669062) (lf 15436669062)) (node (lf 2007219) (lf 8781650062872800903194) (lf 2007219) (lf 2007219)) (lf 954862082686615563))) (node (node (node (lf 319495) (lf 136348502524004) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 954865382295502906) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7969786148149640167432) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 7453376415266868084784) (lf 3244315) (lf 3244315))) (node (node (lf 1450129) (lf 8264952085320225423400) (lf 1450129) (lf 1450129)) (node (lf 132503030833297) (lf 1080980466318524500) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832738461) (lf 7010510422517748121612) (lf 14832738461) (lf 14832738461)) (lf 3457357)) (node (node (lf 156132597465100) (lf 918828887755554860) (lf 156132597465100) (lf 156132597465100)) (node (lf 105015844126878) (lf 1103490770289606676) (lf 105015844126878) (lf 105015844126878)) (node (lf 1630361895557480490) (lf 8191147084731138834454) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3383707)) (node (node (lf 99517413499043) (lf 8855446060660679245876) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175202411205714526218) (lf 972891876573773904) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023543) (lf 7674737337554715590692) (lf 2023543) (lf 2023543)) (lf 1106006))) (node (node (node (lf 1155211) (lf 7822230220953321111580) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 8265060184905422045248) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486509076) (lf 8781532959386884407304) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260711) (lf 7453376422963449479230) (lf 3260711) (lf 3260711))) (node (node (lf 10182981046450943836164) (lf 8855274917277769089064) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 1117024657037197398) (lf 12550824099) (lf 12550824099)) (node (lf 15101272273) (lf 7674701295563557027852) (lf 15101272273) (lf 15101272273)) (lf 3375457)) (node (node (lf 1564831) (lf 1035922479141126188) (lf 1564831) (lf 1564831)) (node (lf 13624729795) (lf 1103490771363348516) (lf 13624729795) (lf 13624729795)) (node (lf 131957436235950) (lf 8191327228716233981974) (lf 131957436235950) (lf 131957436235950)) (lf 85769020735499)) (node (node (lf 127004935774371) (lf 112163071557696) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724082885) (lf 7453115184498247565320) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905574121688) (lf 7231979452087373643814) (lf 136905574121688) (lf 136905574121688)) (lf 918836583665713163))))) (node (node (node (node (node (lf 155659) (lf 918839882200645643) (lf 155659) (lf 155659)) (node (lf 1035923583082487942) (lf 126456722931776) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793849485) (lf 7674512142180183867400) (lf 121509793849485) (lf 121509793849485)) (node (lf 16376496348) (lf 7453367402570055188518) (lf 16376496348) (lf 16376496348))) (node (node (lf 42334217805837) (lf 9150395794262824747036) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 954868680830386240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 1044943974328483848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244331) (lf 8781541996272953114686) (lf 3244331) (lf 3244331))) (node (node (lf 117110136283283) (lf 954855485751328808) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072917) (lf 1035951066711900256) (lf 3557072917) (lf 3557072917)) (node (lf 7181492323) (lf 7453376395475658784780) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 12819095703) (lf 1116987273641803820) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1103489671985922086) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 202317723713584) (lf 7453232287984164061210) (lf 202317723713584) (lf 202317723713584)) (lf 11275395112))) (node (node (node (lf 1335443) (lf 1080976068271767563) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 14227947604) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465223) (lf 6125057697579801018376) (lf 5436465223) (lf 5436465223)) (node (lf 3178761) (lf 8781623047872106397734) (lf 3178761) (lf 3178761))) (node (node (lf 385041) (lf 864776897476165660) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 1008918473428697164) (lf 11745452199) (lf 11745452199)) (node (lf 6510288981) (lf 5682263784414951669772) (lf 6510288981) (lf 6510288981)) (node (lf 3227961) (lf 8191291225207982391364) (lf 3227961) (lf 3227961))) (node (node (lf 1237141) (lf 1116985074618499112) (lf 1237141) (lf 1237141)) (node (lf 1531963) (lf 1103463281693196296) (lf 1531963) (lf 1531963)) (node (lf 131407277777063) (lf 7231862348601457147924) (lf 131407277777063) (lf 131407277777063)) (lf 3285391)) (node (node (lf 1843393) (lf 8265006135112823734324) (lf 1843393) (lf 1843393)) (node (lf 116561924366468) (lf 1103490772168654896) (lf 116561924366468) (lf 116561924366468)) (node (lf 1085498367650955440) (lf 7453376403172240179226) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 954857688331354156))) (node (node (node (lf 11074084997) (lf 131950455947350) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 16107044964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096337) (lf 8781397851398063046664) (lf 7584096337) (lf 7584096337)) (node (lf 3178773) (lf 8191264189316566958122) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 1116978477548781596) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526761) (lf 1008922871475208276) (lf 97318524526761) (lf 97318524526761)) (node (lf 120960373571738) (lf 6125012663782550487052) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260743) (lf 1071984267951456326) (lf 3260743) (lf 3260743))) (node (node (lf 10671595675) (lf 116559775957036) (lf 10671595675) (lf 10671595675)) (node (lf 1564735) (lf 1103463281961631756) (lf 1564735) (lf 1564735)) (node (lf 136904835915945) (lf 7969930269934786052116) (lf 136904835915945) (lf 136904835915945)) (lf 3506553)) (node (node (lf 8338730055520019054755) (lf 954862084163272756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352519) (lf 1103496271069052996) (lf 5973352519) (lf 5973352519)) (node (lf 1859763) (lf 7969759141945038684196) (lf 1859763) (lf 1859763)) (lf 98962757812235))) (node (node (node (lf 1630343) (lf 131950455947370) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1116994970223034426) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 7305766411889671651336) (lf 14295916739) (lf 14295916739)) (node (lf 3440925) (lf 8191264192615101841456) (lf 3440925) (lf 3440925))) (node (node (lf 1812111379) (lf 105564391079976) (lf 1812111379) (lf 1812111379)) (node (lf 7084346957107568115856) (lf 123152416637014) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376054815) (lf 7305676342096147333132) (lf 6376054815) (lf 6376054815)) (lf 3375445)) (node (node (lf 14832345229) (lf 8265096202707324796972) (lf 14832345229) (lf 14832345229)) (node (lf 12953567408) (lf 1103512760522489876) (lf 12953567408) (lf 12953567408)) (node (lf 1957999) (lf 8191210135125922136086) (lf 1957999) (lf 1957999)) (lf 10470088732)) (node (node (lf 6641602578041397330052) (lf 1116991671688265780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112163810721930) (lf 1103512764549021776) (lf 112163810721930) (lf 112163810721930)) (node (lf 974935) (lf 8781559996377811468324) (lf 974935) (lf 974935)) (lf 1106020)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176782400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 116561923440716) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 7231799291609604079624) (lf 114912724033677) (lf 114912724033677)) (node (lf 210014640652350) (lf 7674737338654227218470) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 81000834017453136196747268) (lf 123155772080156) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228259887) (lf 105560230510656) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 8191264170624869285896) (lf 52232775721031) (lf 52232775721031)) (node (lf 3457325) (lf 8781560010671462629438) (lf 3457325) (lf 3457325))) (node (node (lf 14295408773) (lf 8855392010868080934952) (lf 14295408773) (lf 14295408773)) (node (lf 134152566751380) (lf 1117015860944126048) (lf 134152566751380) (lf 134152566751380)) (node (lf 1603345245797105700) (lf 8781541968785162420236) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3506533)) (node (node (lf 12953313437) (lf 112162266251316) (lf 12953313437) (lf 12953313437)) (node (lf 55531042021443) (lf 1103500667102363686) (lf 55531042021443) (lf 55531042021443)) (node (lf 132507192107217) (lf 7231889373497756303386) (lf 132507192107217) (lf 132507192107217)) (lf 92368037134376))) (node (node (node (lf 1089541) (lf 1008922873824018516) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 819286) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989323) (lf 7453223270889304653832) (lf 6375989323) (lf 6375989323)) (node (lf 3293449) (lf 7453340383171314171946) (lf 3293449) (lf 3293449))) (node (node (lf 1187975) (lf 954848889621086236) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1035940071327170636) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 6493920523659648335884) (lf 136904298930389) (lf 136904298930389)) (node (lf 3473723) (lf 8781623064364780814404) (lf 3473723) (lf 3473723))) (node (node (lf 1220745) (lf 1116985074618548264) (lf 1220745) (lf 1220745)) (node (lf 1414164371814629402) (lf 1103475376321282056) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 127008828350631) (lf 7453232284685629177876) (lf 127008828350631) (lf 127008828350631)) (lf 3441009)) (node (node (lf 2617548835) (lf 7822338320538517733428) (lf 2617548835) (lf 2617548835)) (node (lf 6912925767) (lf 1103500667773452336) (lf 6912925767) (lf 6912925767)) (node (lf 974931) (lf 7674755346455666966554) (lf 974931) (lf 974931)) (lf 94565113888779))) (node (node (node (lf 13221601413) (lf 123152416636939) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 136354877866086) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085556881) (lf 7453250292487068925960) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162391) (lf 7453340386469849055280) (lf 3162391) (lf 3162391))) (node (node (lf 9731940489) (lf 774711500656181288) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849705) (lf 1035944469373681748) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810637) (lf 7453178237092054122508) (lf 1810637) (lf 1810637)) (node (lf 3490121) (lf 8781650092559614853200) (lf 3490121) (lf 3490121))) (node (node (lf 12550627475) (lf 126455380754476) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405487) (lf 1103490769752735756) (lf 106115691405487) (lf 106115691405487)) (node (lf 131957033582760) (lf 7453232285785140805654) (lf 131957033582760) (lf 131957033582760)) (lf 3391869)) (node (node (lf 55528357437477) (lf 98962758090804) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436383241) (lf 1103512763743715396) (lf 5436383241) (lf 5436383241)) (node (lf 991349) (lf 7453340379872779288612) (lf 991349) (lf 991349)) (lf 1116991672695062580))) (node (node (node (lf 11342585993) (lf 756690506016423964) (lf 11342585993) (lf 11342585993)) (node (lf 97318390292621) (lf 1035930175722520634) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 8781505937789120135176) (lf 1744981) (lf 1744981)) (node (lf 3178789) (lf 1044953872617635888) (lf 3178789) (lf 3178789))) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497287824) (lf 7114358870) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 193520556818520) (lf 1044928581433901068) (lf 193520556818520) (lf 193520556818520)) (lf 3490133)) (node (node (lf 2080595991) (lf 8855392013067104190508) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1103496267982045206) (lf 5033746499) (lf 5033746499)) (node (lf 62129856897103) (lf 7453376400973216923670) (lf 62129856897103) (lf 62129856897103)) (lf 954848888546885643)) (node (node (lf 810742502000967812) (lf 116560715481146) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 134706148212846) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 7231916401692590342182) (lf 2039929) (lf 2039929)) (lf 868363)))) (node (node (node (node (lf 1335429) (lf 954875280248963148) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 126457528238156) (lf 2751782921) (lf 2751782921)) (node (lf 130305886822541) (lf 8191029983444245594120) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195139) (lf 7969903258232626429990) (lf 3195139) (lf 3195139))) (node (node (lf 112711552966797) (lf 131951865233436) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 105560230625344) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 8191291192222633558024) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211569) (lf 8191327250706466537534) (lf 3211569) (lf 3211569))) (node (node (lf 117110136283269) (lf 92366090977320) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705077) (lf 1117019159478976612) (lf 8120705077) (lf 8120705077)) (node (lf 61029808136231) (lf 1044946173620207628) (lf 61029808136231) (lf 61029808136231)) (lf 3424615)) (node (node (lf 1286289) (lf 12080414772) (lf 1286289) (lf 1286289)) (node (lf 55531042086981) (lf 1103489672254357546) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507191877809) (lf 7305703371390492999706) (lf 132507191877809) (lf 132507191877809)) (lf 1035920282332479528))) (node (node (node (lf 4630585349) (lf 1035944469373550603) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915957412) (lf 16643981398) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449862223) (lf 6494001586253917896712) (lf 7449862223) (lf 7449862223)) (node (lf 3293453) (lf 7453367404769078444074) (lf 3293453) (lf 3293453))) (node (node (lf 1433739) (lf 1116978477548617756) (lf 1433739) (lf 1433739)) (node (lf 62125695672361) (lf 1117004865827848268) (lf 62125695672361) (lf 62125695672361)) (node (lf 136354476007636) (lf 7453151215494289850380) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244351) (lf 7969930297422576746566) (lf 3244351) (lf 3244351))) (node (node (lf 118757323341960) (lf 810742496698466348) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015911276699) (lf 1103490769484300296) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076870068535266394310) (lf 7453277320681902964756) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359091)) (node (node (lf 11476967587) (lf 8486421107193269551156) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1103490773108179006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 8781559990880253329434) (lf 2023669) (lf 2023669)) (lf 12080734260))) (node (node (node (lf 1105927) (lf 7114358795) (lf 1105927) (lf 1105927)) (node (lf 837765199746654346) (lf 7822284280641524072506) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131955422757008) (lf 7305703361494888349704) (lf 131955422757008) (lf 131955422757008)) (node (lf 3293463) (lf 7453367408067613327408) (lf 3293463) (lf 3293463))) (node (node (lf 1187977) (lf 98967321215016) (lf 1187977) (lf 1187977)) (node (lf 132503030833321) (lf 1035944469642133588) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101304989) (lf 7453223273088327909388) (lf 15101304989) (lf 15101304989)) (lf 3342667)) (node (node (lf 156132597514260) (lf 7822284272944942678060) (lf 156132597514260) (lf 156132597514260)) (node (lf 105565935583390) (lf 1103473178103300116) (lf 105565935583390) (lf 105565935583390)) (node (lf 1630363545429098570) (lf 7305703369191469744150) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506557)) (node (node (lf 88255274414891845003001860) (lf 1116991671688151092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1477229060987322376) (lf 134705745281094) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 2040053) (lf 7453367401470543560740) (lf 2040053) (lf 2040053)) (lf 13690830859))) (node (node (node (lf 221195) (lf 9150359765465805717532) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 1080966172667363386) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623764) (lf 7969876220142187741192) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162407) (lf 7969876249829001691198) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 1080990361923141718) (lf 12550840499) (lf 12550840499)) (node (lf 15101321425) (lf 7231979437793722482700) (lf 15101321425) (lf 15101321425)) (lf 3473751)) (node (node (lf 6375858207) (lf 1116987273641639980) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1103473179177041956) (lf 13624713411) (lf 13624713411)) (node (lf 132507192058031) (lf 7969903249436533407766) (lf 132507192058031) (lf 132507192058031)) (lf 85770967482396)) (node (node (lf 10847144907794660253702) (lf 126456320278586) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1495239061920104460) (lf 6051162634893771505672) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905708437736) (lf 7969786164642314584102) (lf 136905708437736) (lf 136905708437736)) (lf 16644104312)))) (node (node (node (node (lf 1597575) (lf 112159246549068) (lf 1597575) (lf 1597575)) (node (lf 3288670217) (lf 14227783764) (lf 3288670217) (lf 3288670217)) (node (lf 8707854109071898132620) (lf 7305604282303086018568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3318163) (lf 7969930279830390702118) (lf 3318163) (lf 3318163))) (node (node (lf 7527046286980976582794) (lf 8855274910680699322396) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 954875278302806092) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 1044953869933281288) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391797) (lf 7674737355146901635140) (lf 3391797) (lf 3391797))) (node (node (lf 1252047976952643590) (lf 1008898682622050344) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 171531867521076) (lf 1117019159479009382) (lf 171531867521076) (lf 171531867521076)) (node (lf 131407277777123) (lf 1044953870201716748) (lf 131407277777123) (lf 131407277777123)) (lf 3441003)) (node (node (lf 15100780689) (lf 136351522422836) (lf 15100780689) (lf 15100780689)) (node (lf 954875284410613892) (lf 1103496269324222506) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132506789224625) (lf 7453340374375221149722) (lf 132506789224625) (lf 132506789224625)) (lf 11543085067))) (node (node (node (lf 2483200005) (lf 123154362794070) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915941000) (lf 131956428636256) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7583965263) (lf 7674593206973476683784) (lf 7583965263) (lf 7583965263)) (node (lf 3244303) (lf 7969885246033140170794) (lf 3244303) (lf 3244303))) (node (node (lf 783713206245867654) (lf 1035913683048103964) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 91882494649641645491191848) (lf 1035944469373567060) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14161633435) (lf 1044916486805815308) (lf 14161633435) (lf 14161633435)) (node (lf 3522881) (lf 8191327255104513048646) (lf 3522881) (lf 3522881))) (node (node (lf 85231410240267290920763402) (lf 810742498040643628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 1103503963624030216) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076870068535266164902) (lf 7453376399873705295892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408249)) (node (node (lf 12013854883) (lf 954862082821095476) (lf 12013854883) (lf 12013854883)) (node (lf 126457193447558) (lf 972881980969123902) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023651) (lf 6494001601647080685604) (lf 2023651) (lf 2023651)) (lf 98965106901044))) (node (node (node (lf 581639) (lf 136347495727115) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 8486457139288823463994) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 8191147077034557440008) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 7674737344151785357360) (lf 3277083) (lf 3277083))) (node (node (lf 1712273) (lf 810740298614734888) (lf 1712273) (lf 1712273)) (node (lf 106114751733905) (lf 1117009263874359380) (lf 106114751733905) (lf 106114751733905)) (node (lf 1826911) (lf 7453232280287582666764) (lf 1826911) (lf 1826911)) (lf 3490125)) (node (node (lf 10537361557) (lf 918828888695078956) (lf 10537361557) (lf 10537361557)) (node (lf 1581121) (lf 1103492969312894996) (lf 1581121) (lf 1581121)) (node (lf 16175177933) (lf 8781442895090918227990) (lf 16175177933) (lf 16175177933)) (lf 3408255)) (node (node (lf 99517413531813) (lf 9150593965840568942644) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291179273090748661770) (lf 1103500669920936016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991351) (lf 7969885242734605287460) (lf 991351) (lf 991351)) (lf 1138774))) (node (node (node (lf 1269899) (lf 810733700605444124) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 918839883811356736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 7453376393276635529224) (lf 121510599237829) (lf 121510599237829)) (node (lf 3309863) (lf 7674737351848366751806) (lf 3309863) (lf 3309863))) (node (node (lf 10182981059645083369476) (lf 864783494545932328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 1035951066443448416) (lf 12550824083) (lf 12550824083)) (node (lf 1013431976714764496) (lf 7969849200743446724620) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408225)) (node (node (lf 1826975) (lf 94565114347564) (lf 1826975) (lf 1826975)) (node (lf 14161600707) (lf 1103496268921569316) (lf 14161600707) (lf 14161600707)) (node (lf 16040902830) (lf 1044953870872805398) (lf 16040902830) (lf 16040902830)) (lf 1080949679992307723)) (node (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301387) (lf 7674476113383164837896) (lf 121510062301387) (lf 121510062301387)) (node (lf 3113076) (lf 7305766428382346068006) (lf 3113076) (lf 3113076)) (lf 102260353220619))))) (node (node (node (node (node (lf 286731) (lf 105562176667712) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 12885770304) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 6124994647185017716744) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986864223) (lf 7674728331454972461094) (lf 7986864223) (lf 7986864223))) (node (node (lf 80999653353768227677749252) (lf 112160655638556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 954868681233039424) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 8781541966586139164680) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260715) (lf 7674755366246876266558) (lf 3260715) (lf 3260715))) (node (node (lf 12147990677) (lf 8265096200508301541416) (lf 12147990677) (lf 12147990677)) (node (lf 11363716796102272647188) (lf 8855473106447699329120) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15504007363) (lf 7674737324360576057356) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 14966579351) (lf 9150666019036560490540) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1103490771497566246) (lf 1613893) (lf 1613893)) (node (lf 1657386792661942320) (lf 7969741122048971030554) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 11274616843))) (node (node (node (lf 1597587) (lf 1080976070084001868) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 131955623329876) (lf 128104984289447) (lf 128104984289447)) (node (lf 6376005711) (lf 6493992579054663139336) (lf 6376005711) (lf 6376005711)) (node (lf 3211529) (lf 7453277332776530870314) (lf 3211529) (lf 3211529))) (node (node (lf 647185) (lf 9150449837458353291292) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 8486511192379956658252) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 6051198665889813790732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277113) (lf 1044949475913236548) (lf 3277113) (lf 3277113))) (node (node (lf 1237129) (lf 1035920280386322472) (lf 1237129) (lf 1237129)) (node (lf 34638576050203) (lf 1103464381204840456) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805324288199) (lf 7453223277486374420500) (lf 135805324288199) (lf 135805324288199)) (lf 3342703)) (node (node (lf 15101075601) (lf 864790091213045812) (lf 15101075601) (lf 15101075601)) (node (lf 1630279) (lf 909823889604427824) (lf 1630279) (lf 1630279)) (node (lf 1085497268139327664) (lf 7674737332057157451802) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 94567328825388))) (node (node (node (lf 13221568645) (lf 136348502523990) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 16643981412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583965201) (lf 6494019600652427411464) (lf 7583965201) (lf 7583965201)) (node (lf 3195157) (lf 1044946175633473578) (lf 3195157) (lf 3195157))) (node (node (lf 3288473609) (lf 9150666010240467468316) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 1008922871877861460) (lf 106114751783085) (lf 106114751783085)) (node (lf 122059885199514) (lf 6272586616372495335436) (lf 122059885199514) (lf 122059885199514)) (node (lf 3342663) (lf 8191327260602071187536) (lf 3342663) (lf 3342663))) (node (node (lf 10537361555) (lf 11543429164) (lf 10537361555) (lf 10537361555)) (node (lf 4362592315) (lf 1103472078054785036) (lf 4362592315) (lf 4362592315)) (node (lf 136905372803241) (lf 6493947550754970746902) (lf 136905372803241) (lf 136905372803241)) (lf 3187075)) (node (node (lf 1351717) (lf 8855392017465150701620) (lf 1351717) (lf 1351717)) (node (lf 5436399625) (lf 1103500669115629636) (lf 5436399625) (lf 5436399625)) (node (lf 1728691) (lf 7453277329477995986980) (lf 1728691) (lf 1728691)) (lf 98965107064884))) (node (node (node (lf 1122313) (lf 131948912394251) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458404) (lf 1008908577824047162) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916691) (lf 7453340364479616499720) (lf 14295916691) (lf 14295916691)) (node (lf 3473693) (lf 8781560002974881234992) (lf 3473693) (lf 3473693))) (node (node (lf 1812127763) (lf 112161460944936) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320616) (lf 1080987063388209238) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15034212510) (lf 7453250294686092181516) (lf 15034212510) (lf 15034212510)) (lf 3391829)) (node (node (lf 121506572181645) (lf 954857685714108460) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 1103489670912180246) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 7305793441184017317910) (lf 62129856929895) (lf 62129856929895)) (lf 10469212171)) (node (node (lf 810742502202319010) (lf 8855473082258443518004) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1679437) (lf 1103503968992739416) (lf 1679437) (lf 1679437)) (node (lf 7986798679) (lf 7969930278730879074340) (lf 7986798679) (lf 7986798679)) (lf 819211)))) (node (node (node (node (lf 1106053) (lf 105562176831552) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 13690912844) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 7305586267904576503816) (lf 121510062301325) (lf 121510062301325)) (node (lf 210014640521278) (lf 7969885243834116915238) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 112709673787525) (lf 10469802012) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 1008911876358930496) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1044946173351772168) (lf 52232775720983) (lf 52232775720983)) (node (lf 3506477) (lf 7969930293024530235454) (lf 3506477) (lf 3506477))) (node (node (lf 14295670933) (lf 9150539916047970631720) (lf 14295670933) (lf 14295670933)) (node (lf 1098977826827436180) (lf 9150666047623862812768) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 13134604253569890156580) (lf 7674755338759085572108) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539301)) (node (node (lf 1581215) (lf 116560312827956) (lf 1581215) (lf 1581215)) (node (lf 5704884293) (lf 134705745018918) (lf 5704884293) (lf 5704884293)) (node (lf 132507192107185) (lf 7305676349792728727578) (lf 132507192107185) (lf 132507192107185)) (lf 1008898684568207400))) (node (node (node (lf 872488965) (lf 116557293060180) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 15435874390) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731147) (lf 7674584199774221926408) (lf 7449731147) (lf 7449731147)) (node (lf 3178765) (lf 7674701312056231444522) (lf 3178765) (lf 3178765))) (node (node (lf 1302673) (lf 954848890023739420) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 112157300392012) (lf 16040583343) (lf 16040583343)) (node (lf 15101272277) (lf 7010429357724455305228) (lf 15101272277) (lf 15101272277)) (node (lf 3506491) (lf 1071984267817238596) (lf 3506491) (lf 3506491))) (node (node (lf 1777813) (lf 98967589650476) (lf 1777813) (lf 1777813)) (node (lf 1414164371814563866) (lf 1103478674856214536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135805726941383) (lf 7674593213570546450452) (lf 135805726941383) (lf 135805726941383)) (lf 3457393)) (node (node (lf 2885984291) (lf 918833285802065972) (lf 2885984291) (lf 2885984291)) (node (lf 47834057990211) (lf 134705745100848) (lf 47834057990211) (lf 47834057990211)) (node (lf 811091) (lf 7969903251635556663322) (lf 811091) (lf 811091)) (lf 94567328989228))) (node (node (node (lf 11074183301) (lf 1117015861950873696) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649251) (lf 16107044970) (lf 102816082649251) (lf 102816082649251)) (node (lf 132505178579089) (lf 7674611221371986198536) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211543) (lf 7674701315354766327856) (lf 3211543) (lf 3211543))) (node (node (lf 1187981) (lf 8264916056523206393896) (lf 1187981) (lf 1187981)) (node (lf 132504104607919) (lf 116555346903124) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810589) (lf 7674539165976971395084) (lf 1810589) (lf 1810589)) (node (lf 3162443) (lf 1071984268622544976) (lf 3162443) (lf 3162443))) (node (node (lf 6862900449933387776138) (lf 11543593004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 1103496267310956556) (lf 106115691405471) (lf 106115691405471)) (node (lf 136355080093864) (lf 7969741119849947774998) (lf 136355080093864) (lf 136355080093864)) (lf 3416479)) (node (node (lf 55528894308389) (lf 1035926877187522612) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973254153) (lf 1103496271203270726) (lf 5973254153) (lf 5973254153)) (node (lf 958565) (lf 7674701308757696561188) (lf 958565) (lf 958565)) (lf 12482723851))) (node (node (node (lf 756683911430455428) (lf 94568469331996) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 95119232770189) (lf 1080966172667314234) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 7305793433487435923464) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195173) (lf 7305793463174249873470) (lf 3195173) (lf 3195173))) (node (node (lf 12013723795) (lf 11275108392) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827363070096) (lf 131948912345174) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 193520556769360) (lf 7453277316283856453644) (lf 193520556769360) (lf 193520556769360)) (lf 3359063)) (node (node (lf 4228112411) (lf 9150539918246993887276) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 1103500666028621846) (lf 5570617411) (lf 5570617411)) (node (lf 7584211023) (lf 7674737329858134196246) (lf 7584211023) (lf 7584211023)) (lf 85767678558219)) (node (node (lf 810742502202318980) (lf 12482953274) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535388872717) (lf 5460866824533992112136) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988264583256) (lf 7305703377987562766374) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1138794)))) (node (node (node (node (lf 1597573) (lf 112155958018059) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 13691076684) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 6125012661583527231496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3227907) (lf 8191264187117543702566) (lf 3227907) (lf 3227907))) (node (node (lf 6346382602072256233604) (lf 136349911810076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1116998268758032448) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 1044949471886704648) (lf 1777753) (lf 1777753)) (node (lf 3244337) (lf 1044953873557159998) (lf 3244337) (lf 3244337))) (node (node (lf 7822230220957683957892) (lf 1080956277062549544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120606761) (lf 131948912394340) (lf 8120606761) (lf 8120606761)) (node (lf 13208400242012121219142) (lf 8781559983183671934988) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457383)) (node (node (lf 1581213) (lf 126455917625396) (lf 1581213) (lf 1581213)) (node (lf 117111747289283) (lf 1103490771766001706) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507057856721) (lf 7453277323980437848090) (lf 132507057856721) (lf 132507057856721)) (lf 1035920282600914984))) (node (node (node (lf 1409392645) (lf 116557293109332) (lf 1409392645) (lf 1409392645)) (node (lf 8560081976655523119240) (lf 15033204832) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712209) (lf 7231871349203642138632) (lf 1712209) (lf 1712209)) (node (lf 3326221) (lf 7674728333653995716650) (lf 3326221) (lf 3326221))) (node (node (lf 1302663) (lf 1008892085149630492) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 9150666036628746534988) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967087307) (lf 7674512144379207122956) (lf 14967087307) (lf 14967087307)) (node (lf 3309887) (lf 8191291226307494019142) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 8264952087519248678956) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1103492968507588616) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266394278) (lf 8781442893991406600212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473779)) (node (node (lf 12013838499) (lf 918833287144243252) (lf 12013838499) (lf 12013838499)) (node (lf 13356253318) (lf 909831586185822270) (lf 13356253318) (lf 13356253318)) (node (lf 2007267) (lf 8191327230915257237530) (lf 2007267) (lf 2007267)) (lf 918833285130780683))) (node (node (node (lf 73735) (lf 131950455947364) (lf 73735) (lf 73735)) (node (lf 837764100167843978) (lf 864793389747929146) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1080987069898653840) (lf 7453277314084833198088) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3162395) (lf 7674728336952530599984) (lf 3162395) (lf 3162395))) (node (node (lf 11879456905) (lf 7527082322370501181480) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 8855473099850629562452) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804045) (lf 7674584201973245181964) (lf 14832804045) (lf 14832804045)) (lf 3375437)) (node (node (lf 156132597514252) (lf 9150449846254446313516) (lf 156132597514252) (lf 156132597514252)) (node (lf 864796144299262110) (lf 1103486372243030036) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1630363545429098538) (lf 7453277321781414592534) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539325)) (node (node (lf 95119098552483) (lf 1008905279289163828) (lf 95119098552483) (lf 95119098552483)) (node (lf 1477229061658411016) (lf 1103512763877933126) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 2007253) (lf 7674728330355460833316) (lf 2007253) (lf 2007253)) (lf 14228185172))) (node (node (node (lf 352267) (lf 98966515908636) (lf 352267) (lf 352267)) (node (lf 130304007577765) (lf 1116994970223198266) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974708232082422267924) (lf 8191237149027105013768) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211559) (lf 1044942878440718398) (lf 3211559) (lf 3211559))) (node (node (lf 46732801187861) (lf 136350717116456) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 131948912394326) (lf 12148170915) (lf 12148170915)) (node (lf 123709890961617) (lf 7305766414088694906892) (lf 123709890961617) (lf 123709890961617)) (lf 3490135)) (node (node (lf 1302683) (lf 1008900881242652716) (lf 1302683) (lf 1302683)) (node (lf 14161584323) (lf 1103478676735262756) (lf 14161584323) (lf 14161584323)) (node (lf 16108085478) (lf 1044946174291296278) (lf 16108085478) (lf 16108085478)) (lf 85768618082315)) (node (node (lf 10847144907794593103878) (lf 12483117114) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495237412451287052) (lf 7231754255613330292744) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905708437720) (lf 8191147093527231856678) (lf 136905708437720) (lf 136905708437720)) (lf 16643981323)))) (node (node (node (node (lf 1204363) (lf 112156897542155) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 123159530176596) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854107422429315212) (lf 7453178234893030866952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3416479) (lf 8191291208715307974694) (lf 3416479) (lf 3416479))) (node (node (lf 7527046286980775231620) (lf 7527136358968959959068) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 9150539935839179931724) (lf 11879702695) (lf 11879702695)) (node (lf 6510288983) (lf 8781623031379431981064) (lf 6510288983) (lf 6510288983)) (node (lf 3424565) (lf 7969885260326791331908) (lf 3424565) (lf 3424565))) (node (node (lf 1252047977422446598) (lf 9150593959243499175976) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 171531867422760) (lf 9150666050922397696102) (lf 171531867422760) (lf 171531867422760)) (node (lf 128108608643271) (lf 8781650055176219508748) (lf 128108608643271) (lf 128108608643271)) (lf 3457387)) (node (node (lf 15101075613) (lf 837768493448773684) (lf 15101075613) (lf 15101075613)) (node (lf 112163408068740) (lf 1103500667370799146) (lf 112163408068740) (lf 112163408068740)) (node (lf 1085498367919587536) (lf 7969849208440028119066) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 837764092583575563))) (node (node (node (lf 4630683653) (lf 123151745466379) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 7969741112153366380552) (lf 6510223437) (lf 6510223437)) (node (lf 3260687) (lf 8781541985277836836906) (lf 3260687) (lf 3260687))) (node (node (lf 1187857) (lf 85769021325340) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 116555346788436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122060556353738) (lf 8781316788803793485836) (lf 122060556353738) (lf 122060556353738)) (node (lf 3547567) (lf 1044953874094030918) (lf 3547567) (lf 3547567))) (node (node (lf 10404098780955983101962) (lf 9150395803058917769260) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466155389082) (lf 134705744773128) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076870067985174806694) (lf 7969885233938512265236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 15235080355) (lf 8265096207105371308084) (lf 15235080355) (lf 15235080355)) (node (lf 5436399685) (lf 134705745215550) (lf 5436399685) (lf 5436399685)) (node (lf 2023635) (lf 7453232293481722200100) (lf 2023635) (lf 2023635)) (lf 98961818288139))) (node (node (node (lf 1122439) (lf 126452897759334) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 954865382698156090) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 1044931879700398088) (lf 5704933443) (lf 5704933443)) (node (lf 3293467) (lf 7969885249331675054128) (lf 3293467) (lf 3293467))) (node (node (lf 14027202705) (lf 8486313014205142695976) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607913) (lf 9150666041026793046100) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510338135) (lf 8191102043237306908684) (lf 6510338135) (lf 6510338135)) (lf 3539277)) (node (node (lf 10537361549) (lf 918828889097732140) (lf 10537361549) (lf 10537361549)) (node (lf 4362592305) (lf 1103496267847827476) (lf 4362592305) (lf 4362592305)) (node (lf 16175177901) (lf 7305766419586253045782) (lf 16175177901) (lf 16175177901)) (lf 3441023)) (node (node (lf 95119098552453) (lf 1035926877187637300) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175328513094859710474) (lf 1103503968455868496) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8121147495) (lf 8191246171619522560036) (lf 8121147495) (lf 8121147495)) (lf 15033491552))) (node (node (node (lf 1400971) (lf 8264952078723155656732) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907620) (lf 918839884214009920) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 7674737322161552801800) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326247) (lf 7969885257028256448574) (lf 3326247) (lf 3326247))) (node (node (lf 12147925139) (lf 7822338313941447966760) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 123152416669792) (lf 1482805) (lf 1482805)) (node (lf 1859683) (lf 8781505939988143390732) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 10671579287) (lf 1116987273641754668) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1103500666968145956) (lf 15235342531) (lf 15235342531)) (node (lf 1974385) (lf 6272631660065350516762) (lf 1974385) (lf 1974385)) (lf 1116978477548142603)) (node (node (lf 783718705347707014) (lf 12885606464) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082829) (lf 7969624018563054534664) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007277) (lf 7453340380972290916390) (lf 2007277) (lf 2007277)) (lf 102261292744715))))))
set_option maxRecDepth 524288 in
private def p28498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x354c626900b8426402a7f2c2490cbb3f9432e505981ba115235bc6f90d6d414614b805b02de40048288f5ca09b084482650579bfe39346338d610516031c109905582da3dba829c35f1c4d414633c87390d69413e1af904d842a315a19cca07098e0d1c2e3833913ed412e0b88f6e8dab1ae436a50498e8e195a823c2ad0179411601380130741410e06b904180be01ba81fc0eb00553c260228f08a07b05e405e503b836607a281ac0d7044a018c81a8fd89ee73dcc1244ef580fe3bd281cc2a90af940de2a1806e8c7f18fc0545035802a01ba7fbc05b1fed40ce06b80bca063037c05e4fa19f42022a817c20900dd40b62ce854ca05701f4814c0dd01793f7e0318fdea01f0db4807502785223d72360c6c10da31d24368502580fe0a7405e502385b602f2494c9290ae224aa810c063053e02f27fec2ad1ff9407e0b78075203540760018068a037039c7c2501984b607a280bc01b01794056017808a9fb7015c01981af1fb60922321c6430151404e39c90118ca23fa2807c55307c1403631c80a89ebf3d7c0f9500b818e3dba804c34711c5401e2ce82eca00b08547b7500380ae083c0198068a0030c9c1a54fff9f761a5a7fec5310af93fee14b8f6f80ae3e4c37c867d03e200240018f6e9f27015c31686551f253e067c08f5c9ff316741744ff781ce3fd60b68077064e04f47f48f870cb53fce37c86889fe30a8c2bc4fef83d63fb60da82808d8f1ae43634fa19f4202a231dc63b01513fae7dd86329fd3039c08c4243864e090a773c0631dcd3f9e03b82429fcb1c9434346e380be010c06b806e8c6f1b8c35c86369fc71a2437c86349fc3034413a82e49fbf14a41dd4fdd80f6034413a8fac9fb71a2400686f90c353f6614f81fe9faf159429f4ee7853e3b9a7eacf870d091cfe3a0873e9fa7190405446e78e9e1b9a791c6811e460aea7e8c44b0b453f3e2b58b169f9b179426f860e9f9706041ad4fc982f60d5a7e3c04b1ef701ec7bd4759855e0d6a355c0cf1eb1188e31186aa8e9b1d6c3ac874c9f8b0c140e94fc3819a3e727b9c0a91ee61a0a7e0c7470d013efe0d8851503ed3ef639c86789f771ce43144f7780b6084c7bb4f8580b202a47c281209f73065c4484fb78eb61aaa7c6c6831f1a0afa7dac7490c611a4e34982be9f673e8c3074fa58b9a3e927d8cee50e093ebe78c850c8ea31d442fe4fad8096025a7ccc07700b606c47cc82450cee3eae3a486829f53016c7cc4fa787223c6a7d2c74d1f47188c3ac4fa18c721d1c3174f9f8186098c15f4f9d80f6010404b4f9b8c7a02a2361c7390d853e660d881f29f033e0433d4f9786da124c1da4f9580b23d6e01780c11eb5186602c8f828c270164063821d015218e431e86130c3218943288f9380d2000408c4f91808a3c1a7bfc0cb08523dfa7c7c6311f1b1d2434a4f8b81ce3e0a7c4c08101793e0e7c180a89f0f1ce43284f858ca21ce431e4f838c7e3e0678f81189eff02a42c086410582187630e869a927715c449d4f5980f6058c7ac4f7d8e8e19327adc06901523d6c3124f7b819e065c04b4f6b9ed619d27bcc16d02313dde01880689eeb1d1c33a46598e9219627b9c7490c753dc632987250cf53dbe08c80691edb19347b5c7470c49191e3a4864683df01fc0f747298bc61ca27b4c05902313d9e182803d03a53d9630e867c9ec7140c2aa8f618c461c6238dc75d0e9e1c6a7afc67d0152187432041ef854e09520f3c1e7002a07ba7aec1b103e11a4e05486931eb71d1c31c4f598092025a77fc06305563b9e0d981fe8e5f1614310c6210e5d0d5677385ee86a7011c77f41bf86aa02ec1a941bd837a06fc2e44f57896217da77dc5d70c09177e2ef85ee8e9b1774307461f8c3e1d3477d4f558bde17347a9cf450e791a763a7869c9ea303740d446238c461d2e3a585fc9e9f3d1c2754f4d8bce0eb424a4f4b8312139a7a4c4ed1e8f1bf47a2c61f0e9a17f279fcf3f09d917ce2ea85f29e8717742f741b9837200aa7a0c5d505ea0c3279fc6e70e9e1bf279ec4370b3d3cee2eb82f5021e0c3279cc4cd0c0917de2ea85f69e6f113c2d14f358cca1ba63a086e89e6717542a085e90be917ce2a085f29e631254372c6e50ddf1d6c3774f2f867a0cfc17d82528d3f1d0434f42e385c60b3c05e4251854e0942796c2a504a51ca630585830eb21d6c3944f2b8e7e1d0437f4f298ba2126c22e84729e4f0cf41a08f2580fe06d41538252861717641854f238e8e1a4a790c3c519091b163628f1f8e4a194a1dcc3b90a3e149c2e44f1d85ea0c2a78dc5cf0a223c662fe87090e821d420dcc1b70372172278bc065076d3c5615180bc9e27134c20e45f98bd217e2788c0ad016e06a2787c5610c0917ee2ea85fa9e1b13d422c4f0b817606a2784c05f01ae08ac0374f0780be08bc0374f05854615ea781c4f90c093c06032837307713bfe02f80d900dd3bf602f83b89df3158477c4efb8b9a17f277cc5b91def136c3024ef585520952779c1bb04a13bc639e87078e9e1c1a777c2671ddb17f434687310ea53bae2b08ee989a61812773c73b1dcb1d6c3ac4ee39dc62b2424e8ae69dc712842538ac09dc31194233802a9dbf06ec15282069dbb127c21f8ed29db7128c2558a2a9daf3b5c18c8ed991da12844754ed793fe128450045ef8b9a17ba76ac441088a2aaa769c3ad07a5) (q (ReplayFast.packedGroup 6 0x3d7a1dcc06507711d4e03b8fda8e9f01cc7ca43b785260eda121c07704851d2603c900e8e8f0a5c80f474180ba3efa39cc42d1f2d1cc602f90368e4f0194818472580e6405238fc2911f311c561e88f2080d3015c034450f8b9e143a09ec075027907c602d81f0811701cc045408d80e60232122c077048904fe03a813e828701d40a1408780e6021a1eec07907b90ed602e83b483ef016c0fb41f380b607ca0fac05b03e9046e02c811a823b016408e411f80b2047a1edc07907b50f7e03c83de811301cc04443078ba60c1a23bc5d108ed11ee2e8847a88f3174423c44758ba211d2124c07704910f8603c83e088e71744239424780ee091a0a0c075028114462e785108a17173c285450d8b9e1432384c7410e291bce3a086f28e071d0438446638e9e198a30bc7390c2d1a9639c86a48ce31ce433846498e721922367c747201918463a386108d7f1d1c36746bd8d7e1af2358c6bf0d611a4635f86908cd71afc33547018e061c0237bc7030ded1bb638186ec8dbb1c0c36e46cd8e061b32334c7030cd11c66398871e8e2f1cc438b46db8e621b6a365c7310d951c2e398870a8c371d6c30d47118eb61c6237cc75b0e211ae635c87268d531be435446738df219ca353c7250d4d18563a486148cdf1d2433745fd8eae17f239bc7550bf91cd63a985fc8b671cdc2d9461b8e6a16ca006c61b0019185e30b800c8c2b185400646118c220032779c32702de0a4c1a54edf80b6409a726c0e700b23de234dc0631fb119e603f8f2c84a301fc12845f98baa17e233ac0531e0d195e06e8f0c813f01ec04f409b80f6026a187c5d9061d07fe03181fe87cb02041f2420780c6081a101c063040508060318200840b018c102425980fe0962129c07f04a5095603f82548ca701fc779425780fe095a242c5d70909048e0308122813301ec04c409780f6025a04ec07b0139122e2eb848a890f175c24344838bae120a244c5d709110c362ec830c8623176418845f58baa17d20a7c07d029d0eee03283ba8be717a42f9463d8bb23c7231cc37b1e2d036606c8f908adb018c76f443b8082033402f902f075e361402080cd1be237ac037825d0c7102a6208860480df05ec066816d00b237c4144807700de0d7421d81990ca6091c192856d06a21ce4157863d0d2e386c05482bf085215fc22c8e128ca71a14328c7390ad918e66df8f071c3110ee0bd8041019a01ec5c48f9d01323bac0d4406f826638540bd8041019a017c03d80e702da01646f8828900ee18a415d843b035e1a5c0a88dbf0e7202f40378f9d045e1944157827b0236386c2478f7f1c2e384c2d08f0c8c630abc05e456d82da0164808443b81ce05b415d869b0df2197c09f43af875e10ec2b68dfe8c533c8c122456d824a34e47168e4d0516016c0938c67018e084c7bb86250e8e19d47ae443b875e194c2b686570cf2364467381251a66054c6f58c4d0426031c02d816f00ea00c41468f770c4a189c31487470e921ce431c86310d2e02a4044843b20a60b0a21dc3e70afe10ec82c8e408cf3049414680770cf2348c6c28c1f199a06c412f82450d0a1ce431486808cf301dc092828d02de0c9c33c81b104921a1439c8f588d1b300c0a98bfa8cf301dc66e8d2d04be03940a982470cba04f22b6c6530ada195e6cb8df11c4e01d41938297036219e22b6c653075e195c6c88c4d1bd6084c063805b02de01d4146812520a634cc7bb86250c521d1c39c86390cea1a5c05481f50586144c2b6857f0aee3922344c7310d1919e612486850e7219e2341c6830e921acc1a5465780ee0a3432983af0cae06c40928f590e721a141248327183e348c3408f6b0d113d6614686798cf21a2602d904d1eb91a060638f768cfb10447814657819e01dc1468653075e30ec6c28057018e05bc19381251a5a087401880e500d218943a386570d0204f40a886868ca7049c1d7464d9b8608bc72346418ac209fa1dbc07702de0c9c7f2813c875f19341d78dff1c9a38b46b08d9d01ce05b4145805b04223e021d7c3af1b2e37c47138d5700ea0c9c14b81b104921a1439c86511fd10ebe7fa86891eb236446a980d50ca50486061805b00be06b4105803903e219f437c86410c361954054800d02420d9c1d783b71c713d660d8807700b60a348098ccd04be09147ac86848d130a346f58d851a9a337403b816f064e039c12f82470d121be432f813d02a640060968d2c9feb3fd48008d911aa60334329cfe90ca61c9433d805b051a08440f881ad1b863e447235001851a404c6a4817102313d6639c8679200104660d8807700b603341088f5d0cfa19e437c87390caa1a1408c824501c6096c7ac8d22a02706c403b828d064e092434287390cf2016c146900184223d727f4c16f00b63fa27facd851a9a01640b78deb064e03341468ff502a21a1c80986849feb353407380591fe9193632690571b393eb601481ec8c9b412c6f88deb187636143268d4c8d0f01dc03d8249048e06bc12d8fad1b7d19360b780c700ae0c9c03b828d1fd2193432986510e8e1c9439c8625203a1a1c35a82470566400280ec05700ee3e4c37c8689203a0922827c4fb08b1412e14b904f183e365c6a480c70426412a827c29700b601d40b7905b064e06c412486850d061ce43a486790d663d748279000a0b7416c71343bd80ca0ef282dc29702de) (ReplayFast.packedGroup 6 0x1bc1458d910422010c62690551aa601841d7817b00f6033c3188e49024a34cc34086251eea07d428985151c720ef40138122805b01d402d802d0092012c02680691a66370c71a862701ca06b418286470cde185407e838d03a9010e0068d9111fa339c0218d410241010e0168043008a34cc6e180e502a6098c6d8c3050c9b021c07c86490c65048600688fd19ce01bc1088d9100ea0a2c093812d1aa634cc0738e4d02a600dc32681210c9e19546e18fb50c8e3d9404380f903e2096c17f81ab03c9193607280750516048432648fd875e01bc00682111b220a2c47e8d4182da046247ec12d1a66039403d80d500ea016c6d881f1035a370c6a08f9b1f0e23f26a0cd411c8241ae06c8e469b6319ec78f88fd9ed204660938d52801b01bc0d8828b001a097c12286851f7a084476f400d80de00341088ccd03620a2c08c88fd0d5504660068ccd00de08441d78119183e41ac6914119823241941088041019e06c414581731dbe36c433b8fab048a096c04b81991e950466108828b023204b460f8125018e3dbc6a441199a46084408c8c1f20d71a04834c62520cf3dd476f4119823241960938d4882330a2c08c50638c4a3f04124832506b5409e8138ede9fb709847ed506189ae1212037cd8500de37aa82fd05d1e1b033c786505d8b2e18126a0cd41084a019471c505b81a6059c20780989f3334ec3124f9786e63c5a790c37307393916014839e9aeb17543024d438926046a6a0c4271a8206247224d41885202f41578e489a7b0624318400d80de08440064d3b83623f04693c24908770c941a8400d88760034063806f03620a2469381252026097c0178f969a4f10ec006806f03620a2480e8d2704be416c65a4d2783620a2438f82450a261a147dd8d3c8cfb0614091465d827a1974124443b801a01bc1d780cf02f6031c693804b1a761aac0b18125025e096c21d835d203a2dac6ba867d07a20eca69dcd270096033c0d882891a8619dc7b28fab0c5a09143408d3b04b6026c80e840d1a4235040948f209a8706c414481f09a7b1a0469e81291a4134f63408d3b1a860f247808d3c9a4f3e640d88289203a352c0928d2720b71a0482bc62520a73dd40f84d3b818e1a0403480351a753c861e88d42807f3c84342400d80de0034061803f17f6412e0939012a05f049465a44118822026a7e3c40f203a40ba1d9d01d1ae50036037803f0362016c14480771f8e2fec12f871f048a144c3428ff31f0e18d48258125182205b4073811b1fa60ecc63e83bd06ce0dcc006803b18e1412e5fd868d1f02300a81bc6bd0bf93f1e0968fc6a04f19ec80ac6a706353f1e093901304be3f1a809d01d19813f1e0d88289048a3fcc31a901d1a4233047c6c03702a6021a7c0c037010d00fe037803f1dfb04b46bbc1251adb4074608492b85123e3412248fd84b6404201fc06f075e033c01f8b37180640747c08c11185a012c809825b012e026c0b288fd025218146458c0304f61574638848b08e22b6a47ecc031f0230b402580cf203a3044809825b0136025c0b2806102f601ec15b8fc70252322c47e8c89081a31c42458471150d23f62c0863119210da61578358807f033c03782890082405412d825d1f86026c0a88165204e03940938133032e40746a58d7511fa00fc6bb822f125500fe0d8805b00ee10346b4803f08e203ec3228f750c223ea41b383690a263bf46b650319e32143a47ec2b711fa35da495c675082e157449548fd845e23f2817cb6b015235ca813c127203f348480ecedf1ee2393280ac06f202706c41449011848a1a147de81f0a01f049c690500d9efa3932314c0cd208110ee1448077057618a434b800308753fd6069840d0135382e1e883c71c2a382c23f8fe586e60e827f1c1af00663e5a7edc039035e021c7f182449fb3096c0a88fc29f7f01dc12e81af0c5101be0378cdd04be030c7ec8fbf025a34b40a980371fb53f6666e80c304be3f646968153006e021c3198fbb1fca01a461d4fe599ba34b401b80c302a63f6e04386331f0e049c7268d4c9fb33374061812d187600bc0928f6d1a993efe10e8c3a9f5b033c33ec0990cfa06a27d0c27b0c090de61bc83770b9109ee025827b082a026a7cec27b0c093e5627a84e69edb01a47b68e4c80df01bc61d821d00de30ec06380cf075e3e646df804b1f2a34b40b180991f4204bc0348e15006a0f44702840d1c253e566df804b018e033c5c480e5006201a431286271f82191c7d0815102ca065c07d8f9d1a9a04a470a84711c0a3e5412d809b082a18127cac2891f2a091a7d0c62d0c3a012c067817b17120a2404b809904b609ec15d835d1dd206a27cec031018e01a40728625209205b409f4f99818e0a24019825d035e3e5e122868508773eec034406f80de085c0938e191b7e353406c843b0196384a037c3af025a34b4072806f02a205940938d4d02da04cc70a81971f2e046c2488e0b1e2e11a42624f978c9e196409e8f95864a06fa7c0c28904ba3dfe01e8f7880df2e2402080cf1f86026412d81270ac2353403780cb1c26103c3024f79835e0c1412281d30ce21a127bbcfa30c153d7e0a98f069ebb1c042754f599eca18b40344f2d81ba114a791c6dd0e6d3c867de8ede9e3b096c0f24f0d88b219f422a4f0781ca0eda314c2890c511d6e00b8fac8eaf01cc7d0475580b6))) (q (q (ReplayFast.packedGroup 6 0x38c7b4864f0caa3c7c30a8f650c7e0d9c0fb83b10a260ef46d243b7852206c47ee8fc31b02096c10690108673029c19c81b117520edc6338f5f1fee2e221dbc2911fb60edc6e680451b610ede0d88f5f1fee0eda5d4c083052206c40a9868318ce1a3419382490d0a3e1c7f4812518211a0e341812d1a711a0e14881b1064e09243428f871fd20ede093812d1a410ce634180a703620ce463383b71fee03945c4cc11024a300a19cc683014e0ce467c8ff717510ce634180a7052206c400683391712058c6968d410d0a091412d8dbf00f6017c80e820905ca063c05e433980821a0c053833902c634b46d8cdb11b7f049c6b04db1a03a08248204d419f0e049c4fb4d2d83620edc7fb80e5201d1a0e3418151014e0a440d88b8918ce2fec193807b04921a147c38fe918223236030903c9713029c14881b1001a2e2467c832704921a147c38fe91753049c6604b89852206c47ee8fc304b609143428f871f7a049c4fb8fe91a96083476f49f79c9a3582341c151014e0ce600682a301760a440d8807700b61a0c0d489f709ea0ce46338c91191a0c9c0b784351ee50ce600680bb035213d4696833919f127de00682a300ee27dc5d48d2d18ce2e246484d2d9f860104162904093ef3a1c193833f13ed1a0e14881b106ba0b1c6968cf9064e05bc34182489a5b3f747e18c2d18ce08348284ba980ee33e468b8b89864e05bc2148f728d670dcc328c523077910e606f859d08a9029e0068753014d091e2cd8604827b41246a040a7814e30ec6f58dff0526194466e80c1048e3f6c6df802f1b0a04f400082090c5e0224043825b087234b43598e1307ce2e2400680db08a611542cd8f028d67013c1e68e0b1c0910e609e864501ca3d7c07c80fb03560bfc1c781e500a63812123cd851bfe05bc6f583270526029c61d865119ba0304017805700ea2e24006815102a634b406d8df100d2082410d8dbf1b621acc172825b04ee091c7d58ff30c7618d439283e70872384c78184528d67361466e81531a5a013c1048deb1bfe0c9c1498ba90d663eac1248247035640626d8c0db1bfe02ec1518e1b1b622ea40d4812f1c2a0f44709860909ea385a6d8cdff02de0c9c14986b30cb23eac6d84df19bfe05bc19382930c4a41247e08db1849200240a14d4d89ea06a25d4c35d1de519c62ce84588ca32ea43288209001a03440538c3b1bd636145c48db102c6059469680311a9a37fc15083630ce20b926a6c0e5027a0edc32281ab035e03e46df82ff1a992ea6328800d014e30ec0a88ba89b63029c61d8651001a2ea67ee821b1b7d09ee13d81670c090d460c4835091c701840c280bc8007135c3024001827a1894034800100060eda09ec327052641247e0813d00120922328c00d014e37ac6c28ba90ca2238a303c363054203447ee804b04ea181a6cbc3af05d5194661d865102c634b40728031076e04f40d581af0cb636fc324804b04ea03e417f81e5045a38626a6c04b04ea079209ec32702de04f25d4c00d014e37ac6c281510ca2238e6ff875385420d8c343c17b06b1194661d8fdd1b7e00cc0688b8905260c9c34386851f7601a40648e130ca234b4355804920b619c613c86048ca31a1c3428671006606bc07283051ef21d4c0ea825b0712025c0268e04814f003405388e31b0a33741048deb025a34b40728153175237fc150836302f6049c6a6816d0ca2196c6a0c43b02792ea60a9803701ca0a4c193816f1ebe04f40d581af0cb6197c6df86491fe6011407c824705fe3c725d3c55f0505238e0538209001a18c606b804120810d3e1a780bc86e3010415080d704563f7413a82e90136157477b40a7801a37ac6c280a706c60dc466e8127025a353469688e3014a18c447ec03711f9238e0a980e70542035c47182951c362e9c6df822b05da164c70c4ba7806e09846d848e39fb618c67848dbe86e30a8406b83708c0f026c1758165075f1574302437180be05ec1b7c07b0179029e6f58d85001a37fc19380a719ba0dbc6df822b067e238a1b7c1af1ebe4002053cd851bfe05bc6f58327001a049c0968d4d1a5a039c7b480a70c9e36fc32c8fdd02a204f2053c1af0526039401e83b71fb23de2006c00d1b2e37c41d78d4118ae4134053432981d2048a053ce27203a355c0d880750522016c5d38631017e029c06480c11cc633bc03d906b1cce2ea472d85150e3e3ea412d86770cfe1aac7d586b91a6a09242b980e500620ca42bf86150cae0dc41b78e650b12181c31085b2975301ec8358e671c4e0a445d483bb0a263ea433f86b90ae615fc7864631836201d4148805b0c6233bc01780690c4a189c7e08fb50c8e091413081251b8e34d407281530c2203ec044836708da0f9c1c58e5520df014c1ce4631830a018403d80cf20de144c31883bb1cce145472d506f85221c7c7d4825b1eca1aac3168d3520db00c4034506b830a01843184e498a260eea6a0c00d1be203546a08209041a371c71cc045208135060068e271be2365c80e81271aad23f61308f78871b00f418280f880df0de41d040438c460caa006c06f001a08446c8828b0086032c0638e41189a046472686551eca07c40d68121a0d6370a021c06f001a08446c8828b0086313482a8d530242339c01780690c4e191c09481251c8634cc072815301f611c471a8c4d1f2e0f2471c4121801a) (ReplayFast.packedGroup 6 0x6c40068001017e029401681850492049c07c41398362050207cc0f9027203146b08e87203a083474580d91b9909260d880411a5a3504342824504b63f0c04d8165049240746df4249841208347458df11b9906166338f07180504e60d88ff7027103e667c8ff7198100b60168151175203e40c2812717f506167ee8127041a30b207cc1b102ce03e40d88fdd1f86096c12286851f0e27dc7f48db081f333e407c8cc082cf06c46338c1101f30c9c7f48fd5049100b60a88167175200b47ee904a805b059c0a88ba9005a049c07c41678362319c0a0c327007e092207cce0b1ada404c01e8fc301d3096c7bc402d8d06300a000c001001a029c0c2862d01f234cc6c8821501d203e46998215054236445cd807b01a200b40b38141200601a46e180351f4238d20a0c6251efa39344718d5281d3339c01780690c4a3df4092863e805b03e469982151b222e6c068802d1fba025c04c8dc304b609e40d68033200618943138f7d0cde39340e98d5305fe03a4001811681f308541a28d910562039401880690c4a189c8248fb50c8e18bc09d80f9060618c4673808704ce1a2c7db832b028118c66c88215006201a431386470c5e04ec6e18b9b0c0d18be10a803100d2189c337815102a6339c068802d1fba025c6e1825b035a3f12316c18500023644053800d1c5a0a5c10a90550c5a354c6e18e47045a18c414b82150c5a370c5cc82b1006201a431286271eea3ed40f881ab16ba339c0a9862e96bb085401880690c4e191c072802d04ea3f740f2815105fe03e2318c1251a6518be77780868c5b06b482b9002830b000400681850542313406b862f0c5a0d8c172812d1b22339c318825b1a6600dc0438633024e3e1c31fce4d1aa518c60a9812d1a6518be3178631189918be626862d8462391a0c2c00d000231340538185041a09ea0c2c001001a06140534339845623ca0c2ce2d1b2231340c2827b9e12370a0c2cc4d052e06b40f8867b1e3e3fa408c413b81ca0e32000c0a7001a0614000813b04f60ce21d8c0df200d09ee10a80d102762dcc8338625200601a46c0803500623f746d1827b1a450dbe6da85151b4904ee10a836f027605b4150807b01a20ec44718e0b16d6181a1d8c16b05420a440d89063200504ee10a813b06df0a84148836302f634ec3128069005e00c4817901282770a84148836302f63e640bd836301a201ec1509003027601a401880bd00c2382c3038fdd02c62d7209dc0d1052206c403b805b04123f8417282ed1bc6096c2ce8593048a37841b78de48003061400080a702760ce610a8c91199904ee14881b1042a3b7c33b8f651f5618b4122806904b600c43558d228003003406d800081133fac0444001830a029c10a8000827333047af8d20800306140538291036201dc02d800d076200040b7833919f200bc03486250c4e3f047da86470492091409c813b04c2049404486111b9a34e41f3836701f611b41c5906f1ce10ce60b7829106721aac31f8d38875705943024001814e061414881b100020eac12483271a4d0eae148807700b61a147d58fbb1f7a18ec0348fa9006a00bc1d585131a023c046824001801a029c0c283b10c5e0a4403b805b00022ee419c863f1a72012404b809b02ce37546ec86251eea1b3c7d485131b2e3a3421983bb1cf5365e1518d969bb32ee403480351f4239c26eac00d014e06140008dcd20d2400a31fc0310c7d000614881b100ee016c1938001049205443428fab1fba3eec7de863b200601a47d480350756144c6ea8f011bb118be1ae862f20a2349e67c8c91805e18fe83480688c5f05e41ae8061052218bc64890510c7e3734355825b1fc532460cb8fdc8c7f0d7418890511a7237340728031060a400c313862b0252069432386a71d12236c07e84a7064518be03d82cb01790ec614881b10c5e35841938001049205443428fbb200601a46a5802f076118be148905487633f74660433984b609d47f18dcc830b029c0068339030a307c83283b1041a3c246c043b1852206c41d8816b06c63b7c150862f0ced0ec606b805f054205ec05e807b076233320c2c0db030918be7d58d2686df3eac214863a830b0dbc15083630c5e30440c2835888e30d8c0c282a105220544092812918061a3464580e51fba30b4106803d060a34ec7bc864504b603f404b8471009a31c2317c2a1052206c403b805b02da393480e864f1e3e08246478fab0c7e091412d82e90b261674648842919110dbe317836e9c1740746a5462f824e0d8c1508291036218bc104812d05ca096c12286851fe63e1c31a8f8d1c0b3934690462f82f60d8c15082911a7618bc6f58fdb0876352c115812d05ca348412d8f809bd7054c096901e9b6308346a5436f824e05ec1b182a105220dbc0a8843b19822dac0b186071a42352c072838d1a76191221dc17b06c60a8414881b102da039c21d865c86df05ec1b182a1052204b41b78cc11a423f747e18d4b04b608347bf436f852206c41b790131c9a082432782e51f56096c122436f80be0dba19cc00d01b6029c00683391b3a307c6f58db11bff419402081631a4605940a88291036205c40718f690c9e19543238fab1eca0e341228edf1b02096c104809b1b6637c60cb867501b20bbc2ae84169bd70edc6d8cccd20ca05c41d8c3b1171304b469143b1852206c403b805b006e)) (q (ReplayFast.packedGroup 6 0x11743af4d4988ba126426f8f3f08e935063ae85010e0e143269dc4df1f9a34e62768d2d8e021d8a3afc4991f9a11d4374875e9a4f0e3c1f84d23820e0c3231fc4d90c7d34462e08b9b821e0c32431c5c10619214e268860490971344241484381d6053a41ac5690c190fce42983f30e021bdc3768b9b10c6125c688884b0962210c41a4d11973612cc43148439086137c22e8f291a2213aa690c6630df9214e42985cf0e6d344624b85e5077e1252680c7190d9d33c61538358977312b45cc486186f60ef21f9c86107e6132c41a486190c2214c2e78cc1106a0e4c5dc4cc188c6120a648c4830b7e17da430c853070e21842818471191f142c381871c97731b645dc4c678ba2313636c847a983f01441cf43a58d1a0fda1cdc39b002e0e92608c7350c421622601c0d301352086201837507391b66376873687e70fcc264884a87e701e403984cd104210fc1c783f30db21ba45dccf2910852ea636d83f49737187c25188429733132c23184848c3f187c5c4c73d1e852dce17a834096d71b9c383850b0b5e11ca197c347065d2d7617a830e8cc3025433049f785ea0c32495c74b0e22156247ec2df0b41238e77682688ea71cd438c855a8e7f1764302473988ea1c7e37687450bdd1b3e2b485588d8b133c342468d8e221b5a345c6e709be1bf4275468582921302341c6e908e919d615383568ce719ac2fe4661884210dc277465d88c612fa325c2c92045191e2dc86048c8b044c187463f8212121231ac0f702b118c634882688c5f01e4039844107e918b61988fb70cc1185e3a582f31f6e0cc2308cf530bdd181e17a833a8b370b642d1452f85e60cc2295c1b504a511c603c8077071110ee089831088231cfc38e43b785a20d921d9c44307e90e3603a807302ad0e26281855a86ff0a9c19b8fca86e301e421786ce86a701ec06780bc86731334262427b809a026213cc0dd1a9909d606480c1018e33c2124c17d2051075602c84930e721b1408d41858bb207aa0b2c1651cbe0f3c729416587860f2472c41419a2e1454682413d8082026209dc17f01da053a09cc561083d04861168ff881fb03cc17a814e81f3035c02380f8815303ac0bb815d029d029e0f381e905ee0c32052c25d035e24aa046c52b0a5e1722016c4d71df500361bf837d0b91000600680a7000202fc05280a3005a2e6c0468c4d019203047208ce7027236445cd80fd0152370a07ecd33173603f4150836302f6391c2ce82eb04f204847818151035103f610781ad1a6600c40728e2d0232354c18281f10cee19ec32386a701fa0c7c25481291c8504667f48f7103e103a610681ad03e1023609680a7000200b40468ce7018a390408c8d9101460034699815301d20a841b1817b04f60486072813b027a191208cc20d024103a60168d9100020294053800d023238b47f486551eca07c40d683391b850236096800d014e000405f802d011a36445cd80a51a6605041b88dc3007a0c140748151027619147be8e4d023103a60d681271f86354c12d80e91c9902360208b9b041208346e18e471fba09d4046867502ca065c177809b0b32105a0a0ce2d1a6605040a883391b8606b409d81f11eea19120a0c1271fba3f0c6a98dc304b63fa40d6803d060a03a60e986730ca902360208249030900b600080a3014a02fc053800d005a0324060808d16e636b466680e91a4604e6024843a81d308540d880a11a923b7c33b8fab048a096c074816516e6417c6d940e9812e04a40268daf079e368a054cfdd0096059420840a181c63b7c7b88f68811b000401680c10192029405f80a7001a023468780a119f20a841b180a904120ec468a40a9814233e48098363054204a46888d15079e0f242ce8d011a0a0bac780825b0a261c7a050c21502710236000802d019202fc053808d042a01240b1812501323f1c1d9408d801a1d4c01680a7042a000401680c90142029405f80a7001a02340a080e5006204e45dc81d501d2012c6e68f7904b602a41d5859b032e0bba074cbb9014a02fc12483ab1fba025c0748dcc83ab00c40d8805b06a6012c0268dcd1ce20c147bc825b015205440ea838c81532ee404e840f01510d4e01881b100b60d4c1168dcd060a3de412d809701360544206838d1ce20756322864b0c2219cc1c481d486a709245dc8067047206161d58fdc828306c40a08d38811b06c40a08e86805b000405180a7001a00b460f808d1b3a0a840c28ccd018a36b41b183b706a62e221dbc209076236ca0c2c08d030a3672046c12d0146348c0468ccd018a36b41a9820d1b0203646d943539dbe19ec78f81271a92038c7b4408d817e37fc1db402d8002029c006802d05420234238812d17f60314644836306a63bf40464471811a061459b8d77041a181c616443ba0b61046302824984f21042046c2a10362028c0528249011a300c34680e50cba0c941c5c3631f910d4e10483b1191d02360938363054206c405080a5017e016c238820905ca096c12286851fe619247c386351c0a039431680c502a600dc21d80fb0c2e02346b9838b06a635a2316ce4d198111c605290131bd610ec69088fd1e12352a124c0a5017e06146018b3705420d8c0bd8607185a083469d901d0c8a3044238813a830b02fc02f807b0542059e0bd80bc81f308c4820402d805a029c00080a5025a04940b3402d814e) (ReplayFast.packedGroup 6 0x1b741c883f6a0df14047a9506b8a8a1f8a834c5031ea5419e14f8204a0cb06cc10150638b8a14ea7accf5903e9417e17a833c9dcf087c7734f8183623e0282dc3951a6d3ea626884848f230f1c80747158f22325c38a8c9c8f233ea43c84087805e021a82bc1ad052e07c209ec0cd0279412e116826b209306d40f4503d88c61302817c50900550d562ee83550c1540a61a0835a8cf306ec33c40878182021c03450238062031c034501f8366081a80ec04d012d20f600b8f16905320f441684a1105120f6253849d1079406e26b8488a033057c04c481d835a2072200c01d001e10041cf50138e7a1b9c7944f479e8e13ba808c5d7096913de27b860499bb01cc03c8cdc9a8705cc6a1500f9d420f3475c447d803a003c266847d0739401e266841c81f700dc0a980fa8c93192432d500180ca017c6428c79077e325a7fcc0730516030c3214ff78032003c25781169fd3098c0454fe78ad6145a7f1cea1079e3afa7f0c3c307923aaa7e3cbcf079a2f0a7d4c3c9078e3b223aac1b10ea93d361488fa89e7319bc34a4e11990a0f0463c4df787823152005c00b0769326e2af8604982b3ef40f9481d84163f1a40ac01d001e1e6e2eb83a087db32241f68bfc8f2b207440a8391105d1e4675c83d11d7d14f62ec8ef68a7314f42de85388f1f158404a84208f1b05b480d46e583a21442338cc9b0ce21b942a3878b9bee1f7a372cc1509621b9460a84b1193619c4032806300be007400787df0fae1f6c22287f10a821fac3f283a1075a0e4c79c8c6e8dcb326c60a84970ce21e3c3c5879b0f221e343ca839308ba1b947a64c9b8ce2384464d4fdb8a02142a79cc2151c053a96266873e8f3715142a0879a9bef11143f84ca1803a003c1d04c9b80ca017c76183c71941305660a867100ca017c7088c9b078e3af23cdc4450f35320e22e8472982b19c470887db07a21bbe032806100be326c60a8491190519c6377806500c2017c70886711936305464184910fb519c637785f70dde38442f485fb0ce21e142a38fdb0fd519c60568063042a087470f86711bed384605b84e6906707dc7b8811a8fb302b42298f390deb02b422c855d08a51bbe75286ef016e0194031805f09ce3f6c2a386f51c3e3104708859d1bee087441946f58dde3a9405b84e71fb6151c28984971fc21f642ce84b10de93f86032805f192a3adc10a88329fb7144c05c80ad00ca018c22c857b1c3e3adc28a8ecc9d4b1bbc05b80ad00ca017c00e800f0962139c7ed8459192a3adc1d083c31d493f6e2a087ea8ddf12c424b87e30dde1faa7ecc60f1fab3d743b14fcb84d60b92428c4cf0c091b9637284728ddf1f7c3ed86ef0fad20ce1d6878c8deb007400783a100be1bd441988510f2a0e4c108821518a51bd602f86f50a2a0eb43c68211042a318237acfcb0f1a1e2c3c8845d07263d341e986cb0de93f2e032805f0422085462a46ef88ba3d3427586ef0df53f261d683931d391f6605687d8830b06141414fc785161d522e1c5c30b8e07127e2c1ad053207ca7e0c0b10af904fe0728153027d06f60de81fe9f77025c77b809a9f4305b4073811a9f3301640b98fd29f1b02b4055837500a200aa7c0c29103ed3dfe07881229ef317647874f7387060f92556c5030a0a2ab27b4c3931ebf140c2854f538722142a79fc17b1b5d3c76252839316d511be2d7846f0a1d3c3639585889e0f1b7438646db810a1cd436d83f89dfb15a42818c8f991e155277dc36505621612777c5710a313bb6381872c9d1b00bc3ab4e8b8a063eba743c4f508a539ee09683109c4f0e5478d47e98882160a3f1c5e90be91f662c884588f6b02cc040807d0b7e139c2634769810201f43f487e31c4e1f642e887370dda1f7473d8d5309ba03d426184c7099e171c3b4830d01ee1ed273dc5d109323d22732c6d91aa51fa63f48e650ff1399e25985f69ccb02cc040807d0992130c26285bf1bc617da3f4c7e9034a1f8a716c4d31c59398e2d7831101ea11e272dc3950a1539660e38f1a9cab136c20e4e4785be169a3f4c7e91c4e1f623f4c4a71c8e1bb472a85ad08e60e4c3f44e55894e3d52729c2df06b60d92723c5cd0e6d390e1c984729c5b15747164e4180f601fc16c8e169c6b17f433581589c5b020403d844b0839389e040807d0996118c2624e1b805e01a228ec51d0b91386639a86210b05385e2af82808d5b1c643564e158e6a1c2c2854e139f461832705c5030a19381600f80b3024537fe34187509bf31b642394df1854a06ec1004deb809a026a47fc909072223fa6f2c5ab0b5e1252021c241008507060e081c30b911b060d9822304010f86215836d076a1b041f04de389e6139a6f0c10b062137660c08337029d37562f1860c9b9b036c0b34dbf89a610043024c5f81b6310e0be80bc8e9b1d3462f82151bf11d36108821d18851cee3a6873a9b6b0e4c78d4d378a06143a69ac05300dd20761c78393103934c669a8d370aa634c26d9c0dd019e32da6d8c55307b9021e7f580869b5f01fc15380bc9b5b097c0d88fe69b4b02c42bc4da385ae15846cec0910501365e14481af04ba09126bbc581058503b60bf80ed0245094619b825085df0d1411f833a85cf0bbc05882e69ae73b943054d6d896617ea6b4c4df1e993586280850c9aa7117424c84749a9b14042b5850d0a32352e37c87048ebf)))) (q (q (q (ReplayFast.packedGroup 6 0x20ba42ac5d104da020c09b823f07b221544cf814d19ad227630b874b113a1c443674cd7985a185c44d889919ab140c3a94cd3862a230a666c3151189331618a885a985b174407b8e3497eb0aa42bc499f9bb20d944cf89a782ee053a4cfc14b03512156136823f07b2269c012814d04b20aa442a43318ab616c42818331133d21562e886050b46175442a4ba9865e26824d5c4a70932275242ac9ab10aa2e267a28b88935717442538854934f3764136817706ca06a242ac9eb13d21ffe7b086ce882326ac4d489a71e86140c208855a830f061c09147c9842a41520c2c5ff03091eb62f18fe68f47032c6bb40a182e2028208cc29702311e7e145900a8f2310dc3c840fb81ca03ea3c9c0391fd11e3e02d8ff88f033f847f14749854237323a0c17d1bc5048606f812084870a4c121473188561d22392c2950e81194e26590788c63014c825462989b61e3a1b4c18906d109e60be827888e3030439243a5808218a21b7c2a50ca509ce2038273046d094671d8e370786313a11bcc2d19dd05063ff87c50c6242042388237074a094403980791a261f1430185ff06de050482e8d1486df01cc03b807919ce157c33c80b104a600540da8cd50f020b841b742518abe01d40398079199a01dc6738d130052094c12882a919f2182468b414180e601e468781411a0a157c03b8ce70f8a1cc466a81e7036a1e4c12982a9053a1692398c06500e601dc03c8ce70abe01d466687810e62345c3c985a5204a06043048cf88f27150c1de414180e601dc03c8ce70abe19e43e2814119aa06d40f68045078e2fea0a0c3a719ba157c03c80730f020f1c5fd805f0e6205041f985430a711cc603a807300f2333403b8ce700e20aa436fc17701790e963e287ff0f920f9c66283a50ac51a161f2846306ea12221d2c7c50ffe331411b87c907ce180c2ff807300ee0e9461683e506ea0dec6718ce50d0a4174676468580e601dc1df8ce88b1b0f9401483810d0a095a1d2c7c50f92174c03c8073074a163421b881e8b1b08dc3e287c907ce01cc03b8ce907ca0dd41bd8ce3077e33921d2c7c50ffe331431887c907ce180c2ff807900e601dc33c8cd1074a10dc2c6905d07ea0f9436b837b0dbd0e963e287ff198a19e431887c907ce1e4c39882a907ca0dec1d247318f920f9c42a43a58e6201e403b85990a720e92398c07900ee169439883a587e641dc1d247938f8a1f241f387ad0f8a1ffc66282370c621f241f3807304a607b4154829d07ca16941bd87930f02335c66983c717e91e063cf87808f27174c03c80770f251b7e29c871107e60e96282855a846f1f143ff86df019e18c45d487c907ce158c3e486030bfe0f9c04e807500f201dc11b815f1b2108de1f3809b0096010400a809d0cf2094c12b82a705520a743d1879f0f020e9482e8236874b0f9c04e809b009601243d18deb0b4a0e9424485c702be0cf23d1c07500f2057c6c043a580f201cc03b879f0f02150c1f985050f460e942ad46df8f8a1ffc23886310f920f9c3018d3307ca00a400b8375070213045d48c2d013e058424487c50f920f9c04f81ed0dbd34ce3e483e7198a33be04d8cd1802e0f9262bc603106305243d4c4c10b8e0d0236fc7c900ea01dc36f87a302be35fa3d1c7a3071e20c23d1c1d10f451e7e0e781cb0f511b7e03a807900e601dc1fb8d8d0dae1b7c0a48fb70d22315c3cf4cc5975218c63e4807900e601dc3184c5780ea01dc2974c2d8162215612987ad80520f92238c7ff0f8a1f2403c807300ee11c4318c7ad20f62152238c7c50ffe174c0398077198a30b423881c70bfa18c4839447180ee01e46e1807319ce174c3e4847107ce334404f804918ad334603c807700ea36440398ce702c2315e1828d32985b33143e287ff2102174c238807900e619e462b80b104a6005401481b506de16640688d1486df01e4039836f19ba3354677820b0f02035411b85430b160fcc1de814086df1f241f3807500f2033404f815f1b0a36046168781046e150c2c583f3077a0dba62bc7c50ba61f243ff84710cf2331484083e700f201cc62b8dc71b26079c6688d149b8f01cc03c85991a29364e039807919aa01d4666818319ba01c4677820b0f02334411b805f1b1e3a1c2d24d8f855202f2668c07300f2150c2c583f30ae2345a62bc6790f920f9c03a8079013a026c00a80410096094c14e815f1b0a360461687810ba601e403b82370f27150c66583f28f031e4c0e88780985b315c61682131b8d315e105820f18ad33163e287ff0ba61f2423883e700ea01cc03b83e50052005c1ba838306f612ec6628cc71b1a363c60183bf1b25332e2828752998b01d4039867904ae094c05882a70552026c19e8cd1199633142e085150a7e0fca840c5d30f9211c41f3856288e3157c2388858a0e71f2403c8073175241cc3d44ba98f9201e4039855f20e621623d6c8670abe1eb23d1c3950f451ffe3e287c90ba601e40398735175211043e4479f80e601dc3ff907d0f3d41fe2e98734a0fb07441344f239e460fda83dc1d104d241c43475079829240f283bc5d31ec1207e5d487348f931f242e9881f0aba216442a8f6100f201dc3675075839e14323e4c7c90ba641d42b084710f5932463018c90a0eb174c23888228f93174c039807703a2238a3e2c7c50f92173c238cf6108e141ce238872120e3) (ReplayFast.packedGroup 6 0x1a0c3a84a598bba184452bc49d13a11a0e2d7868294ab129c5c449a98ba6335466988a2934b19cc0ad49a18a0238524cfc6d908f123e62228f46918f1cac2c148b7888a160a44ec5e30ad6182a306c60d15b521962f485348fff2bfc6da8ac68c2f137c2e98f488c1b15ac56a452f8ad215c456b449588e612541df84ea884f3b947e6441180a60e8216bc313062a24b20c6c315150d015602a8a86828b1c0c7b4405599aa2a1201dc08107c6133401d809500aa22dc0c6860d026e051c0a2841105ae109c2e9823f07b2185c3ff4427810214bc04a8865053a409412c844d084d219604a823f050a06d443281df00a623e43148437118d0b5e04083e3099a025445b860d028e015444e82d7050923e62e98616918f174c53a8a59057223e244ec08107c6133404a88b70c1a051429780db20491ffe2e98cd50ffe29ba330c4a708f5104604083e3099a025445b84110c1b05a4260846b0c1a0a140da804f10c9183629780db03164092208c18d00aa22dc09b823f082218342e785d11381109e00a84268c1b08fc1ec860c882327144d485d10c462ea216bc1b504b221940588410831b22dc297809501020b5c0cd818d0c5b40941b242d78a5e0a9c0c682d68a5f006c05c82588823014c22c862885af096405e81b505ae0a12198d03706c1015604a83e3047e02041ec88b7066204dc0a3814500aa231c12c8865054e0a7414281df06ca104467285d319aa345c52a4411938a2a1c189890a8663133444e405581020f8c45b8095099a08fc1ec8137028e0514463825910ca0a9c14e828500a618a422583650c0a175402a852f066101562ea80550baa10444d08bb313c114be2e88cd5133e14bc35787010cc218b24cfca57062a29c202ac629086e267c02a852f1a0219862528660933f29a453b84a50bba17bc79584ee8823269425284108663174419848c7803606d43258284916f13340a4889d9df2130244dc3ad0a2d183666a860d1255226607b8d5290bf0e4c794403b8076217a434cf170a7d219612c80b90055217e26688578c8e1302416c5d3102b03dc6ff47c1893a17ba306c56913c503ae38c87610c1900ee075803a8ee335fc54346df862a21a2075c7c10dbe341407584cd07b208fc09b882d010233e46768bf50ee218123bac8c701ee2b7a3b8c5d30eea335444c877101ee22723bac5d311361dc407b8ce68ee32d8c5ab860916c91b7e3e084cd07c608fc04083d90c0a1b7c5fa8775049a053426687708eeb003c4cf80eb10291b7e2668605049a05343e083e30102112c27e8775015a024436f802a8eeb125c2e98137047e02041ec885500be01947fb899f0eea335c07b8b5b07862c9240ac0630b6e16d4032853f0ba6215c3ba886510be03dc2b58b648f8304dc11f83d90f82205445b49db8b9a17444e448bb8ad6375245bcce50ba22982416ccf9089605dc0a780250032096481282a90b45205604087c119f233b43d88d0f06c91f0626683e30102053412687b10ee32154015844d0122205236fc44f05b61084029828480ab2c3418a8a9080771b7c01d8137047e0f6402a8a5e8c5b2c0c18a8a8e8b97174c66a405580aa174c30b8a68884f0e8421040558ba6335430b8a6680771b7c266823f07b218142e5803b158a3354563403b866e1b7c04083e704b6109c1fd803b01ba215201dc137001e015402f806300ca1f043b8882d01d603dc01d44278b6e16d42ea824d066e053436f862d099a0f8c04083d907ce096c21083871b0a21540158f8d00a6011c14282db05a60b5c5fa855113b636342138df11e2e14d2213c42701ee22dc77e88ba884f2d145aa805b084d363648e83131521276e4eb89d91dfa276a6c2c137001e015402f80630f821dc441680eb01ee109a6c0c31515a535fe18a8adc9a033edc37d43318bfa1cd4358871906610ae615c8c1090af335439a8d0110ad345e18989089133185c44c489b8c2e226a66bc0f708f63cd40aa47758eea33543bc47c7888a16223e1c7c319aa1f1a406c80d19aa203a36fc0810dbe341468b8cd69aef34cc66a8abb893e2aea699c49f157d345e67c8ced08b234544d54a558ba6185c52a4bb3868e0e4c5d94d1585b20d92689c1bb054a0962687c1772049341600a801304b202ec0a74cf9816202bc12c8025029d03ae075811699af18b4266842107c60e82530c7350e961c647db8331175226a24d5c17703511b7e31684cd07c608fc040825b029a0cdc12686050dbe215401580dd102b108402980db05091b7e2ea83d907ce003c08b86df086e0fec40a87d700ca018c02f805514c226ac01dcb6316ae2d645aa8b5b164a05d401d8297086203043ab4a61968a26ae07b8764902b1ee43e189ab0f8e1ef4281855b09be3d7439046df902a1082213cb6316be2d5c5aa8b25084e03140ba82971d1918b626683e3010609b41ff8093012218b436f4a5f93ae33744ec46df810204dc4168a5f1e161b7a52fcced06c92156125814b017920b63e08771185a20b2316c26d0106215466b823f07b218b4672489d8ba61d2c30b87110d9e2982316c5d3010204dc11f83d90c5a297c2fe889d0cd6055a52fc5a30552096400d86de8c5b297c45782f30c5a055a676c2a71bb2060400c80bc99cf185c52f4ce59382271466ec5cf19a9335e11f808107b20534126802b133f20dc3dc85d319aa)) (q (ReplayFast.packedGroup 6 0x9a41fb8543039623fa11bc1b7046e00ec33c8d1708ea13fe44184b990e622a445f81d11c4d11d611f83d908ea133c66e888e88eb174430285b90b6a16dc260814919ba332c4958fd7117908de01d84b919a208dc11f8d1702a2045c33086df08ea03dc2e888a3114235d42648a17072a1cdc376899f08f511d611f83d901ee174466a87370ea624ac37685af0aca11e423a87c109920e3c27f86170d062ab23e0cd750c0a25fc558808516891b7e1ec887d0ba2345c1ec892b0ea633542b284ff10aa1a0c4f24661847e0f643e088ab01ee174445089b109921b7c1ca866114751b7e2f685d10dbe2e224d8c6050b7213044d4c5fd026e238e3358154914325f44508aae915703dc11f85d10e6e1d4c37685af095211d23e0c7c110f9228e4c28ab5113e2c62450c5fd010a19ac0ad489f83a202144714381810a29a4260838107c921f62e882d68973009c1f242d7927a27844db8395010a3c8a02ac04b013100ee01d81b700aa0b5c6ba84b9067e0d0417d887d13b227441ac487d815e0f9400b809919cd1dc65148a75131d0b5e16b803b036e01544e88771007606dc16b805513a221f451485d3062a29e439a870b20d22a1243ec9db101f26b439a870b20d2270235ec315112d0b5e01d86bd10fa0b5c01d81b700aa27442e8808107b2203c53f8a9109921ea40a58a95072a192c4d442d78ba20f6444f831516322ad41ca89a905aa0b5a44fc5d114b227a243ec03b036e01544e883d9136221f4453889f1146140c1ca8aa5093a228243ec5d110fa1cdc39a86dd0e160c5446188ab072a295a43ec88515e2127443e49b18076015404089b109921ea409b814b150230b404182811a02192a540c5d107b2313453dc4a9171126c601d81b700aa27444d846bd807606dc02a89d10d79276605882c907ca0a0400b809893a30b6413f828107ca012c01480990162034c2cd85a719da15f24d8c05500760f6435e89b1161a2a4418a89d8936317444d88b0313a22aaa4d8c5d113622a3c4e88a7a93630c544d84a69826e30b24d8c5d113ae27444d846bd8ba200ec0db86bd15da2c644f48ab5118a03dc1ca87370dda29a423d46618e6e1bb433046bd8ba2015401d81b707b22bb435e88c313a222aa35ec5d10d7a2a5c4e88a808d7b174462685fd01ee1af4335815502b604dc041833f05020d145544c4d8ba227944dd89d18e6e1cd41ca86dd0e160fdc4e88d3695e32204578887895ff034c04c4af18a060e545524aed894e17445c44aa985620d82552c50b15473bc47a14a8d8dda11ea52bd05b07ee27460e38083050522ce4d989b50ae23d8a3b8c7711389015602a88b313a228942e9823f07b233522e5c7031ea50156459805513a20b6411f803b07b2172c50b83950ba626a2459ca43144201544e8823f0076284c2e983d9116526a639b86dd07ee020c72c8284916724ac39b85650dba166c21b8d2690ab278466589de8dbf2ad42538aa88c2f2ac42538aa480ab27442e9823f0076345c1ec861700aa1b7c66e8abf10aa128c56e8d75099235dc56348558ba60c5456e8d750992361456346df8ba62b3c6658acd0ea624ac27f85651b021a0e2a088648c2f27442e9823f007606dc1ec86df1aea132430b84970be61a0c66e8855072a267c45c84991165267e2e980f7133e129457248559546126455446838d06332c576849915fd1a0e57e849915d5185e2e9823f0d06337430b88b31b2222a230bccdd0ba603dc42a8616902b0b542d346179546185c55446838d062bb430b8afe8d0708fc44785d301ee1a0a36fc9d10ba608fc01d81b707b21b7c66e88150952231455a8af901ee0e544cfc45d133d205666e85d313522a3440a88a4935333742e98ccd01ee0c5455a8855872a313236fc9d1047e06dc04083d91352132452b8af1092e13f406e86df10a92bc62e98af11516228c40ac45d10292bc657880f719a52bc62e9831515e211746ff49a993523412687cb0309322bc2682ca95062a2c624d4c5d3047e26a407b8d05151639945474d05862a291a52bcd051a1d274611f83d919ca295c6ba84c913a133e61ca8c8293a3174467c89d913a2363624c8d8499f3174466a89d7139a12646c64a5787b200ec11f8ce519f217443e089e113a226dc52b8d9188ba0e546fc47c18ba233543a98f45139a16ac39e87c09b1b33544eb89cd1b0b137c7a44d1786f60f92687c4c10b8e0cf2682c33710ad33e64f28cdd13d106de26780938292215a01dc4cd007620c4040803b099a1ea40a58cf9036e3c440494d01801e006c673c28105060b540f54093810200ec26687a9029605341f18092836f112c30285bb067606dc05c8358836f192c6808ce68127192c673809304fe0a040db83ff0676340615785a28127192c0158093050133e626680810c0a0b646d185b90b7609fc14084c106760ffc049814b069a166c2d380bd0afa006c676c54303d5339e3258d9d0179335e26b83fb1981331625185ee976717a429f4ba989da3cac2f74b658102120c2428375207d2d8e38e87031ebd203625884828f9b17342e789e48f8712ac2518ae48dbf1f343e1880d0dbe335466247cd8b9a174c3e64b57854e0d5e0c0835696ab005c0f54a75862a27f2537c315140529a624c8af88317062c05e4a67872611e228cc20d0a312986376870c94bf037422c46838ea6) (ReplayFast.packedGroup 6 0x1ea4302855f10e2220c4db893d0f9a0562438c5d30996118c26085d70c0a157c09b865307b221c455a88c502b22612438c6531126174c2658463098204dc4548497173203d445543f780760fdc38ec7a909621c7241bc1d1039e233a418c341067a0a9c129482f862e23ba40fc4d902121222407cef10bdd1d4e11f87528f73125c7aa47a98076000e2eb855d00051e862518ae087ef00ec2eb83d908c6132c32984c1026e18142af855d07ee1e843e688851376056449f47a187ee00ec329889707ee00ec3d085d7099618142af89528f4300ec1fb88790ba6132c2eb86050aba157c4bf8ab1010a2ac41ec871d095e2c0c21f881e87ef00ec26585d70c0a15741fb471d8996118c38e47798cc605521fbc46309960fdc38ec48317321c6e1ba8c1e87ef173443841598e6e021433486dd07ee056437bc38701ea1222341c5710d061c6c6ea459b8abe166a36fc6830e360e02330c45d0b970e4c13444a783a23c6a16bc60b05ae13aa239c4a51c850e062b885e30c1509a62e586eb08e5069e0678096831b16d42db853482af0d6419f403b831a00ec2ae855f0c06129c0d38381153a22bc4b58085159e07442e987350e6e1a243348269047e1ea409b815689ff124c65d4381834e063401d85d314421b7c2af855d1442140c2e984b912b1069e01d855f0aba129c0c68933135a21ec04289c10b9e15744d683d9101d063601d855d0abe0f64253818d09fe15742af85d1034e21f407b838103a2127639a87510e161a7c1c4c3070b6214321c0c0f710e5069e2e88aaf13c225f404280f7134906361ec81a7071220c401d855f0aba129c4478389031a069c01d855d0c060e021c4c18d034e00ec2ae871d142508de546870c834f069c11b803b0abe15744a141a78076157c4a5418d8076157c2ae84a707b206341c4883107b2069c2ae88a11e6626ea1c4c9b3110202142e88388834f069c41885d10aba22ca0d3c5d10cc2277a0c6c03b0abe15741ec89391262140c1ca818d034e1bdc01d855f1272140c2af89390aba24c41ca8935093a2a9237bc7e3127d163626f860a894f180c2c68c56834f0e542a0893f09522a920c6c55f1272140c49d8c8e812714142b8889a8077024c0c684cd0076129c6ba844b09fa125c04083d90dee1de43d087b903a220bc41b81a7150d20be225808107b2140c70587050e161c443a185550aca168c7a1883b10fe2a223dcc44b105e069c54247a188961e840d389548ef3112c3dc81a713451bde4c78d7f0dee0c5456981d10a06382c38287110d06155456c85650b3e150c189890e894f06342668d750076024c25385d3114622e445e877915b922f645e88bf89462afa45ec5d30dbe12ac56248b98ba622e45c48adc9173174c3bc88a98ba62e22452c2df06c9228e4b788a51711129e1ec803b031a024c26684a701021ee44e289c11346276c3028ce50b7216ec7b1823f09820cec2b2814b069a0b8c79b80bc894f228c25348a592de12ac4b248a39afe1bdc2e983150ef31b7c56946f7862a25ba253c9bf1392276c2558b88836f1c0437b86ed0bca06da24ac4df1f6506de22e84df092905162e88df881270514451818d099a00ec0db80931aea23120dbc4cd012613340db84a70e3a35d443a44a79aea22120dbc0931aea230a0a2c8a3031a133404081b7028a129c22580930ef20c540d388a4894f133404985d114aa22e20a2c8a3031a13340a28093111d06de451818d099a06dc0498882836f228c0c684cd094e112c27e8497115206da43fc19305c5129e2668093036e21fc25388a995463da20dbc1b71101069e30281a70b7622a2456c2df0b4522a60c982e3017a168c1a688a89147063445180f70ba213344d848ab91c617f2451c4cd114622846ba89e89147051445148a985520cea451c4cd1aea2794450c5d114f50d0e2e38342913f0b8416680bc90e3125c5c445cb8e163d7a16bc4370aca167a0c6c18d0c2e00ec16b85cb10f621c445688af10f3174c36f45cb80760b5c2e5896b153a02144e283d9159e174c407d0710e6d172e16b803b07b2172c40785d30e6a1c6434188790dbe2b4c7998acc90f3345c1ec896712de25a47b185e90a8215947b98534901f24cc4d689c1139202142e78f630e6e15942b886dd13860fd42a08f3c8b9717342e589450dbe28822e5c5cd101d12e62e5875085af063430b803b05ae21e425c803b031a0b5c1ec8617113e221c418888e913f185c4374879910621e411b888090ab17042fa4831872a174439b875119aa1b7438183f704c2416a30bc4cf10610b5e01d861705ae03dc2e883d910e6215450b48738ba2257c4be83950e6e1bb423c845d12e50b5e2e883d905ad215604283888cc31cd438c86828c2f198401d86168f83151c2fa46178ba217f433580f70c2e1c74509808502b51c762e886df83a23a2a30bc5d11296185c4a146838a0a15c42aa4661828a265230bc39508eb140c70a43898e6e1b741c783f6846f0e5428185d11c2905162e881450ea1063611b84750712185c45784cf1aea2b740cb818c8c2f08fc1ec81b719ba22b21c4c23f07b226b44e289c10a060e242e5871c88eb08dc01d823f0cc2174c30b85d30cf208fc68b83d908e919861ec823f046e339230bc96b153a227c567447599ba2a6c4b38085199624ac2fe8737159a159434886dd0a72))) (q (q (ReplayFast.packedGroup 6 0x35ee2e78f550b563eba6bcc4cf1ae9231e2b488c71c1535ce1a2872b1df5351e2c18eed0a15350608783109a431c5c3b0483b868a20ea11ac2ad0469346e6a088ba994315b411a4c958a061c2c38c8d730a190cb67db832c901b014c672480782ee40aa3c1c07f00f609f43c147d98a523c023dec1b303fd1e5603f82a501791d966ca8d4709263662377c2d503d919c6265903c88031b9c36443558fb610041aa85e10fbe125c6e28ba888b7116c6ff447d88fa1f7a1aac06100be04d405b84e70fbe00640078765022e0d5426f86ef0ce220a40308d7b00c6388410a815d02c636dc68d80c10e7700bc7b643558032003c3b281170fbe0d543de87d90f2a1cea3ecc671108e1e5618a8197100d1d9605b84e70f2a1f6c3ef8dd908c6132c260813701ea12843b281551a4213b23b2c4630c7e1d9239dc5f71bc50d561aa84018f2a37621aac3550fa20c543d843558fb21e543d88401062e02dc27385ed0bb617ac3c283550e751f663ef84ab08010d5603280630fb214e42b283548fb302b4031806100be150c2f787f108b21e2c3a18d791c3e325431081710f3e16223cac7db0deb137c3ef447d89be19c2200c4010fea20342f885b500ca11f430286f519424004807879107863a9a23ec5b500ca11f426687d920021e543c88ea6901b018402f8019001e370a200c5bf0fbe02dc2738dc70c0637646f184bf080220326f1c4df108d376633887f49b8f371c3fa4dcd899618126e3c4cb1ae9371626f87da9b8704d40cb81169ae721e40e3823f04fd213e2af82d90b4120ee1588364905320a441d8499109d35362f18d4c8f470a3c3d14cc18a8635ca09cc09502712ba62678ae893b313644ec479381861e4a3e6c4cb1981106e2e987cc8833106c30184189b6b01140dc4da383ba0c2a1cec0510739367609182f90619364e0e385109b2312bc7d44d8183ba18f262fc2a318bd1cee39d8f429aff01ec040841e9aef1e0464e4d73859a15d42d240cd819a026a6b5c87d132519d60bd86749acf0a0c14282c904b134e621f8d2789be3d3a682c15d1347268c82f42678482099a680cd011ce933960408ce499d7062419e4cd999b238a467982611b91336666c825d04c633aa66cccd904be3712172c0ab016a0b92680cea90c123ab2678c4e7098533b6057845299cf06d412b4ce586ea00aa66ac2d9050909162a9824499a7171c186493d895624f24edc5d313b53346157857c8f1b124c3c64c1f81a2307a666cc591cae0f0c72e4ccb87ca131248fc90f094a247a5b1cb631415323e6168d2294d729ac26f8a6498af40244724c4d9ca2374412e8e308207040c0154c2d85ee0be40154c1f9f82168a608c04d1fe930364bc84a512dd2e267258e97064e36e253bca070ae22812539ca770ae229ca544c0951ca927be083831092d30d1c4f749559286255418a8969145125564aa8a89094a2a4a4aac4a912a92b26564849b15cd2d8e1a389f895531774554419582fa139a0c5c195031504e626d81389607133c25f4973887e25ca459c939116525ce1c784a51d4522ce459899c927324e44b9434f869a0d3a578c393094d22fe25488be95db35ac60683c71acd2ba60a484c489ab006c26a8604959b02c40578358959707440e788d2957f154429a4ab98b8217da2aac5030aa92ad6546830a9137159c44d4aaf8ac61812556c98703a227aa463c707118d2aae0cc801a9553179451a4aa588ba2952498cfa311750676498801b029220c40ce90169503159c5404aa3889a02f2537ca6f13291426283902e83f714240fd853a952f052419e487f870e21fa54ac39709112a4601481e8951f15c443c4a8d83b207840154a8786b20abc1558538950715742104a818b9e3d143a58e8b0e561c442c2825d10f129fe5b1887894f71b343864a799a72183a53acfb11c1529a624c8cf894b3136c1fb48b78c4222da52bc3910dc929561c9814493d3127c27544758b9e11d24f0c75d13bb173c7a249d9821212c424240eb81d621e628185568037052443c85c71062065419e834100363cfa43cc1490d8a21e427349d19dda16224e4c4451e3a231a4e2c5cf1d15270e5308510937f174478c905a87e311041f849b78632239a399c73309d526c617a8d2285af1bf43ae82d68d1712943458f2885af179426f82d68e671c0439949ad871e05124d2c33d134705ec4cfc34119e20cf24c2c38f1e5125f60da88ae92e7235418c898a856b111415a8c1092d70bec19d4969894a28fa4aac4ab1505250e4a189dd094a27224a1c4ab095226fa49ec4a9143d24ee4598939862a0c5c4724879816621e2495c45d0289238e49584a50956238a49ac01b038a093c05e492b926a12a449549359572128c565493380c2017c09a493180fa0084418492b89362ba2471c49f158505a60ca8deb02d1233e29d853503fa15e2462c33d067e01fc45e48c380fa01fc19f48bd85f60bf401548b980fa01ec0b448b391ee0c4c50548af853a094a454c5e11455228e1ba83e4912712c42fd488580b23e2a441c4df0bca3dda440c5e91ead21fe22d848290fb28fc18a8a0090f73c5c29d48798176062479748738a8a17d2438c5450bf11ea6374872c8e3b0eb43d646538b7e3d5a0acc74b0bc615ac26f8d72807700ec38e815887ef15746ba41598076132c23184c1026e194c1fb85d707b2) (ReplayFast.packedGroup 6 0x3df43094d97818e20ca5a1c17b195d20ce0048bee801718944198bef0d8e002a419c00b197a089c1118cad194e1a660638e268c77089c65e461382f205dc8448ca28adf14a4100400b82f632bc0be8cbb001602ec84e820489ff09ac1744321878e32ca105ccbd044e32b208ec6a70d31002e3048cbe801332f40048cb3001632bc08e90851959002606a8009195208a484d80172081002606a8f91194e082c1048009195e415c33d86a71e3e08c4656835f024e328c27f8cb9195e05c419084a3023d082e06a81f7907a410208ec20b195207dc08e400b80160024654400b81aa002c363904080171b1c00a82ab040232f429485251966002c65f44ff82e20a341af813317de031c802821d19523e4c35b861d06960aec161832504b615fc1b78cab00ee184c2b78cbf055a14c42bd42bd84b60af20fbc0d51f22329c10490571f7a1a5c33d8f1f046232b41af8297001632fc0fb8cab00fe0aa431d817702f213fc7d08ca48c770aa403f80d500be02f20fbc00b01aa3e446538b4304ba0af415d80cb1c31002606a8f91194e017c0bd8f3f195607dc1188cad04fa09740048cb3001632fc15780bd0c761e9a004c05f01aa3cfc6558f91194e07dc1188cad052206b4104817b03e219dc7d58d97001232fc2a9909083ef03540999063208232e400b8f171c8500261578651004602f2003c17100b200147cd8f851f7a00240fb4005800a001c41950a5878a32e20f9c1af0522083c0f950a3a0f2081a850c3c7196d427e1e38beea11f124c847509d8a4a32f27d0cfa11945426e29483bca067017c8195099878e0f2465b84f119710a4e03b82931f35425e7cb9095879a32c2849c129079232e2848c6391969423e0918ca2a11b1a5465b46c7845232f2105c2b1001632fc1568525045237c436081331956329c13e8cb9024e0974651821709222332005c63b024e328c8428cad001632a4114811d826632e406a9063078232c2005c28f0866082c28a81f50cf619fc78f86c700160472842c0f9196204cc1e08cb88c774214248863a89ff035402f8c8d017a328c0be84fe8d2b0f1c1e28bef0c7704cc65c42c18aa60a2403b8d9704ba3eac34a863b06920b02845c639196542267268ca48eab01dc3aa420b8416084c65e8ca717de422406c8cb6a11332f41e38bef210f03547c848a387f6228a842c12719453a8e3cf8ca28a433dbc651451d8a42147263ad08518ea0f1c7515085877e0f0c6494ff78abe0b547fb508394060d1c4f949f5940a0d1c4fa4b4796fa2de41f78b46a103136c20b459f8a9e167a83dc4fb1f7d41e601483bc92ef25dc5ee507785aa0b644595073a0063dac7e250718092045a410c04d0bae2082798c5d71e6141a60288116823306b408c5063808e410282dc2d505b2236a82ac1171649412e0268f2aa07f0d040c0833aa07b13e47965037932625240e88a36a05f33c405e40f381e6053a815c3c7077e31e280bc01500520e82808c2df0479385e08984d911712e9e08388b88ddf2e9c3778e16935b11744d64e2d899a38b46784ba780f601fc5d346ef8022008437781ea99e302cc040807d19e13d8e2e78f629def158477b500f8b82171429a4e1780f601fc70b4157816a02cc03f807d02ad402e2e09062988b17ec098886390c617d23dac08100fa16fc3da84c9098930ce6198553188907560b680e703a92dce03f807d16e50ade15b8c54a01307744f750018abe35d219cc02708d20ce470fce1f097d2316015814d11893fe606880989fef077413f4fb39a1e3ecc1828ff71af628b27fbc5d514693fae2db85b50baa15442a482270a7d3f8659f8fe117c111c67f584709feb14fc2a44fe9888a274a7f3c5d50bae3f8e0d284b49ee70f1c1e68f7317a93f861e38bd49f7f17548084fb38bb22642783c3c3178d275e2c9855092ef0f1c5e849378192031c5d540e381c6047246dc5d50bb222ca41bc8db13ae073449b41cb906e25dc0e5891a87f30fe478385109f53176402281eb036a079c2ff83a51e120a027d1c59d0aa13e2e1ff80d308a93dce5e580531e553db65948f6196f60f1c5be4f5d879e0f445e24bb185320a2c5d84f3d835a0a2c0f94f3987922f0a79bc09105093cc6206839a9a1f175451a84a90bae2872606c5d50bae238a4a1c5d90baa175c4a18c0d03a2343c5694f2f808e3f92795c5d71fc929d653a88349e470b4c1424f198a7e3c4615581bc9dfb173c78c4efb985e0f246ed4e45802a391277cc2f70615274610d821d13a21442675c18319d53bc60638289035e00cc12e821905763ce40e94e299c4e08647144dcd8bae3732776c6030501033602080cc901f3da4254880e9d5b01442414ea999063a3622e8f308aaf15a42ab4e8b89b21222394c56b0e51399615482589cb308fc09b8327067e298a72bc5470bf539562e88f449c8732c41e08cb291c3249447081d111a527960e581cd13c9389e0198e269c770abc2bc48538bae214a71bc023073d38d612f8289057538a67ff82ba9c4f086403442478c0a102c1238e2181be1152057c0af08a9378e0098de29c3f060c0a74df980ee01d46634deb995a329c7df8caa9bc7009c1cf4dd98a2606b40f941c59fba09b40e24dc783760a940ff4dc58abe09fa6e1c2ad040918b61a7862d0c0d36de4fd831513193666156901e9b2b30b401580ff0619)) (q (ReplayFast.packedGroup 6 0x245f782130486091c65780a5196601940518d3c81e3016c0038ca90516365c0048bef0426090c1238caf014a32cc032800b086a10b465f8cb5055e3e22052c00917de00141e48cb90252328c0b98292800b0014005812300b6001c65480090235001e0048bef000e32dc1908007196e00245f78cbd0fb24252003ccbd000e3f7c659400781e2001c4518cb4800f001c1558caf054a32ac1568cbf00b6365c1588553014a0824111835f1bd5029600382a519560ab465f80a508660aac657805b1b2e00245f7805720ca329c160857f086103c6004852117dd029600382ad054a016c0048bef03fa029465a88a30a41029665f8cab0aa623cc004821d17dd001e031805b00122fbc0058f89196a0294659821d000d0296031800b017a008c14a4007800e32dc031805b001603c465d8795017a32ac1058cbf0aa602940048bef21321162052ccbd1956365c2bf80a5194e088c3cc40f1800e32dc02d800917de0f2465e820b197232fc193828f06da10ac03c8d9700122fbc02b800500163e6c36180f1211e0ed2078c28f1b2e00245f7805706e2189428986c11c4e329a003ccbd01e2001a095c28904b903c629490a280b732b465e83b900b632a414f85290531016e0048bef042a03c465b8cad077201940048bef001604ac653852d195607cc65a8081017a0a8c1508cbf195e10a402d41f38256329c2968cab195a0afc0f980f1196e0ee40328cbd00122fbc005842300b632bc15080bd0f2e148c65f85530f3114b60788cb7195a32f40048bef0c624252095c0f1196e32b41dc8065057e00245f7800b025507ce0788cb7195a0ee403282bf197a00245f7800b045a089c6538ca9025704ac3128f7503e64094655412b80122fbc095900281e332b465e800917de2d142ce80e108b213ec65c83cf01e114861e18cb089ff0fec22a43b9877232cc65e859d086300245f783c908b213ec65c43e1853a13fa1dcc007196d0dfe14e8fca857f00245f782bf195239246598515197e082c850432782e604a465142ed8b260a8c17642bf8a2632f411382bf205a32da15fc513000e0a7c14c425d84ba0afa14cccbd044e41e42b74247994605c4290414381ba050a105c437197a36cc1054243800a002c091420b828632e40048bef079e0f2465886b31965050e2c8904e82373a8c5f740f1848e32c2070c45509a6116205fc0df1e29028e0118081196a32f42158651196500163098cb3028632940028431085632ec25d8cb4800f1a5465940058c2632cc0028cbb000e006400f8242800f0c9c0028cbb028632940788ca30532038425d8cb500f2028c0038cbf055e32bc0b88f84800f028c0a18ca5000a32ec25d8cb5064e02fc6548613196603c465182990a2a001c1f08caf0aa60a9c65540a3864e001465d80f1194603840518d97195a0a8c14e811b197e32ac32786d104150c9e3098cb301e2328c2488cb9000a0a4e3a08cba8487092484640bf817e0a94655807705320a7c6568d9701e2328c02c82ab195e05c432186d5055a32fc0028cbb0417050c6528613196612ec3988cb4817f02fc5f780250d8e07fa05fc61319660f1c0028cbb0032007c1248cb6800b00940028ca9017e0aac0ff82431b2e082a121c143194a02fc1bf8cab00ee03c465181730c2632cc249829901c23e1205fc0051952090c6cb8cad053e02fa121ccaf0c2632cc07080f11946350c7c38005195205cc249805905323e141498cab054a0ee2002c327195a184c659852d197e145412180f1194605cc249829901c202fc0028f848487184c65980f11946038414e8cab0486350a296c327195a03c465181730c2632cc249829901c20a8c05f8f850773050c652802500ee0ee465543279066365c19343b9829a0962193c0f119460a640b99004836310c43c641438286195465f863b195203c4651816d0532007c00582a3017e40cc8028bee828732b40a18d970772184c6598019003e002c212852c8287195465f863b195203c4651816d0532038415782a9195e32ac19381b10285195632c8cad1b2e195232cc65b0c2632cc31d8ca901e2328c0b680e1053a0a846558caf064e1c9433b86590285196e05f86548c77009432d865f1b2e32b414f863a8cbf196c1dc8613196600942198cbf055a081a32dc025197a196c6cb8cad044e1a6a32dccbd0a4a32fc32ac613196610cc1dcc0f1194605b403a8059053203847c142439ee23e020d8c65f0d6e3fcc32d8fbd0362090c0f882b31de503c607880ef004e00245f783b9212632ca1dccb45077232f2299c3e5099a1302296cdb3017902fe00c801f001602fc05e429b8a5a14cc2e44299850e0a6c65f802505324274103463b8c76080214dc28f195a0a6414380250535184e0138f16853718ec0ff4299850e006400f8025001632a414c828b052232fc6568cab04a6192c2bc4295a13632f2122c42905363e6a02dc05b0256085476f8fbd052605c4651812907a232e2090c2950489002e4198121196e002c84b8cb282570324419400b824232dc84f800b194604ac09090a5196d002e0908cb7084a002c654800902ee05f40bd8bef194a32ec65780c909261d1a090c833168604840bc8ca28243184c0058ca90caa3d9410a800b195232f40b580bb1ff6415c76f80c7194e32ac656826b02413e4e2ca84589c87070412c400b8016) (ReplayFast.packedGroup 6 0x7cc21b820a8deb018402f84b1026a1f6c08783550f620c4c2fb87850b7e17a42a3884b0fd61fc41c38501075a142c6a587ac815b1f940568065003a003c25884b30fb60e843eb84590f163f2231dc5fb0bea17a43f580650fb61d0431d84b30de91f1e1088c268f73154436dc7470a99177e26884fc89c335746b140fb8b9e2682031c5d708da3cec5cd83111b6a1da40f08d670b8e17042e282f9038e125c25784b10db62a344348f17015a02dc0cb87df012e03f4031885b108e173c7a38f491e360efc1e684e1183a300407d8bf880c702e405b80631ca61ee2031c8370bde018c2bf85df1fae1f1a41bc5e10fb51f1e45b87428bbf018c2a4823b0562177c3dcc8450bc23d522efc7b90bbe17bc2f088408f731d0c31087c68db736d425886db148e2e6c2e38a950622359c0cb8db5095e12c40e38953147e286c44b83911b611b6e6b38b9b0b8e2a540cb8db5095e17343dc85e1115228b45078947111610fc1c886da8f731ee46da4489906e2e6c2e3810f0622132c2448dc380a6029a6cbc6c31d3520de0878311106e09dc6e6483797361da4087831105f220dc0f18f3b0342065c1b285c700562a5402a85c7190a3bb46cb880d18e936d60878b989b67088c7fa4c85854e329a3c8cdb30f2240ac6424db3992e3a9c1e18eb89b6310fc04283f8906f0bdc5cd420f8a02083a110c0d50266418c24541cb839620da0a9c045036608840a94dad9d563afc1df8ec88117022c224488585120a3c71f46d180ea2212004c6d1001118de2e785d115a5022e31b808a9b2f3b8424444918922123c73041b180ea06c26aecd5d0926123c73f4d5d9d02124474a4d5791d628d418c89fe9aa335446ae85531aad17262e4846b88d611a40154d93948e23bc18c8a028a37109421484231d65143e06d836305d50f5628086eb041f1c2c36587170a1e0f54107851a9b1f104c13d43f187220fc257dcee3161e2bec24c8ade9acf0774188433580fe363a079c181066a03ca6afca39075a28aa45ec501039e143a326c03b0cb9054e82080b103fd03960df88bd133d00de01b80c304be03940a9864c9a8f037c22c49658caa25926a1c4d30896169c20e80d119893356246848f1abd331620e901d082d32fe24d8f2908020f4a65ec7931f1e3e7a65dc0d51c7132e60088e36996f15a470c4cb5804e005c08b487780a63f920efc6bd10ed075e0eb81df005532ce0608e1a9963395437e843f094a13ba657cee51ba92c265848381161932b622585a69957089c689827c995336dc50d4ca78b8216ec2e38e42994b12ac4c940ef81de19f2651c5c50b82171c0e08d131cca14da63ace1f09890436080810d005531ce06e805a8d73178c35c41b7893606da637c28b1b5916362f2858c86730f8c19c4c43818638d25f7c0df1f250c9e26983268a5b017c2964b458ac23a92100c29f0401002e06f800a952b135c54a4b4385b237121c5c2a107152c7e106905695ff157c66a465d899619721dcc163077124d60398df890d3017c6da42fb85f624d2324c55f1acd04fe2f4886881f704fc32480fa9573033c80c41b9809e06e202cc05902e23f4a201c04d06ea100c1cf420b841631d41e483c5078231ca105c20b15720f3c1e58c7e95733a741e88c6e8417082c74f4a8989a212b427e4a7b855608124e5c5cd0ea23d5438185ab1ea5258e53d8edc9207137c7ec48ff9dee006a419c3ad09be3aa2327c55f05b2193c66a47558eaa320a3ecc5d11bfd1e663aa885e8f2f134425687959efe0ca4242472f86be1cba3c6c5e5198912e62e7850109711d56530850a8e8f17a42fb47398a02145a105c20b1d691cc634a856d0675055607b81548e4b0e6c1d0804d1e251b1e4cd8a09062a294a361c6c3163e15c459046c38ad215ac58e46c180e6015c7ad411f818200bc03486251efa05cc249811e8d73141477741f38ad607ca35bc4d709051a7611986958556081a33fc18106b1197e55c830a8cb7085c7054659838e27ba32ac4a5093e258a1c4c1d10e0e1a741c44651868e3f32327c1e703d6157c7f6464388ba178439c458f8b1e181231dc3ad1d8510be2928dc2801310bc004461398e60fac638456f8ade184c4814631801a3c5a309c38f11fd15ce028806e8adf0e4c47f45679f623d7a100c225040114b606a8f3e8a4302ac05981a8886b3b2475583cd193910c6268810f090a171c2328467151a0c3a216d03919a20cea1ffc55f1b990f7e0248afe8773033c1dac04901310dc64b489fe86d73fa44e543278b6a3c3a190c02904ad0b06207905c857f009400981e8854b1574774425d8222097214cc55f05b2169a14ac39920350a4e027804502690a462b0828484bb078c5ae42478102018c82342438102310a105cc75079a32020f9c5011a8d059e14887548237159c2c140f1870e364a052c5c11a45028e0698096813b1584544405b855e059a005c2a30b2a0baa004c36b1b61001e1ff809c800b00146d9800917de0f3465886951f2e32ca002c005196e02946598009212e2fba002c20b014a32cc72480f1196a32fc0528cb300160194002811b1b5e32ac2a980071952028c02d828b00122fbc1098f4d0cee19fc36886b90ae615fc22a83e707bd046e657800b02ea3e5465d40f1814a422a051c0a51966028c65f842f2121028e0788cbb00b6001c654828b1b2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c6274df98bf637ae2fa85c1025e0c326d7cdaf1bc308bc6dac1330cbd36be1cd84cd034211640d0839b1956309c04b906b1e0208241ae8daf0cbe08b42bb8db18f4632cc68c83c71a111e8e6498c5b0f46327a6d7cc2707420dd41bb80270be201bc63a4d95825e0c42399c4450e6534f613a8005996641b400247818f02384223fc47f072f0e5c69e4d7b9da239b42c08ec89acb17141c24a5b8ad214bc2b8849b15e9259e52d824112cd08de1c982371ed135762f280929a8709044b74d33887e2ada491c40b081235d248bc0f51e811cce3998588921b24344918661122d115e06e84569997346c56a4cbf89362be2572c063034a2b1e56384a509362b92563cd33158d2c2e5858af70ebe2b6a3ffc4450ffd270e1c989c310bd2a2e1dd838494db174439a870b0726142c2d7814491430e3c65f47ef88c6332c1ba84c48c232bac3288a6c8943178425044319516350c3088a070fde0c644798431114112862508f549aaf066430848a191422892653c35f0b09323e2b485711495192665380990c912a2e6ae8a8b1aae323a6aecd570bda1dc453785dd101d355e30887d11a8717347a2873d0f1a2a32308cd430b9a2a2c76d86109a8717b46b584ab1eaa17845464a8b8bc217b42b98d5684cf0d7c13342838a1616bc23c411180fe01ec14140fd81fa044214ace17021e119414a8d228fd315a43f44a858bb2157c6b38d8103ba0b546d182a502160a14653809890ff277439e461b8a06142c43f861a94fb2a14545898514f934f614a830c9997118c66540f181e210ea680c7db06152b1621f89b895372a6c2218ac48c533bfc6e38606813b18a43ef809c994f157c05882db194e09fa547c241151d2a7656a906f153933e6222811a816f29145208a43016e28b2651c3bd06fa120a14ac5c705290d5617a8354990b16ec651463b89b218ea287c2a10a1d0ce626683388c6f173431b4a9586663212232c465152933961a28e588c5b2dcc31642fb80420bea414c8c31051334e0638e2896cb2d9452640b78bce02da656c55f10a532ae6b38d8103ba0b443208d13025a08ca650c1fd058a08ca647cf550952128c50e4c738ac20244791461387222a72030c61300c20b1412c4c6f8a8632ac2948229070a3e2c1054c5f9cca14e25aec393141903c6078801c8ae717747aa84a3095215cc76d47dd927a187a3e8c10f19a636422b9c7dd08622872082c1050fa20c42037c2f50bb201bc2b981e116b90a5617b8105052a1f6a616ce4b204e388a282c7db0fd60094282435586aa27da613c1e11bc12e6e17a8b9a97f7052c5d484c30b8e33aa5d4c14b098901562af805516852e6e325826b207d2d965028315132d060616f823d0476407c155836481e703cc0c0811190860c32081c11103c20764081411186160c4408887da82071f6c081830c8cff0bd431e8b650cfe3c9a5b2c2f50c7a14ac19d4ab59fee077416a8ca09547015413f4a978ac200b2543c6071e4e06045434a8d93fe0c544c84a1b86ca063c1714933854608ea427cced1ea1015602a82808533213c14c88411a29231622780bc916f0e5463347b18992181238fc029002e07a2245c5ff0b4d0e6644f87b0822b15746a14105822a0412086c4d707321214241839702190e6626b84650e3e04341cc848a9153139c0c184c4811f133480384bf011e11aa422c27f108a0a0244fcead0909180e30185a09137062405e4105820a00aa12ec34514f1017e0a482f500be09740c4899e90f30b7c47e85a50aba3cb2218c4af086121a62ae8cac90b7157429e484789a63de2422c04b03d507060e082568913173c70a43ef80a61c7a031c10f00c612221f6c7050e2221e2169c2c505a602f21f4c0b11e150cd615182e8829f053c1f683e907de2fea007c00f0669172600785c888d7003c2354489801e12220dcc00f0371075e00781d6821b003c08640e5801e0392420c00f18e520de007889e8863003c2184243801e090a284c00f0a112036007880c817f003c05f405b801e016a414c00f1189201e007902e8feb003c40347f1801e323a316c00f0c591fae0078d948fcb003c62f418b801e062a3efc00f19c90d3e007834e8fb7003c61647d7801e2a8a3e8c00f15191ec60078b648f33003c79f478b801e36ba3a4c00f0e91192e007864a86a7003c1a94249801e09223c2c00f1a790b8e00782e2817b003c05e402b801e00aa38fc00f1dc11bd610e8c368d8b15846ba46458bb20a9230bc12f1acd184e2b0809505050d5607f850484bb09741aa4505801e2ad223ece5b14c233e21aac00f0c2e1b14126846a807f00fc6374103801e0444081414f8c262fda007c00f0fb502b61e18e06801f02b423e800e816f141444d4019895635ea007c7f5015a003c3ed8829096a17843ef893301ea1f5c38f8d52801f1f6c05687df0942178400780b700320d540cb8f3b029e2ea426e86708c77044c32285c7090902e61c985010f3102b60d2800e80cb35746b24061812a0a4202fc2f5152d00760898cd31d15003e00788370fb6128c7aa400f8fea018431d87d1003a003c3f286f507421f5c1c9805f015a1d1c3f54061896611f43ed405f8fa218ec2a3878506261ec43f286f50fae0e4c00e800f074202e405b835900ca018402f81350416041c2c882790fb6126c68040ad8fca019402f87f1015a) (ReplayFast.packedGroup 6 0x53c0d882cb0c6e2c6457c8add0db2217a11bccbb1cf506c601b81b103eb08bc73d41b1806e39ec65d8036829f209c6f08c44806f069404c80370c6e2b1c30f873715f22b740db8b0c806f00dc6fc40ad815a053a01bc1a5006e0c4404c812f0cbe2b1c11b8b1915f22a9456e4037846e071c04c82c7006e07d4104835d05fe026411b83230d4e18ac3528697045a069456381dd03c2071c57685f70e8e06841b285c10aee025c1a2830d0f4603d46598b0b0ffe346201bc1f504120d7417f823706461a847be822d034a077411181e1096a2bb483581a106ca025c0c7812f02523c947a087db01e62fc401b80c506b63d2c1dd8287053e06c211ccd9d026907d60fa82ff0ae608e418583110c7a0bdc2a881188b9322fc65f8adc847307d42b98551047115ce36d85fa83eb07d46ca451f95220e821f0cc6715b90cd6354839b074200a45a281e885d31a9418e41f583ea17b47f141f5838e02640fa82c795f22b744e18b1883eb37ac163855105d215442a682dd057e068409789a7061a171c2e28c3b06ca0cd40fa42c78aa20b1c174c12f1e810b1e2a8854d05ba0b1c28f852305d20f82282cf4b098d0f8618682f90b8e269c0fa42e98bb20c2412842c78bd204bc18685c50a7e38ec1b282c70af10b767738eff06c90aee029839b0742211c54842759c120f0c7074099813209d415d8e7b059717b41ae82ff1e12054c0d288e3096a388c73682111976077409689f719ce30b213ac0990ae60bfc04c85ed04ea18f4188830b05ee0aec08cc35d034a04bc054812511c636e46be8c9d1bd205b410d81191cda3bc43cf8e4b1b8e388a08cc3630d363a5c08c8e22857708dc04c429f8636409c3508c09201a3062149c5d916e60bd42e44275813217b41ae82ff046e06840d288e3096a08e410481e103ba025c28290150c5508e60d284b511c632740c7835d05fe08e4736821d04ea0afc09182932076412461642759cda031c10e81a5031e0d7417f825b03b609d4711828b05761a5c352831a84eb3bfc6e3862903fe03f41568b8914be35ec47d4239834a12d44718c9d0342063c1ae836307c2181c74b8e4b01fa36e411c82e9053e388c10a9050847312d42ec81e304ee0b2c30283a1073610241b98714846f17b42b9855081330b74188812d05ba026418880f504ea063c0d081a5025e238c11b823d04721da481042379bd2327410d823685bb06941ae82ff05ba082419186a70c561a9434b809903ba078413a88e3096a068404b8661025a3c244fb8ce70c61198625a88e304121412318cd1d1c96310c7364505993a32cc68e42dd84ea02640c781a11976069447184b5193a0b74736821d121e2464330892485bb0d8c1f086071d2e392c07e8db917123394532866114e109ae135897c846f243c11b89248597238c25a8eab193a0f346a38ec884eb18c413a8769184e141418880f5061617142e3863d0132152416581a511c612d409682331a260b74483851d8d56336216eccab073631ba165c6310ed20b2c16e818f017909d604c86310a92077411781e1045a08241ae85d905fe069419188e3096a1a9435386970c562bb40c781a1012e09d47f283a1004e0ddc0918135061214746d8427584ea148c105490792de08dc4bf463181321542128c5270c6102661288827013237e2413ccbb1b69206e10e821b042a36f23a0cc2b185e0efc614414f829e30f204cc09908b30c44097865e813330cc2f485f70132063c0978f41061a03f42e385c51dce3fc40fac5e90a7e18e43a084c6829f30dc1df8c38813330cc2f485f704a20d94097830d152a17a42fb812f061a17641b281a11e82171461d841303c6096c77f80f3034a11640c784970a260d7417f814f00f602641a98f9d00b60a1c202881b03ea087410a8c071be507d619186a10d4a1a9c7ba86970c5607d441383cd01920aec6f648279be6408c697481b92463004644881b042241346308553188d206e486844512360e4c483414f8bd217dc097830d08260d940d085c70b8a069422c835d05fe3bb43628c410a46016c60b808117ee053c01b881b088a209a620c5d91e3218e4262441387363de42098eec98773bfc0538769002e016c09f4c3384a21532056c0ad079a0f1c70140ad815a38325fbcbf717fa0efc5fc4c178fb6087410a8ccd180f0f346f64c0598a2327c2a98c8a8363301c60b8c3903623102600cc3318752fce11d869506c92bb60d28a5e84a306941284923989231ec2a98c708d3b1a741b247db9a7a18ac35383228d5301440298310806f31646108c4f006e3012128c92304120d7417f83230d421a9435386a91efa1a5c3158df920d637841288a5f0776082a13ac7a304ea32cc03484b7806a340a128c617189630042b18bf3184e068430b809720d608241ae85d905fe0d940c7812f025218147a0830d1a7a1da40f780f30b8e17143ed8bf1126a2a2c31c84b704a202f4062828715d9312e0d084589803309c0d08617012e106404083e30a092fce1168d9495db2bb462a8c1d189600dc6004aed877e10945768f9918ed2fc65f88e4d17e509461288ccd18862ff2491d06b1e020e6c104835d05fe309c0d08cab0646025c1d086a50d4e0dd434b862b1bf236bc24b865f045a08bc2bb83651e4a248c6ff83c907a232cc6834dff99120f145fc8c551886312a644cc991912)) (q (ReplayFast.packedGroup 6 0xe5c2de85bf0a8e07840ec839b037e1ed43f5829919da0eec07e8385059e00bc41b8fc10c050a661dd80e2813f125c02181c7020a00040df84510532119404f8a45146e0a7c3a8874b0dd23b9453e88bb0c210a7e2e88a9b17750a66841809f86c6140c78d8a6d0c25010e1f28105073600040df85d906220c2c08585c705e2170404f81c10f82114426c8871072e010c5228a37088a373c7478cfb1c5e098432a404388a2173c14f829907e21d4439a89650e06188454e8a27008633e452e43f1853e129414cc5cf0e6e1b743a88703147a0a641f88cf51fb639cc23a83eb15650a7e6e88cfd1c620a7c73a44d987ca0c2c2e087c108a200041888105073606fc0988465072e038c2e285c70c722a2c1de4465a0d60f921f8c3f105323f6c5534413886229321f2c413038e0f9423244b785c60ce400f87ea88cb29444e28a4687cb04141f2445b871e0e4c558445987220e4c54f441386160bc408283e500022d8c31b810f0ea21c0c5288f69148d0f96471861e821f0f944b741058002043c6a0830d03b2171c17c8521020a1194265868518e910160a9900a87fb0efc73b43ef9d1238c42a98e9887cb2b740218a62873f10c45b14397a10627d477e85010a1641bc5ae429f84c20a7a1c5c391014d0d8e2e78fae86b731ac18ec3c31cfd0c6e57d8adf163622dc55b43099642271458d42e386721334678802a859f139c26042cb9c8609f2160c393143d0afe7808714853f0e441c9895885330e441c98a9884eb08f4294823284730e6c3c842138786376a0f4c0530a3d076e38a8f21037107563c08d7681c7075407183c3079a39f20eace7318c60f1c73741b9886a06e41e783cb192d06e663c83d11d4d059670b8113072d053e08c839b19723914089863b07de121208ecc5b1cd20f1c72f411989b2136c1cd40f390820d92000c197000103be001839e81c731941df8c688003018c00040ad9daa2adc56f8973161d029e5ae8a1280a330c46f383c71bb900de02883a0800300dc00080a71cf63c2465d812d034a0d944fb818f0ed202b43ac85a4815b210443c40a7800200dc053901106160bdc056863d0b8217d417f8118814f00dc00080ad014e229416f823b0556063c0d08769017902b618685c10bea03ba053c037031e029c1b2876905c5029e01b8001025e17ec0d2804f05fe0264792836311c60d7481d874d18590266720829880ab00a478b402f87fa114a000c001210e39ea000c0370002069416f85430a8e12d40c78239005e0c2c17b869c805f00dc00081a1114a063c0798037000204941848c270342077404b88a51e4a088c2a381a5096a238c0c782df05fe00bc02a82af20510156104835d115a15741cd80a700aa0a7a017c35d0bb2417401784090735000601b85d9000202b418583110b8e170407a810b013206941b288e3096a06847888a95023e2d0c04b8cd911a6233432188ca813302b431e8099006d02b600081a5096a063c11c80ad06ca06840c780e301e718b407940e3809e00dc00080ad034a12d447183651dfe038c28f8f250d560494184835d005f047c2bf85d905fe00bc12883ba805f09d414f81650516084c01784b6815b000405680ef834a12d40c78238815b00dc16c80ff059e14ac05683630c0e269a056c03705b20c247938098814f30fc70483cd1c39015610a902706361a9c3158cb319c60f34674400188b200dc2a0814f034a0154572811d06ca0d140dc80a7002e0ef416e830d01de370c2e38f4101e61da479281a103b602b47a5853300b6075400041db86ca03cc2ec82cb0a09075647982150422302c62a8c6118ba306c28a81d4837303d4027812f2076047c48589150ebe24720a7c2c1006d047601b814f006e0b6402a8ae50a82013c0f4851f00520ef42ce820b0be228942e882d9009e07a4014802101ea0afc2ec845b0371015601b85410bda015424b85f705ba1704186804f023a038c0f4851f209200a40d583bd03b50b2e165905c83b7125c2bf835d0bb20bfc105859120ba0b2c0ed831d0516084419190530d410c7624b81651bee248a165c3fd07c9076e24b8c0103b60f24442816481c70d940d085d901c50b1e1638c3d078a30e2163c3c907a2383208ec4970bee1704186804f0a820b642ce81e90a3e00a41de820a80ab00dc02a85f705ba1704186804f058207a428f90490052047208fc11f0422085462d411f987e08746fa411d8bee17041868541077a0b1c1b286ab031e16fc0d285ed0afe0d7417f820b0b2209d408e8f27069a1fd208ec12501523d2c1ad8533023e0a1c6028211018e047213ac275187d0b1e2ce820a8583176468a81a101c5047e62d8d591cbe39ac6798215023d06c661f8e0f078e3872071c55f1c820b643cc805b05022a8c160859a80ab00dc2a081a50bda15fc1ae82ff00aa0afc16e812f1e820c340538ce70b8e370c00b804b077a06c41b2818f0252269c7a5835b0a660a1c15780e28427031c10982c385863ffc03440e383b6038c10883230d421a947be86970586031c0618bf081c734c46a8831d0d423df4726876501c5076e60081db018e087408ec2c3023a0c8a0edcded078637ba0d8c037025e053e7a080998ed20e2c50d4055806e0b6472081db03c6157c68a81a1025e1fac18685c70b8a2a54800805508260a042028a8a806f00dc73d8099006e) (ReplayFast.packedGroup 6 0x2d8c04f814f010a047204fc001001a01bc6ab8b63037e00046ab89ef0bb2027c08e8cb90232163c099823b055a062a08ec01d016e39da04fc58b010a0464302406f801a27bc037802f88a2053c017406f823a125c00689ef1a4601bc65c8133013e402c0fe818a80df01bc2bb411d892e00344f790091a4617642a4806f02322aba037c001003a01ba082c2a305d5027e2bd82ad12650236006808d020e218c046800d1a4617043e085450aed023600689ef0102040c1ba808d1e5a00ba046c00d0102040c1ba801d096902162c8822f01c501be228806f080a08e2037c1c7037e08bc07181052105010e2e78042805f082c1178258801b0004613802f16e636041aa800d010a01bc1b9837d011a134c33f80b1012e106413c84be80df021400683e7005e2dcc1aa82f5184e000404684d30c8a027c23484bf00de068c1288001086213a431e8f3b05fe082409885fb10e208bc111822d04f2076c08e8a5b0c1a126c579856b15ed04760d8811d0526146c2c080cb08921b84352831e85273ad428a8c8f1491076e0ed8293078a0f44643429399320f2475d41db9d963b041e38c9e826300042188b7306aa0bd42ec81310bd6152436183791d8a3b441e08eae826313745b9835508d227dc07a863d038e00a479d850705260e142ed838702621d74305829b03b6172214dc1db07c109461b4800f067501be006808d09a602140178b7306aa000423484bf09ba19144fb80f50c7a071c79d8d81184e125c25984f1086219fc058809708320e1c03783e10bb604c43ae860b03b715a418441318e0e144472a8ad2813f00040178d81013d0236042800d005e2dcc1aa8d810002023404fc0bb0cfd0236266846909ce12fa042c00d005e2dcc1f18354801b00bc6c08b7306aa27dc17a80010bb202341be800d04a202142fd809f0bd60a6c33f82cd025a08ea04fc02f1e76023412880850bf60bd42ec8b7306aa00341be89f7184e17ac14d812d03b6388411d4085810a0234128802f05ea17645b98355001a0df44fb8d81000204c404f829b04760bdc2b187b084a300bc17a85d916e60d5400685270775027e25985ea811b00bc4fb812d005e2dcc1aa802905ea360404f8251011a1cc4000831a811b0004046853903fa19fa128c085013e043c0178f3b073618f40e389f70bb208bc128820b09f24172128c0f5092e0b8a04fc02f1e760e6c04289f7013e36042ec825103aa01b422a82599b5a0b1475383c51d41094609887910ac613da04fc02f1e760e6c042863d045e027c25990590415027e017863d1e760e6c4fb82f50bb215241289059013d094607a8497059609646334085805e2dcc1aa802913ee360417a8001010a09443e08e570a8e17a40988731063708ec17bc2cd0cfd0946017808516e60d5417a85d904a20c6c17b802f1e760e6c4fb83df02620f944718dac87cb01b422943df85ee00bc79d839b096a075217bc02f16e60d5417a808504a23cec000863d0bb208bc17b831b8bd6003217bc39b096a213c10542e38596096423d86eb0dda1c2c3a28f430a22291a165ca0d1442272c51442519b02000433f80b108a63302046c5750cfd02160178d810c7a071c4fb8f3b011a09441dd8451073608e4098808508a236b4252849b058a2a8456484411d4d0216228839b1b5a0214162c3cb07823ae2128cd810c7a08bc1dd84511e760e6c1058f3b13ee03d431e81c7092e09446338085928a0214513425184a209661c9838f142509465068391144102165068a21143e2224042844307f102360178f3b13ee2dcc1aa82f50bb202342a285e910e20e6c228800d02621e42046c02f16e60d540008d8113ee03d431e8f3b05ea17641cd8451096a238c234809f086a3c240a98251011a35ec218831a84a30bd429c8bf5150d027e1178251041500be01781dd013e197c30b802e83c315a452141d3a10603ec4fa41af83b227d42e783931341027e017809f108e027c0178a85005e359c07a81dd1a8200040df839b03c210c405b81af0a921b0c2bb8eae835f368c17b85c10b8e359c0ee8c270bb20bfc28981d3035e372a0e9c1d305c60b2a0e9c12d194106be12d8209058a3fe412c8cf51c5600e40d781d30cda19bc7ba86271e9a32cc6fd903518c50b8e09e83df04ea038a04fc02f1b46027c61382f7096d0a7e2a48d9685072dac39541e1a1062d8c0ec81e1072611ec37586ed0e161d142f785ab0a15027e01781dd1a82368c17b8d67000206fc61384310c922d8c1cd8451013e02de22c845b15a5027e739812f015900be01780b7013e043e2598e56816f00bc3e88001021e0a0c259865f038e339c05b429999962b6a05bc1bf0532420c02187510e1202da14cc9c51e360d8c1c9850115a90a0e00084310c6e0a0a087c02f0532027e0008431005e291c3e886370ea21ba4381843116c6027c0e389c515ba217c57c409f8c6e0c4418580f505e2027c0874299896621c2141c6c316c61d2c7728dd5082507865b184a903b327f41a389ec820b187c07ec4591e35027e1c98282808717445c98967159d00be017804303b2078425b4043805e0c4418580ff02160bdc171402f87ca04141cd8043038e00bc72b887108a2027c51b8a2112e6284a04fc5cf0ea21c0c1b18d610a062c1454e8cb1156500be1f2809f0f82170418681310086041400087c10bd2))) (q (q (ReplayFast.packedGroup 6 0x11ca1c1c6391f2e107a1becfdb0e0a1c1c772872b06af15ac1ab43799f623f6a1bbc43f0d150d6e252845d1ad10d5e65388ba86ab111426f872886a3374c6eb83c70e810cb62e78930859f132c167431f888a231a12cc55d118a02f47e0825886373b546998b0e86131d2c7728380860312c443842f788ea3c6c4d0899903a22602167c463059d0bc60e882e38b9e1272165c70707121bdc37242c9874a41040238420858b086c0e942c182d204d2151c021002207aa128c7130eba094214fc1b504650a6e0cb8018829f3c1c5e840e380522d5200cc019053600342ee80e30536003400c87d110fe053c7a1429b8c3e00642518a8c803300040d280190536135c2ee85cf0ea21d2c7aa8703092e32943e185cf138a0c0430d429b834a1f7214cc2111a990966456859e803300640068259000226dc4fd42939ac232bc38240198526096409e81c700322842149c259034a36da12cc13d038e3e9a09ec13d0861075628087030e1214646b0413d827a06ee0d2800103aa187a09ec1a5027a187c25587a0827b187c25581a50c3e0a4c0d2813d0c3e17347a2872b03761fa451d41bb89462b9a09ec25915fe04f45a182df1a2a0264119854303761a5212cc61f0956096430f81a50527128c55042598c3e12ac0d289490b9a1cd43858a570c3e06940068ca484a3227424687ac8473140438e422f905e2652110c4cb0fdd07f66d9855080bf2dcc02f408f8156023a0facb73173507860b686d083bb04b411041db8bca240a0eacca5062e3b62045c0c50115074e2388cb2835f04d40bc812282d30354831414f8952053a0b2c16b0f1d053e474831913f904c60ea8591041504761f68e0a82331bc46f241138abe02c416482a715460a0420785a2820707341b140f1801a080c8328ef881c73b5c7aa4043875a010a056c5cf206102960088023074235fa04fc35706a21302043cd1318bd01be19d903f06b101862588e56805f05e43ca401d805e00741ad402f9cde318c1e48e74803b0f3c1e08c64801b00340cc800d1362003400e8103099e2e9a00ec061005e00746d18ff7190a2ad200ec001001a00bc052806f00c2355c5b18023037e00741c3837306ee02b404381190226121423f830d02d20bc409b80f11d35007601482570002355c0df801d014a2d8c52388e3096a39d40988e3080c300bc000800d0a8e150c6ab811d00c20e1c0b280878c6e027c5234061805e04742ae800d09b600a4804800100de095c6ab80610a8e150c0df85d9003a291c0a781af07264174840837b1cde038c0438515045237ea0d7cadd0ae22b620a7ce791c6604c61c981ae823b00340179009000201bc6ab80610a8e150c0df85d9023a0dcc1cd8119022610ec82e830d02d208bc1788137026203c60788b150ae22c62078ca7301e20cb438241319d0a3a4c1e38c6c823b355c00e8637148e116404fc9a1010f11d458e40618002151c1cf402f80de0004006809f005e01841c381d3023a0774043411d837e3a6a030c06f001a00bc04f811d00c1021e0f08a4480c300040df8d57053e215469140438a02145c6a5850c805f00bc006802900c20c8400081bf029e021c0b28043026200bc006802900c2021c0b28387029e0c8400089ef038e144438581bf03b5077632c8f1a83b7010c39a41af95ba350c5314087801a00740a7802f005201841908001037e010c0438131948a28dc39a8621088a07842c1408782620034043806f005e00a4030809f003a053c1908001037e06bc73c8e2b1ce2076c2a98ac714d906be0a7800d013e00741c989ef038e06bc705829883b714bc30641af8e0e1cac1c982c1144e0a6467c8a228263053c52f8001037e04c20a7c09f000204741c381d2823b00040069083013e00740d7406183ba018204fc06f013e00340008d57037e41ac5b180ad06e6007447184b51d2d02b68078d22813f00bc006800100de355c0df854516c6027c04383730272007447184b50642291c1f78e7507262b7204fc001001a01bc0178d570a8a2d8c0df85d9013e05941ba853d1dee102c1908a5311c612d41f78e8f088a2c3204fc507002e008c01483e308d60e12017c09f077600ba04fc02f06e6003400e8001037e11446ab906b11c612d45b180ad1d1d00be006802f0bb20472017c02f001a027c691411d82320e6c0898d67155d027e2e38d64805f01bc1c1802f013e00341ba801d0002053c228811c829f00bc228806f0706027c0068375003a00040df8397026307d4071402f801a0dd41c1806f0002355c5b181bf08a200bc3618e851d260efc73c411d837e0e5c74183fd1d21027e2a28864805f007404f802f0a69027e00e802f1b6627ba017c5c1061612d4017406f801a000403781031aae027c83587f880df0034037837d023a021e040837b020501be006806f10b6021a046c73518ce0514385846e810f021c8358576810f00040df808d001a01bc26d815104123de429e8d571dea15dc6d28b63020a04c420a840b14a6348c4f785c10b8a233c1178a3f088a38bc7278cfb18d2097c0434131801a348c08385c70b8a22e41c28102811b01bc006808107c6040a037c00d00de0234052c0a50f81047626788a91605027e08180b50af90236037808d001a309c69185c70b8a27641cd83850fe202d42bc4085816215ea037c001037e00344f7806f1aae) (ReplayFast.packedGroup 6 0x24414284730026160a0b7c16f099a12fc2dc83ae82df2d1401d415d8aba0a041428a83049a20320adca47133a23dc0ad89f90c7a071c28b415b80020c945b18a0b0b9e294439a83310e16196a08fc8f5001a266a083c991001a23aa07fc5cf1e361cdc24481c70dda398a073c24b069a0cfa05ac9e300af0a6c2f686c6808308dc0208c6b009e0c3417c8067035d013e0838041009e015c62b80b5025a31aa05ac0410096013c02b8c571c02039c05a8e5081cf013c02b8c5701ea010415881250152358c6cf88e510d639341b08f1f0d7618ac3318cb302b503962f685aa816b031c14581250152358c3e48d9e80af012c07286e3009e010402588db016a03fc0928107134e015c08f8c3f043637040738e22823f083410a8c31193a039e1d8859d07d209dc781405781b6015c10682151862308c64e8fdd05da039c5ff405781b6387461f8d871a9e032402b807502de39347118f8705da091471240e782de01d414b8215193e304c649842901ce031430c40b59c020854635404f8082181c31e826b13ee18f4027804120be0bd402588db016a39446fa8297023e23941a4812d024a34140bb8c5b1ab23dbc06480c11cd23eb4679411f809627dc072c12d023d02d6020905f026e27dc07a82f5016a0844472835f177a341407240b593ee010482f832505fe012c700835f051a02d40a9c431141502d62f680b50082012c7008d4f02e20d2c17486b4816b05fc194404180962b340df80410c7a012405a8e39023d045e44a856b112102d602081bf1e76141c17a80b513ee348c1a0813701ea0396455886a816b2b343cc404986fe142a020c049159a14b40bd835905424104020804504fa33644648941062624ba024c04b0d0e0a9c150811f016a01240728013035d039605a868705420a9c05d88b3037e03940f5827d0c8217dc55c85c1133d03960df8687054e0a84025811f016a2b340f288c919b22aac04b4049809203940f2851d119103960f5827d0c820ee2024c04f009209f410140b5804a005402586870542047c05d88b3037e2b341a288db035e02d42fb83e9022e16f42f484d105f623c40e381e711de326c68d8293149d02d60148021002a0574072404b80960aac343404b816a012c2cf82051b8e054c62688c90bee17ec2f4842f1d3215f46e2892882a7081462b81ff02a5080e66c88c883ff371c4b5415380961d1c10140b58b36012e1028dc71166163c3038c5703fe1ef40d98153016a0ab4635804b03c61fac218892d004e0fbc406837b063a39d2025c2051b8e22cc2c7860718ae07fc7738e511c62232412f8cfd009640ea0ffc8b313de08146e3858f0c0e315c2d78c4d042e07fc05888c904fa19041da8310842f1e0c00a85a4840b081445982171dce16be77c869a8b4b00a468042179b8e0814459858f0c0e16942d782170b9622cc2e48d928b97371c10288b30b1e181c0a9839f18d517264f78dd100322d8a2d7cdc71166163c3038c5b1ca2054c5b189ef0b5700646c945a59b8e0814459858f0c0e08741cf8e50840b167c102821d0436166c6e4459f8e8e419a102c59f0e8e080c1028015016241022cfcc5b042e30c42cdc74720c9163e0df8eff0c79162e24d83d48b0703bc2084181a0d606022bec56b0ad2249a2bdc26303a515ce4629006845f0a6c1174567893611c22b1c77513d513fe26f849f09d90afe1fd84ff08a239141cd8de31f1a2ee20dcc2bf037108de00682368a170bd428544e1912e03dc514406580ca138229ec4df1faa163229cc317132111c65468a34858f173c23841b1858e06c2299ca5305362912234c469127d14be0f38b810a57238429589e5159624fa295c92513ca25fa290c4b31cce14842fd45278ba23632290c5e90a990a4e2b882928303395c2a38133030101460288efb07a20f14615451f9902123c607451b81b23c242d142558036095228cc29b086106d60da81ed001a412228bc9c514a10de61bc889c865716ec1a042f383a207344ce8267801a23da120c1d105e6090469b87050e1e3edc34882670655143629183ba892312446ad848d1aa9019666a806484ef09dc173450b80de0a8430345078b9e174448445058e4e14fa17bc5cf05ed0dde1c7837689ef133436241d783ae09f2275c49f14f1136626f80928947137c22284a289a7035c83140938bca0e046908092896f127c69c44ab87763af20dbc1b70ec619421fcc49f07f112a6252835b89be0d6c37986ff09d9128e2758d2d113912762528aba88ff174c46e4473918a2a0a238c5d10ba62702237c7df083911ae22e849b0fb111a64b780f710e911962ea8ef688b7073c4e243d7894a0f5a14cc4df03b620ec39941d58bc615ac0ea872d0b0a085c14c43d787263c7422286c913a20f5a046c5cf01190f561ea885e88b3173c1c9808c88a7114c40d87c71849114e10b820d043630d2021c1d100850d5e395875d06ad10ee1c98396886b179c7b48d4b012510661c8896320dd10562b3883487db14041f64413893624aa202c45d0936172a1f8c39307e10ff622281da870b0e4c1c243f9888a349a1f8c5010ea90fb60e88362847308e438b87090ec21cb41ab41598b9e0562051c04b01450f962f1856b0e6a1cbc70943e18b9e0f7e2b58e18872f12942f1883287131b9c37e84df09d90e162e787510dd21cd4385850b0b5e)) (q (ReplayFast.packedGroup 6 0x176c0218117034a05640ae8e57033e083c12c8af51306137c24f825d076d09663a38117034a056410785d3088a38642b4825f15e5083e2e98ae315fa1cdc376885f0f9a287a0cfc19f05e22bf20cfc5d305e22bac1fc8b1282bb1d1c0ae88f0833b137c68a834509d5057608b80430e8e29040e782e282b31d1c0ac894d022e1d1c02182f1148105661c381a50bee176c3a381591cae0edc1a2819d02ba2c1c20a8b0482bb17dc0d281591cae09643a383b7068a05741c380430bb6083c2228d45093e067a107c20f15e9096622884090d89083e3af8fcd09be1d8c380825917322b5a0cecafd15d609dc589415d82b20edc1a282d11cae0e1c0d2811705fe17dc2ed8747025a057454b8e450d3a071c0cf819d160e2bf453a8b04833f2bac579841515e906760ce8511084e1c120cec27d162505760ce803682b3045c17f815902ba067427b839c833b065c65a415d82b205a482281ae82b317ec0b487470a9a2a5c8008de3090206ba08bc1a50e8e00044ef80011326045c24f8001022e173c6c28992822f045c3a389cf00c62af208bc747022e00044e741178002010c0d28d49132502e626f84991e9d028e53d906706c9010e0ae80b9033e065c0ac80f71116225402183551119010e0ae81970172056407b889511161d1c08b819f0bee170407a830d05fa176c0518887064e010c4374159833e06740ae8a1d144e069450f81591441067e0ce80b90e8e288c07b8fb8833b03d45cc40b981ea2e642fb85c101ea0c344c787470bee17041868997132202e44ca415d8bee170407a830d0bb61d1c2fd854702ba26444cb88d5132a0eb40ce831d131d057607a815d033b17ec2fb85bf20c2121c6f18547033a049c0d7415d82ba067c52c820e833f05745108747144628745068419143e067c107c311111105762fd85470bee170407a830d0bb61d1c194815d11d6283c1078a2c82bb17ec2a385f70bb61d1c0ae88f114822854107c1cf1f4d057607b815d111e284c0cf8377146d057624d83ad08ba174c280815d0726239c10783030b650ca607b8a5910d6224444582fd075a0c7624d839307a90c462fb85c101ea0c343a38311131e26444cb81a50952264a188c74701ee287451181a5143e288418881591cae289a188ca2111d2116c51242fd932a03dc44742f98b9e11fa176cedb034a10c2174c2d112f50b8652583ad14650b061608c53042a37b2160c2110de90abe2af854710290a86526829b16c90a5e7d38a110962224c3a380030a990a4e4a5829b12a505be14984a109be17940b785cf1eee15a414b888114a10a5e0b785cf09be17947bb85690a4e28920b7c445093e05bc521429386aa137c2f2827d0b9e3ddc2b48a4884fb2c44222849f02dd09de24f83fc84bf127c6934259888a27a200fc025003e043482242518a7228d2122c029115d08d62228f1d1e1900761b8801c845f10dc26e8a8881a71784407400781a6001a10dc0dd1d0d085e1178938816b02d44f54113855e044a102d0650ada2d0a101c569133107fe47681eb94020c4c4c941e58d8e0bfc006815a834f1ea42c2419d9eae12c416085bf090d05fe59f817797aa0f0c5e5416f8ad214f20aec85f14c241ba051c3950a023f6c23e870704a1023e270899c8027004c047855d005a13340a480a2805b023c266855d0026057401684bb014718142dd8f26805b004c04784cd0aba1cfc3ad802d0aba028c208841682bb13342ae873f00760672051c55d0822028c20f41158702348435c408f899a15740ae817702ba38b4266808f022a113c05d814b03fe226c2614115811e23140ae8115099a157439f83f702de0d34459408f8aba133420e801302ba069c66280d10b46169c0f2852502fe12fc2e1808e82ff1574266841d082e057400981a7198a03442d185a703ca15043598fc3022a1cfc26e860502de0d147b68fa50a5505be30285bb067504560bf80130aba05740d3816f022a133467881eb05c20b3466288c5029607fc7a584c283d7004c2ae815d034e13340bf816f022a33c42d085a703d607fc11a88c483ff052c1a18ba883d7113c2668785055e130c0a588c482df15740ae817f099a150c2a3816f000618145fd80a50b760cec1a6825882df10c40b741e58aba107460f8cc4834f052419584d482df150c0bf80130aba13340b7841d082e013460f8cc51f7616e4574416f82fe112c2a384cd0aba1cfc20d8543000605bc26e819d8c8e12fa0b7c74b1dca2934584838102dd05fe0ae84cd0aba05de39f803b09760cac302416f95ba12947a4415d800613342ae815d002605bc30285bb1062093c42b8ceb033a0f8c2dd8ceb0b7620c400a824f00fe23141d081a7150505be25d86050bb200ea0aec55d099a18142ae84cd0b722ea425f815d02de401a0aec5b9099a12fc5d4815d02df112c273415d8b722ba400984cd0aba033c66240138aba13340098bfb168a1814377905b02ba0a1413f80910496003c46285a282bb004c2ae84cd0c0a2d14377800317f605bc1fb815d049609bc2b9415da0b616ec37784dd0aba0a0419d8091068a1e142d185a1086e112c1a7815d0a8622ca0aec955086229342f18fd9147d004e0b7855d099a12ec00986050b76416c675833d06821e2c048844f02b9004e0b783e309760204266855d004a004c17e882919d60d043c5864b0496) (ReplayFast.packedGroup 6 0x26444c789970876265208cc2090282056c0dd82090232050618b814681ff082407f8001042e04fc4ce815f028103fe10480ff127604666c9851902b503fe08c80ff039e06d20a0c1411325073e07f81190382264c4ca85cf11f107066888f5681ff03fc0e08a371eae07542f48a388383127c51685cf1eae17a44ff83e5145d03fe07f8445094a28844fe85cf057103fe08c8993146e287c1c980fe836b07040a081b5140628b451081b71a92245c4f941b5888a173c1eb825f143905064c783d7132904fe0a38119839a07bc0af81411e660464516813f144104660e681ef02be05047998043092e073c0da8205129a28bc26f8118840b0fb44a384a9128906d60af8f330086082416c820509ee04cc1cd838b058105060e681ef02be06d411d84df028106d65228a2d144211140da83770d16252c27b80a6847707bc0e6815f039e08ec1eb831f144908ee02184971466289c08c837712a213dc50c41ef839a0c4c50181ef141207541eb8a05110227f20f7c313039a3ccc50289ff09b2281a0e6c31305fe08240e181ff0966399c2df85db0bd227fc1898a05075a280c0e6831d13f907361898a051406212c1c388bd0e0a1be453b87388387010c24b815f0966070650f8a6d146d06d62e982b482bf12c40214147948e116c528414194660f5c50e413f8952290208cc5d31a4e129c4ee8363077e046204cc23b0e9a026447a81a511da0d54475407984e206d203bc21711ed01d612888ea80e7067c1c9877080e300342a1854705be2d9200dc07100360c5418c87b3001a1e1a038c7d300360a6c3f3401b803605043e9401b80e21e7403a800d0f8a006c1c686670d1201dc039907d0fcd01d63c38075039a1f9a03ac2b300e601dc132801b0d1e19a41c6401b80361d9a038c07500e21fb403c80770d9e1c8436e862f0fa901c603a8071003604fc3bd88672002132c41c838d0ba219ca09fc13f00e201e403b81472002132466e8848828f01e403b8cdd10b104fe00d807100f204fc3b7877d0ed6137c800855f0dbe09f41f984990a820b5c3738a690eed04fe03c8077071a199c335871903dd01d626686c500e301c42e7885c80e319cc00d838d0efd006e3fb8141033201c400d87cf027e1f4c0df8079068e2edc03a8077059d04fe3e981bf028e04fc25d807500e61f3c1a381c31991051e3e9813f09761f3c03a8077068e0a5a09fc147038204fc0398077037e057c67041ef8ab616a42fe41c18fa60d1c3e74147827e01c42ea807306de3bd45ab82550176051c25e81c10bd2048c43083f3038609dc0f7860919b6145467b41ef99fe3434661849306e1070e26782731ae904fe03882911dea01c4148836f00ea095c01481c3027e0fcc43082e105c607bc03a8da104b2137c16a42e383de0dbc03a82e30a2a18246c142e383de01d43048d9a85c336ec6c485151b550b3e311832e852f06fc6c5429180e2175449a80cf0756101c677425980ea01e403b880b13e2213419786ad0ab101c612c807100ea01cc03b82910292331c0c5c24b03150a4623282cf099e400412c807500e601dc3e982e10522331c33a8cc905c60a5c03a80730886115c6674291859e1f4c14882e085c70d1c40142e180ea01dc4f88a1f065e17443114291899e400414842d590120d1c3fe42cf899e400416a867102fa0b3a16ac2910fc1096612c855f1af109663f087f3012a096214bc3470ff509663ea82590fd90a460a48291087e01d403c807300ee0a5c4098803065e0fd436e86ae852f01d403c807300ee0ecc36b8fb704b220041978810852301d403c8077100a209441186cf0e461ac40a4832f0ff509de66f8d1f0a2a342a0a0c1410fee09762598042828301d403987f70baa010c000825d132612c441f8a1f028235d442884cd0ee6206431a8f351309097600085d504ee09746ba8851099a09f43b583770edd09f626784cb0ed909de0218497028235d46e684cd04ee174c13e8d85105509f6021849700ea01cc07b86350cca1ba423d8d53071e205a13bc7bb0f6e0ddc3df425d8002050212cc07900e601dc1d9868d0d9d084e47485451445083e2ae8fd0833f29bc523419d85aa22ca0aecacd154505661a88741079a084a081c5010205045e4ba829b12e1028e2f388f080a30e6c1d0804d0521010e0008043132200040218117034a264c00084d91331010e051804300a205643a38a33144e2914170849b07260eec74f40a380a21f32021c117034a083c0ae85f70bf6010c08b8547034a16fc02885010146176c0ce8911123a357421a8713143e1c1c35b8f53120106762a385d305e2067c16c819d122a15c40e5cc950e69067e46684d911a105762fd8043022e151c0d281cf02ba28ac14b8a3b086a287a0aec2f1138a28c421d8a31129e289420c8a97142d028e02881a50bf6151c08b80430e8e1574648855f0b2e1664051820f05fe079c0ae856f05ed05760e78453025a349469583cb1a51014617f81170bf61d1c0ae819f0a8e05a478081a5032e007c0d79069090240040f382590b2e1664051805108a6072c48984d9124109660cf85fb0a8e05a400f81af032e0bfc83484811ae9083e5168a3709b2290a0cfc15d02b2045c57781a51602136458b415d822e14041c3848882b3045c2b585d30bee176c0ac401f803e378a0acce131e8a35ca08bc7470bee)))) (q (q (q (ReplayFast.packedGroup 6 0x2c03f8f170c723e5c1dd80170a26026c5918b2916662cdc60183e7167e089c2868b2b168209147e28b2d001219da04dc07f1f2e17542eb809b01a307b4066c3cf1795026e78b801701be18042ff859d0872351c1c18199012d01fe00580110136167403f8fea81372d4c608817e801708c400585d50bae2d4c5ea8c110419002e11282310b6e16d41dd8537030a002a023c09f019a011c1188be0808f0334016809f008e096c04d8b39179e0f240688bdc819b027c12d802d008e033404d813f01a3175c2ea84b5013e096c0168047013603442ec8199203a05640d2819f00320bca09fc0d10bae082c822901d02c606ba066c6010bfe3f0c066813f0c72056e8258416827f08c45ea82310baa175c1e2815b17d103e61d68b64808f18042eb85ff169e03e45a5839b070610745a68375078e0e840238b2281f30f345a982311645027e016809f027e076407c83a516962d3c1e5813316a1076612d802d013e064c2ea85d90377042c59441938c02175c2ff8147169e0f1c1e68b4d16960e0c1cd41478baa17640dd85d50bb20f1c04d810b16f5026e06886010bfe18e48258417107a026a09fcbe116a60e947f08b3f0183412c081409f84b6073404f402d805a17542eb80c104b600b42ea85d70bb207542958b7f116604460d288e2818312d42ea85d9034a22ca04fc5d9042e04fa016c02d04b6027c04180c100aa2f5414e86010baa17fc113859d0a92051c057838317ea3faa060c09f010618042eb85ff01822f845ea838307362f2c1e683cb167e04cc5f440c1813e020c30085d50bae17fc1138231018210840888b3916660f2c05b8b3b027b04f40adc199096904467e3805580aa22ba060c083002218042eb85ff07360e0c59a8b7b170e030480186251eea2c7c3a48bb4813f0a7404186010bae17fc1d3815b07860f1c04f81111789027e14e80df0326027c5e5415b874e020c2ea85d702b6076404f820d97960f040f6cbe909f612d20ecc0df053a064e2ce82eb1fd606160d28bee82b70a7430085d70bfe02ac1188b39077e2ccc088c39b083a0dd41d0801504a502ae30085d70bfe2f8459f83bf17960e6c8229017008e11ba04fc29d0bae405c129407f817e002c0c98bee805b18042ff80830bae02ac1cd838300fe00b4269809f078e04441308b81039a2df2088cba1039a2e7204fcb2d04c22ca2016c6010bfe020c2eb80ab07360e0c016807e80e3159c3b8402d822218042ff85d707360e0c12d85bb013e00b4038850f067501c62eb9045073618042dc833918ea0e8445180471fc23fc47f5402d8c0217542ec85b905be0b340168070813f18042ea85d90b722aac0ad82df059a01c65b18471013e2efc1d6807082b70ac40cb819902b504462ee838705620bb4218851905be29142f7873d0e861b9c3108589088a06940ec40ab810618042ff818502220e0c055807e822317542eb8204815706141e083c3015609845bf8133165102ae5cf8133165901fe5bd8261172d00462eb85d9004201fc008802300f60e8405581ed022208340c28b4a841b175c2ff8601014a1754102c0b703df0bb430f418596f209845ca41118156175c3d587af0f4e10143d240ab80463c5c0c285d70bfe180405280ab20b6044422a822d04563f820c2c01100fe008403d81850ed20b920f5c52b16fd07662eb8a1f19062b820eac5d9042d073e5b18bc0839b17547d141bb842e14ac5be41b78c0217fc16441b58baa254a0d8ccb5006d056e2ea85d70bb2067c3638771046a35aa0a3c6010bae17fc06f8147014a11520a3c5b70b6a02fc282414181b606a209fc5d50bb214ba08dc5711f9d046658885691625042e10b852a82070f345e540ff96562cd428a8b40808301044c940f18442207a028c41100a102ce05984e681cb0b6c79b40a7874a2bfa049cf4505ad01662db8ff48037006c02c407980362072027c01b0c29012600d869280831114562401d814e13a400e8119039a399c25985bf0bd2010c4cb898b132226642b88d5d01261c5c38484dd0ec21cb42648dd509fa12fc1a384371312046c01d899a803b029c10482ff003a056c0cc800101c9007605380010412399c25981c10bd200745178a2301fe126c025804913ea010200ec209014e08dc73385c10bd20704259800102060e9c1d680f1009206fc00e82bb061501261048237038212cc0008f410c7a01e40278acd0782012419a82c08207029c11b8e670b82348c2f481c1000203fc50e888b0ba203c418680f5020626a44d140799cce1704186810b0966197c2ec860700f21ec2081c0a713fe399c2f481bf12d20eec63282151bf903fe05382371cce17a407880a71cce17a41dd80a7096635b410480ff043a08540d88def0b3a148207fc0a7038212cc0008209190230e424d8211041a315461580ff01b6012207fc1bf03b23192053c11901fe04fc0e080a7147a287c7998a390bc628dc1c98a2b1abe162a053c119027e070407f80a7144e29140818a32814f070479980a7148228bc5118103893e0e2442f40a78382029c24e8a2106b628b2053c1c102062d1425c8a0d141e029c1cb41038206251c21d8944827f050408c85ed027e03fc0f5899b1e66265c4c589951322127c1d68419131a004c1dd81bf13120d1c0db8e7f0962263a0a0c1190bda04fc07f80010086264c4cd84b11e66) (ReplayFast.packedGroup 6 0x2ac29a409981060824034800b013e0264294853117c22fb4055c0ab1ee62e02055c581051e175c1e68bcb0736412c1f38cbd16a50266005809f010601a47f0852504463d8404c8bd7078e2f9204cc5d701322f3c21983c3178a1a641cd86250c4e0f9c35f8fb50f262d3c4108bd90cf20db41ee8553173902662ea85d90131027e0418069001617542ec8b3f167214941118b41165202662c08a4500af015c556408b801617542a88fe08107022c034800b0a5214c45f0808317d9022e005808b0a4a3f82045c5b70b6a175455f40838b0201fe00e88f480d3002c0048baf17562cbc29483c7174900e65c080090baa17fc2ec82850215002e01c800b0012175483d80690a921544289820900fe2cec0418b33078209d459a408396522cec0048b2f0c02175c2ff839b081a0f9c05282851646020c3c9844d0c6606447de80bd1e7a0aac595407f8baa002c83d80690aa200242a48275041200242eb807f01162eb404c8bd080d32cfc5c08be900d2022a04dc18906b1019e0048232807341ec033800b0012175c03f803916762eb45e8821901330f0c5e3839b081a0f9c2bd8b50807300242eb808b165e2cc459a828d00ba0f04599839b07f610341f38b37164610ac01c80c304c61d5c0ba86571679022e00485d7079e0f245e18ba50736103410c83e70af62d3203fcb2916f60f245bf40678012019c005807f0baa09d42a840838bae24f44a1407f967e2fa4034cf970199019e52f8055167e13ec5f483c9019a3c045ea40558baa1522023c84503cd002e0e38437008e002c5998055074e2bb42ea85d70bb2067c3b885110e1a1b342b383d280ab16dc2da85d502ee2f0c0fe83c902862f1a005c5d70bb2014c7958055166a01a43ad825b073600741f3800a80ab01fc0298067166e0db42158009165e3cac02a81c70c0216dc2da85d50bae17fc2ec839b08220f9c052840d0eb60a04591823f167e088c0fe8b2b0aca004415486c7033e1dc44e4811d1ad60f743eb86d502c901fe2eb839b0bb201a43ad825b00a63cac00e85b70b6a17541f3840d03a60f245a98b51028607f2034c0530f35019e2eb837507f60e8a02ac5d903ce0a8c00485b70b6a175400e88b3042e0b7400889250aa2026429b82a0808f17542eb85d915da01ca019c5d50d8500b62ea85d70bb201ca008c0f3001300b42ea80090022089c4eb40118012004481a8b3e801300242ea85d90066011c1dd805517aa019c1688117075a0a844bd40678baa176407c847080ab00b42ea85930a91011e019801100121754023822d0462150c594807f005a159415885d50bae1764363819f0ee211c422e83930936404c3c6899d060a069c23b4047806616dc2da85d50bae176429d887b06e62f2c023805505a201ca02ac011167e035c01680090baa0a4c08240478012416c16f8431036900ce00885b70b6a00cc023887b167e005c8214033805a00442ea83bb0a9e2f5459f83a501561654782402d802217542ec802d0066153c59f8bed01ae410400a801704020ef45c78bd50a2a085c526403380220154113803280ab00b41dd8055046200b400485d50bb22f545f68b8f0a2a2d9415082e880ab020c01680110baa29341dd80fe805b004400486010b6a17542ff851300ce01a4104822d044e08c42a1805916822ca45958639035a3f1459b86771f5604845968083005a0e0c1368054810700242ea843100ff0b44149406980ce011e00885d50bb207342a8905b03ce06ec2ec81e70baa035c26983a5036e011a033c0110b6e16d429b818d00ce01a459f402d802217542eb802c80d3035c0fb4067802200ce1128b3e805b0e6c05b8b32802300b430085ff00660e0c825863900d204e4033801105a616ec136903f1e2e009c2dc8c7480d300b42ff86390c0200cc1c1904b082e020c04d80668067019c104802d0bae0e6c019822d044e143421c807f1c9201a203fc5d7073600cc21c8f5d00ce08b42ea83cd016e04f45ee4069978a2de45c28bcd019241ca019c5d7073600cc71080688067175c1cd80cd00ce00242ea905b05be00cc218896f135a25d2033c02d00ce07342ea85d71f2e0342033c02d0c7218042ff806702b60e0a033c0670bae0e6c034c10317c1019e01686010baa175c2ff85d90aa2416c0f3814707060e6c023c03302162d1a019c0090baa175c4ac896112ba257c069895a805b00242ea85d70bb2011c0168067179e3f1c1e8839b17aa2f441f38551096a15fc82d859309d2079c5eb8b7b032610a4019808a80cf00b402380090baa175c2ec83c707862f845e285510736416c1f381e703260b145be402d808e073400e802c808f0044104802d008e16747f580bf03222fba023c209005a08b40238b7b044e2e1c0d685d9006600242ea85d70bfe2f3c7e383d101920e6c8228bd100d20f9c25a86250c4e074c7be8f750cde2d3458f8f6710422ed45ad87250cfa32d40b08b691c9a2dc2023c5d50bae17641e383c9008e2f7425a8fe7025e06640cf8b5f0032023a023c3c307920f1c104802d0012004415885d50bae17642ce8feb0aca02fc05783e703a601fc168819f0d8e1dc41418586805b019c00485d702ee0e6c1f38fe1081a074c5a9400b881a074c5a640098b6e16d42eb85d904b600243ad81e71e121044116821f10f60ef40bf400984b600b404f8209008e)) (q (ReplayFast.packedGroup 6 0x1240b5800e80eb175c02683a1000a00242ff839b081a168c03382090c020294822800b0bb21d6c1118091012a09bc595878520d22cb459880a11649014e034801100aa019c10485d707362cec00480050baa014c10784b480a72c8c2eb839b07ce002459780050afe18042ff8591083a0dd4208805100a62ca2034c011167d019e2ea854f167d01560088067003a0152033c5130bae0e6c0048b2f000a17fc2ec840d009a208424585a316720e8459b85430aea1494019842301c62cac594807902d60d4a02ac5d70bfe18041cd83e700222cec023800b000a00242dd85d900aa10443ad80e300520dd41408543083a16844348087089e15d4675880680ab2c8c0048b2f000a15fc2ff8b29050a014e65e828b05122cac33c8b2c808f002c00280090bfe3efc27880468023004401ac053006a0014005844b0c0216e431c88a880a7001400485ff008f122c28685a2806b086c00540118016004401383cd0786086c5e740278bae0e6c005821b00a50046013801100120f0c5d2800502ee0f345e7859117ae0a3c2bf801d00120f0c5d2803500aa0d7401640118022175c00585d500a600c627884b4804f009c5e885d70baa12d4279800a804f002c1e3802709e6175c1e380270baa12d2013c00b000a18042dc8bdd08960fec4544011829e0f3c79c400b808e009c00580050afe002400e8e0500ce0d740d28125002204a40348031181a2fac5d6828f00a901a62ea85d711c62d82033c5d50bb2175c3b88005004e011c0338069073604a4039cbc70936343a034c005001600242ea85d70bb2112c4aa8069096a2eb2034c5d70baa17640058005089625542278027008e019c00e80c707ce04a40bc8125178e2d840d4840d0062408c0a8808916a1019e01680351c0a00742bf835d034204a40338055050e3232033c009079e2eb202ac0c70585011e013800b000a011c02a8be700ce2f4c2ea85d7096a0f0c225839b1791019e2ea85d71f2e12d45e4844b034a10c405b4055808e009c1e48bd31f2e0f3c5e44047804e019c023805507922da202acf97079e2d9a023c067004e002c00285d50bae011c5b78055096a0f0c225839b16cd019e013800b000a00242ff8173008e123c2498055175a2f443cf8b8d1ffa3f7c2d040558baa175c25a84370baa175c2ec844b034a32a44508770808f011c00486010baa175c2ec85b908e21da40d08365096a130409a834f0151011e0d285d50bb211c2013c5d50bae176459e8027164e011c59d848f00ce238a023d07b0015009e59e8027024a2c92013c129167603d468781af091a009c78b8b348017011c0058005001217fc2d1848b0a1a01545938129167501564bb812916da0f1c5b440478012001401b848b0bfe168c286804700a6002c2ea85d70bb2015459e8b3b00d22cd202ac009091617fc2d1850d0a8617542eb85d900aa0f1c5ee8bdf00d312d42498067834a11c202ac0090baa175c2ff8bd317a22e940b984b50f3e06440d18b87055a081c12380290e49014e5e18bc5078e2cca023c009000a122c2ff85a30a1a17542eb85d9070e04c425a81a500e500e6291854e806f00dc00e85d50bb200e410b8924807317542eb81d5121e101449640378baa176403a4033801224dc0658b2e8017180424b84fd1819001601c8033001208cc2eb8037008e2ccc822839b000a002c59c80cb00662cac01c82090c0217542ff85d90822014c014837306ea1d6c59a841d013a09bc21283c520e22cb459d8b3f164a15242898fb302ce05ac25a812309e62c9c2498b3c808f002c01b8b39000a17542eb85d9077e2cd459f85490a462d042c086c7148a065c1c9801915bd00de0028039041200cc00585d5008e2e2c145803717c215242898bc5006a002449b8f58806f002c01980471716002449b8039041218042ea85d70bfe17641cd904517c2152428980370822014c01483750eb6107404e826f20d22e745af8f4d1ed641b2023c0050072082401985d7079a0f1c0238b8f170a2e1c1cd904b10ee1acc1f38b4916ea2e4414785811979011e1e383d1079a001401c8209001617542eb85d9006e3dcc2a48513008e3f1c5e38523179a16043638a45032e0064097856316b1011e30085d70bfe17641cd90450822014c43b802906ea1d6c20e809d04de32d45cb8b5b1e9a3dac3404037807200cc033400580720824019800b001217542eb8bab165e2e0c49b80050c4a3dd41e683c717462e945d788770d6615245bb8bb11bb1001600483cd1746175c1e38ba506e6412c01b8004807317540058039008e01542a88be080ab17542a88f72808f175402340398baa00e4023c551167d00e62ea800b011615445f080c1007100ce00485d50bfe176403480330a9637c40238b8104fe042a023c0090bfe17640d9804680670024019806900aa08f2019c1b3044601a400485bb0baa366434a873117e610c401981ce80d3002c00485d50bae17fc2ec80690106026404f8b3f167214a42928223166a2d041428b29077e160459980b50d8e41140268305032e415204fc09904b6020c034800b0012175c2ff809f0a52149411182851ec202ac5f28bcf08660f0c5e2869907360144410862507ce0d9c5ec86bf07b502ae2ea85d9078e2f5c147858119a60d74363409f8016020c0348be1013e2fb42988fe0813f08242db85b50aca) (ReplayFast.packedGroup 6 0x1cdc37681df00920262028c0e501821dc2024c0f701d100ee64184011da500ae2aa80c28027014405b803b0026417c0a5814d026e181c125824d05ea030c461855f0092016c07a830f038e09bc0f1802b00b202aa02dc0c30b9e22aa024c04900b5016626688c507c6107201dc0b700a2004c02480890076171c19e813700ba016406185cf0bfa19ac06881550139017602880671ad500ee0288067016e35ac024803b00b30164293805c8077030c2e787370e0217f4335808901a613b426e87710076055409b84c681a712943b840d18186173c26f8f4909321dc205bc3ff00a1019e264803480a3021c05b856900a2030c28185cf1552019c006808920fe1d2c7b18f770e323b941ec84dd01a2171c07140678186140c2e787350e160304044907500cd014605b80c3010e140c2e780490e6a1d442fe87190dd219ac2b48557047e0304044805101a603dc0798345067e04dc0aa40f38b9e384c2d68a66815b16c405640f18aba391a075cd09078e2ffa073c0e717f20f4468340e7878a0f245fe409b8136369c1e88c1c81370f1404d4053a106014c7428e93078a3a6204dc3c9184102060248aaa80f70204262405580f2111403d40498332012406180870a06133c0a485cf00aa004c19e85c7098a0f6407840558186021c26781491552039c1a2809b098a171c1a0823f00aa03aa04dc0e70136066c040834e81cf026c0a4833d0b8e039a04dc14902ae026c0c5833e8137052404d83331349026e1a28087099e05241a085c70b82171426284c107b2345c04d83690d060aac29f80ae81e31d4c19f40e7899e039c0cd84c50486130204dc09b067d03a622e84788037000400d40e58726030a071c4cb097d020e109808281bf00743a7409f803a027a06bc9dd0185034e17f877081a3155c1778834811f12bc086408b875a23c2035c8e90a4e23b202fc425084631f2028c6bd00d500e604581d1011d004e0098a97002601447a5864d0072005c2af805f01a1004e01c80170abe034c009819d04fd004e00b801301a6071c04380c3195226fc3b840d3802e017c01c8013002e157c068c50b02b9030600e80c0807300e4135863d20ee00e2053c50319520e4424440398026014400b8337054e08fc2af8359031233b4338803880a3030c656800b040a011623a80868073021c06185a30aca081453f4019938a030a00bc1a5032e034402283ff05b2157c00b839b003212d401c4019802e157c81e8018802f157c0688017008a0b6406b803901a6157c2078018802f0ffc00082d90abe014400b80e30c9e03946c78034808b00042af8045014d035e1ff84b481a70a0422787991a2900e62d185a70072082a068c3b702f606840cb8e410abe006408980bc819b13743264047808e065c06180cd02a6065c238807300ea278432840cd88c6052407840c78eba183a061c1ef148d03060f78266817f07bc53540b783de079205ac1ef08d102be0f78a4c815707bc07e40a983de0c6a052c1ef0d8502860f787ca813f07bc191409d83de2b0a04cc1ef146902560f789d4812307bc549408f83de2582045c1ef137502260f7899c810f07bc528408383de28a203dc1ef130d01e60f7897880ef07bc4ab407583de28fa039c1ef13f101c60f7895280db07bc529406b83de229a034c1ef12e9019e0f788f680bb07bc45a405b83de225a02cc1ef116101560f78a510ad2294a029c11b023101161d28f09008a3fba023c4db008d013625987cc800b001469a4049800a23fa023c0051e1d00de00282a4806b001464d4033800a06f2018c0051b7d00b6002905c804f00147814019800a1812008c01d18ad003e1c981f28017001477540098bca123c3074005800a17542eb85d900e200142ea85d70221001600c8be9000a00640048bad001e2fac2ea801100162f1c0168aed0a6616045ee4005801e00645f58009175a0a3c00285ff0afe16842d1851b16fe00dc1048229171a03a40358fbd0d2e3e7c5a88f31178e00b41ae82bd1ef5004600780108037007403b401982660012008c0050b6a17542a8822900b1003e2ea85d9001e06940cf801103320062008c00f0332003c2ea85d90bae06943b8800500224114834813308e2126c0478b608023003c2ea85d90bae06943b8802d000a04cc039400f8bae175425a85d50bae238c002800f00da17542ec80110a32067c3b4801a80230014007806d0bae17542ec801100f6006c6b5819f070a1dc200dc00900b60d92008c009000a003c03685ff16a2006c0088284803700245d6801b16fe098c0da401b800a00467c88be8801f007400280090baa175c2ff85d9074a3ea410b8285123e07aa005c0050bae3cba002c0350022002c00783c9079e0f44002802708962f3a008cc0d0015003e0058005001e00442258c0c8023002c2ea85d707362ccc17680b6801f002c00280090bfe122c2d18b39078a0f2c59a86b31665002e00585d50bae004459d8047166a003c59983bf00622ce2007c0110016175c822800f030e2c9a007c5d70736004459d8047166a01740048b2f000a17fc02a806700d2014c206804d1042168c59c83a1006601d4007828b05122cac2b68b2c801f2ca459b84230412002459780050afe003c0248b2d0256334430e801b1661012600585bb06420aa46758352801f0824002857f001217fc12d8c7304fe))) (q (q (ReplayFast.packedGroup 6 0x74035403b8026126c03688f51e6623bc01d88f080db004c24d85470a8a292c522803b872600ea032ca5511dd018e008806d00ca018c4ff406d803a004400985e910e62392032c0130e8e004403289ff07763ad41d68a0480cb004c008800100ca17a44388e6703fe127c4ff4065802600444ff849b13fa01940368a8909ba28243948a0480db004424f8a0080d3004c00880010a4207fa032c0110026007479989ff00c6395c47240638026004424b84b113fa280c1c98c830dd61b2c769805d8022281202ccc8f1461015e2fa80128083132c7808ca2806b0eb424f8eb4800700d4001805700b2010403f405b802612b426e85df19ae197202bc05700b326441048041023d011e00984ad0bbe0afc32e40418082080c02385cf1329011e2f28047133101561d6854d1d7d011e0098cb7045e3dda020c9930082015424f804700c2004a02ac01300c2274c1b58013060227341f08a2e8083015c0208993093e011e27f86fb1dca16344c984df133215a47a485cf13c501060098f331326015c27f86fb1dca16344cc8571003a237a01ac047008200d402a89af145e12e44e640559326015421f801d11ad01564c9825f003a0be201ac041006a1484009403580260134023804109a20e1c01a801d05ee2372020c013008213442568047021e399c2df8483070e015421b8a8909ba016402d89b306f226e202dc4410972278a02cc9b50882279a02ac047008b26544cd81f3132d010600984b11cae01042288993008a2642023c0130602004c79980130bd212c4733899308a2010402b8045893e2f6c6934017943a011400b8001131d005e50f85d3002d011601c8013143a043c2598871008700444fe8a27144608e45104039803a23a2008c0130072015402285d30086125c02d8a1f11f2004c01c804700aa016402d8a1f00220114021849715822b5c5688d3b07da0d141db896c80b7016402d805d15de0e4c23a8af680bb004c02d8059032e0114021849700ba137c27686fd0dce320c44c83931181017602a8a3c80b7016c2228011008a174c02e8045088a174c05c405d87be28ba02dc1c3002501660098181008f004c00e825d11da004c024801d0022065c0228043092e00e447488f110d6028c26f83ad1d1a2262008c01320d63ccc03f801320d601142e98039003a016c0088445008e097c48240118026007402c906b00720974008405b802601148358197003a21b401c890901ee11ac4894059834a065c0228039143e03dc446404f8bc617945174049803a23aa022c045000201240278f330025013e02a804f1325015e00e88d88093011400080391382004c0228001139a277c02485d10002137c184899880ab0974009404f939a05bc4f14045802601140c08001003a2352024c25d13250116009800104ba264c02280470026000401c89bd088a010c24b8298808f004c2228043092e0e4c5b586fd09dd011600980010072010c24b89d3138e11741c98269133100e60af8012802324442358a1e80030004006801d002200e4009800d003a070400088eb11da1264474403991da34ec4754005945e137c51c40018022004c11b80011cce17a42598005037e00740e0800d0a4200dc1cd856f1cea318c1e483bb1cdd00ae00e851f11d500460028001001a0042002c02b002600146b6402d802615041dd400580720bd4185800d000a00ac11b84c90f7200d4016871f1e2e082a015c01313ee070407a802a800b004c0e0803905ea0c2c006800503d20e6c2f485611ef21ee420481f5085a168a01cc01313ee03d42f880131cce12c4015c01d001a0bfc08388ed1a9223a2011c5f70025006e2fc8012803301f403d40138182006400980c3014e021a009c0c10032004c06185cf003611c400bc49f1b09004e02280190072004c00b8f17005601ca00bc0170052008c04740398182030c038808903a2005c01c8463002d01160228017052a0222022c199008a0bfc00b8087008e030c0408073002e118c40f8387048201c2022c199010200644ff8091008a01dc1cf80c3002e135c7e6875d08c60b2a022ca97002d00e62e787510d3e12bc6c8884b01ea0e1c05683068057006419281bf073e005c06084711552030c01584af00721374338813b00c900e600c839f1552035c063402b803211c42e784951ad5006e6b58019810e0124044801900da174c3a58711002e2aa42b48f7709ba19741ec802a803300e400d80190a86157447e85750ed203c40c788c48033021c00b83ff0092042c00c4039810e012400b83ff0186011401c89c48037012400b80af010e069400d83ff08360154034804f00f1015602481a5003602bc043841b0e961c4406180170bc615c47bb8a8f019a02fa00dc1a50aee029402c81a5014a021c00d80af0092030c20d805505a215840e54055938a015c54080551c31016622880a90a923b3a028c4cb18e900e61c88038809f15c4441404980c6005a01ec0bb09cd005e02481a500ea014400b816f0139005e02481a500b2005c04e89db11c6361450f4017807a238c00b403d834a012200bc06d0092030c1c98017032e01641ae8c67016a02340a2803d03a2072422f84610142013c351809e80b300040244051870a030a024c0c101120124060877110fa149c238404981821dc402880c10092104c04a40498332054c02880c113b6) (ReplayFast.packedGroup 6 0xe42658485090606443ca86ab09220054685826303ce377a00ac05b0e3612fa003c01d0096383c72f828b1d7a138c27284f9097e130400380ed1a121b04131802b01b23772009c4f5000500160248019075a0eec043849f09be3af401e80b30491000e008800d0016000400e8049119200641d68003010e127c0f3800f077637740e888d480070004005804900320eb400e800d11920014030801507a2126c01c80410026000c0b481e7001e0744615401580320eb4464854d03ce003c2808037002a11f401c8041000607446ee400d80160004008801700c200b401185c100ce006402483ad003a021c24f84df1d7a00342738e7f03060cf403e40178016004400c8049002e0eec02a4019803a23c200bc00b0092127c0344015803a239a007c01d11dd00367a584aa8017018403a80770412003c00b84cb0082007c0068199032201fc0d185bf0b7a3644241812d008e006403580bd000a00546b88c810192002c25d84031b521cec075400b808232042658019017a0a1c6c88101090608240288eb1064a006c047800b03f2093c80e82fb1c1e38f4075822d007e397a00dc4230996120c020827b01d6037c1f58171142a284c1968a18802b132c00c8483008e0e1c00d8d91025a06641e3842500660ea400a84bb1916008413d8bff07d62852010c28704120f9c04783db035607e43698c15187d003600b81950996118c338865d0c7e0e64006806c803f132c0174017801e01d403b80010776009400b80dd14be195c070819900fe16fc0138043075a007c1c98e9f010612fa00fc45d132a20b44474017800201dc03a8025000a00cc007801f077600a40cc8021002e04b40184033877e0eb400d40319a7e29b417e4029832a00a45198a3d075a137c75e4029888a287c51583f1146d009603a8a2f00ee010c520800f14d9008600081350362082a00fc3bb024e05e47bf80ed0246007c10580dd0cae0384260400f80ea01dc0078179004a001452f80790042009e00d8a2d07262872012c3cb004e126c01280790085003e030807500ee0824007800507960f441e280270936127c1dd8043099600940cc819100fe068c03d85bf0b8216f46c8889f003204b405e8c0f050e00a45228a4b0972286408681ab03f230e401981f1006219ec02f8f1f0976393404d4033878a0f4406280cb01ce31540e2809680630a1c104844914321b840868fbd035607e40f88c38805301ec26e8441087a111c0148a410ad615dc6434029981e0de402e80bd050e078450a8c1d021a210c0fc800b05f6253411682b6804b127c01240278796006a012ca3701f628e200dc045145e28cc1be8a2c801f01d403b843701ba297c070807f0b7e006c5178a33145a0094241800f143900965178437070e07ca00dc07714be01fc2df807501ba038482c849b0086006c24140218936010a00dc40b004d005626280310e35004600d803b00ca1ee2006c0291e2e035406e800d002206e2006c0dd01aa082c80b801101ba0354105800d00520054077854c8023037406a820b001a02c40128021002a01640328509202e0204019857900e100360148f17009a036c06780250042014c0eb800d01aa03740dc804f00e6021410583870162008c2e0806f05ee0042029c04d01aa036c2b6829e809b016401d81fa802300440294013809a004a043c01103fd012e008804a81070afc00940818ca6004a03fce67002501f60088c5680df0044037407b9512004a03cc797002501de72b801280eb21c4009407380222b32038cbb3002501b600889aa80d7004413c40658be6004a031c4b3002501862fd801280b317a4009404f8a8e004a022c01113fd00ee2a28012806b004417340098962004a002c0130076007400280091446020c3f14009802600ec0008005131e0b1c00483df144e0abc51083ed12890016009800900c601841808005002612c40008c91070e01142e98f45006a0d5c65b8a48806b292c07d8a44800b214c009800909620c04020806100c600042bb804f00b2001401a856b06ae2f8c7a240598026002418080610aee12c40208ec71d6e3b346af849f00b1013e009804f0962132c26e846309060e1c02285d31eee323c02c825f147500260088013000200ec01c806d03fe2a2426e8e670bd200744788009022a23ca004c0110026018c000803b0072019403584b1099601b40ff8125009a3e5c0248e670bd2007447883ad1ade077463f886b00e203d40398e5d06be1e7c004816d0ef21d72039c0130022000401d803900da07fc544804d1f2e012473385e9003a23c41d687890fca3aec2b888f280e300740458eb480db004c0088063007600e4024806b096213a424f84df03b63b1c1af8e6902fa0502032c0130962132c032848480d7004c25884cb02122764032c46703ba06ba01aca33006a28f201dc01300760074083800111aa01944c984b310e201c2032c01d0a4e041a01dc06d093600ec22e801d00c900ee009906b002601b401d80730966126c0358a41094628da039c06d00e3126c1dd8eb5075a29b4520406d8076012400985d107be28bc438849714da28b2035c39303e60e1451c403b803a00ec4758013007601ac1578a2d15e2251a035ca330077004c24d85d108da007401d8d6d00d601b46c28a3c80db004c6b6849b00020abc2938a37206e1162035c0131ada)) (q (ReplayFast.packedGroup 2 0x41638003092e287404984b70aba2832005c009000a287c0058003092e287451184a3144d0026004800280170164003803b00ad001e00180090006125c01c800f154a0122002c0630007000c00883bb001a002c000804900320eb4002806100fe16fc00980070b3a00d2003c199003a232402480070936) (ReplayFast.packedGroup 1 0xa000c0008393092e24ac23a8a30800b00040028a2d0a4e28da000c0050012001c50f800b009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28498 : (runProg 6 (evenMask 217) (s28498,get4 s28498 0) p28498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h91 h94 h100 h103 h107 h109 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28498 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4407 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,(R (R Z5436 u27 27) u91 91),Z966,Z966⟩,⟨Z1956,Z6741,Z1956,Z1956⟩,⟨(R u126 Z3205 126),Z7601,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),Z5606,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2180,Z6865,Z2180,Z2180⟩,⟨Z3517,Z7779,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z470 76),Z5141,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1290 28),(R Z5840 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u57 Z2509 57),Z7010,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R u71 Z745 71),(R Z5303 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z6394 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2888,Z7314,Z2888,Z2888⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4535,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R (R (R Z5467 u27 27) u91 91) u114 114),Z999,Z999⟩,⟨Z1976,Z6774,Z1976,Z1976⟩,⟨Z3335,Z7627,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z302 7),(R Z4982 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R Z5718 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,(R Z6881 u52 52),Z2248,Z2248⟩,⟨Z3581,(R Z7801 u52 52),Z3581,Z3581⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5179 u114 114) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5869 u117 117),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2644,Z7047,Z2644,Z2644⟩,Z3808⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5336 u117 117),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6486 u52 52),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2926 u128 128),Z7369,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4602 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R (R (R Z5494 u27 27) u91 91) u114 114),Z1032,Z1032⟩,⟨(R u36 Z2042 36),Z6815,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3388,Z7673,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),(R Z5044 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1206,(R Z5758 u107 107),Z1206,Z1206⟩,⟨(R (R u109 Z2344 109) u125 125),Z6911,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3644,Z7829,Z3644,Z3644⟩⟩,⟨⟨(R Z624 u45 45),(R (R Z5209 u27 27) u91 91),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6026,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2697,Z7158,Z2697,Z2697⟩,Z3861⟩,⟨⟨(R u65 Z854 65),(R Z5376 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1820 36),Z6598,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2957 121),Z7497,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z5548,Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z6838,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3451,Z7715,Z3451,Z3451⟩⟩,⟨⟨Z387,Z5086,Z387,Z387⟩,⟨Z1227,(R (R Z5796 u107 107) u114 114),Z1227,Z1227⟩,⟨Z2408,Z6973,Z2408,Z2408⟩,Z3691⟩,⟨⟨Z683,Z5266,Z683,Z683⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6154,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u126 Z2818 126),Z7259,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3884⟩,⟨⟨Z904,(R (R Z5404 u114 114) u117 117),Z904,Z904⟩,⟨(R Z1897 u45 45),(R Z6682 u52 52),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3021 57),Z7552,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4343 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4435 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R Z5440 u27 27) u91 91),Z970,Z970⟩,⟨Z1961,Z6752,Z1961,Z1961⟩,⟨(R u63 Z3231 63),Z7608,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z269,(R (R Z4956 u27 27) u91 91),Z269,Z269⟩,⟨(R u7 Z1132 7),Z5615,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6869,Z2187,Z2187⟩,⟨Z3524,Z7783,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z479 76),(R Z5151 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1322,Z5845,Z1322,Z1322⟩,⟨(R u121 Z2548 121),Z7018,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨(R u71 Z751 71),(R (R Z5313 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1715 36),Z6426,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7329,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4132 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4554 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1006,(R (R Z5471 u27 27) u91 91),Z1006,Z1006⟩,⟨(R u7 Z1987 7),Z6798,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3353,Z7639,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z317 7),(R Z5008 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5734 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2256 36),Z6888,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3586,Z7812,Z3586,Z3586⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5184,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1464,Z5974,Z1464,Z1464⟩,⟨Z2649,Z7090,Z2649,Z2649⟩,Z3826⟩,⟨⟨(R u80 Z808 80),(R Z5348 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1767 36),Z6510,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u57 Z2935 57),Z7379,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4651 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1049,Z1049⟩,⟨Z2054,Z6821,Z2054,Z2054⟩,⟨Z3415,Z7677,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5058 u27 27) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,Z5771,Z1212,Z1212⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6923,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3653,(R Z7844 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z5215 u27 27) u91 91),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u63 Z1563 63),Z6050,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7182,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3868⟩,⟨⟨Z871,Z5380,Z871,Z871⟩,⟨(R u36 Z1827 36),Z6618,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7518,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4714 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5568 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6851,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3456,Z7723,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5092 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1231,(R Z5800 u107 107),Z1231,Z1231⟩,⟨Z2454,Z6977,Z2454,Z2454⟩,Z3710⟩,⟨⟨(R Z703 u94 94),Z5272,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2827 63),Z7266,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4064 u27 27) u91 91)⟩,⟨⟨(R Z913 u114 114),(R Z5413 u117 117),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1925,(R Z6694 u52 52),Z1925,Z1925⟩,⟨(R u121 Z3046 121),(R Z7562 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4348 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4455 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z975 28),(R (R Z5457 u27 27) u91 91),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1966,Z6758,Z1966,Z1966⟩,⟨Z3317,Z7615,Z3317,Z3317⟩⟩,⟨⟨Z289,(R (R Z4961 u27 27) u91 91),Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5634 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6873,Z2198,Z2198⟩,⟨Z3534,(R Z7789 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z483,(R Z5158 u107 107),Z483,Z483⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5853 u114 114) u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7023,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3784⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z5318 u27 27) u91 91) u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u36 Z1724 36),Z6446,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2910,Z7337,Z2910,Z2910⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4567 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1015,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z1015,Z1015⟩,⟨(R u7 Z1995 7),Z6802,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3373,Z7656,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z321 71),Z5019,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5741 u114 114),Z1182,Z1182⟩,⟨(R u76 Z2284 76),Z6893,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3596,Z7819,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z587 76),Z5197,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5994,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2658,Z7107,Z2658,Z2658⟩,Z3830⟩,⟨⟨(R u1 Z823 1),Z5366,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1777,Z6530,Z1777,Z1777⟩,⟨(R u57 Z2946 57),Z7385,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4674 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R (R (R Z5504 u27 27) u91 91) u117 117),Z1070,Z1070⟩,⟨(R (R Z2077 u100 100) u103 103),Z6825,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3425,Z7701,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z363 71),(R Z5069 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1219,(R Z5776 u114 114),Z1219,Z1219⟩,⟨(R u126 Z2386 126),Z6931,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3663,(R Z7851 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z652,(R (R Z5219 u27 27) u91 91),Z652,Z652⟩,⟨(R Z1600 u91 91),Z6086,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7227,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3876⟩,⟨⟨Z882,(R (R Z5386 u107 107) u117 117),Z882,Z882⟩,⟨(R u36 Z1836 36),Z6638,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7535,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4318 u27 27) u91 91)⟩⟩,⟨⟨⟨Z194,Z4927,Z194,Z194⟩,⟨Z1109,(R Z5575 u114 114),Z1109,Z1109⟩,⟨Z2151,Z6857,Z2151,Z2151⟩,⟨Z3491,Z7770,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5097 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5805 u107 107) u114 114),Z1235,Z1235⟩,⟨Z2485,Z6987,Z2485,Z2485⟩,Z3718⟩,⟨⟨(R u7 Z722 7),(R (R Z5279 u107 107) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),Z6266,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2836 63),Z7274,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4094⟩,⟨⟨(R Z938 u27 27),(R (R Z5424 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6714,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3105,Z7582,Z3105,Z3105⟩,(R (R Z4358 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4527,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R (R Z5461 u27 27) u91 91),Z982,Z982⟩,⟨Z1972,Z6767,Z1972,Z1972⟩,⟨Z3322,(R Z7621 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z295,(R Z4973 u114 114),Z295,Z295⟩,⟨(R u7 Z1148 7),Z5710,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z6877,Z2243,Z2243⟩,⟨Z3548,Z7793,Z3548,Z3548⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5163 u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 Z1412 28),(R (R Z5858 u114 114) u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2635 u52 52),Z7027,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3801⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1756,Z6469,Z1756,Z1756⟩,⟨Z2917,Z7350,Z2917,Z2917⟩,(R Z4176 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4575 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1020 u92 92),(R (R Z5489 u27 27) u91 91),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2031 36),Z6811,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3382,Z7667,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z328 71),(R Z5038 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1200,(R Z5754 u107 107),Z1200,Z1200⟩,⟨(R u109 Z2330 109),Z6897,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3613,(R Z7825 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z602,(R Z5202 u114 114),Z602,Z602⟩,⟨(R Z1494 u94 94),Z6010,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2662,Z7139,Z2662,Z2662⟩,Z3854⟩,⟨⟨(R u65 Z847 65),Z5370,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6578,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2952 121),(R Z7393 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4683 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5517 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6834,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3443,Z7708,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z367 71),(R Z5079 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1223,Z5781,Z1223,Z1223⟩,⟨(R u126 Z2393 126),Z6955,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3674⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5258,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6138,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7244,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3880⟩,⟨⟨Z892,(R Z5399 u117 117),Z892,Z892⟩,⟨Z1871,Z6654,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7546,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4332 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4941,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z5598,Z1118,Z1118⟩,⟨(R Z2161 u46 46),(R Z6861 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3501,Z7775,Z3501,Z3501⟩⟩,⟨⟨(R Z461 u12 12),(R Z5111 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),(R (R Z5812 u107 107) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u80 Z2495 80),Z7003,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3756⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5296,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1695 65),Z6370,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z7284,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R Z4106 u117 117)⟩,⟨⟨Z944,(R (R Z5429 u27 27) u91 91),Z944,Z944⟩,⟨(R (R Z1950 u46 46) u54 54),Z6724,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z3121 u92 92),(R Z7586 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R (R Z4364 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4411,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u91 91),(R (R (R Z5437 u27 27) u91 91) u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1957,Z6742,Z1957,Z1957⟩,⟨(R u126 Z3207 126),Z7605,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z247,(R Z4948 u117 117),Z247,Z247⟩,⟨(R Z1127 u94 94),Z5610,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,Z6866,Z2183,Z2183⟩,⟨Z3519,(R Z7780 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z472,(R Z5142 u114 114),Z472,Z472⟩,⟨(R u28 Z1291 28),(R Z5841 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u57 Z2512 57),Z7012,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R u71 Z746 71),Z5304,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z6406,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7323,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4539 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1000,(R (R Z5468 u27 27) u91 91),Z1000,Z1000⟩,⟨(R u7 Z1981 7),Z6775,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3341,(R Z7628 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z304 7),(R Z4985 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R Z5721 u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2250 36),Z6884,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3582,Z7808,Z3582,Z3582⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5180 u114 114),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5954,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2645,Z7062,Z2645,Z2645⟩,Z3809⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5342,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1763 u114 114),Z6502,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2928 u128 128),Z7371,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4603 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R (R (R (R Z5495 u27 27) u91 91) u114 114) u117 117),Z1044,Z1044⟩,⟨Z2044,(R Z6816 u52 52),Z2044,Z2044⟩,⟨Z3390,Z7674,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),(R Z5045 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,(R Z5759 u107 107),Z1207,Z1207⟩,⟨(R (R u109 Z2345 109) u125 125),Z6916,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3645,(R Z7830 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z5211 u27 27) u91 91),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1499 u125 125),Z6029,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2699,Z7159,Z2699,Z2699⟩,Z3862⟩,⟨⟨(R u65 Z856 65),Z5377,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1822 36),Z6602,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2961 121),Z7506,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4703,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,Z5549,Z1088,Z1088⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6848,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3452,Z7718,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5088 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,(R Z5797 u107 107),Z1228,Z1228⟩,⟨(R u63 Z2418 63),Z6974,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3696⟩,⟨⟨(R u80 Z689 80),(R Z5268 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1640 80),Z6158,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2821 u114 114) u117 117),Z7261,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z3885⟩,⟨⟨Z907,(R Z5405 u114 114),Z907,Z907⟩,⟨(R u109 Z1902 109),Z6685,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7555 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4344 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R (R Z5441 u27 27) u91 91),Z971,Z971⟩,⟨Z1962,Z6753,Z1962,Z1962⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7612,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z270,(R (R (R Z4957 u27 27) u91 91) u107 107),Z270,Z270⟩,⟨(R u7 Z1135 7),(R (R Z5619 u107 107) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z6870,Z2188,Z2188⟩,⟨Z3527,(R Z7785 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z480 76),(R Z5153 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5847 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7019,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3780⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5314 u27 27) u91 91),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1717,Z6430,Z1717,Z1717⟩,⟨Z2905,Z7334,Z2905,Z2905⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4555 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1008,(R (R (R Z5474 u27 27) u91 91) u107 107),Z1008,Z1008⟩,⟨(R u7 Z1990 7),Z6799,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3355,Z7652,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z318 71),Z5010,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5736,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2259 36),Z6889,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3589,(R Z7813 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z581 76),(R Z5187 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5978,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2651,Z7091,Z2651,Z2651⟩,Z3827⟩,⟨⟨Z811,Z5350,Z811,Z811⟩,⟨(R u36 Z1771 36),Z6514,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u57 Z2939 57),Z7380,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4655,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,(R (R Z5500 u27 27) u91 91),Z1051,Z1051⟩,⟨Z2070,Z6822,Z2070,Z2070⟩,⟨Z3418,(R Z7683 u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z344 7),Z5063,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1213,Z5772,Z1213,Z1213⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6925,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3656,Z7845,Z3656,Z3656⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5216 u27 27) u91 91) u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1574 u27 27),Z6070,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2714 u114 114),Z7209,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3873⟩,⟨⟨Z875,(R Z5383 u107 107),Z875,Z875⟩,⟨(R u36 Z1829 36),(R Z6622 u52 52),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2965,Z7531,Z2965,Z2965⟩,Z4305⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4906 u27 27) u91 91),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1103,Z5570,Z1103,Z1103⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6852,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3458,Z7727,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5093 u27 27) u91 91) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1232,(R (R Z5802 u107 107) u114 114),Z1232,Z1232⟩,⟨(R (R Z2475 u46 46) u64 64),Z6978,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3712⟩,⟨⟨Z705,(R Z5273 u117 117),Z705,Z705⟩,⟨(R u1 Z1666 1),Z6210,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2830 63),Z7267,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4079⟩,⟨⟨(R Z914 u114 114),Z5415,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1928,Z6698,Z1928,Z1928⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7572,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R (R Z4350 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4459,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R (R (R Z5458 u27 27) u91 91) u114 114),Z976,Z976⟩,⟨Z1968,Z6760,Z1968,Z1968⟩,⟨Z3318,Z7618,Z3318,Z3318⟩⟩,⟨⟨Z292,(R (R (R Z4962 u27 27) u91 91) u117 117),Z292,Z292⟩,⟨(R u7 Z1143 7),Z5636,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z6874,Z2207,Z2207⟩,⟨Z3545,Z7790,Z3545,Z3545⟩⟩,⟨⟨Z485,(R (R Z5159 u107 107) u114 114),Z485,Z485⟩,⟨(R u28 Z1405 28),(R Z5854 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2613,Z7024,Z2613,Z2613⟩,Z3786⟩,⟨⟨(R u80 Z794 80),(R (R Z5320 u27 27) u91 91),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u36 Z1726 36),Z6457,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2911,Z7338,Z2911,Z2911⟩,(R Z4167 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1017 u92 92),(R (R (R Z5478 u27 27) u91 91) u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1996 7),Z6806,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3375,Z7659,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5025 u107 107) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R Z5743 u117 117),Z1193,Z1193⟩,⟨(R u76 Z2287 76),Z6894,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3608,Z7822,Z3608,Z3608⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5198,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1484,Z5998,Z1484,Z1484⟩,⟨Z2659,Z7112,Z2659,Z2659⟩,Z3831⟩,⟨⟨(R u65 Z840 65),(R Z5367 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z6570,Z1782,Z1782⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7386 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4255 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4675 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R (R Z5506 u27 27) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6831,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3427,Z7705,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z364 71),Z5071,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1220,(R Z5777 u114 114),Z1220,Z1220⟩,⟨(R u126 Z2388 126),Z6952,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3665⟩,⟨⟨Z657,(R (R Z5220 u27 27) u91 91),Z657,Z657⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6094 u52 52),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2735,Z7232,Z2735,Z2735⟩,Z3877⟩,⟨⟨Z885,(R Z5387 u107 107),Z885,Z885⟩,⟨(R (R u36 Z1839 36) u52 52),Z6642,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7539,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4319 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,Z5579,Z1112,Z1112⟩,⟨(R Z2157 u46 46),Z6858,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3495,Z7771,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5098 u27 27) u91 91) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5807 u107 107) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u80 Z2487 80),Z6988,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3719⟩,⟨⟨(R u7 Z723 7),(R (R Z5281 u107 107) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2848,Z7278,Z2848,Z2848⟩,Z4095⟩,⟨⟨Z940,(R (R (R Z5425 u27 27) u91 91) u114 114),Z940,Z940⟩,⟨(R Z1946 u46 46),Z6715,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z3118 u128 128),Z7583,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z4359 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4528,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z984 28),(R (R Z5462 u27 27) u91 91),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1973,Z6768,Z1973,Z1973⟩,⟨Z3325,Z7622,Z3325,Z3325⟩⟩,⟨⟨Z296,(R Z4975 u117 117),Z296,Z296⟩,⟨(R u7 Z1149 7),(R Z5711 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2244 36),Z6878,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3550,(R Z7796 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R Z515 u12 12),(R Z5172 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5860 u114 114),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R Z2637 u52 52),Z7031,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3803⟩,⟨⟨(R u80 Z798 80),(R (R Z5324 u27 27) u91 91),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6470,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2920,Z7363,Z2920,Z2920⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4582,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1021 u92 92),(R (R (R Z5490 u27 27) u91 91) u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2033,Z6812,Z2033,Z2033⟩,⟨Z3384,Z7668,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z330 71),Z5039,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,(R (R Z5755 u107 107) u114 114),Z1203,Z1203⟩,⟨(R u109 Z2336 109),Z6898,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3615,Z7826,Z3615,Z3615⟩⟩,⟨⟨Z611,Z5203,Z611,Z611⟩,⟨(R (R Z1495 u94 94) u125 125),Z6014,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2663,Z7146,Z2663,Z2663⟩,Z3858⟩,⟨⟨(R u65 Z849 65),Z5371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6581,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2953 121),Z7396,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4275⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4686 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5545 u114 114),Z1076,Z1076⟩,⟨Z2083,Z6835,Z2083,Z2083⟩,⟨Z3445,Z7712,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5081,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1224,(R Z5783 u117 117),Z1224,Z1224⟩,⟨(R u126 Z2394 126),Z6962,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3675⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5259 u107 107),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6142,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7245,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3881⟩,⟨⟨Z895,Z5400,Z895,Z895⟩,⟨(R Z1893 u45 45),Z6673,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3018,Z7547,Z3018,Z3018⟩,(R (R (R Z4334 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4942,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z5601,Z1121,Z1121⟩,⟨(R Z2162 u46 46),Z6862,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3503,Z7776,Z3503,Z3503⟩⟩,⟨⟨(R Z462 u12 12),Z5112,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5814 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u80 Z2498 80),Z7004,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3758⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5298 u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1698 65),Z6374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7287,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4107 u117 117)⟩,⟨⟨Z947,(R (R Z5432 u27 27) u91 91),Z947,Z947⟩,⟨Z1951,Z6725,Z1951,Z1951⟩,⟨(R (R Z3123 u92 92) u128 128),Z7597,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4427,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R (R Z5438 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1959,Z6743,Z1959,Z1959⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7606,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z267,Z4950,Z267,Z267⟩,⟨(R Z1128 u94 94),(R Z5611 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,(R Z6867 u52 52),Z2185,Z2185⟩,⟨Z3521,Z7781,Z3521,Z3521⟩⟩,⟨⟨Z476,(R Z5148 u107 107),Z476,Z476⟩,⟨(R u28 Z1302 28),(R Z5843 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u57 Z2518 57),Z7016,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨(R u71 Z748 71),(R Z5308 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z6418,Z1706,Z1706⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7326,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4130 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4543,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R (R (R Z5469 u27 27) u91 91) u117 117),Z1002,Z1002⟩,⟨(R u7 Z1984 7),Z6793,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3351,Z7629,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z305 7),(R Z4987 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z5732 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2253 36),Z6885,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3583,Z7809,Z3583,Z3583⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5181 u114 114),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1447,Z5958,Z1447,Z1447⟩,⟨Z2646,Z7087,Z2646,Z2646⟩,Z3823⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5345,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6506,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2929 u128 128),Z7377,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4610 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R (R Z5496 u27 27) u91 91) u114 114),Z1046,Z1046⟩,⟨(R u36 Z2047 36),Z6817,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3412,Z7675,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z338 7),(R Z5052 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1209,(R Z5768 u114 114),Z1209,Z1209⟩,⟨(R (R u109 Z2346 109) u125 125),Z6919,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3647,(R Z7832 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z5212 u27 27) u91 91),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨Z2701,Z7163,Z2701,Z2701⟩,Z3863⟩,⟨⟨Z859,(R Z5378 u117 117),Z859,Z859⟩,⟨(R u36 Z1823 36),Z6610,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2962 121),Z7508,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4710 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5557 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2117 121),Z6849,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3454,Z7720,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5089 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1229,(R (R Z5798 u107 107) u117 117),Z1229,Z1229⟩,⟨(R u63 Z2420 63),Z6975,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3707⟩,⟨⟨(R u80 Z693 80),Z5270,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6166,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2825,Z7262,Z2825,Z2825⟩,(R (R Z4062 u27 27) u91 91)⟩,⟨⟨Z911,(R Z5406 u114 114),Z911,Z911⟩,⟨(R (R Z1920 u103 103) u117 117),Z6686,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7556,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R (R Z4346 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4446 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z972 28),(R (R Z5454 u27 27) u91 91),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1963,Z6756,Z1963,Z1963⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7613,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z272,(R (R Z4959 u27 27) u91 91),Z272,Z272⟩,⟨(R u7 Z1137 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z6871,Z2194,Z2194⟩,⟨Z3531,Z7786,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z481 76),Z5154,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5848 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7021,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3782⟩,⟨⟨(R u80 Z787 80),(R (R Z5316 u27 27) u91 91),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1720,Z6434,Z1720,Z1720⟩,⟨Z2907,Z7335,Z2907,Z2907⟩,(R Z4154 u107 107)⟩⟩,⟨⟨⟨Z35,Z4562,Z35,Z35⟩,⟨Z1009,(R (R (R (R Z5475 u27 27) u91 91) u107 107) u114 114),Z1009,Z1009⟩,⟨(R u7 Z1992 7),Z6800,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3357,Z7654,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z319 71),(R Z5015 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5738 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,Z6890,Z2280,Z2280⟩,⟨Z3594,Z7814,Z3594,Z3594⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5188 u117 117),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5982,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2655,Z7101,Z2655,Z2655⟩,Z3828⟩,⟨⟨(R u1 Z814 1),Z5363,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1773 36),Z6518,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2940 57),Z7383,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4659 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,(R (R Z5501 u27 27) u91 91),Z1054,Z1054⟩,⟨Z2071,Z6823,Z2071,Z2071⟩,⟨Z3422,Z7699,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z361 71),(R Z5064 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1215,(R Z5774 u114 114),Z1215,Z1215⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6926,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3658,Z7847,Z3658,Z3658⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z5217 u27 27) u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1581,Z6074,Z1581,Z1581⟩,⟨(R (R Z2715 u100 100) u114 114),Z7221,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3874⟩,⟨⟨Z877,(R (R Z5384 u107 107) u114 114),Z877,Z877⟩,⟨(R u36 Z1831 36),Z6626,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7533,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4306⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4915 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1105,(R Z5572 u114 114),Z1105,Z1105⟩,⟨Z2136,Z6855,Z2136,Z2136⟩,⟨Z3488,(R Z7728 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5095 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1233,(R (R (R Z5803 u107 107) u114 114) u117 117),Z1233,Z1233⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6980 u52 52),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R u7 Z716 7),Z5274,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z6214,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2831,Z7272,Z2831,Z2831⟩,Z4083⟩,⟨⟨(R Z915 u114 114),(R (R Z5421 u27 27) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1931,(R Z6710 u52 52),Z1931,Z1931⟩,⟨Z3071,Z7580,Z3071,Z3071⟩,(R (R (R Z4355 u27 27) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4514,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z978 28),(R (R Z5459 u27 27) u91 91),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1969,Z6761,Z1969,Z1969⟩,⟨Z3319,Z7619,Z3319,Z3319⟩⟩,⟨⟨Z293,(R (R Z4963 u27 27) u91 91),Z293,Z293⟩,⟨(R u7 Z1145 7),(R (R Z5639 u114 114) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z6875,Z2210,Z2210⟩,⟨Z3546,Z7791,Z3546,Z3546⟩⟩,⟨⟨Z486,(R (R Z5161 u107 107) u117 117),Z486,Z486⟩,⟨(R u28 Z1407 28),(R Z5855 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2632,(R Z7025 u52 52),Z2632,Z2632⟩,Z3787⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z5321 u27 27) u91 91) u114 114),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1729,Z6462,Z1729,Z1729⟩,⟨Z2914,Z7346,Z2914,Z2914⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4571,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1018 u92 92),(R (R (R Z5479 u27 27) u91 91) u107 107),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1997 7),Z6807,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3378,Z7661,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z325 71),(R Z5027 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1195,(R Z5748 u117 117),Z1195,Z1195⟩,⟨(R (R Z2289 u100 100) u107 107),Z6895,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3609,Z7823,Z3609,Z3609⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5199 u107 107),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1485,Z6002,Z1485,Z1485⟩,⟨Z2660,Z7122,Z2660,Z2660⟩,Z3833⟩,⟨⟨(R u65 Z843 65),Z5368,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z6574,Z1791,Z1791⟩,⟨(R u121 Z2949 121),Z7387,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4256 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z4679 u114 114) u117 117),Z88,Z88⟩,⟨(R Z1073 u117 117),Z5511,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2079 u100 100) u103 103),Z6832,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3428,Z7706,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5073 u27 27) u91 91),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1221,(R Z5779 u117 117),Z1221,Z1221⟩,⟨(R u126 Z2390 126),Z6953,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3670⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5237,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6118,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7241,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3878⟩,⟨⟨Z888,(R Z5388 u107 107),Z888,Z888⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z6646 u52 52),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7540,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4327 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4935,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5581 u117 117),Z1114,Z1114⟩,⟨(R Z2159 u46 46),Z6859,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3498,Z7772,Z3498,Z3498⟩⟩,⟨⟨Z440,(R (R Z5099 u27 27) u91 91),Z440,Z440⟩,⟨(R u121 Z1268 121),(R Z5808 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u80 Z2489 80),Z7001,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3721⟩,⟨⟨(R u7 Z725 7),(R Z5283 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2858,Z7279,Z2858,Z2858⟩,(R Z4098 u114 114)⟩,⟨⟨(R Z942 u27 27),(R (R Z5426 u27 27) u91 91),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6717,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7584,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R (R Z4362 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4530 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z987 28),(R (R (R Z5464 u27 27) u91 91) u107 107),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1974,Z6772,Z1974,Z1974⟩,⟨Z3326,Z7623,Z3326,Z3326⟩⟩,⟨⟨Z297,Z4976,Z297,Z297⟩,⟨(R u71 Z1158 71),(R Z5713 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,(R Z6879 u52 52),Z2245,Z2245⟩,⟨Z3564,Z7798,Z3564,Z3564⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5174 u117 117),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R Z5864 u117 117),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨Z2640,(R Z7032 u52 52),Z2640,Z2640⟩,Z3805⟩,⟨⟨(R u80 Z799 80),(R (R Z5325 u27 27) u91 91),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1760 u100 100),Z6474,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2923,Z7364,Z2923,Z2923⟩,(R (R Z4195 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4594 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1022 u92 92),(R (R Z5491 u27 27) u91 91),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u36 Z2036 36),Z6813,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3385,Z7669,Z3385,Z3385⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5042 u114 114),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1204,(R Z5756 u107 107),Z1204,Z1204⟩,⟨(R u109 Z2339 109),(R Z6899 u52 52),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3619,Z7827,Z3619,Z3619⟩⟩,⟨⟨Z620,(R Z5204 u117 117),Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z6018,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2664,Z7152,Z2664,Z2664⟩,Z3859⟩,⟨⟨(R u65 Z851 65),(R Z5373 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6585,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2955 121),Z7490,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4687 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5546,Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6836,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,Z7713,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5082 u114 114),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1225,(R Z5784 u117 117),Z1225,Z1225⟩,⟨Z2401,Z6965,Z2401,Z2401⟩,Z3677⟩,⟨⟨(R u80 Z679 80),(R Z5262 u114 114),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1606,Z6146,Z1606,Z1606⟩,⟨(R u126 Z2812 126),Z7247,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3882⟩,⟨⟨Z901,Z5401,Z901,Z901⟩,⟨Z1894,Z6674,Z1894,Z1894⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7548,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R (R Z4336 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4943 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5602 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z6863,Z2173,Z2173⟩,⟨Z3505,Z7777,Z3505,Z3505⟩⟩,⟨⟨(R Z464 u12 12),(R Z5123 u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5838 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2501 u128 128),Z7005,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3759⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5299 u114 114) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1700 65),Z6382,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7288 u52 52),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,Z4111⟩,⟨⟨Z950,(R (R Z5433 u27 27) u91 91),Z950,Z950⟩,⟨Z1952,Z6726,Z1952,Z1952⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7598,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4434 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5439 u27 27) u91 91) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1960,Z6751,Z1960,Z1960⟩,⟨(R u63 Z3228 63),Z7607,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z268,(R (R Z4955 u27 27) u91 91),Z268,Z268⟩,⟨Z1129,(R Z5613 u117 117),Z1129,Z1129⟩,⟨Z2186,Z6868,Z2186,Z2186⟩,⟨Z3522,Z7782,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z478 76),Z5150,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1313 u30 30),Z5844,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 Z2547 121),Z7017,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨(R u71 Z749 71),Z5310,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6422,Z1712,Z1712⟩,⟨(R (R Z2903 u52 52) u64 64),Z7328,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R (R Z4131 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4544,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,(R (R Z5470 u27 27) u91 91),Z1003,Z1003⟩,⟨(R u7 Z1986 7),Z6795,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3352,Z7637,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z306 7),Z4989,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z5733,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z6887,Z2254,Z2254⟩,⟨Z3585,(R Z7810 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5183 u117 117),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1461,Z5962,Z1461,Z1461⟩,⟨Z2647,Z7089,Z2647,Z2647⟩,Z3825⟩,⟨⟨(R u80 Z804 80),(R Z5346 u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1765,Z6509,Z1765,Z1765⟩,⟨(R Z2930 u128 128),Z7378,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4614 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,(R (R (R Z5497 u27 27) u91 91) u114 114),Z1047,Z1047⟩,⟨(R u36 Z2049 36),Z6818,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3413,(R Z7676 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z340 7),Z5054,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R Z5770 u117 117),Z1210,Z1210⟩,⟨(R (R u109 Z2347 109) u125 125),Z6920,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3651,Z7843,Z3651,Z3651⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u63 Z1557 63),Z6046,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2710,Z7177,Z2710,Z2710⟩,Z3866⟩,⟨⟨Z864,Z5379,Z864,Z864⟩,⟨(R u36 Z1825 36),Z6614,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2963 121),Z7516,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4711 u117 117),Z141,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5566 u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6850,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3455,Z7722,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5091 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1230,(R Z5799 u107 107),Z1230,Z1230⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6976,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,Z3708⟩,⟨⟨Z696,(R Z5271 u114 114),Z696,Z696⟩,⟨Z1659,Z6202,Z1659,Z1659⟩,⟨Z2826,Z7265,Z2826,Z2826⟩,(R (R Z4063 u27 27) u91 91)⟩,⟨⟨(R Z912 u114 114),Z5409,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1924,Z6690,Z1924,Z1924⟩,⟨(R u57 Z3032 57),Z7557,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4347 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4454 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R (R (R Z5455 u27 27) u91 91) u107 107),Z973,Z973⟩,⟨Z1965,Z6757,Z1965,Z1965⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7614,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z286,(R (R (R Z4960 u27 27) u91 91) u114 114),Z286,Z286⟩,⟨(R u7 Z1139 7),(R Z5632 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z6872 u52 52),Z2196,Z2196⟩,⟨Z3533,Z7787,Z3533,Z3533⟩⟩,⟨⟨(R u76 Z482 76),Z5155,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1339 u94 94),Z5850,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2585 u54 54),Z7022,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3783⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5317 u27 27) u91 91),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u36 Z1723 36),(R Z6442 u52 52),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2908,Z7336,Z2908,Z2908⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4566 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1012,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1012,Z1012⟩,⟨(R u7 Z1993 7),Z6801,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3372,Z7655,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z320 71),(R Z5017 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z5739 u114 114) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2281 76),Z6892,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3595,(R Z7817 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5193 u27 27) u91 91),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5986,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2656,Z7102,Z2656,Z2656⟩,Z3829⟩,⟨⟨(R u1 Z817 1),(R Z5364 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1776,(R Z6526 u52 52),Z1776,Z1776⟩,⟨(R u57 Z2945 57),Z7384,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1060,(R (R (R Z5503 u27 27) u91 91) u117 117),Z1060,Z1060⟩,⟨Z2072,Z6824,Z2072,Z2072⟩,⟨Z3424,Z7700,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5066,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1217,(R (R Z5775 u114 114) u117 117),Z1217,Z1217⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6927,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3661,(R Z7848 u52 52),Z3661,Z3661⟩⟩,⟨⟨Z646,(R (R (R Z5218 u27 27) u91 91) u117 117),Z646,Z646⟩,⟨Z1582,Z6082,Z1582,Z1582⟩,⟨(R (R Z2716 u100 100) u114 114),Z7223,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3875⟩,⟨⟨Z879,(R Z5385 u107 107),Z879,Z879⟩,⟨(R u36 Z1833 36),Z6634,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7534,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4315 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4922 u27 27) u91 91),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1108,(R Z5574 u114 114),Z1108,Z1108⟩,⟨Z2145,Z6856,Z2145,Z2145⟩,⟨Z3489,Z7769,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1234,(R (R Z5804 u107 107) u114 114),Z1234,Z1234⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6986,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3716⟩,⟨⟨(R u7 Z719 7),Z5275,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),Z6218,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2833 63),Z7273,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4087 u107 107)⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5422 u27 27) u91 91) u107 107),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1937,Z6713,Z1937,Z1937⟩,⟨(R (R Z3092 u52 52) u64 64),Z7581,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R (R Z4356 u27 27) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4519 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z981 28),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1971,Z6766,Z1971,Z1971⟩,⟨Z3321,Z7620,Z3321,Z3321⟩⟩,⟨⟨Z294,(R (R Z4964 u27 27) u91 91),Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5641 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,(R Z6876 u52 52),Z2242,Z2242⟩,⟨Z3547,(R Z7792 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z491,(R Z5162 u107 107),Z491,Z491⟩,⟨(R u28 Z1409 28),(R (R Z5857 u114 114) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2634 u52 52),Z7026,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3789⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5322 u27 27) u91 91),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1743,Z6466,Z1743,Z1743⟩,⟨Z2916,Z7347,Z2916,Z2916⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4574 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,(R (R (R Z5488 u27 27) u91 91) u114 114),Z1019,Z1019⟩,⟨Z2030,Z6810,Z2030,Z2030⟩,⟨Z3380,Z7662,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z327 71),(R Z5036 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,Z5750,Z1197,Z1197⟩,⟨(R u109 Z2323 109),Z6896,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3611,Z7824,Z3611,Z3611⟩⟩,⟨⟨Z599,Z5201,Z599,Z599⟩,⟨Z1487,Z6006,Z1487,Z1487⟩,⟨Z2661,Z7127,Z2661,Z2661⟩,Z3839⟩,⟨⟨(R u65 Z845 65),(R Z5369 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6577,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2951 121),Z7392,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4271⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4682 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5515 u114 114),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2080 u103 103),Z6833,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3441,Z7707,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z366 71),Z5077,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,Z5780,Z1222,Z1222⟩,⟨(R u126 Z2391 126),Z6954,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3671⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5245,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1603 u127 127),Z6134,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7242,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3879⟩,⟨⟨Z891,(R Z5397 u114 114),Z891,Z891⟩,⟨(R (R u36 Z1844 36) u52 52),Z6650,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7541,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4330 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4937 u27 27) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R Z5582 u117 117),Z1115,Z1115⟩,⟨Z2160,Z6860,Z2160,Z2160⟩,⟨Z3500,(R Z7774 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z459,(R (R Z5100 u27 27) u91 91),Z459,Z459⟩,⟨(R u121 Z1270 121),(R (R Z5811 u107 107) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2491,Z7002,Z2491,Z2491⟩,Z3722⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5292 u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7281 u52 52),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4099 u114 114)⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5427 u27 27) u91 91) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6723,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7585,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z4363 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4531 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,(R (R Z5466 u27 27) u91 91),Z997,Z997⟩,⟨Z1975,Z6773,Z1975,Z1975⟩,⟨Z3331,Z7624,Z3331,Z3331⟩⟩,⟨⟨Z298,Z4980,Z298,Z298⟩,⟨(R u71 Z1161 71),Z5715,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2247 36),Z6880,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3566,Z7799,Z3566,Z3566⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5176,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),Z5866,(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨Z2642,Z7035,Z2642,Z2642⟩,Z3806⟩,⟨⟨(R u80 Z800 80),(R Z5334 u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6478,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2925 u128 128),Z7366,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4595 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5492 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u36 Z2041 36),Z6814,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3386,Z7672,Z3386,Z3386⟩⟩,⟨⟨Z334,(R (R Z5043 u114 114) u117 117),Z334,Z334⟩,⟨Z1205,(R (R Z5757 u107 107) u117 117),Z1205,Z1205⟩,⟨(R (R u109 Z2342 109) u125 125),Z6900,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3620,(R Z7828 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R Z621 u45 45),Z5206,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6022 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2665,Z7154,Z2665,Z2665⟩,Z3860⟩,⟨⟨(R u65 Z853 65),Z5375,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1819 36),(R Z6594 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2956 121),Z7495,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4694 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5547 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2091 57),(R Z6837 u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3447,Z7714,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z370 71),Z5083,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1226,Z5786,Z1226,Z1226⟩,⟨(R u63 Z2407 63),Z6968,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3679⟩,⟨⟨(R u80 Z680 80),(R Z5264 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u28 Z1611 28),Z6150,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u126 Z2813 126),Z7258,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3883⟩,⟨⟨Z902,(R Z5403 u114 114),Z902,Z902⟩,⟨(R Z1895 u45 45),Z6678,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u57 Z3020 57),Z7549,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4342 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4945,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5604 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,Z6864,Z2177,Z2177⟩,⟨Z3506,Z7778,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z469 76),Z5138,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,(R (R Z5839 u114 114) u117 117),Z1288,Z1288⟩,⟨Z2507,Z7008,Z2507,Z2507⟩,Z3760⟩,⟨⟨(R u71 Z742 71),(R Z5301 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z6386,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2878,Z7308,Z2878,Z2878⟩,Z4115⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5434 u27 27) u91 91) u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1954,Z6727,Z1954,Z1954⟩,⟨(R u126 Z3204 126),Z7599,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4399 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28498 ok28498)
