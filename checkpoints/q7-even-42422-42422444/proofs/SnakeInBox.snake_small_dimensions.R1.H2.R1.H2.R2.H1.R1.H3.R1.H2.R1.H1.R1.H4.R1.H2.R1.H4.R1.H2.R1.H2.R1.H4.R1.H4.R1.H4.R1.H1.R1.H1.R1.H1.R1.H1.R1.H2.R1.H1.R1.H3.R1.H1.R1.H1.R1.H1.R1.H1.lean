import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32958 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 93468420816916) (lf 155653)) (node (lf 864779649745649808) (lf 123151745450008) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128107668906121) (lf 126450683002932) (lf 128107668906121) (lf 128107668906121)) (node (lf 811091) (lf 1130534358420930582) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 1138740) (lf 972868789312208922) (lf 221195)) (node (lf 24741897609229) (lf 918820091662532636) (lf 24741897609229) (lf 24741897609229)) (node (lf 65427317907479) (lf 1117002666804412488) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056429) (lf 1130525563669954602) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 1116994971229945914) (lf 96768432144426) (lf 10134659219)) (node (lf 12416606359) (lf 125356808634426) (lf 12416606359) (lf 12416606359)) (node (lf 123710025212065) (lf 8486511200076538052698) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277079) (lf 1130534363252768862) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 864776894657298456) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 864785690750517292) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 1130485979237498892) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359043) (lf 828750301761896460) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1204363) (lf 3539325) (lf 127553281785876) (lf 1204363)) (node (lf 11476967587) (lf 94568469331996) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 139646433312820) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 1103472079396962336) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 15301640199) (lf 91270202834976) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 85769021210652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12765696389844702937114) (lf 9371981927318366765128) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 69826975227967) (lf 16845832254) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 29139004465157) (lf 112155958018059) (lf 130853695766576) (lf 29139004465157)) (node (lf 32439015923739) (lf 13422477384) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181459523) (lf 9150621011627589025888) (lf 7181459523) (lf 7181459523)) (node (lf 3490077) (lf 82472499068936) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638229) (lf 13422362648) (lf 103914654638229) (lf 103914654638229)) (node (lf 46734412161093) (lf 8043699245025388494892) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425608) (lf 1103466581033435156) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391829) (lf 972870987395973132) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 102263641554968) (lf 90170020102166) (lf 10000343173)) (node (lf 125355869642914) (lf 7527046286976412385308) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472097464460) (lf 1144016568389910586) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114800375) (lf 1130494776941264932) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433745) (lf 94563771711499) (lf 6494001601647080685604) (lf 1433745)) (node (lf 11879702699) (lf 105564659515436) (lf 11879702699) (lf 11879702699)) (node (lf 15101304989) (lf 9372062994310682837068) (lf 15101304989) (lf 15101304989)) (node (lf 17249018049) (lf 138004682096702) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871553228934) (lf 119852807929867) (lf 13288128574) (lf 86871553228934)) (node (lf 12953559197) (lf 15033172052) (lf 12953559197) (lf 12953559197)) (node (lf 125909316706469) (lf 16845283390) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309867) (lf 96766150443016) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 102258474123288) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878649892996) (lf 864793387331960884) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307430383788) (lf 9933070356) (lf 130307430383788) (lf 130307430383788)) (node (lf 3318163) (lf 8560181039900245147660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 85765396856843) (lf 972886381230080022) (lf 1237127)) (node (lf 58827831877675) (lf 1144000075715215388) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998051014) (lf 981890277923536960) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956054201) (lf 1130500274633703462) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214731785) (lf 136348502523956) (lf 111061680865316) (lf 2214731785)) (node (lf 97318457409680) (lf 688180) (lf 97318457409680) (lf 97318457409680)) (node (lf 140202833862815) (lf 139646433312852) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227913) (lf 16845979722) (lf 3227913) (lf 3227913))) (node (node (lf 87421711769747) (lf 1144034161448697946) (lf 127556637229126) (lf 87421711769747)) (node (lf 106115557171377) (lf 14630600794) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777123) (lf 1130500272620437512) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391803) (lf 81373255860236) (lf 3391803) (lf 3391803))) (node (node (lf 53328528777241) (lf 1116994970222805016) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035941177416278150) (lf 112155823800372) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1144045712428351662) (lf 1130496975025029142) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3309929) (lf 7305604288900155785236) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 882806691967041556) (lf 286739)) (node (lf 1008911880453079184) (lf 136347495596056) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1044953874296258696) (lf 1026940568519524404) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2023669) (lf 1130500273828397082) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 12886007872) (lf 93468823470106) (lf 1269899)) (node (lf 1351104630041640972) (lf 9150503880653881835548) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 136354476007624) (lf 1026930672914841672) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105581) (lf 138000520953904) (lf 2105581) (lf 2105581))) (node (node (lf 10403111059) (lf 105558753935371) (lf 14496907306) (lf 10403111059)) (node (lf 12013854871) (lf 109964048269376) (lf 12013854871) (lf 12013854871)) (node (lf 123709890961569) (lf 1026940568922259546) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490073) (lf 6493884492663606050824) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305635348) (lf 85767678558232) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277955) (lf 1035922479140732972) (lf 13356277955) (lf 13356277955)) (node (lf 7047274597) (lf 1130494775330652172) (lf 7047274597) (lf 7047274597)) (node (lf 3260743) (lf 972865489837752332) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3441023) (lf 5903651740395191353366) (lf 1597587)) (node (lf 12013854883) (lf 109961632350236) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 864793390150582330) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 1130500274231050272) (lf 958565) (lf 958565))) (node (node (lf 6346382602072256233604) (lf 15436144742) (lf 12349341728) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 8486484144393913319452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245066955) (lf 1008918473160163404) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902529086) (lf 16443441336) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10470203538) (lf 1144026463994478603) (lf 1071964475802632260) (lf 10470203538)) (node (lf 11585104749883086422042) (lf 126457259802696) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 9372063005305799114848) (lf 15369789635) (lf 15369789635)) (node (lf 3244321) (lf 972862191034384392) (lf 3244321) (lf 3244321))) (node (node (lf 103914386137229) (lf 14630469656) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713432342723) (lf 1144008871808499756) (lf 112713432342723) (lf 112713432342723)) (node (lf 136355080077512) (lf 1130491477332590612) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539285) (lf 828759097855049740) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 112155286503435) (lf 8781415873493153955862) (lf 11074117765)) (node (lf 1368103) (lf 8486276978811053899804) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 981886980462428218) (lf 5302214727) (lf 5302214727)) (node (lf 2089207) (lf 134702523777060) (lf 2089207) (lf 2089207))) (node (node (lf 1695883) (lf 105557411659787) (lf 7305676355290286866468) (lf 1695883)) (node (lf 16040452267) (lf 11543429164) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701915) (lf 136347495612500) (lf 69825498701915) (lf 69825498701915)) (node (lf 3187075) (lf 138003206406212) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 136347495612427) (lf 127557845188670) (lf 18143619751945)) (node (lf 69823350956079) (lf 16643981396) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003074085041039229124) (lf 1130480481410842632) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 118756383113224) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 119852807651352) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 1035930175722176564) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960527) (lf 134704671129620) (lf 7449960527) (lf 7449960527)) (node (lf 3440993) (lf 8560199054298754662412) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40133852209157) (lf 85770967351324) (lf 127553416003606) (lf 40133852209157)) (node (lf 90068884532267569981440010) (lf 837755298369716252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 981890278997311552) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812229816) (lf 16443031590) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805715085) (lf 864793387331960843) (lf 972870989140803622) (lf 10805715085)) (node (lf 3959857203) (lf 15301640244) (lf 3959857203) (lf 3959857203)) (node (lf 1008928926708908190) (lf 119853881704534) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 1769595) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 1144037459110920203) (lf 127556905664586) (lf 120407060603027)) (node (lf 141300197695665) (lf 126458870415456) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288167) (lf 1130512367248523272) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522875) (lf 6493929530858903093260) (lf 3522875) (lf 3522875))) (node (node (lf 53328528744465) (lf 1008911876090232856) (lf 53328528744465) (lf 53328528744465)) (node (lf 40136939708425) (lf 1117004865827602484) (lf 40136939708425) (lf 40136939708425)) (node (lf 24696963120) (lf 137998776123414) (lf 24696963120) (lf 24696963120)) (node (lf 3457387) (lf 7231844334202947633172) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1044936278552674324) (lf 1106053)) (node (lf 2885984291) (lf 139646433148952) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 1144034160575987764) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 1130512368456482842) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 13690830859) (lf 107762474844186) (lf 42334217805837)) (node (lf 95119232770189) (lf 1035913683047972892) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354476007624) (lf 8265123239698251857992) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007261) (lf 16443113520) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 105560230330379) (lf 11811668016) (lf 14161240211)) (node (lf 135252279607446) (lf 119859653066816) (lf 135252279607446) (lf 135252279607446)) (node (lf 9445746397716005191840) (lf 9150621008329054142554) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244315) (lf 828743704423596040) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 1035913683047514136) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 837764094328520748) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 1130512367516958732) (lf 7047258185) (lf 7047258185)) (node (lf 3195211) (lf 972867688861040652) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 85770966892568) (lf 720658407912374294) (lf 872488965)) (node (lf 8338730055520019054755) (lf 123155772080156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 182524098150412) (lf 918836584202731578) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007269) (lf 1130512368859136032) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980775231620) (lf 1138794) (lf 8560172043696106668064) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 1008892085552283676) (lf 4228259887) (lf 4228259887)) (node (lf 9224371956933029675210) (lf 1117004865827684428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153061709118619886) (lf 138001863180350) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1237015) (lf 125351037141003) (lf 14899675230) (lf 1237015)) (node (lf 1126003273486450842) (lf 13690896460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1035953273856082082) (lf 1117019159479009382) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162407) (lf 972865489569316872) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939732) (lf 868376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112713432342661) (lf 981879283881033772) (lf 112713432342661) (lf 112713432342661)) (node (lf 13355992209000575549514) (lf 1103478675661520916) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3490135) (lf 972874285930905612) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 119852807421963) (lf 118759605059606) (lf 13221798021)) (node (lf 1324114368627269638) (lf 900805692213329948) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7449731143) (lf 1035930175990972474) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 16443015204) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 9060384820) (lf 792723698531827748) (lf 1433759)) (node (lf 4362477615) (lf 126455380754476) (lf 4362477615) (lf 4362477615)) (node (lf 69825364451415) (lf 119853881704532) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293443) (lf 13288513606) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 1008926172627337306) (lf 122058944790596) (lf 1269787)) (node (lf 96114251527134608856825886) (lf 15301640278) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9003074085041038983332) (lf 1130485978969063432) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309873) (lf 111059801817096) (lf 3309873) (lf 3309873))) (node (node (lf 14966595743) (lf 136347495333912) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 105558753935412) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324327) (lf 1130531059751780372) (lf 69826438324327) (lf 69826438324327)) (node (lf 3309923) (lf 130851279847436) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740205138888510980100) (lf 981870486713761803) (lf 6272613645666841002010) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 8043645193033766928412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 9150593972437638709312) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 1130534359494672422) (lf 1007723) (lf 1007723))) (node (node (lf 11879587985) (lf 102263641784378) (lf 108862791794726) (lf 11879587985)) (node (lf 1466531) (lf 17046683700) (lf 1466531) (lf 1466531)) (node (lf 1144036915530023070) (lf 125351439925334) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162383) (lf 15570264168) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 136347495776267) (lf 127558247841886) (lf 120409073868947)) (node (lf 1153027620096901296) (lf 136354743648356) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 127008828350631) (lf 16845438984) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309887) (lf 828747003226963980) (lf 3309887) (lf 3309887))) (node (node (lf 87046201075363972919787536) (lf 981894675969933336) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119310502125765) (lf 125351037141044) (lf 119310502125765) (lf 119310502125765)) (node (lf 958547) (lf 1130514567211335702) (lf 958547) (lf 958547)) (node (lf 3375473) (lf 8560009907512451268628) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 972886381095862292) (lf 1597573)) (node (lf 6644097059) (lf 1144034160575987736) (lf 6644097059) (lf 6644097059)) (node (lf 113813212455107) (lf 1117018059967332404) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 10335723546) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017453136398098442) (lf 1106006) (lf 130852219371546) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 981870486714236956) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232909840411) (lf 9371927884122838220872) (lf 52232909840411) (lf 52232909840411)) (node (lf 1810621) (lf 1130525564072607792) (lf 1810621) (lf 1810621))) (node (node (lf 46732801122323) (lf 109960223178824) (lf 8560181059691454447664) (lf 46732801122323)) (node (lf 1531963) (lf 136352327729216) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 9372063002007264231514) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 8191020976244990836744) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 11543085080) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8043645201829859950636) (lf 15235375299) (lf 15235375299)) (node (lf 136904835916005) (lf 1130525561656688652) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391821) (lf 828755799320117260) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 1138712) (lf 972865490508840982) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 139648446742556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886822541) (lf 102261695610938) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 134704671227936) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 17046683659) (lf 122056528871456) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 9371981903129110954012) (lf 7449468971) (lf 7449468971)) (node (lf 15101305051) (lf 9371954907919625748556) (lf 15101305051) (lf 15101305051)) (node (lf 17249067257) (lf 2056254) (lf 17249067257) (lf 17249067257))) (node (node (lf 84023517438318590189256710) (lf 136347495596043) (lf 127557845844072) (lf 84023517438318590189256710)) (node (lf 12953559227) (lf 136353133035596) (lf 12953559227) (lf 12953559227)) (node (lf 13134604255219359170596) (lf 137998105485324) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3309863) (lf 91268592222216) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 837764092583575576) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 9371954890327439704108) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176132714901618730) (lf 137998641905684) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473755) (lf 7453367388276404027404) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 139647037456408) (lf 1044917583901868054) (lf 188423)) (node (lf 15503581351) (lf 1026906483658752028) (lf 15503581351) (lf 15503581351)) (node (lf 16040714443) (lf 105558888316992) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456473) (lf 1103509463061299236) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 119852807651339) (lf 8560081973902582349860) (lf 1187857)) (node (lf 106114751783085) (lf 12482723892) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025195727) (lf 125351439925332) (lf 123710025195727) (lf 123710025195727)) (node (lf 3514795) (lf 1130525565549002822) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 1117012562409111563) (lf 8560289157077627813956) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 17046683734) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 1103472077786349576) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 999917873659625480) (lf 3473717) (lf 3473717))) (node (node (lf 999887088878043286) (lf 102260353220632) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127007486173379) (lf 109956934729780) (lf 127007486173379) (lf 127007486173379)) (node (lf 139654017630414) (lf 1130491477466808342) (lf 139654017630414) (lf 139654017630414)) (node (lf 3457381) (lf 972859992816402452) (lf 3457381) (lf 3457381)))) (node (node (node (lf 109960827576454) (lf 11543085067) (lf 87971265249306) (lf 109960827576454)) (node (lf 837765199679471754) (lf 8043681221830785957916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531287650685190164) (lf 918844280918343752) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2056411) (lf 1130511270018580522) (lf 2056411) (lf 2056411))) (node (node (lf 1812111379) (lf 1026922976333217803) (lf 999917875672891430) (lf 1812111379)) (node (lf 1387172460461703204) (lf 12482936890) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 193520556818464) (lf 136347495776342) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293455) (lf 16846274670) (lf 3293455) (lf 3293455))) (node (node (lf 8043618171440365453450) (lf 1144050653250650123) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602263833815416992) (lf 139653412798566) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805189808295) (lf 1103509461182251016) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440961) (lf 84671790792716) (lf 3440961) (lf 3440961))) (node (node (lf 106113677893777) (lf 1144024264971190296) (lf 106113677893777) (lf 106113677893777)) (node (lf 128106595147913) (lf 139646433132596) (lf 128106595147913) (lf 128106595147913)) (node (lf 974899) (lf 134704671146006) (lf 974899) (lf 974899)) (node (lf 3482023) (lf 91269397528596) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 972870987932844052) (lf 286725)) (node (lf 1008894837821505680) (lf 125351037141016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044953874296258756) (lf 136347495612468) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 811059) (lf 1130491477735243802) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 12482723847) (lf 6494019610548032061466) (lf 352267)) (node (lf 26941055082509) (lf 8043699236229295472668) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672326) (lf 1144024264971288648) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056413) (lf 1130534359763107882) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 1116994970222805003) (lf 972874287944171562) (lf 10403094675)) (node (lf 12416508055) (lf 12483117114) (lf 12416508055) (lf 12416508055)) (node (lf 141302345490649) (lf 1008926170412744794) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293463) (lf 1103512766159634536) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 900805692213133336) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 94563637559340) (lf 5570650179) (lf 5570650179)) (node (lf 9076870068535266164902) (lf 1130488178260787212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162439) (lf 7231844329804901122060) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3359103) (lf 130851816718356) (lf 1335435)) (node (lf 12013838499) (lf 10469408796) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 1144050653250650164) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 1130493677161185312) (lf 1728691) (lf 1728691))) (node (node (lf 112710479093893) (lf 15301927012) (lf 8781415878990712094752) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 1144000075715493916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12765696388194831515674) (lf 1144024264971468872) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 69826975096895) (lf 2007224) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 46732801187861) (lf 981896874993221643) (lf 1044953872617766960) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 119860189937736) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181459491) (lf 9371981940512506298464) (lf 7181459491) (lf 7181459491)) (node (lf 3522845) (lf 972859992011096072) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682645) (lf 13690830872) (lf 121506840682645) (lf 121506840682645)) (node (lf 55530505183301) (lf 94563772039212) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093924) (lf 1130488178797658132) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424597) (lf 8191120057635816423436) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 102258473893899) (lf 91269531746326) (lf 11074084997)) (node (lf 125355399856260) (lf 774704903452196892) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854107422429315212) (lf 8265123232001670463546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130791) (lf 1130496975964553252) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 1008900883859898412) (lf 91270471270436) (lf 1695889)) (node (lf 11879702695) (lf 109962706092076) (lf 11879702695) (lf 11879702695)) (node (lf 14832738461) (lf 125351037157460) (lf 14832738461) (lf 14832738461)) (node (lf 17248821441) (lf 16443277380) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768341) (lf 123151745466379) (lf 118760543928382) (lf 18143619768341)) (node (lf 12684992669) (lf 15301640276) (lf 12684992669) (lf 12684992669)) (node (lf 130307766132933) (lf 2056309) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375405) (lf 12349145096) (lf 3375405) (lf 3375405))) (node (node (lf 2080595991) (lf 109955995041816) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 102260219002932) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 16442884116) (lf 1957999) (lf 1957999)) (node (lf 3342687) (lf 111060070252556) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 837755296490422283) (lf 8560181045397803286550) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 7084387479601361141788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 1116998268757917760) (lf 1728595) (lf 1728595)) (node (lf 136904835801273) (lf 137999849865254) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288473609) (lf 136347495333899) (lf 14496858148) (lf 3288473609)) (node (lf 105564995960976) (lf 704564) (lf 105564995960976) (lf 105564995960976)) (node (lf 140202699612367) (lf 1144050653250650196) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260681) (lf 1130525565817438282) (lf 3260681) (lf 3260681))) (node (node (lf 102815008792731) (lf 123152416636939) (lf 999917877820375110) (lf 102815008792731)) (node (lf 106115557171361) (lf 136354072559706) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608643239) (lf 134702523547656) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440955) (lf 972858892767887372) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777233) (lf 1144016568389681176) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035941177349128326) (lf 112155958018100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449944113) (lf 1130500273559961622) (lf 7449944113) (lf 7449944113)) (node (lf 3359083) (lf 84672327663636) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 891813891221798932) (lf 548883)) (node (lf 1008911880453062800) (lf 139646433132568) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1044953874296242312) (lf 1035947767908483124) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2007267) (lf 138001058578458) (lf 2007267) (lf 2007267))) (node (node (lf 1400971) (lf 12885426187) (lf 96767358402586) (lf 1400971)) (node (lf 1351106279510409228) (lf 85767679016988) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15034163400) (lf 109958277021768) (lf 15034163400) (lf 15034163400)) (node (lf 2105565) (lf 1130512369932877872) (lf 2105565) (lf 2105565))) (node (node (lf 12013723795) (lf 105558888153099) (lf 1044953872215113770) (lf 12013723795)) (node (lf 101167016493206) (lf 112163071557696) (lf 101167016493206) (lf 101167016493206)) (node (lf 141302345441441) (lf 9150612001129799385178) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522841) (lf 7453115184498247565320) (lf 3522841) (lf 3522841))) (node (node (lf 1279039888305635340) (lf 981870486713761816) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 1116987273641361452) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 1130496974353940492) (lf 8121032807) (lf 8121032807)) (node (lf 3293511) (lf 828752500785184780) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 3506559) (lf 693636810148102166) (lf 1597603)) (node (lf 15235080355) (lf 10469670940) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 9371810782835944980538) (lf 42336231399437) (lf 42336231399437)) (node (lf 958549) (lf 134702523744288) (lf 958549) (lf 958549))) (node (node (lf 7526974222789667537028) (lf 15435874315) (lf 1044936279357980704) (lf 7526974222789667537028)) (node (lf 1433647) (lf 981870487788011548) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 1026932871938080844) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902398014) (lf 14497022075) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10000416900) (lf 9060401236) (lf 13289062470) (lf 10000416900)) (node (lf 103916399583387) (lf 13422641224) (lf 103916399583387) (lf 103916399583387)) (node (lf 15369789603) (lf 1117018059967381604) (lf 15369789603) (lf 15369789603)) (node (lf 3277089) (lf 828750301493461000) (lf 3277089) (lf 3277089))) (node (node (lf 121506572181645) (lf 15033171992) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571876035) (lf 981879282807259180) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076801099) (lf 1103472078591655956) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359063) (lf 7305703363693911605260) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 9060384792) (lf 96767089967126) (lf 13221601413)) (node (lf 1324083581831888902) (lf 774704904928591900) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 6375989323) (lf 9150566947541339553850) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 137999715647524) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 109960223064116) (lf 972870989006585892) (lf 1302663)) (node (lf 16040452263) (lf 119858310889516) (lf 16040452263) (lf 16040452263)) (node (lf 53332690001999) (lf 139646433149012) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195139) (lf 1130525565414785092) (lf 3195139) (lf 3195139))) (node (node (lf 1261025489527685140) (lf 139647037456470) (lf 108864805060676) (lf 1261025489527685140)) (node (lf 69823350956063) (lf 17046683732) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003074085041039229092) (lf 1103463281693196296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178801) (lf 107761266884616) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 125351036878872) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 102261695397940) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523735143) (lf 118757188919316) (lf 8523735143) (lf 8523735143)) (node (lf 3490145) (lf 8781559983183671934988) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852274697) (lf 85767544340491) (lf 130851950936086) (lf 40133852274697)) (node (lf 102816082665643) (lf 8043618171436002656284) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569923) (lf 9150566950839874437184) (lf 14698569923) (lf 14698569923)) (node (lf 9445854496202495295672) (lf 16845684774) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11879456909) (lf 918836583665713163) (lf 96768163708966) (lf 11879456909)) (node (lf 3557187619) (lf 15435874356) (lf 3557187619) (lf 3557187619)) (node (lf 1144037465621479582) (lf 1117012562409111638) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244301) (lf 14899126366) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 125351439925259) (lf 14899937374) (lf 120409073885339)) (node (lf 141300197695649) (lf 15033253984) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608413863) (lf 1130514566271811592) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211583) (lf 7453160222693544607756) (lf 3211583) (lf 3211583))) (node (node (lf 53330676293657) (lf 918844280247222296) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259986953) (lf 1144026463994478644) (lf 57729259986953) (lf 57729259986953)) (node (lf 24696913968) (lf 1103489670912180246) (lf 24696913968) (lf 24696913968)) (node (lf 3506539) (lf 7305631310497920057364) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 118757188419604) (lf 1138821)) (node (lf 6644080675) (lf 1008926169741606936) (lf 6644080675) (lf 6644080675)) (node (lf 99740291179273090748661770) (lf 1026943867054456884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 909811794976522266) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 1106004) (lf 111061009776666) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 85769021194268) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354476007624) (lf 8412697192288196706376) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007229) (lf 11812167728) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 1116998268757737483) (lf 107763951239216) (lf 7748434236364146507923)) (node (lf 135251876954262) (lf 123158187999296) (lf 135251876954262) (lf 135251876954262)) (node (lf 1153045214564941984) (lf 9371981937213971415130) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277083) (lf 666607515802435592) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 85769020735512) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 8043618180232095678508) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 1130514566540247052) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293515) (lf 8560027917512914272268) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 85763786211339) (lf 7231844335302459260950) (lf 1409359877)) (node (lf 1351717) (lf 125354795368476) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 8043699252721969889338) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 1130514567882424352) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 16644104312) (lf 108862389141536) (lf 385041)) (node (lf 7449485359) (lf 9371954881531346681884) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956933029675162) (lf 1144026463994560588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061709118619870) (lf 138001997414462) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 47830433718291) (lf 126452897726548) (lf 15570763880) (lf 47830433718291)) (node (lf 1126003273486385306) (lf 119860458373196) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876069) (lf 9372063008604333998182) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8560009900915381501960) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939724) (lf 16643981336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907571875973) (lf 9150566939844758159404) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355992209000575549482) (lf 792714906532446228) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3359067) (lf 8560081960708442816524) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7231862348606289805445) (lf 126452897726488) (lf 1044936278686892054) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 85767544537116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 9371981919621785370682) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161204) (lf 16845668388) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695903) (lf 5637570571) (lf 7305703376888051138596) (lf 1695903)) (node (lf 4362477613) (lf 11543593004) (lf 4362477613) (lf 4362477613)) (node (lf 69825364451407) (lf 1117012562409111636) (lf 69825364451407) (lf 69825364451407)) (node (lf 3318163) (lf 16443293766) (lf 3318163) (lf 3318163))) (node (node (lf 32437539397651) (lf 1026940568519524363) (lf 127556503011396) (lf 32437539397651)) (node (lf 11732696719620923834398) (lf 15435874390) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1892455) (lf 1130488177992351752) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 14496628744) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 139646432870424) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 981890277923356724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324303) (lf 1130534358286712852) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375461) (lf 1044953870201847820) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79174032212100) (lf 85769020735499) (lf 828750302701420570) (lf 79174032212100)) (node (lf 783720904639398026) (lf 864776897476165660) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531287650685304900) (lf 1035933474525855808) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007707) (lf 1103478677137915946) (lf 1007707) (lf 1007707))) (node (node (lf 792721505079361672) (lf 102260353220619) (lf 14496874534) (lf 792721505079361672)) (node (lf 1466515) (lf 105565599039546) (lf 1466515) (lf 1466515)) (node (lf 1843297) (lf 1117018059967332438) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 16846225512) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 139646433312779) (lf 130857453863016) (lf 6862900449933387776138)) (node (lf 1153027620096901280) (lf 139653278580836) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 135805726941383) (lf 134704671031304) (lf 135805726941383) (lf 135805726941383)) (node (lf 3350935) (lf 693631312589963276) (lf 3350935) (lf 3350935))) (node (node (lf 106113677910173) (lf 1008916274136809496) (lf 106113677910173) (lf 106113677910173)) (node (lf 110514274869385) (lf 126450682986548) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007735) (lf 10067288086) (lf 1007735) (lf 1007735)) (node (lf 3408241) (lf 6272631656766815633428) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 111060607123476) (lf 1204359)) (node (lf 3422904355) (lf 1144037459110920216) (lf 3422904355) (lf 3422904355)) (node (lf 120410416455883) (lf 1144039658134208564) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056403) (lf 16845586458) (lf 2056403) (lf 2056403))) (node (node (lf 95118293082253) (lf 1138774) (lf 999917874867585050) (lf 95118293082253)) (node (lf 103915460010125) (lf 1008892084881113116) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033349713947) (lf 9371954905720602493000) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445858999802391134396) (lf 1103509463866605616) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 29139004497941) (lf 1026930675263766600) (lf 14496956464) (lf 29139004497941)) (node (lf 34638576115755) (lf 139650862661696) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913040483) (lf 1026943867457142880) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 8559955857719852957704) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186381) (lf 426008) (lf 103914386186381) (lf 103914386186381)) (node (lf 8338874188302428700867) (lf 864785693569187884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659657) (lf 1130534357749841932) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457357) (lf 765688906628022284) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 94560952975371) (lf 8560009908611962896406) (lf 2483134469)) (node (lf 125905692565667) (lf 774704901304713244) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472097464516) (lf 1116994970223018042) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523800679) (lf 1130525562998865952) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 94561490010123) (lf 127554087092256) (lf 1187979)) (node (lf 4228243495) (lf 1144000075715657756) (lf 4228243495) (lf 4228243495)) (node (lf 14832853197) (lf 9150611993433217990732) (lf 14832853197) (lf 14832853197)) (node (lf 17249067233) (lf 138003608223806) (lf 17249067233) (lf 17249067233))) (node (node (lf 10256777031044749778950) (lf 139647037456468) (lf 13153894462) (lf 10256777031044749778950)) (node (lf 12685107373) (lf 139651667968076) (lf 12685107373) (lf 12685107373)) (node (lf 13134604253569890156580) (lf 137999716098084) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195179) (lf 6494019600652427411464) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 864785690750451736) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 1116987273641803820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676941) (lf 1103489670777962516) (lf 15906676941) (lf 15906676941)) (node (lf 3490139) (lf 107761535320076) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 10469212171) (lf 107762206408726) (lf 319495)) (node (lf 1035923583015338118) (lf 1035913683047710748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 981890277923520576) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 1130534359360454692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140957193) (lf 119856096297012) (lf 12349374500) (lf 1140957193)) (node (lf 106114751766673) (lf 12885426228) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202833862875) (lf 1117018059967332436) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 1130534361642156102) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 1144034160575987719) (lf 8781695121958818873412) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 123159932829786) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 1130494775062216712) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506485) (lf 1044953869933412360) (lf 3506485) (lf 3506485))) (node (node (lf 1318945) (lf 981886979388424216) (lf 1318945) (lf 1318945)) (node (lf 927851487757353094) (lf 981894675969933364) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 139654017630382) (lf 1103472078725873686) (lf 139654017630382) (lf 139654017630382)) (node (lf 3506533) (lf 8559964871516177481748) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109960827576452) (lf 11543863340) (lf 972865490777276442) (lf 109960827576452)) (node (lf 1417261) (lf 9150485866255372320796) (lf 1417261) (lf 1417261)) (node (lf 52232641470487) (lf 9150503904843137646664) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056379) (lf 1130512369530224682) (lf 2056379) (lf 2056379))) (node (node (lf 1812127763) (lf 102261695397895) (lf 1044953871946678310) (lf 1812127763)) (node (lf 1387172460461703188) (lf 12482953274) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 193520556818464) (lf 139646433312854) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326223) (lf 134705745428584) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 10469212184) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 16643981418) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 1130531058946473992) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473729) (lf 972862191302819852) (lf 3473729) (lf 3473729))) (node (node (lf 123705863938193) (lf 112155823800344) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107668906181) (lf 119852807929908) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007715) (lf 1130525562327777302) (lf 1007715) (lf 1007715)) (node (lf 3506545) (lf 972868788909555732) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 96766955749396) (lf 548869)) (node (lf 1008911880453079196) (lf 126450682986520) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 972888033719779464) (lf 139646433148980) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 679987) (lf 1130494776270176282) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 12482723851) (lf 765696603209416730) (lf 614411)) (node (lf 1351106279510458404) (lf 8412634117704157593628) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12618104422856248672278) (lf 981894675970048072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056381) (lf 101166881873968) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 1144016568389681163) (lf 8560081977201117233194) (lf 12013707411)) (node (lf 16577405095) (lf 136351925076026) (lf 16577405095) (lf 16577405095)) (node (lf 123710025179297) (lf 9150593986731289870426) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408153) (lf 6051162634893771505672) (lf 3408153) (lf 3408153))) (node (node (lf 18143888187405) (lf 918820090991050776) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 94563771777068) (lf 6644392003) (lf 6644392003)) (node (lf 9076870067985174806694) (lf 1130491476795719692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 7453205258689818394636) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3383707) (lf 999917874464931860) (lf 1597579)) (node (lf 15235063971) (lf 102265050841116) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 864793388808405050) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 1130494776672829472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835717) (lf 15301640203) (lf 96767761055776) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 8265123215508996046876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104576584825607806998102042) (lf 9372062992111659581512) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 69826438225983) (lf 1507451) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85771907383428) (lf 1008918473160097803) (lf 1507390) (lf 85771907383428)) (node (lf 11585104751532957909018) (lf 123158724870216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106993846205060452603936802) (lf 1117015860944126048) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178785) (lf 8559964864919107715080) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638221) (lf 688152) (lf 103914654638221) (lf 103914654638221)) (node (lf 55531042054213) (lf 981879282807242796) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108541542600) (lf 1103469879568367636) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473749) (lf 8560054939110678544396) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 105557411430411) (lf 6494019608349008805910) (lf 13221568645)) (node (lf 1026915284114751620) (lf 774704903586414620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097415308) (lf 8412697184591615311930) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2040055) (lf 1103478676735262756) (lf 2040055) (lf 2040055))) (node (node (lf 1302667) (lf 102263641554996) (lf 6494019616045590200356) (lf 1302667)) (node (lf 16040468655) (lf 112161729380396) (lf 16040468655) (lf 16040468655)) (node (lf 1826911) (lf 126450683002964) (lf 1826911) (lf 1826911)) (node (lf 1157564758855778496) (lf 16845930564) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 13745439023113) (lf 7114244107) (lf 1769534) (lf 13745439023113)) (node (lf 864795044787617948) (lf 15435874388) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 130307766132901) (lf 138003608412254) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440941) (lf 118759604944904) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 5637570584) (lf 4228112411) (lf 4228112411)) (node (lf 47833655337027) (lf 102260353220660) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449960551) (lf 9933119508) (lf 7449960551) (lf 7449960551)) (node (lf 3375457) (lf 972888579582279692) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 864776894657298443) (lf 111060741341206) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 7527109337371195686940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 8265123235300205346880) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360920) (lf 1130512369261789222) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3288604689) (lf 139647037456436) (lf 127554355527716) (lf 3288604689)) (node (lf 105564995944592) (lf 14630469684) (lf 105564995944592) (lf 105564995944592)) (node (lf 140202699612319) (lf 1026940568519524438) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293449) (lf 1130534361910591562) (lf 3293449) (lf 3293449))) (node (node (lf 120407194837147) (lf 1117015860944044043) (lf 1071975471858434118) (lf 120407194837147)) (node (lf 106115557105825) (lf 139652607492186) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777095) (lf 138001058430984) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 6051207673089068548108) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 105558753935384) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 1026932871938015284) (lf 1646665) (lf 1646665)) (node (lf 24696963176) (lf 134702523662358) (lf 24696963176) (lf 24696963176)) (node (lf 3391851) (lf 972862191839690772) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 12349243412) (lf 548899)) (node (lf 1335331) (lf 119852807929880) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 119853881704500) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 137999044558874) (lf 2007251) (lf 2007251))) (node (node (lf 1663115) (lf 12886040640) (lf 972874286870429722) (lf 1663115)) (node (lf 97318390292645) (lf 981870486714220572) (lf 97318390292645) (lf 97318390292645)) (node (lf 16644833497) (lf 1117002666804428872) (lf 16644833497) (lf 16644833497)) (node (lf 2105533) (lf 1130514568956166192) (lf 2105533) (lf 2105533))) (node (node (lf 14161207443) (lf 981890277923356683) (lf 12349472816) (lf 14161207443)) (node (lf 135252279705766) (lf 12885590080) (lf 135252279705766) (lf 135252279705766)) (node (lf 1153045214564942040) (lf 9371972930014716657754) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162395) (lf 76974940848136) (lf 3162395) (lf 3162395))) (node (node (lf 1279038238836817932) (lf 1008892084880637976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 1144008871808237612) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 1130500272888872972) (lf 7047274569) (lf 7047274569)) (node (lf 3342663) (lf 7305649320498383061004) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 84672461881366) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 10469687324) (lf 12013887651) (lf 12013887651)) (node (lf 182524098199564) (lf 8043681238323460374586) (lf 182524098199564) (lf 182524098199564)) (node (lf 958517) (lf 137999447212064) (lf 958517) (lf 958517))) (node (node (lf 7527046280383705464964) (lf 1106026) (lf 10737926176) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 9150566931048665137180) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 1117004865827668044) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358953183) (lf 134705745166440) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 85771907383428) (lf 5772050443) (lf 13557497930) (lf 85771907383428)) (node (lf 102816351084699) (lf 136352864600136) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007363) (lf 1144039658134257764) (lf 15504007363) (lf 15504007363)) (node (lf 3178789) (lf 7231844327605877866504) (lf 3178789) (lf 3178789))) (node (node (lf 6936696433977169445004) (lf 15301640216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907840311491) (lf 1116987273641639980) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 1130494775867523092) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408215) (lf 7453277316283856453644) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 5637341195) (lf 8560081966206000955414) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 837755296490618908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 9371927876426256826426) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 1130512369127571492) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 109955995041803) (lf 8560054952304818077732) (lf 1433735)) (node (lf 1071953480082866342) (lf 123156845821996) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 69825498701911) (lf 1008926169741606996) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227907) (lf 1130534361507938372) (lf 3227907) (lf 3227907))) (node (node (lf 1261025489527685128) (lf 139646433148939) (lf 111063828348996) (lf 1261025489527685128)) (node (lf 69823216705567) (lf 14630469718) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003056068993060733092) (lf 1130484879457419272) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211569) (lf 8560172030501967134728) (lf 3211569) (lf 3211569))) (node (node (lf 10805829787) (lf 126450682724376) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 1144016568389681204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735119) (lf 1130525562193559572) (lf 8523735119) (lf 8523735119)) (node (lf 3514795) (lf 122055186694156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9739988966106397196292) (lf 85770967367708) (lf 999917874599149590) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 837755299711893532) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 9371927879724791709760) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 1130525563401519142) (lf 2056315) (lf 2056315))) (node (node (lf 10805715081) (lf 102263641767994) (lf 12349390886) (lf 10805715081)) (node (lf 3557187603) (lf 868404) (lf 3557187603) (lf 3557187603)) (node (lf 9371954918371161129118) (lf 1026943867054456918) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260685) (lf 16846143582) (lf 3260685) (lf 3260685))) (node (node (lf 102815008776339) (lf 1117018059967332363) (lf 15571026024) (lf 102815008776339)) (node (lf 141300197630113) (lf 126459138850916) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 16442785800) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244351) (lf 82472767504396) (lf 3244351) (lf 3244351))) (node (node (lf 87045020344130017658339344) (lf 109956800512024) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259970569) (lf 5772050484) (lf 57729259970569) (lf 57729259970569)) (node (lf 974965) (lf 1130511268676403222) (lf 974965) (lf 974965)) (node (lf 3539307) (lf 87970862596116) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 107762072190996) (lf 1204357)) (node (lf 2886000675) (lf 119853881704472) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 1117015860944044084) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 909811795379175450) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 688139) (lf 122056126218266) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1116978477548601372) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 981894677043822664) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 16845766704) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 1144019866924613639) (lf 108863462883376) (lf 1220629)) (node (lf 16711688377) (lf 125357211287616) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564909216) (lf 1117012562409242714) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293467) (lf 81372987424776) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638235) (lf 1116978477548142616) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235342531) (lf 837764095804915756) (lf 15235342531) (lf 15235342531)) (node (lf 8121032777) (lf 16442818572) (lf 8121032777) (lf 8121032777)) (node (lf 3342667) (lf 7453232280287582666764) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 1105944) (lf 7305631311597431685142) (lf 2483101701)) (node (lf 55528894341157) (lf 126454307012636) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 102260353433658) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 10738376736) (lf 8523817079) (lf 8523817079))) (node (node (lf 385035) (lf 16643981323) (lf 111061412429856) (lf 385035)) (node (lf 3154468903) (lf 1026906484061798428) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029609626) (lf 9150566957436944203852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153061709118554334) (lf 138002265882686) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 47830836387863) (lf 7114227723) (lf 15973417070) (lf 47830836387863)) (node (lf 9224218816401005428890) (lf 123158993305676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 1144050653250650218) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 6272631650169745866760) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 17046683672) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 1008900881645305900) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355992209000575352874) (lf 134702523645972) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3391835) (lf 12349177868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 136348502523928) (lf 10066837526) (lf 1105927)) (node (lf 11745419427) (lf 85767678754844) (lf 11745419427) (lf 11745419427)) (node (lf 13893198023) (lf 1144016568390074426) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144808) (lf 134704671260708) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1695919) (lf 9060401204) (lf 96768029491236) (lf 1695919)) (node (lf 4362477585) (lf 136350985551916) (lf 4362477585) (lf 4362477585)) (node (lf 105785658228184424664121374) (lf 123152416637012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 16845946950) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 119853881704459) (lf 999917877686157380) (lf 50029725442067)) (node (lf 11732696719070832476190) (lf 868438) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029942616135) (lf 1103469878763061256) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391797) (lf 122054918258696) (lf 3391797) (lf 3391797))) (node (node (lf 14966579355) (lf 918836583665713176) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 1026926274868150324) (lf 127007083520195) (lf 127007083520195)) (node (lf 140203773452495) (lf 1130488178931875862) (lf 140203773452495) (lf 140203773452495)) (node (lf 3391845) (lf 828744804740546580) (lf 3391845) (lf 3391845)))) (node (node (node (lf 900799099506311300) (lf 1116978477548142603) (lf 720660606935629850) (lf 900799099506311300)) (node (lf 837765199746654346) (lf 9371810766343270563868) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1531287650685304852) (lf 1144019866924957760) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1007675) (lf 1130500274902138922) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 981886979388424203) (lf 127554489745446) (lf 1204243)) (node (lf 12550824099) (lf 109963645616186) (lf 12550824099) (lf 12550824099)) (node (lf 23623114846) (lf 1144039658134208598) (lf 23623114846) (lf 23623114846)) (node (lf 3244303) (lf 15972868206) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 139647305891946) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620096835744) (lf 15435907174) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 135805726941351) (lf 138003205914632) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375425) (lf 7231817308207136849932) (lf 3375425) (lf 3375425))) (node (node (lf 123705863954589) (lf 1026930672914726936) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107668906183) (lf 7114227764) (lf 128107668906183) (lf 128107668906183)) (node (lf 974947) (lf 16442900502) (lf 974947) (lf 974947)) (node (lf 3441009) (lf 6493992585651732906004) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 14496727060) (lf 1335431)) (node (lf 6644129827) (lf 139646433312792) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 1117019159478976564) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 1130525562596212762) (lf 2056371) (lf 2056371))) (node (node (lf 112710479126669) (lf 15033491552) (lf 1044953871141371930) (lf 112710479126669)) (node (lf 130303739076749) (lf 1026906483659030556) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765696389844703002698) (lf 9150611991234194735176) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089087) (lf 1130531061630828592) (lf 2089087) (lf 2089087))) (node (node (lf 46731190542357) (lf 109960223342664) (lf 122057602613296) (lf 46731190542357)) (node (lf 34638576115739) (lf 112163608428616) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 9150612004428334268512) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 8781316786604770230280) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230797) (lf 12482723864) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 9371810775139363586092) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 1103464382010146836) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 7305676342096147333132) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 9060122648) (lf 6272631657866327261206) (lf 2483200005)) (node (lf 125905692565637) (lf 6862963500321660567580) (lf 125905692565637) (lf 125905692565637)) (node (lf 990904631520952460) (lf 1144016568389894202) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800663) (lf 1103509462792863776) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 837764092583575563) (lf 130852622024736) (lf 1187975)) (node (lf 7449468967) (lf 11543150636) (lf 7449468967) (lf 7449468967)) (node (lf 14832853149) (lf 1117004865827848268) (lf 14832853149) (lf 14832853149)) (node (lf 17249067201) (lf 134705744511038) (lf 17249067201) (lf 17249067201))) (node (node (lf 10256777031044682629126) (lf 139646433132555) (lf 118760409694270) (lf 10256777031044682629126)) (node (lf 12685107357) (lf 704596) (lf 12685107357) (lf 12685107357)) (node (lf 13134604255219358924836) (lf 138000118751274) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3244331) (lf 972870987127537672) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 900814488306286616) (lf 2214846487) (lf 2214846487)) (node (lf 1026930679425286276) (lf 1144008871808679980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676909) (lf 1130512368053829652) (lf 15906676909) (lf 15906676909)) (node (lf 3539291) (lf 7453376395475658784780) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 774704900767711243) (lf 8560172038198548529174) (lf 581639)) (node (lf 1400875) (lf 85769020932124) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 105560230494272) (lf 16040714439) (lf 16040714439)) (node (lf 136905775325369) (lf 1130496976098770982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 125351036878859) (lf 107763145932836) (lf 2214731789)) (node (lf 864788446912544912) (lf 13422362676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025195679) (lf 1117019159478976596) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178761) (lf 13556949066) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 1144034161180262490) (lf 14497136710) (lf 85232590957989897477251082)) (node (lf 175926223028256) (lf 125358956118106) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 1130496974085505032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522869) (lf 1071975467697684488) (lf 3522869) (lf 3522869))) (node (node (lf 53328528793629) (lf 1026922976333217816) (lf 53328528793629) (lf 53328528793629)) (node (lf 8486430125394151096454) (lf 1026930672914726964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 1130493676490096662) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539301) (lf 828747003763834900) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138699) (lf 1105972) (lf 6493992588950267789338) (lf 1138699)) (node (lf 26941055131685) (lf 9371846795140289593372) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 981894675970031688) (lf 47834326425623) (lf 47834326425623)) (node (lf 25502367860) (lf 1130514568553513002) (lf 25502367860) (lf 25502367860))) (node (node (lf 3422773267) (lf 102261695397899) (lf 828759099868315690) (lf 3422773267)) (node (lf 1387172460461588500) (lf 119859250413626) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 23623114784) (lf 1144050653250650198) (lf 23623114784) (lf 23623114784)) (node (lf 3162391) (lf 127557845344360) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 774704900767711256) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 17046683754) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 1130534357481406472) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 8191048000041778364428) (lf 3522881) (lf 3522881))) (node (node (lf 123708011454621) (lf 5772050456) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502109321) (lf 123151745466420) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007699) (lf 1103509462121775126) (lf 1007699) (lf 1007699)) (node (lf 3359091) (lf 6494019607249497178132) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286731) (lf 3424633) (lf 972874286467776532) (lf 286731)) (node (lf 8265006124671624773776) (lf 7114227736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1044945627757707400) (lf 1008926169741606964) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 111830139851395718072385586) (lf 1130496975293464602) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155211) (lf 12483387450) (lf 7453250302382673575962) (lf 1155211)) (node (lf 1351106279510458380) (lf 918820093004709916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 136904298930377) (lf 1008916274136924232) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105589) (lf 101166881923120) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 918839882200645643) (lf 12349423658) (lf 14161191059)) (node (lf 16577405079) (lf 139650460008506) (lf 16577405079) (lf 16577405079)) (node (lf 141302345490593) (lf 8486529214475047567450) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424537) (lf 6272523563778688778248) (lf 3424537) (lf 3424537))) (node (node (lf 10477894764999764770828) (lf 85767544340504) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97322144410151951708749891) (lf 981879282806980652) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1908841) (lf 1130493675819008012) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 87970325725196) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1044953870738718740) (lf 1335443)) (node (lf 11476983971) (lf 105563585773596) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 8043645209526441345082) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 991349) (lf 1130496975696117792) (lf 991349) (lf 991349))) (node (node (lf 112711552966797) (lf 15301959780) (lf 972874287273082912) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 8412697168098940895260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610379350171) (lf 112155958083660) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902529118) (lf 2056376) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85771907383428) (lf 112157300195339) (lf 13154844740) (lf 85771907383428)) (node (lf 11585104751532957843482) (lf 125357748158536) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504023779) (lf 1144037459111002208) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 84671522357256) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682637) (lf 704536) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042086981) (lf 1116987273641623596) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080093896) (lf 720657312494387220) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490133) (lf 8781415867995595816972) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 109960223064088) (lf 93468555034646) (lf 10000375941)) (node (lf 125355869642884) (lf 8043555121041219354652) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 8486484160886587736122) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 1130500274499485732) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433739) (lf 102258474123275) (lf 828755800930730020) (lf 1433739)) (node (lf 11745452199) (lf 11543412780) (lf 11745452199) (lf 11745452199)) (node (lf 53332690034775) (lf 7114244180) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162371) (lf 134704671522884) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 136348502523990) (lf 15570108478) (lf 18143619768329)) (node (lf 69823350956091) (lf 868436) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474179749) (lf 138004682154094) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 9127313416) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 5771788312) (lf 6375596059) (lf 6375596059)) (node (lf 56629748359235) (lf 981886979388424244) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523735147) (lf 16845537300) (lf 8523735147) (lf 8523735147)) (node (lf 3408225) (lf 8191264172823892541452) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 918820090991050763) (lf 14496743446) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 837755298235498524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 8412697187890150195264) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360888) (lf 1130514568285077542) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9731940489) (lf 139646432870411) (lf 130852890460196) (lf 9731940489)) (node (lf 1466419) (lf 15033172020) (lf 1466419) (lf 1466419)) (node (lf 1144037465621479630) (lf 1035947767908483158) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178765) (lf 2007256) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 1144037459715145824) (lf 8781695123058330501190) (lf 102814874558611)) (node (lf 106115288670369) (lf 125359358771296) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777063) (lf 137997836599304) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506491) (lf 6272568601973985820684) (lf 3506491) (lf 3506491))) (node (node (lf 35736342700049) (lf 981890277923356696) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259987013) (lf 1035940071326974004) (lf 57729259987013) (lf 57729259987013)) (node (lf 202317522337840) (lf 138001058545686) (lf 202317522337840) (lf 202317522337840)) (node (lf 3441003) (lf 828750302298767380) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 118759605043220) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 123151745466392) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1117012562409111604) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 1130511268944838682) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 13422878792) (lf 12349292570) (lf 1155085)) (node (lf 97318390292621) (lf 1026906483659014172) (lf 97318390292621) (lf 97318390292621)) (node (lf 16644776136) (lf 1144024264971305032) (lf 16644776136) (lf 16644776136)) (node (lf 2007277) (lf 11812118576) (lf 2007277) (lf 2007277))) (node (node (lf 12013756563) (lf 1008911876090232843) (lf 118759605272624) (lf 12013756563)) (node (lf 135252279705750) (lf 12885606464) (lf 135252279705750) (lf 135252279705750)) (node (lf 1013431976714764448) (lf 1035947768177016922) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195163) (lf 5903624711100845686792) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305586188) (lf 1026906483658555416) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235326147) (lf 7084387488397454164012) (lf 15235326147) (lf 15235326147)) (node (lf 8121032805) (lf 137998105034764) (lf 8121032805) (lf 8121032805)) (node (lf 3408201) (lf 7453223273088327909388) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1089541) (lf 1105931) (lf 828750302432985110) (lf 1089541)) (node (lf 15235113123) (lf 119857237147676) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 8486403096093294919738) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2040053) (lf 1130511269347491872) (lf 2040053) (lf 2040053))) (node (node (lf 7527046286980976582794) (lf 868363) (lf 107762877497376) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 9371927859933582409756) (lf 3288719399) (lf 3288719399)) (node (lf 120410684874907) (lf 1144026463994544204) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099734106334) (lf 138004682702958) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10470203524) (lf 119852807913483) (lf 1769656) (lf 10470203524)) (node (lf 1126003273486450858) (lf 139651399532616) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15504007331) (lf 9372063007504822370404) (lf 15504007331) (lf 15504007331)) (node (lf 3195173) (lf 87970057289736) (lf 3195173) (lf 3195173))) (node (node (lf 8117288054694580748428) (lf 15435874328) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840344261) (lf 8412697176895033917484) (lf 125907840344261) (lf 125907840344261)) (node (lf 58830516477995) (lf 1130496974890811412) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424599) (lf 96766418878476) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 9060401176) (lf 12349259798) (lf 13221666949)) (node (lf 1324114368157466630) (lf 864776894657495068) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6375989319) (lf 9150611983537613340730) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 1130514568150859812) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695879) (lf 112155286732811) (lf 828759099465662500) (lf 1695879)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 69825498701903) (lf 1026940568519524436) (lf 69825498701903) (lf 69825498701903)) (node (lf 3252619) (lf 1130514570432561222) (lf 3252619) (lf 3252619))) (node (node (lf 1261025489527668744) (lf 1008926169741606923) (lf 14497120324) (lf 1261025489527668744)) (node (lf 11732417495893935505438) (lf 15033172054) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9003074083391570215076) (lf 1103464381204840456) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244337) (lf 108860778528776) (lf 3244337) (lf 3244337))) (node (node (lf 10805829783) (lf 7113965592) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 918839882200645684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735087) (lf 1103509461987557396) (lf 8523735087) (lf 8523735087)) (node (lf 3539297) (lf 127552744914956) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79791760533807327459983364) (lf 85767678558219) (lf 1044953870872936470) (lf 79791760533807327459983364)) (node (lf 102816082649251) (lf 864776895999770652) (lf 102816082649251) (lf 102816082649251)) (node (lf 119860928987282) (lf 1008911876761583680) (lf 119860928987282) (lf 119860928987282)) (node (lf 1040507) (lf 1103509463195516966) (lf 1040507) (lf 1040507))) (node (node (lf 11879456905) (lf 102260219002891) (lf 107763280150566) (lf 11879456905)) (node (lf 1532083) (lf 16643981364) (lf 1532083) (lf 1532083)) (node (lf 1144037465621381278) (lf 1144037459110920278) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293453) (lf 16443572328) (lf 3293453) (lf 3293453))) (node (node (lf 120409073901723) (lf 1144039658134208523) (lf 15973679214) (lf 120409073901723)) (node (lf 869298094524989600) (lf 15301689444) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143526567) (lf 9127813128) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277119) (lf 6272586616372495335436) (lf 3277119) (lf 3277119))) (node (node (lf 87046200935750735069642768) (lf 109956934729752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1477237857281687620) (lf 119852807913524) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 958563) (lf 1130512368188047382) (lf 958563) (lf 958563)) (node (lf 3285391) (lf 972865490374623252) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 108861583835156) (lf 1335429)) (node (lf 3422871587) (lf 1117012562409111576) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385788735498) (lf 1144037459110920244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 1130514567479771162) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 1138772) (lf 127553684439066) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 1144000075715477532) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232909905995) (lf 9150566955237920948296) (lf 52232909905995) (lf 52232909905995)) (node (lf 1941693) (lf 118759067967536) (lf 1941693) (lf 1941693))) (node (node (lf 29139004465171) (lf 1144019866924613643) (lf 972886382974910512) (lf 29139004465171)) (node (lf 16644571321) (lf 12885770304) (lf 16644571321) (lf 16644571321)) (node (lf 1153045214430691488) (lf 1144034160576118874) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326235) (lf 972858892499451912) (lf 3326235) (lf 3326235))) (node (node (lf 121506840682651) (lf 1144000075715018776) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 9371783753541599313964) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757368004680) (lf 16845471756) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375437) (lf 91268860657676) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 196619) (lf 87970996813846) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 136349911810076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121509793800333) (lf 981886979388637242) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 16845635616) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 17046757502) (lf 14496825376) (lf 647215)) (node (lf 4228243499) (lf 1035913683316555804) (lf 4228243499) (lf 4228243499)) (node (lf 9224362949183415074970) (lf 9150593979034708475980) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1148555360443678942) (lf 2007102) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10256524826167014998022) (lf 136348502523988) (lf 122060287705182) (lf 10256524826167014998022)) (node (lf 1126002723126591642) (lf 125358016593996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13134604255219359170628) (lf 137997837049864) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3260711) (lf 6493992579054663139336) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615890572) (lf 94561490010136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026932878649893058) (lf 9150593961442522431532) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13355992207350703931434) (lf 138001058529300) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3440987) (lf 909804095509348364) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 136347495104523) (lf 118757322637334) (lf 73735)) (node (lf 15503515811) (lf 981870486713958428) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 8043681241621995257920) (lf 14966972619) (lf 14966972619)) (node (lf 141303956300009) (lf 1130525563267301412) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7600842271574581133446) (lf 5771788299) (lf 972874287541518372) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 139649520484396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 105785658223678075989245982) (lf 1117015860944044116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3482023) (lf 134704671539270) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 1117012562409111559) (lf 1071975471724216388) (lf 50031738724379)) (node (lf 1581121) (lf 16643981398) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 1130491476527284232) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424565) (lf 127552476479496) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 102260219002904) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 918844280247222324) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203773452463) (lf 1103469879702585366) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424613) (lf 82473304375316) (lf 3424613) (lf 3424613)))) (node (node (node (lf 109960357789828) (lf 1144000075715018763) (lf 7231844337501482516506) (lf 109960357789828)) (node (lf 837764100167843978) (lf 900805693153017884) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12544308434414017740820) (lf 9372062987713613070400) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089211) (lf 138000118300714) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 981886982677020730) (lf 130853024677926) (lf 1543675923)) (node (lf 12550824083) (lf 112162668904506) (lf 12550824083) (lf 12550824083)) (node (lf 193520556818464) (lf 1144040757645852758) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260687) (lf 16443621486) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 1144050653854679160) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027619828400288) (lf 136354877866086) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407143297191) (lf 1130525561388253192) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 7453178237092054122508) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454623) (lf 1117002666804314136) (lf 123708011454623) (lf 123708011454623)) (node (lf 119310502125705) (lf 136347495596084) (lf 119310502125705) (lf 119310502125705)) (node (lf 974931) (lf 16845553686) (lf 974931) (lf 974931)) (node (lf 3457393) (lf 90169885884436) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 122055723565076) (lf 1597575)) (node (lf 11208532131) (lf 1144050653250650136) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 136347495776308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 1130534358689366042) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 15033171979) (lf 90170691190816) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 1035913683047989276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12765696389844703002650) (lf 1035937872572366920) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 69826975227999) (lf 1130534360165761072) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 46732801155093) (lf 1117002667811340360) (lf 127555160834096) (lf 46732801155093)) (node (lf 34638576050203) (lf 13422461000) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 9371972933313251541088) (lf 7181492323) (lf 7181492323)) (node (lf 3473693) (lf 828744803935240200) (lf 3473693) (lf 3473693))) (node (node (lf 88521223348365) (lf 12885426200) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734143692867) (lf 900814489246040108) (lf 46734143692867) (lf 46734143692867)) (node (lf 136904835899593) (lf 1130485979774369812) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375445) (lf 7453250294686092181516) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 102258473893895) (lf 6493992586751244533782) (lf 9463472261)) (node (lf 94569074278532) (lf 7379472334386467536924) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062962225558880396) (lf 981886979388653626) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798679) (lf 1130534359092019232) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 94563637493771) (lf 999917875270238240) (lf 1302673)) (node (lf 7449600047) (lf 102266124582956) (lf 7449600047) (lf 7449600047)) (node (lf 15101305037) (lf 1144026463994724428) (lf 15101305037) (lf 15101305037)) (node (lf 17249018081) (lf 138004279394366) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671546515) (lf 119855827861590) (lf 1044942872669356094) (lf 10671546515)) (node (lf 12953559213) (lf 14630469716) (lf 12953559213) (lf 12953559213)) (node (lf 128108474425541) (lf 138000521404464) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260715) (lf 8781415865796572561416) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 94563637493784) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878448541828) (lf 9372062976718496792620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 1130514567077117972) (lf 15906480301) (lf 15906480301)) (node (lf 3277151) (lf 108861046964236) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 85770967089180) (lf 108861718052886) (lf 1122439)) (node (lf 58827026571307) (lf 1116978477548339228) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 1144019866924777536) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 1103478676869480486) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473613) (lf 126452897726516) (lf 108862657576996) (lf 3288473613)) (node (lf 105564995961004) (lf 13690830900) (lf 105564995961004) (lf 105564995961004)) (node (lf 140202833862863) (lf 136347495776340) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 16443326538) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 1144034160575987723) (lf 122059079008326) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 126458467762266) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798918) (lf 1103478674856214536) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 828743704692031500) (lf 3359035) (lf 3359035))) (node (node (lf 35736342732825) (lf 102261695397912) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035937878814244998) (lf 1117002666804314164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139654017433774) (lf 1130494776001740822) (lf 139654017433774) (lf 139654017433774)) (node (lf 3359079) (lf 7231817312605183361044) (lf 3359079) (lf 3359079)))) (node (node (node (lf 106507) (lf 425995) (lf 972867689800564762) (lf 106507)) (node (lf 26941055131661) (lf 918820091528314908) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 1026930672914825288) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105595) (lf 16845717546) (lf 2105595) (lf 2105595))) (node (node (lf 5570256915) (lf 102263910383674) (lf 7305703380186586021930) (lf 5570256915)) (node (lf 12416606375) (lf 123157785346106) (lf 12416606375) (lf 12416606375)) (node (lf 123710025212121) (lf 8412724223781565628506) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227927) (lf 1103509466953613406) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 837755296490422296) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644342851) (lf 139654620758136) (lf 6644342851) (lf 6644342851)) (node (lf 8781695141208057757862) (lf 1130484879725854732) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 8781343810401557757964) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454609) (lf 119852807913496) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595131529) (lf 125351037157428) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007667) (lf 1130531059885998102) (lf 1007667) (lf 1007667)) (node (lf 3391859) (lf 828755799856988180) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p32958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b45aa863d09a21aac41388190ec248723d0c8190f414bfe40c876125fd4c0631682e905f54bfe33d8b030cda487297ec4271d692e6e13c8e76972b19dc33d8b95177a0d1c5cd52fb8c3a184418947758eea1d7a97cc1fd06e94bde2a985d8a5eb18f426686aaa5e70ba417c52f19d6a113476052ef811219ec13b8275004e034491352ed839a498a123c1d3048d4ba604486790cf64ba2975c0890cf219ec01880331b1e36e4974c103033205e290ec32505d22bb2411c82510464872973ce070b5a385a275c4eb1aa54b9633b845f0bbd4b1e227844b258d4b8e073878ca5c319dc2ef5237843e08fa6d1c0bf018a48da6bfd2e11b4635fc0bf8d829b4706140c08da2a5c336a470181831b094b7e02f867700e6030c2ef52dd8cee4b6e06985dea573020c2e385cd04ca02e492c873a9c87390c95c8d8aa3b3010c8ec52d9a3ae3b8296bc6791cfa475c73d52d5842a157412952d390021cd2968cde11b5e3574967c145026d4b3607180df1a91390e141827f1c854b2e40086e0a56f016c95b52c980b204da963ce6723ae3992962c059017249d409e52c38cf219dc23f84f11cd94b06412875ea57f19e495ed1d71da94aee07280e31aad31ce33b8c730b9631d295cc27d1b0d4ade019806ca56b399c2ae8ecea567204c37452b18cf2381470b855d23ae38428c8c6070cfa46443fe52af8db61aaa956ced525423bb2955c5cb2553171468b52a7809202a2939d2730e694a960fe8378a547016c94b52a188b64a523c6c087007e02a23c5c67b0cee314c2e38c508e631a14341803f008206d236ac44d08a23b3a369c78d01721b5437d46c98e621ce436486d30dba1e2c002529f8dea02e2367c0b90de21bd436486cf0dba1e1c002c00500e14a7605c83cf0dea20043c3529b80b601747325299841a09e294bc21504990f4e1c0847f07a54a5633c867709e14a4e0138278a523498c714528f8cf211342288e8d23ae3a2a946c5ad0702126420b42478112091a945d1d71db14a2637f8136a50f38448eb8e16a50b03ec93e528380da000409b474d81260b5c37488130e994a060208072a4ff49d405c527da4e202e293dc8010dfd49e633b8b170b8e2c6a93bc5c7136949d637f927390021bd2938c6f7239204da3a8c6d30ea1001600283cea4df16b46f8526d8102020c703526b81c635c237ec8110df949a60318072a4cf016401a80e1028e48ee03680b924761b72389c7ef0e2549961ab81eca497492c05c524da49a1cc2931c19324a949864088730a4bf0aa492ec22104f1496e22b84f08f0720443c1525990261bca92bc0e524ad492e92586f8a4af07b405c923b0e49495633d867924a702240bb5239a47206040438d9aa4a3039c03947378e021fbc39b524f826e01b437e924d90221b728dec08d2379492e12586d30e71492601f8072a48f209c3f2c8190fc948f639c80b90da61be2123c67b0cf248f2120c241002e091a922c3fd00ed490e044923ca4830854125523f89e23c0291ec10902f51d2e16b80b90e9648ee40886f0a47305f40bf81811ba6366c91bc047015148d633c844f089648ce76d91d71dc901de02f80768fef179c36bc6d70fed48c68bf864ea45f01941c483dea45b0064015823ea4571aa436dc8230db6205640a867ca45303b403952278cf619e4912c08902f508ae22d84f0845308a41158624a3e30d0426191f0a44711d43d386530db31b64406522183c213da90fc09d0889487631a9208a437201490cc8190ea9485e315846508e9485631f83cb0905484e06a84eea423191431786c1062a19a23bac6db0ee9483e0f5835ca41b13d4905c7a110321f1a904c66f0d55470617d87578cfa47043ab52078c4e194a902c71d0f4720243d147b38f66209438c52038cee190435847098db21c22900c79f23ff20943d951fd83fa145a3d5c8250f5547ee33d833106660bd413951f98e3a47de4048756a3eb009c0148530a3e708bc1648272a3e307e404e81b2a33318643059198a3df0d0434d51ed858e09ca8f5c66f0d4e179441188250fe147a627a91e7900e20243e451e58d72199a8f1c62b08ca11ca8f0c01500520ee28efc45b2361477602f91db81de01ca8ecc05f080201da8d1c3912345475e04684550722109a19ac67b0669475605f80c309d1474e0eb84e8a3a319dc35e91cf867e1a6a8e6c0c301a6080a8e5c06507b547263f78700a38f0324067802ca38b18a429e91c38cfa1f5c8e0c8091035089611182250c4946fe032845507b546f622b8426a377190427351b980ca199432183e2a36f03b40e78200a36b041c23751b3897e11028d8c1d109d146be07691ad80be01ca105c4bf0889081610580bf040919ae317866aa35718bc3208668840f0b8c0688206a353017c1ff8074a34f03c48d2c36705c5468e0468455083d13ae6b584991aed139e27580d309cd468633e835b102e20643bb519f8b7e186c306919d89860d0c34d519b8c3618348ccc341232f130c34d51958ce6103c24e91938cfa1ecc8c8c8251029463e1648274a31b089c138518b8ce6103c2da51898c4e194429c88050fab20643ea51878cfa1d1c3fc881ca30b12fc34d51838ce6103c2515181820e04440d8517f900645f64128822a2f7189c31c8652a2f304440ba517785a617aa8bac673098e11a424e428585a60a12327c6270c9d) (ReplayFast.packedGroup 6 0x4bea975c31f069d4a6606980d125c149fe07d80810e4e05625cdc0d1018a19ec106821517351c9e33c86770e1e204c3938e23a60a07ba6d4c03500d91c06018818101251ba674193391cb5097e2f08e9e800b187430882470626034c068867726764de409d9371000904ee0418e7e800b4cec00281cd0372015c09d8e771c4e03840a386e901721bd412f880100024a22374d33b01a6034433b82bf0bbe3a0a12fc005039a4cec713814701c239dc9bc81b9017e034406280570cf219ec37886f51022200437387250dfe04dc9ae80f506ae0d640bc8e7502fa0b749b2827b012504ee00281cd048e06e406280570cf219ec99a813b262e051c716937b1b520adc0188103017205e4378817d10221b9c049827b05024c84711413ba66a00140dc8057027600049758137056e49fa09dd33526f200140dc80d301a2032c06280570cf219ec09d8179004e00a407a8427026e1c043f786f70f1202e415b82b904b63ad476085530aee0f4c759413b839a019c12f929904be4df40be9379000a05440bb81cd0372015c05c86f10dea1bdc9b2881110021fbc37487250dfe1dbc13f8261027638a474481ef099a0d529bec2b7055a3a2212fc17d26f206e406980d100ae19dc12f933526ca02e415b82b90bbe3b029b2c005039a06e402b86790cee1bc437a86f7102220043f787250dfe04dc09d80f726f64d940f784cd14314dee6c292e91b514cd60e6926581c238da12fc17d267605440bb81cd0372015c04780db0dd209ec12f828101721bc4408872524ca4c8610f9321047d1ba606d9379000a06e406980cb00ae024c99a86eb0dd20f9440088130dfe1bcc09d80b908fe0adc15c8eb31d8215dc1f05379a67600140e681d5037202fc06880c500ae19e433d8ebb1c763a04070814701060adc9bc80b90de21bd440888010dce1c9437f935d026e0d5c1ac80f5000203dc74c81791b9a0b740be92e904f6024c6cc537983aa034c06886790cee4ddc77191d71db211442ef8f00a6ef034c06886770892113476c8f0126eb15dc2f053738b5a3b8a6c4c031006636249748daca58f19e4963537188a6177c91a536f857e3a0a124c3e9079d001612381d51bf64d7c6f482491bbe4cec6f082b7039a376407081b900ae020c05c86f70fde1dbc37a88010f0e1bc440886dd000a3804352835306b24dbc6f14dff8aa6096a002c0d301a2015c33b85e10aee4dac2a98def1bfe0fac002536f837202fc06886a506a64db61ab82e2a6d7034c06886770ace1782124c2470c3a18441248312a533038495d8e28a5070344062867b2482092c94c8e26a49f015c38187c10e72092c0048003249d1c0e02b86e50e064a0a9b4c453246949ce9398250a6cf38cc8eb8e30a6cb1cac38081b9018a015c33c867b028e04dc09d80f5098e05e40be81eea6bb06e406280570cf219ec0a3813703da03d49ae536381a20b8a9b0d34b1b014d7e33c844b089e37c48eb8deea6bb05f40bc535b889602e2932c1b9017e03443428681054e388c93282dca6b303ec0e18083063e0564998925da4f61c4292cc00f0172496436547418f821d02723c67b1c8e39d4045925ca6ab4d5470f533984424ce29abc06103ae05029aac31f1d054d4e2138e8ca6a3047408d8bc2a68b07140409344a69b0184080934ca69f01849a6c1cf02814d2e043867b051e09d29a4c10102554d1e16285dea68b0d3c0ac93438ee21f0438a534180920a44110823ea67f0d9c18b533d9cea0c7c744533b8116297299cc67b01160a3413b5317828a4c5a91bc04d246d4cde18f8158a66b015c06d809300de4cce96586eaa66303ec09b532f863e098a996c469098e127a995c4c71a3d4c2e07882470c3a18449858312a653177c74f531581a24c52993c08304c51d563138754a64b489c991c103036d4c8604486850d0619e433d8015009a01240bc817b039a06da98fc34706b54c7634286810cf60aa4153931b858209e252ec67b14b91d8640c8760a633015c07081bd03da04dc93d8728a62f05246ec5315817e0b8a989c05f008248a28edc05f0082476a981c0eb26054c4607882e2a61f0134095530d8e821bbe3e086eea6170b0c17152a7810e03ac14a92a6a613201c3bc4a5d844e0b1c13c49cf940e273c5fa811d14b9281e503811b023e2a4a503ca070246264a983c3e91c1d4c1627984e6a6070a5417046518ca24bfe33e88051032205a911c015007e06dc0bc4e0b8fde1bda6f3c0bf01964a02458c5df1c011ed6313846724451b6636c87a68ebf29b40918c388eab18d432846ab904e194e40c87b482ef19ec3558b0302ee2c5c33b8b7d068e076c1ae92ff0eed05de3af81310d56076c33d867916c219dc5be88b10c3a1844187831506ce2dec57686270c6a1d540e6817703fa2dac26484f723ce194a403c809100d1d5633d8b0305d219dc5be86350c4e1a1433686811c12194c40288190eaa1d8417c8329046609f412e82a115a51be637c80b88ebf2bb433d8b0305d218b43af8e0b05f51d7e6f3867716fa19ec58182e90cda1d4c412875f064a0d1c58b875d0efe203c316831516f618d432946ab8cf62c0c33b8b7d0d0a19fc3558347162e0dcc18a8b7b15da189c31a82e91c160bec3ae877f101e194a705c9b1023e2d1a6f3cde7048e382a90ec7b10f9a20aa355c67b160619e45b0867716fa)) (q (ReplayFast.packedGroup 6 0x172623f86a51881092606980d10cee177c12444d787d60f3602b86ce870711345cb42498e024cec72385c9000a49b40dc80d3018a015c33c83830492387c71f9355039e07447008f0101f648d405c86f30dea204c400870f0f0e057c24c8ee523ae109c76d837b071611fc1e683e91d99092602b80050e02172499d8e47070649b40dc80d3018a19e47068e7f0b5a2e5c05c86f510021e1c12484d71c064c8470b81cf23ae109c6ea8e1106f60e2c23f9307079909265cb80d3018a015c33c86a50ba209240e88e3323ae109c718837b07160f3c1f48e2e8493034c06280570cf23b8c8eb84271db20dec1c58248972f19e49b384531b05135e18f80050e024cec93681b900ae02e437b87ef0ede0d52240c27d172d11ee35280fb093216ac0af84d7063a120423d91909c1b05dc73f831f0709360e22881d11b051a7e8eb8ee2870b19ec5814383a67649b40dc86790cda19dc9b28e2d1c1a35047608e771d76073c6398de9017203ec37988130e1e1e4463a85ad0932105c1c18d1702be0e1434f8321232131d60dc8c730cf23ad48eb8eb308fe4b12132c701267639dc002926d01a6031402b8679006a0844007826506f616b497e45c98e024cec06980d1018a1a1433c86770cfe1a040ed85df06ea391c93c85c906b23b0473b8ea10bc63afc63a802b043e109c1508eb50b5a2b4a63ac701000a383499d926d03720344065805704b615ac1818eb31bd211440a392848b931c04069867701a2177c33f868503b60dd493c933b1c8e31d42e48701267600149aa8e1f0372015c7578303069e38043b68e57828e03ec40092888b930014380933b24da06e402b85c90e9531d60028701267649b40dc80571c1a3b042e48e570171172633b85c90b9a31d293cc0d30cee03442ef82d3260a49e4760530585a619ec57982d301a619dc06885df000a1c0499d927926a94ac60a393189caf1bd472b88011bd21bfc945c14726611b5636a8edb08923b92943cebb03ae37a2941c6f101713b2e1ac831f171d395e1818ea09c8f4df41588e768e03034c06886770bbe1c02712c6790896113c9434c738cf2112c2278eb523ae3aca380c701116322c415e82bf1cc522c673882bb1d811c0677c930526fe001433c87011cda3aec70e88b11d020c7c639844d08a2360e9458ee298e722c47408215000a387404081b901a6031402b867901721bcc37a881310021cec3c382690b5a3b8c8eb84271db20dec1c5855d0493092476548b1800a387404081b901a6034406580c500ae19e433d82790056083411084271cae3b8c01a844d1bb202e42a9855d0de23b644088d868e034c1445881cf0372015c34286790cee19fc229870106ea360c639808101721bd440087872706391c7128e631cce398435292b09c8f4a0c33f8685039e0dd406880c50cf219dc33d820d041e2e6c13c8e470d4a389c73e92b186b21264636528388a606e4925c0570102492a639c67f0d0a22c40e7837508a600140dc80d1018a19dc33d8e051c1a380c7048e070d4a0d6413c8917041a31ca6c1c67f0d0a22c40e7870106ea114c00281b901064e047028e0d1c06382410a835918e51c062299305000a06e406980c500ae19e438081771c0a360c9368e0725ce02e42d691d7084e1bd49588e1106f60e2c4008e0f0f0e09226c1c0050372034c06880cb018a015c33d8279269600ac1068d8300fe00c405c8dd90de2154c2ae88111c22361e36e935c8e03114c98288b1039e06e402b808101721bd440087350e024a0c712470188a64c140dc8057010202e437a88010f0e4e049c186f70fde1efc37888110dba1b9c06880c50cf64e1c3528d87093239f413a934b04f61c046c9538781020344062867b1cee09d49a5827b0e02363a6c3d3051162073c0dc84d51cfe001406886850d0619e433b934b267206cc55781e1030236a46c353858cf219dc73b8e7d0d4a1264689538381a6034406280570cf219ec206842700560dec1c582791cf239749c292d6a703114c98281b900ae020405c86f70fde1dbc37988130f2219e430c86112702475c2c29382a70b1574124538388a606e402b808101721bcc40987910dee1fbc3b793810cee19ec75c86a5063e314c95f855d1cd54e060408453037219e433686770cf64de46a08eb5093216b46248d17082e0c846f6c69f1bd94de63529361863e0d5291ec6790cf648f4716535f8b5a3122982c8b1039e499291ece33063e16b424c8c4891634dfc98280050372034406280570cf637546ef8dfb01024de49af88b11bc209e401592991c020af491e8dd901c6036c9b08de2a47b034c06585530aba0f8c6f74dd9a47a0932458d30501a6034433b88b1260a377c15a937f1bf64d7c0028dd50cf219dc6ec8df1093216b468b86a51bd137b61c18385232137669bc80051baa02040dc80d3018a015c33c91d7084e37bc014801906f60e2c2ae8ded006e0fa41e787850f0e204c40086cb0dea003c05c80f901c2036c6cf8dd91b02067c093537f8c3a18449bdc1d706254de606880c50cf6083410a82791bc14d9e33c844d08a24d9a9b8c0d10bbd31ce15e805701c602e437a88010e6a09342e2855318e54d960e88e2ca6bb0f741f280708fff20643ff86068ddf1bbc39c533584f6098a990ce1d03a2380a612c4d118494c5e02681249b53015c6d453058262) (ReplayFast.packedGroup 6 0x2e2037c153000a1c0499d926d0372034c06880570cf201bc0e88c75057207646f180b90de61bdc40987ef0e761dbc94c80b723ae0d4418f83db172e3b8a1edc31f0cda19dc33d85ad0932126c62a82691a8a1a846c143839bf612646f843519e02126467440b7a676076418f8edb172e3b62037c1530e0206e406980d10cf20d440eb806f05720e0c1ed80af23ae1b3c978831f0dc234fc05b46e19c0211346f840af83ae054c0028701267649b40dc8e311bde02bc0a3872687b74cec73d86cf1b3d0ae61ed82b705723acc3678ec087b74cec73b8e7b0d9e37fa1c1c06f06a2075c0a980050e024cec93681b901a6034402b867901721bcc409870f0e7602bc8eb86cf02aa0e0c0ac800901f609a49378e0087070d4403781550de2204439284c5037219e433b831f1c4638b20aac6f510021bfc380933b1c5e389a057cdef1cf63acc07d933680df0d440eb80af253201bc05bc3831c7d01be380933b02a6367c05b815502ae05f4124800524da034c065805702fe060477c844d257e37c46df8d931d9e051c9538da31c9e09ec01a821104c61cf440086cd0dc2003c037837b07ca0f6a6cfd2d7089a3a0a057c35103ae1c0499d8dd5015e36066ff9328815f0d440eb8dd502ae05f40a98249000a1c0499d926d037202fc06280570cf202e437986f510262004387873b0f221bfc7068d9123ae360471f93651c6610442d6841304ce10a4048827b015e36126c0c15702fa075c12480050e024cec93681b900ae05fc0c0928b1b3e36049538ddc9b2305f4718817f030236f46c892a71b464c147264e0d800a1c0499d926d0372015c05c86f510021bfc7068e269bab05f40a98249000a1c0499d926d0372034c06886cf1c6237bc73d8eb303020adc6c892a724ce39321a8c70102a6378c99d81d9000a49b40dc80570cf231d418f82b70172375437988130e1e1cec94c81590012098c134827b06a23b6478091d726e50d460028701267649b40dc805701721bdc3f7876f02a6092405f80d1093233a4352923506a1378e06980d10cf24b849b48ed926ee1a7a6eac17d0e024cec0a981d918ea0adc18f800524da06e402b867901721bcc37b88130fde1cec3b792991baa3b647808e3b23ae05fc0c08ee31b9a36642d68da304f6099a6eacc75056e0c7c33c849919d21a941a88dd51c62475c91e4dd58cee19ec0ef89e299d319e49194c758cf23acc75d91d709323ad20ecd2d709323a020a9c0050e024cec93681b900ae4a646ea81531c3e381c70782b90171054e93c92990e024cec33c867b19d2054c0ec8c491cee3b0463a82658b5a3ad20eccce902a6378c93c81b904ca07649b28d3f1bd1076667481d884cb33a40aa826499d3378c93c92990e024cec33c81db04be39dc7608c751bd211fc75a85ad093233a20a9c15324f2375494c80050e024cec93681b900ae4a3405c93299cee0ae4760528da4f206e433c86770de2204439281d9098a4d94711d287028e388a0eccde3000a07626f1d2791baa4a640028701267649b40dc805702624a1c73b8ec1057202e437988130f2231d49468eb498eb0014380933b24da37540dc805724f24a647608e77057202e406980d10196031433c84271bc60e2c7584153a4f24a640028701267649b433c815702a609940ed81cf04be37a473b8ec108fe0ae467485ad18e909960be92791baa4a6412480050e024cec93681b900ae39dc7608e2d057205fc0c080b91b72363c37992a71b46204c725827b0d961cec13252798e024a64002933b24da37540dc80571bfe02e493c8e0f9baa4a64380800501a6034406580c50cf23abc2138de30716383a93cc701267639fc93c80050e024cec9368dd50372015c94c8dff01721bcc409873b0e1e092405f80d1063e0564004826304f60b82944ce2702fe36ba93cd289000a1c0499d926d1baa06e402b92991bfe02e437988130e761c3c990831f02be0024131827b24f14c863809319a67639fa944c7012676001493692991bfe37540dc80570172055c12486f70fde1dbc9445307828a04e26eecde11b0237746d1930584224cd297ec057028e04e2944c701267637fc0dc80bf01a24a22973c3e900e14a269b6834ea4ff02fc06882e0a4f30014380933b24da37540dc8057253237fc05c86f70fde1dbc12480bf01a20b741ab834ea46b0d5c16e4ebf9bf637346cc80fb03060562757c70126760014750c17725ce387a74ec5ad082d38be00287012676381c0dc805703ae38369458de09c0719e433b86a509322aba6ffc2b726dd378e37a88010f0e0dec015805707d237fc1e74dd5a532114477c4d3f828e49fa12fd3651d7509261248e890492034c068867704be4a3c994425f8e024cec1248e75056e0014704831f1a7e49b40dc80d301a2015c33c866d0cee19ec05c86f310261cec12f8e8b23ae3a343678e9f0b5a315462482690d42126c6c1c21d04364642367c67726e9104615b831f001600340af841104d1097e0028701267649b41248e75056e06e402b80b90dea20043c380d3018a19e43678e9d07d6097c1e7837b07024d4a12fc0d301a219dc2a9855504bd1b3e37b87ef0ede1bd440086ff000a09247048701267639d418f81b900ae4dac74f86cf1c52360c74c81d72516378a6c1d33b1cea0adc9bc4b978d4a0d52367c6770cf6073c0e88de31d32))) (q (q (ReplayFast.packedGroup 6 0x14142ae8d3b080a30ba6c8c0630586035a1c2c09908ae0e126c1c2690e4f3b8477c85ad0e4d34fe6cb83cd1cfd0e1611580db01c6026452e8ee11d2a365c1e68e7f063e16b41c2421b8e1e1cec3c8821a8e4f0f0c30c86110cf61c9c7354d3b87d23b22115c679013219dc002925b045534e60468679084e0e2c00f84230d020b0c06b80eb041508ae04c80050cf219dc115844709e11b3e16586ce88270d6461442698cee4d1a133c6771b05054e02b8152845708ac15b8081038a015c05c86f310261c3c39d87911a7e086c770421d81860354170421b863e0adc0e280810cda19dc33d849b082216b4209826911fe099c62a84290012084410e821b04f61a840ac817d0122464469c8d3b009202c26c3c45f1b070b2c2ef4c758cf219dc2788a5d88be3be2115c099045619e433b800524b508ae04c800518ea297498c822a9a83001494a422b9a7e026473f8d41013207140408d83000a19e433b822b1cc9360e15f80570172001433c86771b0e022c33d8279041a1bd44008735057e015c1254d41857e02040e2805701721bd440087350786350473392b504a1350604080570172001433c8677070235046c18d8781aa13c26c1c08b0de6204c365808100ae19ec13c8017004e08341108e41006a003c07c812b1b5935060458057000a19e433b867b0aba13c406a8279041a376269fc09918ea3be252ed2a10da91ba637a88010e6a3a0c0458a5d1ce222c402b86e9041e092a674c2b10576398263ac6790cee00145cb4c538cf219dc5cbc45f09e11cf67368f010c32184433d8ed90e4f1614392c55d18a10f36160934a8133026477643218b56464204cc32101323ae418f8ef90d4a19dc33d8b0685730e2c07584448133026415c933b1ced0ae619080991d820ae40469369038e020433c873d0e4a035415582c1084e31d47318e890716157407183cd1d611c9639e832101323b0415c8b97116219e4046867b04f200ac212842904ea09ec30891d70c3216149b481c70102015c05c86f110221b9c3938d97086a029c39285c70b961e2c0ab8ab68e7b39dc04cd3190572023433c809901aa109c01582ab0cf639fc16082770e7a038c74a473d8642184433c82b923ae18642c2808d084e0e2c2119369038e020402b80b90de2204436e8c530d4a1c9634186770d0219ec22280a70e7a19dc3924c5380ae3b6c766803725cd02665cb931901312e5e07180db1cfe3a549a58d9681330c8445886110cf20ae48eb86190b0a02349b481c7010219dc33d8ef90d4a39fc13a82790056109404c873d82ae31542e28c528e4f00c404b4099885209ec02b80b90de2204437386110c32161433b80991b2e029c392cabb0b8a2ae2380d27301711bee06182e28dc33b9430c86110cee19ec2c292b518a50af602b867b0116297413c8e67003a00ac1068221057a393c05c80350de2376440885531b0e4ad22e9c0572481135e071844909ad0c861908eec8b93154c2ed447b81c6036c6c6432186420b1415580d5018e126433c86771dc2475c213838b25ee071c0408e951daa3b14071844f079b0fa41e64415a5ee37621a8c27f1d950c8633b824905731264770426581ea0502124c4590bbd076633d808b059209e4015867908b2109a0a9c5531bb101be33b800b8592177a002c0051c36034c06886790cf6002c0e8806f257e054c970932103b23aec7718f01063e4d7a0ecd32102a601bc95f86790cee19ec0ec8c49189a092435282648493034406992e11df10766392932082a701bc95f8ee1001612640e88eec80df4a6400581d1039e1c0499d8e7f1bee3ae418f8ef91dda19dc33d85c880174994380800501a6034433c8153001638448eb86cf1d5d002e0a980050e024cec93681b901a6034402b806f0016073c0e882b91bc602e437986f710261fbc387873b0f221efc0aa86cf0cf205548eb866d0cee076405786fb01f6057c18f83211a823aec75a85ad1d3a37b468b40af9c0202bc76041d98cf219b433b8d3d1cee4b5c6f08e811d061a9423d8d1682ab37bc73d8eb3015f03ec18f815e801701bc0a980050e024cec93681b901a6034402b86790cee19ec00581d705724a640ec80af23ae0554124870f10261bcc05c86e125e20c7c6268c491a7e174c71f424982b6057407d831f1bd1055606880d30e02054c15c8005267649b40dc80571b3e055405c41d9a532002c0eb806f02a60014380933b24da06e402b86790cee19ec0ec824906a2475c37092f101f60c7c6268c4902be174c3888e571c7d0d4695f86d48493076494c80d101a61c040a9800b0572075c0378249000a4cec93681b9017e015c33c80b90de6204c387873b0f220d4420a91d70df603ec0af8725863e3ae237dcde91be2104474e44159d660c7c6c841d9a5320344069870102a6002c15c81d72676367c706400b8e02002c06880d302a60ae2005d2990e0209240a98de300de001499d926d0372015c05c86f70fde1efc37988130f221cec387926d037219e40ec815d02b6002c73f831f1d663b048eb8e9d1d6907660dc80bf018a19e40be81d906a21bec7598e2d23ae05fc0c08eb51b72363c2d68047082a10a405546fb8cf219dc33d831f1b22313462491d707b71a949b943519c7e3b0491c831f04f6057c004826283b319e433b8e771c4e3a0474186a509aa078450c40b78df6) (ReplayFast.packedGroup 6 0x258633d80d5019219e400282b91c6205ec0138279020603d4123809908be072c6a3844700ae33a4639808301721bc440886dd1a8e39ac6fb8dc70847051495b42b99d72343c00286830cf21a044b08d4326760b0c6a08a5d011a108c21382b91b21350e308861d1c5e38c26a0c6850d0619e433d8d4294bb026475049619a1e02640bb867914ba072c707933b1bfe39044b08e7f0b5a3502720d33b1c62091c33c867b019200140bd80f514ba111c6a38eed1bee39fc23f8083258938c604c8e1a9c1f026452e81cb01aa032468780050cf219ec4588e311c36091c0bd802701ea040c13c92bd1a8e383a52ec0d5019202640bb80050cf219ec52e84571c363b840bd85ad004e09e473f4e318c22343c30c83c30b0a026433b8ef91c3639ac776855d048e1a946fb847f19ed38be12383129c47051493e4e0f888e02640bb805718e6020c05c86f510021bfc70785ad1be24b3c6df4e0f80ae38049678dd298e7111c06a80c900ae019c6398085017249d49684e0d848e4bea6eec1c91c0237c46ecc5ad1bc13756741855d1cb9343e6878eb89a87022492a817b0036040c6a180d69a1f19dc1628d471a1e177a6a3c099000a038406d8e371b2e498c70d4d0f8132117c0e5845d088e032468782b70106001402b86790cf602e437a88010dfe351c70d8da3048e05ec6fb80f50206360623f93071b8d351e04c800500ae19e433d8e11048e05ec6f780f502064b3c6de4d0fa632343a6a1c0eb01e206da69fc7830db9113e044844e9a1f09a469f82c50132032422c845f08ba343c6a18c7303960aec6a34d3f81b634fa6a3c085088e0b1404c805701721bd440087871c36368c706824707a637da6a1c099000a19e433d8e11089e39ea687c099000a19e433d8e05089e3972639c099000a19e433d8e171cfa113e949817a839707240e58dfb048e387207ece631d8219e430c86110b0a3acc2ae8d0e813303f406d80e3013219e433d8e951d72113c69f4c3f86b2309a07ec0fd088e001433c8677187e31cc2788eba987f30fc18f867b013219e457e4c3f987e03f433c8ef908a211346a0d2d91da934e69478e9e987f03f473f88f7888e01ba07eceb911ee03f404c831f0cee19ec33c8c4d1892171c77c48f7a632350207ecc3f0102015c69c80fd1a824cec72380b90de6204c39d870f26323ae404c80810cf219ec18f88f702be057400480f902fa098c13d827f04fa371c6cb8e5304ce013406180a89a8339ac61f808100ae350445880990cf219dc77c92ab0e0135066a080990cf219ec2278eb89a8319ec7358e7f1d720aec04582c904f20714106924a9a7303f474a4c2f82a617622adc6a50aba344a227c31f15f903f600280fd26760b0c2ad8447089e4b849b48c2f1d82113469c4c2fa6d202640028c2f1a81113e2238449089e34e633c86771dda3b8469c84ec8ab7156c61fc1c51d71156e2ad80fd05864cec04c838525c23ae46a38e7f0f2330fc77c4385870a1e4473f89611d72350461fc6790cee19ec18f86a51899258677c879188ba3b522adc55b1d7230fc07e82c30ab64b846a1455b81fa4cec04080570ab6368c6c080b90de6204c3c880fd0132020498c8eed08ae29744b08ee09b47117c776455b81fa4cec04c80570ab63ae46a1c0990cf219dc33d8d43063e31343528ef89a874c6407e455b810219e433686770cf611647708eb91a86156c73f4d47a676026400286790cee13c46a0c6790cf63b647408f0123ae0c7c9af8ee2987f001433c867709e23bb24b0c3811d391ba633c86770cf6313462184cd187d1a7e02781268ab70c7c15b8c49189a02e42d786a30de6204c3878e0f02bd0f6e0e281c71d7503f607e8eb8857b3b0473186790c32184433b83c31bb103f604c80050cf219dc07e844709e219e415e93691e021144226869f1bb90af6223826881fb03f46a080990cf21864308867708b6117c52e83851bb239aa07ece6b038a020402b8da304d222c405c80990cf219dc33d80fd23ae3be415e831f18920f6c62642bd8cf2475c1e181c501023bb42ad92d705820af22adc0650132001433c86770d4a25842ad80d7058239fa2adc1510d0a1a0c07580f11a7e38dc0d980ff8302380a07ec0990cf2186430886770b0a37746ea86f310261c3c0e28099010219e433686770cf63c046a386e9063e31340af8c470d4603fc07e855b2321368e0e280990102015c33c86770cf6032406a8da3116202e437888110dce1b743968eed1df21a94626831f1cfe34fc99c827904ea00c47298017004e083413d8da9046e024c08d817d024a371a707c0ff01fa46426d1c0d5038a0264040800500ae1874308845908ba3b847768e6b1daa0aec05c86f30dea204c400870f0f0e38341e98df71b46469c1864e0d8cee17226f6c08b0582035a6f1c08d0845377633c86190c2219dc76c8edb0b0a1a949548d129bb316146eac55d1a26171c687422b8456363a6d1c0cf0282071406a80c9010219ec01380f5020209e40af815b063e4a226cfc0eb1b21360e33c8d3b811a109a3c5c6770cf61e2a04cc0991d711e2e3c585cb18a908ae1e68e7681330264002822b185f1314956438588b63b52115c0990456038406d8d97010e038c74a8d3f063e036400280670cf2186430886770cf60f0c1c284ed1b2209a46c18ef90b0a108c71b8e6b086a)) (q (ReplayFast.packedGroup 6 0x9ec67481c50102001447b806f08be035c07384971ac101be67481c501023a5424b80e701ae117494d8e6b0102071467482b90dea200439a867700dd125e0028d5b1aae4aec02d83590e95057633b815d08c3034c9b8415d82ba3b82211c6790cf6309c33b8c2b184a3b8a1e9c6f701710f3633f868501fa0dd41c2826906a31a1434186810cf60a940d983cd063e0f4c21184991c760d446cc44238cf219ec6138b9306b209fc6c243d38cf219ec7148d8d1d32060424c8a6a879b19e473a8d8b1c4e3a040c08359093229c21c2c0050cf219ec6ae8d611aae13ac18f8c3e82bb05747354383807e46ba0aec0fd04a60574629825f84be09a601f805f24a1097e34286790d0219ec1528e7f063e097c74a8eed04fe12645c9425f8d0a1a0415286790cf636346cc84991726390c10ac043235d057607e825319d219e433b825f172e039c02d81c5010239fc18f821505721bcc409870f0e76098c13d878d04d205f40ae815901f60e0a15cce951c6e3bb4072935a84d3039c02f86850d061e340d881010281097e33f868501fa0dd434186790cee1a0422081b3172e1a1434082a50d0619e433f867b0a2639fc18f8eed093229ac6198c43184e2e4c04881e51b0903f607e8e1a8397073c18941b980b64d6207fc0ff1a9103f615c81b901fa072c129422b89321e420e5c0d3017e032c30c861100e601e400c83f90afa0f8a0dcd299057103f604082b90372034c94d82690daa22c40e58eb51cc63b047598b9b070215741c28de901f603f42d68e7704564ce4725803b001e1b2c40986f30f0a02e41e980dd04bd03f63088e6301a609a47608eb30aba00146b386190b0a1a14341867b01fa314424c81571d762adc0e88de703610e1673180d304d23b04759855d0c2218642c286850d0619e409881cf250e38b424c80fd0b5a39dc11583cd030206cc55441cb8c220ae430e81cb0626034c1348ee5256a184430c85850d0a1a0c33c8677039e075c77186a50dc2344c18f81571cfa2ae41e681b28397184430e83130572034c13480d1018a19ec0eb842308c20e140e58e808573094c15c808b0cf60b041c2c27901de0e12211c6110c32161400286790cee356c6be8d6909d6156c6bb4385803a0c8600b8072863b135c100431b863a126c35083208573187430882b906250af6351831b08450ae673f82b91d420e1415e8eb91d423be4770831f078619e433d85ad18921264956447b88f646da15ec6110c32161421380ef00c219ec24b8eb51cc63acc76082bd0aba16b46288157156e135e3988072892f19e433b831f092e3b9437086a509ad125e33c867709e2118618f86770cf63be42d68c550d4a1cf21c2c2b91cfe0e142628eb9063e1c9c956438588c20f0c7708eed09320e12213c0050cf21864308867b1ab6359c6b58d7d063e16b462484eb254216143928d688573109c15c447b8e6248a2213c0f1058a187430891a506190ae670d82691cfe117c75c8ee11b460c7c33f86830a2612643744253800a35c20e5ce830c32184473d85851baa4e1203dc04500f505de06b80210281026601f925080df1724129406d88be099a002ceb90572026400286790cee01b46a1933b18e601bc33c91d71daa19e4046800500ae19ec0bb8e3102f611ec01480f50206109c2238457039604ec05c41cb80ae1bd440086ff1bee36047764177848e38c2037d25b039501b604c817700de350c99d8a5d048e37740378d432676297433c867b011200140bd810301ea0ae423d82471bfe015c33b806d1be236fc73e81450106125c05c844726d2135e2788ee2892f015c938406d80de350c99d8a5d0cf219ec044800502f6040c07a82b908f6091c6ff80570cee021403680b9088e112c226923e80db02640bb933b092e015c03386f510021bfc03685ad25a101b637888110dba015c6e98033028a01b224bcdd91c0110567468e750b5a3a7a037c4d704ce135c2e984d7000a19e433b84f100dd054e5608abf068e2b5a037c2b909ae01bc0448247000a11ec33c867b02f6040c97082c919d2015c0a98e5d1b12377c6d68e6d01060514963923a82a70ae426b841500de0224123800508f619e433d817b0036040c97082c9005233a424b870307c6054c68747039bde25846de4153842a020c02b855302a64a5c22587391bf637343e081450e05125e6d789611bc101be6748099000a19e433b8e171c0a13c404c806f1c0e08540428e0901c619dc0e58e1d1c4a30ba211c4972321105626b826709ae105412385d3057211ec33c867b011200140bd810319d24b8416484231cce343e6f88dbf12c3051492745d38132001433c867709e2072a23dc00501c2038c948847a884711240428ce90cf219ec044800502f6040c07a824700ae02e437886f51022200436e86ff0e6a108c2e98ddf1b5a4b0c98344238cf219ec044800502f6040c1238daf1bc2108c72e441589ae026470b82670572026470480050cf219dc27880991c0a4b841648e07042a112404282b101c6015c33b81cb0829135e15c8099000a015c33c867b01920354223845f08ba351c0e58e31048e05ec01380f5020609e463984d71d9e37bc6de80851c45135e15c867b01aa032433c80051c6205ec013827918e6026422f81cb019e258412d85530ace135a639d37d1c8e39d226bcef31cfe3b8474a808309ad) (q (ReplayFast.packedGroup 6 0xa84020803f0e62011413e8db91b1e097c75841cb800a359c076933b00c61a1434081ca815f01b403780630c3a184412980af043611ec187421b81da1a0c33f807900e61cc41028201062e121c0aac1d10a1902be036825301da0c7418f806f267608ac63981c524da018c342867f0d0219ec1ab8371042a01cc1508041007e1cc40aa830325d61dc43b7876b0f821fbc40987150f261cfc0578e8d1b7e364c7218183147902be0e2841104ce086c74e80ae8437086c74f8e5b0422098a0aac25300de018c03680ed0cfe08ac342837100e600fc020801700f20f9499d8357063a0c7c63981c524da0b2c132825b0642154c18192e525d61db43b8876f10021f043f787870e2a1cfc75f8ee1038a10442258499079e055218ec06d00de4cec1158063000a35740768e7d1cea1a143418681042a01cc1508041007e1cc40228daf1b16390c73c825f8886060c2158a40845701b4037933b00c61a1434080f10456072e12f81cb01e20b0c170422b81e20b0c11582e28637073c06b425f80c6010c914422b800a0d9c6b2406d9d7219fc342825f06ea01bc99d86770cf608ac7468e331cfa0d6418f8c2b1852108c03685c71dc90ae610f824284cf113477c422b80de097c33f868506ea0e1499d82671cfe0c7c15c822b24d219e433b80bf018613c2115ce7f04560c7c74c8e3b06b20c6a15cc6830cf21a0433d8041007e1cc40228d7f088629ac536840f14c9099e03782650596097c33f868506ea0e140e2933b18e649b433b82670186117c1a88e7f063a00fc15c86f30dea204c400870f0e761e1c20885db04ca0c74031855306a60f9403a435386a60f3c76a4385a67600146b0838500da104a1a9c4491da90c8633d888284bf01bc12f8252863b017476a426588ba1b3a12fc68502ba03bc161933b00c61a0417081cba4920a9a0aec04323b903fe045918e80df386c0378eb881fb0b242f0409980be010c03a406f9dc203f403780ff02ba02640e8825301da017c18e40998396094c02f8099042a03b402f808b0d0a1a0433d832083cf126c8c841cb99d23be40e58e6b04a6085402f844d06ae0714040809900b6365c2138e5283970b340e880050c32184433d8d61082a4cf402f80ed11fe035c3c5845b0b09057607f806f01fa00140ae8d6b1dca3b8c35283cd000a35ac10a835282bb079c07f806f01fa0014132815d0396097c6bb83cd81da017c045867b042a0f34039425f889a33a40e286790c3a184433b84990d4a257418981cf08f60204002825f01d20804104817d033e13cc6a684d501f21f0c0ad87730e2d097e33c867712b6125c96680c10172082437b84f30fde1efc26a415d84be0572132cce9038a0204002861d0c2235f47388f0100be016c24c82150626396c0e791b7041e05f412587390f821c54132815a83cf03fc03780fd19d20714040800506ae079c6b58e671d1a3b8c02f821500b64da472784270132364a1a9ce4f1d1a1a1433b86810cf639f4150831f0901079e07e835701fe01bc00286790cee072c0f384d71ab639b402f84990d4a256c04c835289af079c1ab805b06a60e0c00284eb1aee1a9433c867716c90d4e226825f011633a40e280810d0a1a0433d8497019a03041a9821506430aa41908276884f0a0c06f874a86a700146bb92cd0d4a02e437b87ef0ede0d4a0f3c25f06ae33a40e28081000a35f4780805f042a4da40f380991b35079e72d80df0506079a12fc08b000a19ec6b080ed042a097c1e6c017007e4c7413b425f800a46b46b041cb84be03fc30e86110395097e07f806f01fa0f3412f8426879b001412f8d5c82bb001412f8d6081ff3b840ae861d0c224dec07f41e79ce2016c3a540ff8cfe1a1407e837500de0f3407f8e611c5234e474f8e9900b6079a18dc6790cf6309c61484990b5a3c020aecee101fa057474a80ff1c6e33a473580e506b2071404086790cee31d422684f100b6022c33d80d504ea09ec3a540ff8cfe1a1407e837500de03fc13480050cf219dc6be8d5709d635dc1ac86a518d903fe33f868506ea1a0c33b81b3092e033406080ff06b20c6c26b805b122a1a9473640ff8d0a1a0c0d980ff1c7e38ec70192811afd0c6e33c866d0cee19ec1ac84d7089a079c6a2831b1b31135e33c8f011b3612640c08a7081ff00146be8d5701fe35da24bc08b0d0a1a0433d925f04e9079e67481c5010219e433b84990d4a31b450c81eb03ce135405c8e0b0f7d057633f868501fa0dd403782cd02ba0f34209805f092e021c07380d708b639fc18f84d6892f03f4037867f0d0a0dd40ae86830366125c1e686790cee13c418f845b09af1c9c76a4263863e020439d821b04c609fc6cd44978cf219b433b867b1d0634f47138d8b06b20c6e0c08a7114c629d418d8a728827001433d8d7d1aba355c2d6831f0825057667486790cee19ec20a8e611cea4cf469c8e9f11f6315462486a504363a64409873325424b54745406f80de057416492dc80df1a0434280fd02ba022c164867b04ea09e411082a900de03a400e801719d2071404088f701ae117494d849724a20b2400286771ab649ac2e48700892f00149288d6080df057433d82c9011609d413d80fd19d20714040806f1cce3a34719805b06b2039447b874a80df03f40ae82c90cee4b6c340868501160b2433d827504f20884154820d003a) (ReplayFast.packedGroup 6 0x35c04381b292c31a5c34c843a92b712ec25b491587120fc48e548fb809602aa47bcde31a760e2c10548b1809a090a441c0db01c63eba412c38107d620861e78d3f00e100e601c805901ba208409b86fd0dcd20860c28092903f18c41214037806e038c1f68070903b13040db481b9f9615747de4819807e02aa40bc1d3021205ca409c5bf0885204625584d68a2b030c06085de8a1f1454345850e901303bc02291a89003040c0e6819102e51ff60b99253022212c23fcc04702551fbe01a80708ae700a40828107063a15b42b986248fd34d8c10047e386020c1c3f0c395072618923efc38f07710d961b683650d351e6e107879b1b511f661fb807486c30d8434d431b80c20c6a3ebc31f038a05623e8c1410052472a3e6c38f07791f2e22d831c8f87116c1f047c188b6472a3dfc02702551eee17483228f2b0ef42dd91b28dd71e5437547b18056090a39bc56506390a7639b824c85370a7414d869a8f5f4b0440a47a78712472a3cec38906391e6e36e926104950a8e02191ac853f0a8c34b829e8f3306940544795a5a6092a3c9c3af0b7646642a447918a8e0ef23c6c35725611e2e1c483bc8f0f19f439c835c871f0e3c1c68624838f071c39d47858d7246aa36dc6db0d4d1e0602091ac8eff1b543bec72b09e91dce157874c8ee3379c0a0474d81be00ec141874c8edf04040a0431184f61d22185c30b0c2e0c423a6c07f0e991db633792ae8d93017436441cb80b6072a3b5c083265d1da631791b8840f03c41034137837a04da3aec1bd25f91d26026823e80e3015c03845b98ce216e22dac6710b6916de33885b68b6719c42d945b18ce216c2252c6730949128633984a0893b19cc24e453b8c5214ea0acc08102b1092e02d824a812f01fc04b415b8102056a0afc08102bd0f3e02e83ce812701fc04943d180ba0f42127c05b049d093602d824c84a3016c128413d80b204f209cc0590271025603f809485f718b417d42fd8c5a0bf223cc62b08f111de315847688eb18ac23a42f98c5a0be220bc085082d1a9e33786a6864719d419144a38ce6128a24fc673093d0ca633a8328864f19d419343258cea0c9232ac6270ca911ce31584728d5319bc354453d8c5214f229bc6290a6d14e631485388e8f20243d7470790121c1a39fc8090fad1b4640c86d08e7b20643cc471b90321c6a365c8010d951cee40892828d6f204435b47398efe1df239ac77f0ed11cc63bf875c8e5f1dfc3a447238efe1c8a385c77f0e151cae3e687ca8e4f1f343dd47258f9a1ec2390c7cd0f4d1c3e3e6879c8e1b1f3439047038ff21fa2380c7f90f351bfe3fc87d88c0f20943034387904a0e1a37bc8250fc51bd641287de8de71dcc3e145258f821492378c7c10fc11ba63f7872a8d8f204c36346e190261cba33ec8210cf91b5640f867c8da3205c33e46cf903a19f2366c81b0cf9181e3fe86068a4b1f4429243878f020e1a007c6d1001d1b2e366800e8d8f1b2c00746b78d8e003a35ac62d25e51ace339932c8d6319bc97a46af811647ca351c08b23d91a8631791e48cdb14148ef441f811a107a058c087016102b604380ac8a9718c42a54421811a1082212c08d0849096e031825a84f3022c13c4271811609c2139c08b04e509d604582748cd3022c8c64277811609da333c6770d6d199633b86b48bc319dc35843318cf60cc22e9c6770d5d172633b86b28b5f18bc33244b38cf212ca25ac679096912de33c84b6896319e425843dd80ca0f7203cc05f00f102ae04380aa8153021c054414180c205022a4c6310a91154631885508a9b18c42a6454f8c62153a03ac05f00e9156e317866689d718bc33443378cf60cda199c67b06650cbe33d832e89af02248bc4175811205d20b9c08902e505e6044817887bf01941ef43e180ca0f82115c08b0455126e1c891be890300146be447b800a35d2226c0051ad5109e0028d68884700146b04415800a3572209c0051ab510460028d5087c700146a643cd800a354a1c2c0051af50dde35d869a86df16ec34d43558ff21d1a0d7c0e3256d06b60d786990359039615880e506b20b5a1a9c5bf08750d460cf8047025d0c860e8850504050c7603283e2857b1414133c1d109dd098e8e684ee848f1f043b841cb8576071418f924106aa1cd4400876c82f70ddc346836e8173072492740af8ee61e52039c8110e1901be03f80df050600ec049406d80da022433c867b00de07340bd801b002a48a4129406f80da0014039806f1acd01ce036800500e601bc6b5407384c6072c99d8c730cfe1a141ba806d00e601be133806e80e7021412380051ac24aec6a88d5700b207241ac80731a9a03dc0a180af03aa35dc225927c815f00141238d5100b2021433c867724aa05f40f6872b0fde1bdc05c8447089613c46bb4073800a35746b08d370d0a19e433686770d0219ec97481031a920a94913827f172a2e640ea8b9d171e16bc15e8d7680df02bc02f86850d0601cc92880bf00dd099e0818de7244d04de07b8143026d098e03682470c3a1844131830f06ce4c2a132c2a701d60b8a131c1cb00c601b412980ef015e01ca12fc029077d08ae33d931a843700146b241cb9c1a01b2057c04101121a1434186790cf6488a037c1b724a901b670d80af00de01b40e58e89000a359c076933b1cee3ad403186850d061a0410a80731c96))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc0538444a4bf13ec244525b8196006c0ba8de124492086402800da4320be2001c00d00062082350c6410d4149562329214a4a3007c00885430779493e2de91d09d77191418a8ebaa49716f434d5249823e11e2817c75905f13f9e02f8f589e3f050c78f4fd59fce051c0a48fd49fcf3f9c0a2902ea48f3c840a18f14a48b006c008812aa4830c54104523f819602f41048341040548f63be9208a477172c353477d8efa20aa91cc35b105b1ce44164d978686365a91ac14702923f5a444d1ed077913ee8e78835113222744498315111207ac27d87c70f4246fc43e5233819a02f4171485f86720dd2418c85f106148a625e869aa447047c8df91f39cca4c02429c06300c20bbc189484790a6211c1e5884ea3db019403191e58a4e16028efc011003a090a8e7c06300c20c2a8dfc11f242d394e3498e52a373100403c46c98d9209328dbc27904e646ae177919786760cc28c7c1d302811d0601f918e8e2b011492246ed88ba0f72156c0d3018608220acc6490bc10026255922480030c7c13f86ed02b2000400482ac8ddb1c5438987410dda1dac00180929bc30cf48cb42ad855a37828d4c1c301f604f28d2c0e9032602a28ccc3990c49066602783be825f06640975191839204f28c7c0e700e94636026854ea2f30d0c0d9881d02064892547c45907321082501cc731dd9272e36787030b61234638187b890d30ce46cc484b909621a44c7811f151d21a608d81231405212e4e58a59023a2fc2418c8311096048c41e485f91a2217c08f886891a3047408d88d082ef01840bb4fdd8f66062a7ccc67b06721a6a7c4c6470ba53de631b864e9ebf1b0c8e74f01808201da77cc51d0a6d3bce2fb85f91cd53bb626085129dcb192472e4ee38d2e1a2497c4edb89923b6c30085f70b623b8692386a69db713246d18ece9db30e946b444718c0211c429d4eb38a4e3aca218c6cf0e0210c26b5d1f70e7e35ac17d4ed58b8e35ee28e8d7b0b613b3e264849c9d9b171428f85b09d970d0c2df80a705493b261d583b30059097e00a825e9d8b012c0584ec1859e179a73cc62d1cf11fd639f87f49d7f190c75dc6c10ab53ae63cf87ab09091e560468087004a004c3ca843c9d6b047490b4eb38b361522758c2831f313abe0468089097a12d2750cf6d0856416a74fcddd09ed3a768be86a89d331c842394e95810e00840098089025606d2746c4c308813a2e27486649d133f9c7ee81811ebd3a0e90c93009d030bec73fc731101e481a73dc08701160a9414f85bd1c811d6637f87589ceb0d0404380891ce935f66be867c9cf31d5c35a4e778a3a14e273ac4c103fa06ca738c40f093939b623384749cd711d4733c2fb1ccb1cc43d44e63810e00840098089025606b2730c013004608fa72ec6bd0b91396e36786d70bc9395e19f80870026022c01191d11ca7207c1534e4f8e061d923fbc7f70d9d393636786ff0a6d392e38185b29c8f0a94721c0c701760b8a412c4491049390600980230485149662985b2864719d4191400f8a4a003a71fc2e9238138ee264849e8db31b6423a4e37830a05fc7bc4e33818e02ec1704e318dae1b3a69ecd3d0d9938be6b884729c5b189c32788050faa1b442fd85389c53060c7c44e27858e089c12d4e25809602b2711cb4316620e8c58f4e1d8bea1804241432384c2205496083229c3708b411786249c1f1a34343867f05ea189411783349c1b087c12d46b780b6083c35b42dd81e20d9c16e4e0b808e03ac14780ac9c1303c4701c1d101ad380622e83e09bff0b04170428d85820a3411082709047208c4014dfb8a3a46226fbc467093d37c628e853a9bdf01443e64de98bce379e36b880a8d571aac24f4de184fe024c98693269bbf070c07d81589bbb1cac36a4dd9821e48926eac0510059374e07680749b9b14b46e3c64b0c4936fe2a785bb0b7a02c26dec4510aaa0f3a6dcc0d50186096c00b80749b5f16cc6d6c25d065d368e393882b0f721c0c2e385b11b3717d435342e581d602b216fc2e501820b7a3bcd1f70ef13666177832e9b2f130c05381b69b1f2bbc2c78ae89b1b146c29c482988ca20a26c4c72b105520a635884750f4620a26c2c6c10d3504be0818172825304bc00a81289b0319142d74d7f8e0635726bec723031935ee29b873f0fcd0f0631686ce876f0edc00c83c09aef1b3c36b85ea9aeb1fb439782849ae31c8436a4d6b8c0614da6b4c7a10faa14dc3008472894b13442524327868e0c9a6b3c16b0369359636787030b6d358630f854b0a9201441c683b88ec71d8c8fb93009a8b351423a4d5d8b8e16d26adc1fd06e5353625e8d4c9aaf1c3436a4d538dee1e5a6a8c7c709e935360b584b29a9314ac0164d47899212826a2c7211a8720349034d418102021453a84670f6e34f63d184749a7318d49034d3783d613f2687c52b0a5200b2674c473073a111263ac33b0d3531ce0fd81f501ad0a1e169828698db048c0c64c538e061b3a628d2c10e31310e33e85f3240d30fe40a82e925820ca2619c7010f7130be1748328985708841394c29810a01fc2164c25810a020c55b4b9d900e1f9a5cdd2ff240d2e5e040807f03ca062a5cac6b315732ae43db4b8f83b60dca55cc807240d2ade28e85b694eb119c2514a738e021c7a532d29f000e0932531c08701d2035a52ec015047d28f626191f10682) (ReplayFast.packedGroup 6 0x379c32a46c988b20b242ee400380061b223b9c6bb0b911cee1d38df08ddf3dec714907a8dd718fc31c863d1a6510ce2c884328d6f1adc65085c519451ade2e585c7193d1a8e32585270af517662ec8f528bb703bc17145d9a3d245722d0cb27086716545b84429874e0e9458e400982220022208c20f0576092a1e4c0e710310f1e312838f06d314bc01641f18c6a48c435341ef844e1a8a0d7ca21146608d451141738bb203542ed40dd809602a204bc2031ebe080204ac07900ee030c00c91ca80ab01841e4906700c2017c1e491cf01ba025c0b980551e420f9400f80110b420f941f481af012a07bc030805f0822211c81b84391bba1a6a0d7c0cb017a01842618203206d02561f283e903de0fac030805f0822032c05e8063108e410c81b90691eda40d493382030cc64a2c820835702fa1dcc825405580c2017c1e48411239e03740f883e500c60f1c01983e907d605240f786b7085201540d7904320d23db4331928b012a20c482541af87ca07bc030805f08221a5434584bb24b610a41f2806300c2211c82190691eda40b4219879100fe025407c906514ca410202ac6b707ca01543c6884680ab0f941f481ef02920384030805f0822018c02a8847208610e421a836920ca412c0428449055e06bc36e873b037e415235bc3e5003e00442d0c3b9108d132e26181b6878f017c1e480611e4105ce8e7809700c2017c1e480dd03e23c8491f86990d261a5c030805f0822045401983eb108e41a481a9041206e48d40708da90dba1b7c959817306d2412a0b9d26100c2018c821820f055e09341e384cb1eda05cc816808101f21ada265c185105d07be0308f0d1bd5025e1e4928907ca03741e4884720023c34030805f0822473c0f88115019a018c00f8011003a00cc1f590692086198c04b9037246a03841de87910a6641041078da90dbe1b8411c827b2516412c13e8273208d025e331806100c6410c8008f0d003e004481a850b2082083c265904b01c60abc0f785430776168421484390aa63db412686ef012d07be071806100c6410c02f8411019602f434d8363040207bc0be86eb1ed9211e030928907d2416a1e4c0dd1fd6211c79c83e911120f2485785051fae45421e4c8891fd6473c06e8f3907d20fac42391530cc60f9492f806321de07c40a2800500aa0f247eb911322a249a427f836091133fac06e8f3903e205141f288889faf07c479c81451fae037279cc8471fd6473c06e8f39250502ae0c980aa9e73017c79c48899112124279cc663251924ce326848e908f3fac8e79287108d237e2338472908f0f947f591cf01ba07c44238145003e00441de88df23da197424748df80c6017c94988df0ab23ce246fc933023e237a949c05f1ead22267eb84fa908f3fac8e780dd07ca007c00892930cba2224423529387ca123c7f5528f8d4e45fc90347338e66092a6eec36b24cd0d861b0831694cb1b9c1c086b68ebb377427e46fd847e153a1e4c1bd01c203dc0d782af0dba4b2c37e92610eba0f2c1e48a64a4bf3c34761523388de18927f5cfeb03e2051441a51418dba49841284f7b830a05fc7bd50f18e5613f282fc6150c460c4a7f5c05f1ea51e3600f8011086e0ee206ec065225607c4947878d01b91bae10782af0dd620be14180928f1b132c3c681450f1a019403190f1222a450415780b981c602e23c6c06500c2417a374c2d306bd1b8e8a583ed22c1132e1b3923283df032c05e92670402142428581a5834a1a6a06ec1f1251e037408a8feb1069037606e84cb251e07c40a483e500ca018c03090f120be44540d782af22ba20bc0f744cb81ba4a3c0f8806500c2417c07b878d246507be0de80f70292038402a86dd0dc61bf439d86e90eba07bc27984cb24bd4a4625d84409a8718e424187251a8505ce06580bd003600440cd8173015120c699981ae81bb07c40be8830812b061406e8094a51f017c0328f4ea51b49cc7ab528980c2017c79040978506025a928c5270a913f5e23f884e83e3006c008812b03e24a249288fd6a51749a41b44fd780c23f5a1b4d23306c30da41b0528980ca491480b52878cc64a0e1f2848ea5030cf40ba527d8e620bf293cc1e509f9486e327921b05f549d66c1806ca4a311fc44c51e987d645b229ec23505fa1d6429e501f841e092a15ac2b52545400600f8011097e0ee20b9c33b02e53fe632085ae9e1b007c0088631077939fe7a8842b1e1938760b58dbb85de0cc2429c64910a5157e70e855e83e349140f8432b9cfe4c0210cc5f905f507c60f88065202d07c610c83eb204247a444e83e504320fa46dd805f07c647a405e806300c2007c008901f1fae3fe480a901d0a0a13fc2818fed01c206f491a879124a20ef47fb869b0a6600d41078da90dbe1b8c37086e9047207bc0f8827b02fa0d5c05483451ec206041408fe30656400210cc05f1e29085e10c82170c0d47a627991e8a4e70f9c7a551e989f647a41f2805f09223d4a938c5270a9549be2d485a70a4e153a934c0cd017a16a42de82e0a3d349a42c3926f23d21952937c4fb116549b62a388b0a4d30f94032926924be4572934c3eb07ca13ec248916c8b07486417e457f8b06184c2bf5267819602f41044dbb803e004431883bd1b75477e1f491268f23007c0088790a06b151c8ef4feb80ca018481a81451fd5499631a86a6a4c7)) (q (ReplayFast.packedGroup 6 0x4ede33786731a2d4ed608a81db03614ece0a88dbaa76308d4410c8211c594dce3399372a75f1b443bb835ea75b161c2a653ab86620cbc0b1816703de4e3a1e3c647078d4d4e9a98868a753133491053a785060bf29d2c38b08494ce635c93389113054499a46658672199435e8888a47f18e49935189a47e17cc2ff8e80801b1d548c488050c0600329d1c1e103114e86316871d0e4647dc33e939f8bfe0bea672c4c919c92b3611a8acca73b192c2978624a73708d456a539983de0cba91fc627247d4e5e3138b9aa72b08d456546518c4e194291fd3270d9a17e491f48218bf220829c9c15106614e46317867b05de1914312528ba51609ca9c7c14106252e8e2348ba2a71b08d45a1538ba2ea33229c4c2ef066d4cf6167933ca70f11a46645385a2ea2fb274cce990fb54e0e11a8ac0a43f130c90f5381874e48029bfc62b0da1470e8e18ef8a6fb047c23a537b823e4a9a945c52b25154de61d38e2ea6ef0e942394de18cf637829bac2e71b594dce2338e2ea6e30e9c6b4536f89a233b29b6c11f25894dae0a88332a6d3009c1395367846a4c1a9b2c0e90151274e08e89d2a6c71824305857aa6c30b9c19a4ab784ba2ada733ce6708f14d7e26686a69ccb11947324d498aa2152c1da8d488eb31d6417e535d8e56133427a535b867a12ec0b584b30c460cc29acc0d1040138be3158e2ea69718ac9a586d4a6ab047c4c1535383de20c29a5c721237d4d1e73391bea67b076c1af53398c82174a99bc5d30b8616c239dc6350cde4c9a217c3a70c561b54366902d0e1e1cfc21782810e75377625e833d1bb946661cb9198a4fb49f433e5335867236ea999c12325894cc60f28786a58b3bcc962532f8c2e328a996c75b0e621c8433e85fd08ed4ca632485c8a64f18b45cd53219ae211e298ec67b05de373298dc4cd1d3d4c661c884550841100e20180450811222644485c8a61720bc15053078ce21474982d1c30a71272e338851d13954bfe0918d40a5ef02fc97b52fda40a485a63ac67b18e94bee1b391ad04354a9e9539206a5f319bc3ae4d6b823635aa97bc17501864bd60148d3a99cb133467252f3867e3612978c6b9208d247602a891ca5d7189c31688e0a5d30b0413c52e7804e00a413c80d51a754a8e06880d3254535463298d50a5cb00a400c812a99d333a432a52e1875e384296ec62f0d7e1a6a3dac11f0f694b6e31c8cf4a5b30e6469d4ce9898620143d08ce8a5af19243334e3f8cea18b471f52d58e421f6a968c45905924a8a714ce290bde17c42db88d1094538a640a8d6523fe38a2117c22f0442152a967c5c302b14a8e13c802b1a752ae631a8ab925453de62c58f78a59b0ebc75952cb861e4b1e0e9810902e94b1690392c3900a48643d09034a57f181423a4e659cca11d2410c8210ca94af62c785e6a577201c32a52b78b1e3faa95ac8050ca9086636886cd100a47dc10c864e8d931b2423a52518b324942957cd7108ed4ab63f985e4a47718ec91d52ab8246047c4cb52a98a3e3592953c58310094a8e2338ecea403119c53a920108e52606091811f130149a62329268a54347fc3e2529f8032090a94dc6090d354a660e683749a8b11946a25297803a033413c529585b60aa2332c6bd0cc936163178d84a527034410451e7a3ce1952411c823240d16e628f85d10b714a36266920d242d4a2e110854ea513048c90b5287874a478a941c0cd005949ce243850ca4d3048c6a25267875e153a6a2c6391a89498e0288444a4bf0ec4222525b876a08f42a74c538cde314a91fd1f705f548c6313862b17ed480e0e680d68653180c19451e9876a11128ebc23305f9469e2ac81f09acb19c46b2518f8cde1b4440287549197015446551798be61b42629cc531ab942be16082e2a0f72014327505b824611e4364ce6505f90b1e314902c844f089c16382788ccb19942e486470d9141562c285a2a08f19042e4502d8ce240b281ac4750c0a0bea61fc675187d40b628e8d649afb18ac0918d7ca00319bc7fcc63517353fae97f86549faf18e45cd4bcb8cea19c45e54f7b8cde19c46104f6d898245e2000c2b10001394e3478e529db70adc9b0457388ba15ca40cc6211031387e1f592729c2f171c76d4795897e1e52252c46909491dae15b876a9bd712f46f54e118986498a703c2c5234d3816084918e9b1b16246c6413780b204da651c339066107660408679010a385c8eb8e110106381c99d8e0503b2387c30c8611194505e633c867b02f200a492980d31a7601b279cc6bd02b100260ea80089e431ae47fc4f0d83aa2042766c6b9240519a616386689c5318042514deb82d612d26eec16b0966188c19a4c2f8102020c6174da988be0b2406b4ca38aba16144554ca188b6245264fc18d024624d258ec66f0ce6257a532c085128a45d44aa4289851221fa448c62d0cea1b3a444c617065d0a2614488ae908f07f47764289851219c431685b5810a01fc367870108590a263168689010a020c14485bb124e19c462985b51aba3b342e1884712510a26144862d0d1225ac3388c53010a020c2da8d5d1d9a170c4b788479156191c2f04289851221e42df88908513020c03f823505121d163a291f70e5e18b417c85ff0cf920c6177830c86f3076c1678378905f009c00a824290330cc419b833b0d5d1e6607487988f2318842c0478d8bd6) (q (ReplayFast.packedGroup 6 0x13a2a01c459233234ea468c8d10b61500623b92d51df14ffe0768078956f103c1d388df24021e940a88703156e0cd29fcc3a727f14ff63f0831ca7f718a498353f383621fe40d953d1823e399a9e6c54900a208fa357c67b0d5d3ae62328eb8a797167c79053c98ce21b528bfd20722fe1aa29dfc6d70ef52e5631c8b94a76f170c26293389d17035416486bd1d154ed62e18ecca7670b4c58653ad828613da9c5c62720014e161698b10a6c3115c6f147558b8e1d523fbc2d30fed4d6e8ff849ea68f133491d533785a62e92954d1e9009606d2918c3a11c5d46367648548a31711d49da8e9ea3074fc425b4df785a6179a693c39d1c5d344e013802b08dd03269dc80c899f70ecc2a64cb3823e4d1a637c5c51a45310e06184ee97f719bc3388d3497eb115c21040c981922cd60b58cb28bd30e848f140c98bd248c40648c0f181a3f5c5fd40c98bd22cd45fb80c917d230549188467183e4fcc8ca4b35819217a49188c43166a30345fa8c6f17c2103c36a87272709333626293369973170c2e94bf598de2fd2621c5e924622cd462182ef067a03242f492311972303436a872726b532e65f093cb17f1310e8008c20966b30347eb8bfc9573047c73645e9819217a45b18b35157218b46374b35957218b49eb86d5102a1bdc393833d166a310c8c6815119670bbc9f64c43996e462c6944b35a7ae1b543958d251a6a132427a4ab9a7ae18b436a872719ae337c656840f271517a62f48b3f0c5a0cf455c8d9904ba310c3988b610ce220543668b9b0dee201c2fa85f70bf219542d98e2f05f2161c2e1839d046605643448550957318b43628ab90bee2e6a55cc62d0d8a1b3440391f71c5e0e7439d8ab90bf218dc689852719652ae636293268bd3032455c85e90c5a31bc59a4cb38caa4eb417c4ca98a4e1532637c673067a18c46dd81510daa4dcc393839d1bee13149e693d0966b2cd417784670ce618b436a872727da054417b86b3230633ea59ac2ef0ce618b436a872727da054417b86b3196517a665485e908ce19cc316833d0daa1c9c59a93b32305181e28f92a90c0e09749b045e98ce618b436a86cf0e4e1b5c2f44bb5898a17222f4cbb508ce0cf46dd815102c6059c24f8ccd098a31bc16992d70b8617a2654c2ef0ce618b436a87271952119c65c918302a24fb265cc73b197132a639d8d2695734edc65486730c5a0cf46dd8d9902a2097436a87270d662ae466353b7995219cc31686d50e4e0cf46dd81510d66329a654c33d1b7636640a8825d19514eb611993aca327464c6fb535b867a4e4c17b8a7517d6103c61051e9836206d407480aca31b0bdc53a8cc1081e34d271dc5c70bc9371e00b802b0771333643481ef0c924e3a654c2f51952333466a8ab9881e38a24adc6310a4e371a465c40f15711b1633893b68d5b310c39882f90bfe17e45cd42f788ce38ea17ac6730ce23342137c4c30b76028c8f440c9898616ec19e826f02d64d6c06483310666188c31082f7011612dc35680a3076a46340da40c9867a09bc0b5935b078e130c2dd84ef0192033c20d845b08be0bd44ad83ad075e0ed430a861f0c4611b4016833503de08bc2c285a6878f03149df42f5883610ea137c4c30b7618c433d826f075a0ebc1da86c5279246d49ee88cb05ea4f849f78027045e0f1c2d353dd810e023422053c984de0ebc9e488cb923a232c02a8671123248fc48f53c9867a130c9ee86c504de0ed41d693e10c924f229fcc4651c5d4fbe19e928aa793009c23793c8a5170bd419746c58b761b1413783af076a0eb419e82ef266a21a437e816302ce07bc9c7864b2516169c117528ba7de4f82362c6c527791bf6044833084df16ec94586fd10a609ba05cc2bb028a02e2137c4c30b760cf422293f9010e028c30b826f065d4fe626185bb088a4fe404380a327924f82945c5bb0dfa4ef436284c30b76111404380a310d209be94580cd04de4f829fcc33d0c464f7c23746fd8056006429486fc886306dc0478430a543103c9504d518d66131c6a853f79bc6115c22c9338a7eb147c2e285b2981b19cc3388c0ca54313d495084a0a7e7131c60153f188ae13ba608d3f11822131c60253f1899a13245fd53ef819a09ca9f6c33d06614fae2ca8adc9fd7189c7f553e986620ccc04582f4a7cf02240458332a7cb117c8d853e3817603141048e62a7c30cf417a802d27bf059c19853d3867a36ec0b3833d1b764f4c0b1814085eb0bd417b802ca7bb022404381b4a7b708240d953d586660cc4045861727a9470631691c0a65f4cbc72e53d9836206d40748208a7af19cc3388d149887203c62153d58d7a47ec1998e0f85921782356c16b067a4ef420e86ad1c1e4a0c8fd53d385de19249cc8312a7a319ec17792d70c921abe19786af0c494f3631192d7065e0b249e653cf902a47fc8c153cd8c4618542e4832f0d124a2a9e5c40f1d9d4f26318867b05ea14ac312528580b24a126d7c4cd0c7a171c35345d18a3e17446d7536b84ba4daa9e3c4cd0efa49929e2c1f906e948e691c86a8a71f0bbc9c7518b8b8e103c8c585b104ba1804199815123051d566f48754a3af04548eb53c38b0215f49e0c45d23954efe06891faa59b16ec96653bd8c6216ec6f04ecf8ce220548ff86cf0e06351c76781510c0216dc12e8332a777089411f53b98c8a0bbc9d5c33d2755) (ReplayFast.packedGroup 6 0x284e82b81451e91283ea0b8a1309a2283a508ca19098e284266ec04f0255335e3228cbc9993130496e4cc1820a041c3124cbd85e60c3265cc4c3102532d625e84b09963198c8934c7b9d1e35da63bcc7301ae026c7b64c7188da12ca631c34715b1308e31b8cf698430b142f04c1f88b6102260ed1b311ee10648de44038812100c8d6400d846a003260ac25d081a16da5fdc31706152f7e286851709be31ca5dfc59117bd16c628e85b0977b11945a6401f85de50ac9e9801f0d8a32da5d9c64b0af92e8e31c8650956f19bc3388ce0943f119c2328c608b670e9c2d9401f85de007a37ec235158d0cd626d8d4c83cf1f54956401f803e0cd437e8bfb067a287ca158ba3182a2fec31481e7156e30720f3ccc103ce32c250fcbfb0c520cf46648ce32856079c6694335803e4ee419a80c90d8607f45fd93df0c52130419e8a1f182a211c26293f302a22eb69ad8814943f50ac5b149cb8c7a287c353433597f618a419e833519f234d40f3942b1a290cd65de8bfb0192130419e8b4928562ecc60a85c7139618f419a49cb975a272c6314bb3867a31ac5d985c7181e08d4197825d1aea50524e5c9cb1c5e14d49834bbd99fa338c2328bbf18ee2fec31480c9098250ac68c93c90e4e4fb40a884a31be208d46114bb9905a1aa2444c6430d7e121c397c59d0b5d0cd626886ab0d4e0544413872f06691aae31e84d108d21aac35346338d7e121c28b4607867a058c19845b3874a31ea00fc01f285616cc3208889182a50ac32093d70c8e18cc314833d183a181c55b8b388c0f32b466e840f177220540a886068b672ef400f86fd182a19cc314833d183a14746dd85b31b31307666f937919792ef600f942b0dfa4f5c6698ba399d64fe465a46fd867a0324260867b0b824b7200fc649003e4ee43398629102a47fc60a80c90d761bf25c5c4671745007e00f942b2772285e9eb8cd319d64d2c50b401f977a19cc00f86410c8e307c5c583c71839007e5de80c90d7618a400f8c1f182a4f2439386fda7da05445da849e803f50ac06486bb27be0cf437e862f003d30562339386977b50ac06486bb27be0cf437e8c0f0c5e190400fc331003e1abc2f048898c82191c9eb8d15176634441e3c5890b8a4c1a00fc1630d760cf433d861508de007c1c78397078e1f76707832e878f1aec260843d0326027477684df01ad079e26887dc81930f1c06481e71a3619c49dc8ced1a39079e06493b9078e079c69593d31a5a18d466c833d19e2119426682ef166a222468441e7a7a6079c33883c701922ef4993873b25b52ef63138ff918352eee3138fd6878f0bbc1e34bb98ce24f3a1b4c52d06d11f7623486d50e4e1f721e3c3c71776079c9e9873b0c52509c5dc4bbb878e2b9a5dbc4670fcb13443f24a1fa43a1212444c7e5240d208e23387e5900a194c3eed393093d1cbe12e87e52829174631a8822878f079c3149001078d16ae2628cb8885f1924a1043c783ce189c9e9842f078e1b142d58d1718421b343d18ab9143916ae56b86270b1e4d9c57843c796fe0f1a217d3d316950f1e0f3862727a60f1c36292b6878f079c31393d3078e2ef4a138c20878f079c9e983c7067a05ac19a825d097a189c33886cd205a1e8c20684b71bd6118c262918a878f0cf40b5833504ba317c5d48ce117f208d43ee41e785de0f1c9dc80c927a62fec6978d1d19b618ac695833d2856342c7678d9b0b56079c67943c785de10bc9ef93b9078e34949e98d290c522fec19e88150dee17446908869266a192c0f78163271d10be9dc83c7176e305411a8d2527a6335c3148bfb067a31c4a158d05085e19f440a84c30e5e47fca17825d285a0cd21e3c3c719ae4ee431493d317f62dfc50f8bbb1a2a20548ff888905ed2eee9dc8a1f17f621a412e8629102a1bdc9f84a1f8c522fec6118d190d9a1e8c55c8a1e96ff05ac99a43c7a77218a49e98bfb067a0f1c5bf8bbf17762ecc28e8ecf03ce2eb25bfc2ef067a4ee466b93d3078e2dfc3148bfb102a47fc33e872f27da054417b8c0f18d636b4a17c235050950b60a88df114e90f1e19e816b06624f4c31183c6a8570cf4a14c16b0661335e9dc8cdf0a3a335c9e98ce30c522fec19e8b3519a63b3c0f38cc899db189c7eb8cec8fbb163c3ee82848b67054412e93c9102a1c9c37b849f284a16caa13c2350d594c1e31486d1102a4c1c3f986f70bce09f4a0a5425898a170c3334cb78c524ada217cd251a0a2edc2178cb6a8474d6c3a94e9da78a035a3f8ce9d0fe110be338842ea8430bbc9cc8830939719c43148df113954f7e19e93dea08f1ae4823940909d11cfe39f8d8c98df171c637541f846a2b5aa0ec1510361079e40a91ff0c7a1acc0f3815105ce0cc2217c40f085d4dae2fb849e9b37132431586d126d6209c6cd52bf823e1b348e087a3257d4dae40a91ff0dee0bdc9b585b2a4fb047c93e4df1881a0b4c314867d0e5e0a2c04786cf0dfe37c41ce843ca8371b44a0cc7770dd1505e26484cd1419505628e85b2a7e314742e385b28fbb1f7473b43c7897a05ac19e8d4d096e0f1c9f854138ce238ba8e1c67123851f7639787dca05f08d48178e768e171c2c3e754118fea17aaa07c6730ce23422a06c0ed036d502e1648ecc9c971b3c28e8e4a8ef31de417d54098d723b3422f9046a80f138c20d84b48f7f005c3df540588ae)))) (q (q (ReplayFast.packedGroup 6 0x2a5408f8a5e938f271c4c4812313f9283e5078a11143541ce3258312a0573b947048f38a02707440e6932e9fcf50249788ecd06721af47f35001865a3c343574fe7a0264002358c2cf0d613f961cb84a91a753f7e2e185e0996332c48a74f838ce61b327c0c5bd0a95382622f8e088e9b075419842b186b20ac43a64f758d2a1a5c0d9401d8056008c00e801727dd3dc610f88b0801b18d40064e71897213040ba40e78d2a1a64152403f807e039a732d275071601b24e2c4691ce1251e315862d138924fe732893f128d3d8e2dd85509ccb06144a34c3f8c2a30fa725c1730bba117c2e44e2d859209e2353c4c922fa47fc9b586a69bcf163c8e14b7796ee060c0bf8f8296ef3dd40c2907692ef006403a49679ec63f940c08fee92973f7c0c08fe8928f3e040bf8f70927f060c839492b92562dc42c48b7692772dc49cd8aee926f379c2f5492b8b1e162c5b6490180864eea182c25b060a08a2476c2251161056e07d815a91cb0d040d948e1892a05d22acc64d0b5106fe0df902a8007156400143cf870211241e748d59bda21a2462c08301023dba45bc04500ea0ff428b489d8086090c11f88998b7a152243dc0ed039e0822436c6bf0a2d216629385990a952156020812a90a703b4104439188aa0e4418e445388a613d2267c5cd099e1a9a427c0510489210612b823e907b19142ad47f58b1e1e3e3148e2d0bea17cc9824789874617943fa85368d63147437f870324b614e22e8c6bf090e16ba2aece9f098a4bc227dc6291c9511f619e83310c1e0ccc0458de10b7e47ea0d2c1a703490f462df82de853b022c043829f10f504e6076851681ef4a3c3bb40cb8f421e3a008c011113102f6732930080c3038c03840118022131407b84fb10a602f447088c522f6018440240bd90a602f4065890122f620143d091bf11d9032e42980bd244624dc10b811f112502f641e885502722102030c67525d61b42008c0f7106a004407b801ba5e21232008cee5019602f4030805f00360044104812b1a35085e31c832a827319d491f40f781ee04e4326848c8273226444e813911c2239426684fa827349cc44e84fb099a22da07bc0cf019613bc44e924501ee018402f8f45250644da07bd245019e032c277889d00ca018c03088590cde24ec31386351a72200c8be8139099a1ac47f3916321f241b481282bb08fa157407b81c9028a4b2410b829c827324ec42c8d39100a1e8431a9245019e032c27780bd00c2017c46a8139127e24ac4278d1b023e080c195847502fa118c436413980aa0194031806100be458c87c906d1eb240944b385d10aba11441e880f7039205143c491c9027124ee42c9245019e032c277806100be24ec4a3884f1a36032c05e92409277227403084cd09f63f9c8369025028a215242cd24511ca252c06580bd00c2017c42c8d1b04120c5449d897691e3185ca15486d90da3534478528f8ec20c92332c66509610c961748324927745ec40287a1237e24ea8d3c465090515762ae91a6a4e7227493980cf019613bc49b801b00222154095848d023e40924aec3e922a524fe44e895d099a132449f528390b21334427527392ee13344a34de79bce193a799c14502863cca36cc6d90c9d496ea0a823304ba0a8291cc57719d9487625f9272a0031af48004cb9814e32e2319c4bf0c6547e625d9406908f1b0c4234f2b8b7e496a638c4bd18e13ac62de8f2a989b19bc62647d78cde3ac221fc67b0fad10f621f86950879463e36886cd0eee47dc9d3835ea31718ac990517f85b60b6406b500f8d7612e48074127809e4784093515786ea0b6c9ea5155a3c2337287ec6470bae1782863c1232601415e02783b8a0a347e498050398bc20b243ee8333021e05d2740c2e902363a02816c41b0961404e1b88e09858a3822771c6bb0bc20b14771500f89b6144a800c33906e51de63bc8d189ff3079427b4f45a01e3d140a290509fb30aa415382d904f13f5e04d92949fab011403b40c58112021c0624fb1868e48e27d0c087011a110a25bc089011a12da7c8c71124f646a2073c0e70159000606f80009edb15442a5852907713cc606392828aeb15d4312481d868207f440e4511898a14422c0c64b0b013cae295823b0a9508be11782789e4703049494f1f839a4892611c1b70366040c98746eb8dd6308a78bc4cd0efd0c1e18386249e233f547958f1f1e2137ae1748dea9db707540d64ecf95c22b741d08ade9d6319d43388c54989b19cc33a8c4c9d1f1a340db4dad9b5a44f2707d0fd1d62431a062c0bb018a4f6a692c08d1a4937c66f891031f620a0486b4df19be209f41418fa09be33e4413f90ca9bd70d1c1924dada2aa1a948ab4c7182d231c26cdc69b264a06ca6bac0510a9134a63108223279929760138a5c9a4b0e2c0164d218c4e463a68ec4250a520e2c2a74d1b9a363fbc78b81471fb1346e68d8f23029240e268dc143028a3cc23ebc02b004e19e491280d324e903e607c87d726863b6a1eec45b07b934661a3835c9a2f107421d4cb5897a11b40b48cb517ea12da65ac4bd196a12cc2108169238d34460b284b29427284c8094d098c9633e43124cfd821a189267cc2f105e600b267bc055111d33b6165825a99c718d48bf431fa216452418f909c92cf18d4947495d92ce2574263894a99c3029c7464c3f8c460c3250cc62d187d) (ReplayFast.packedGroup 6 0x1934375521d8d7e48724e6c6bb1399231603f88c4a487074c9215275a44e00a493a4e298ce638a27ecc33f1fb11ab631686aca65b18ac9964cb5802a32d207cc1c501f10f1e33883c69a2f12ec68b46eb8c6a1baa9eac33927a94e76178939c9933321464c84cd192151ce24d8440a8e303a447d546f8c4e18b460740ab81d202aaa03c4ad280d1be602c81c90df13126624915ca8db184c31086191b79488625f85bb075e10ea8f3d1e7244148f6266923c9bc303242df8de08b571b443e38e5b0b5613d2651c6230c2a39742558ca2a2af1af419c9156a8d7172c72d5469844238b23cec40b0f3a1022a33c59d1d7d519685d86632151098e0e882629b0f149c8f28d870af5518e12b8230a8c30c546ad520988ae4b9469d482d8c7a0d1c98f882d2411517e25f8376a59719246dd82ef25952eb60ab8bac9bd337a432751fd898247f2a0ec11528393ece3158fb28db3047436c545d8b7e31d2925c6312495351608e8d44a6134c2468c545b8b323aeaa2cc12308f1515e09181889a6b0edc1de804b236534c62e385cb1a6134ce69985c51a69515625d85bb083a0eb42214c7f8c5218ac63f54538a5e09e20f3c5c703ce3be2a28c1a106c6081281ec04f077926fe81e89bf1ecd513e0788208a89b33742a647598eb23632a25c5430b4934f63158d3c86e30dc472e5449846a1f5490c91fb0a71053602c8057029949f6316927ca57f18b495f46d380ba1b4a770c5c71dc1511e337934aa88b046c08f8a6e939b191c26f85d50ba51bd61d78f628abf18fc3d586f50abd0dc635e837306e238242f0438b88ae0e2a214c429139a2cda822c04f25ca0ef281ec08f137e40f41419044a6b3023c13f8e0e9c471f848e54a0581824d624e6ce2308520e8459344298852388a4c8c991140a047409189cc940b281408d8bf2a887111425d8d3b0879510632385c8a87f06cc02381b0a87b013402481b4a8771b342fd8536a8030e9ca005439820605d26dec7e107bd1f1626486a70f8a13da594cb290b1216345934b29965216445b644dd89ba3442369cdbd08a21b4aa1bc04300ed50d6738837687330e6421251a18c5a4682a19cb610a3a2d72a18d33510d204247138312a85f0e9c29b4cfb8a4e166c67d542d888a11041c5c38b1a75509e0f79072a5034a0419754218be63faa673c6390c6e339a866c63916993ece08e8d3c9f4b3e94546811b17dd3e9608e811f14ad380e04684571c053e4e8668fb31f2609f47d25417a09e40340a28f42a81345c42f1911ca80f0754a0253f983aa48929f7c2ef1bb14f7e30a8623061d356e36183411ab53d767ac8f5d0d4a3d229edc64527af38141874da3881e368c25053d380c64ee29e7c12323e611e29e6c5bd0a9d1f9623487e49d83170c76053c988ca0e9c23953bb8b7e03228c9c6730c56464a670c5bf19c14e960948f10886b10d49d2510586820dd2866d0cd220a0a0486c50cd850609fc8664e8f8d163a3a6ffc0eb051e37fa9dcc21f1ba94e9e1278035249908a6114825a9b7301148d643f987f215ac6dc83e0821f043c0888578a73709e48cb82728af315c42bc86248aeb15bc2ba538da32e07bc19b5387858a035c171845f1dc90c1e179810d060d497616285dc99fb386c13c431b81e20c6a085c10b19f949369268070a03f017c07780d69bab0e3c6ea4fe5855e407a7b4c02b23953d9622b8fe49bbf46a492e8dde9d130d0c04d81b69893453c1f48f52947719c4624493f927e3a22505cb4b068e2be24dfc9bf050209f47b449bf9eca09fc81f49b793a6282a4bec97d136e290c08f8a3a936f046c08e8b8292fb26fc4be8123136d344625e8d10989319cc33a8c48a707130c21d501ba03610ac7b04dbd86fa36f29b5c45d26d54de631882b8a6d748e42bb802b06393aa62468ea8a6cf01441df4a5f809618c41c58a5ea6b718bc18b8db4a557266c4d2812312f52a4622e831c94b718bc18b8d629423012c508499193222a4408f8a5a94c30754253925293a74aac4e98a60a6934d24518ca3103d607845134a319626077c51853499356267c0f2897aa6872b6c9c18b14a65f0d04094407b81de01ea992c0ef00f1213e1de802b109d4c1e00b802b07794c160279348a5d7177c35152db8ce22eea4bac66f0ce225d247fc6750ce223fa048c0910246063a964c12323814ab60ef89678daa1c340c446ef8dde259a94bc11b2311467626083769feb0c5c18748d1881e234424e4f3b87da40526b8d2170c5635c244dc28104fe3fd244bc5bf23391de617487788dc7161c1f586e2910f02240459389110e220441c889b2446225a79bc1e5275d3c262dd93dc9e0f098479d4f059e0e3cdc782827d1e113cde13f82811e6d1e4630b8790a52b022c0449388a527022c0448f34a51f022c044833b06653cd619c83329e0f3c1c79a82831e7535262dd8d48a50716ec2a44ded854e0aa494b8dec9d3b0d0c74e43778cee0dda76ac44508820e742068ed4a4e70cec939826d251549ce016817127d1496e1968624a48b19c49cb47898b221e225dcc3471772346291fc631247d49060718e909b2336442be424f841e093a3d8c0510f620ef2566cacd16cd48fe14a8240a3f7180c17c51c9958e18c49c650f98c6218bc2d44e9da2fe3a7283bc20f152b0abc1264a5f886a0efa28dc51b1c992846318878a93fb)) (q (ReplayFast.packedGroup 6 0x2f5c31788df0d723784593833d09163c842c389eb1c3a0e9c6b4937319212f5e5df88df215e31fc64249eb8cca31e45eb934b13d5321633286d50e4e18bc26086b923da0cf433292f1098a136c64284651b763664766815104ba170c24f84fb19294a961d389ea990b31e4645849d190947460f2875ca39f0edc2d9914e977f31fc8e791d1165a18e43329327177e19428e8c66523a12f7e00886bb17bd47b6a2e801ea3a34adc64651cf993a43ee5ee936d13e9237e58f88df15e9280e00880d3140542be3328c8913ea4d2c5ee4f1f8b7e47421adc35b04ba0b3c7654dfb8cca32da6f4ce2f0bee4e5a6eec5bf25e535a61d38d690f8e1fcc27a93b70bc935ee71685e091bf2b74590922313411e6602587988f4b16fc05382a68b63103c6bd449d881e0e9c23388df0f4a1e7c38191ff0b624edc24e4d67a6e24ad267bc45f09dd320619e922897671fcc6fb45b3990216cc64e491f867a359a48ec5e306b5246ea1792d527911ba637493bf1bed19963388b2a882f397430a84b90cc902be0578416902709b426180a712320e341cb8812923300449f048b3802237746a6826d07f922b678f81b6915316ec105476b839a0644100403b80760a041088093261a1daa449c02704da3c7a43ec0f1215d20d612b8bb28217042c0a04011906a004418a91ce906b22cc43e883526da224a451c6c306824a92195c11f0655223e0a381431a95033e3398650819b121c9084065a5aa14da031d2610dba018202fc495083d0156232847680230154447801125be017c24388b280bf017c02a88a311524b7c459859d111d017e451805500ca018c02f88ad0afe170c066864723da033c2048919123a246c31c858f1bf643ec7ad8de901c64e9a067c8ad019a3c8402f806500aa102448f40cd819a0194031857f019e177a456c8a911474dbc67b93b91146161c456862900ca017c3388405073a146a9dcd2df00aa4dbc447859f11654dbe67b806500be1022996c6450ba14b7e8e7864d062d4abe1a180a70b7e0aa240bc3430b7a3322084c8170212074c9c7495d9eae25748b0529d9c4e20c2942d0cf0cc6435a940c3cb22cd480e1d79282a0eb4cb417d85ff0c0a4aba608c11123d12b3626584c30d2e1112559cacd15cd0606559818303023fb2559cf6102fe3e1a552caa5153613445594c078112480a5fecc1117fa301a832d0bb1f9e00e48105059897211ba2d0d0590b1e168282cc43316593e2e13e8f8aa09b0ef41dc85bb24e140ee1f3915c826f04dca1b4f7780fe02147bb503181024a12750d3ef25024892706c33b065d36a6207938088a30df42284c5ba07641641ac904c88a30174228929c951311a462d41ed83da13a2540c22705491ca633c8728913b1aec87e47298c4a0ff6236846b0059043e1ea810f0059044e30f811287f33a848324137808646b40608e0d026e087c1fc85670ade22721fcc72907f20ff2394c043235a0304706821f1b52090a1fec043235a03047068137043e15c444e42b98b7e082a09bc04326f2087c02f83ff07e6221c8d680c11c1a192c15c872927720ff41ff8043235a030409b8e0c8e5346b4060861925be15ea1feccc10a4e090a15cc2f3206107b627886bb0bc106ee5448bbb150104de15c888707fa010c10a815d235a09a406c901d20ea419c0dd90b7026e050c71b927b0e5207b48a28359223541d602191ad0186192c9bc821f00be0c2473293b9021a41d298bc5e322192c6656a82d316310ae61f9804326f2087c02f91ad0182030c7068e65057215bc98b824285731a8c15c53178756022476481111a1141d64ad82428ee304043b850319d92090a15cc043057140a6083931682ab055428b48d18a3e1714468469f8d7614320e2d3170d3e153a0dfc049048506f67ab85e31e8106ee0dd81c3037a072483a41bb837e06ec0e29030837f06fc8145281a5020cda6d4c59b0d45305e0458da8838f02040e34bfd982e13445fe4d1fa6de347a647c4c9098e323a7bcc339065d2e767bc8b9d27e9523e9ab8312a83f507c578489b91363d82a46d16f0bc6446a699c5e11c12172268bc3a91a2d34c66988d32a917020c03f8f9ca8ff1af48824d8383aa115c91380291b050fbe2df84448197478c06583eea85b192426d8772a847388c2c240f782a203da8e1c62923854d4634c8697285908663138218813303b404c51f38b3649c254bc7c703d62ed427b40f781ee0d724e9c087053d26de4e989b7152e046c5fc412580420492741ce830eed3e960ab9423260100060c1800093933e944ff8123139127069a8947f138141461f280709413055c08d9051031114460ed851093fb03a410049d1a3e639b24cac99513fa047408d8bf6932b28244ca812313a1044e0898368a91319d47f54bbf8b1e2efa410c58f1041521e08d8fb30c0a47027f8cff11e6640ea85ed0a50bc642f2a42c62b0c5a2f42a41c62b0c5a2b82a40c1df0ef1463631082f323192f566098a5903ca2f52984d3091a7151fea3f8a67023e25faa3fc1230236275a3afc75f15d951f613c829ea8f705fc68c54798c2e183c30e862319f951de30b85e0890711a42688482a8630bcca18535f8c7a4d7a9e2c341278932d60138cb49faf0d047eb401f8a66007a745c0d11d1500060e28000a8db182ca36547588b60af26cfc0871b3d002e22c800a8dd7) (q (ReplayFast.packedGroup 6 0xa82087c309001e161c35183b3021e46b41f98b06821f003c31885270612221c35183b3075631dc326848d08f6161c087864b0afa192c230810b20e5043e007863106121a8c1d988870a4e0eac326848d08f634242c3840918ee4b343258257005a1ca408780f51982043412c85bd141e0c5c1ab833f266a05fc1b3836b15020694a384259801e0c24326848d0b0e1024966864b0a4e18c435183b3110e0eac63b82570e52096413986c508f63424016810d198203d40878463073a29742a586950d2e4aa476288cb06ae05fc50782dd22fd1a8e2c3800f0a4e153428ac2330d5a4e2c4504309801e161c29385150b7a152432586310c9a122496f847b176e4b941c4838f0d4647942ec82ff0612170c7a289ef13f24f1c4f94bb78c9a12242c3800f0a2a16f496f847b0a4e3e0411e85491d62192c3188887278600b41dc8c771a1203d46608729021a0444507831706ae0cfc99a817f06d60d9c34d8437150105fe2738bb7217e426c812906d1eb205fc95849bd9942361a28ac51504661ab49f545158c9a124400785270c9618c42c3854b19521a0428a8317137a0e241c782ff23c926f6007858719520e74293854b0d02192c97593c3209a035406181ef05fe012c170886912b61f5c231917e8a2b161c65485270a9616ec8f0864b22aa3f5499386a323ca176428a846104b207bc1708e25028237c47a289bca64f161c654838925d64f0406a80c305c25232986c2590bbd4bae293864b2786472c12c92ea94734e2c51c517fa71637c47178ba8960f14543514a3995e22d2c51c93cf160d44de1f58f149ef738148bf4997910e161c5938cf90a91263633a8c3c91970814293864b0c6211ec4ad8cc1021a044468d86ef132e26144c98987131a232c4c54a0f89ce3d14507913691433dec45052f3872210f296fd4371faa1542691c4c71a454b56161830499074ccc64152b78c9236640f785d6a56b192427085c89d8b3b1401f840aa517048c69e527389721a6a114d3df0451347e68f8cfe82cb07cc1a084bd02ca50fc05688e4a4574e545724c43817e310a118c52f046146de1778835a66a21a496394268463095c41a80ff0461338e1d89442980b06642034bb7a36a346c50748a585de22925cac38927812d9e82781471e8522969eb938c837f0a840df82a49033381440c48a197763012007c58f001d1ffe772845f1e71175e35d82ef26520c4c2708e0502820cdc01391b6801f2d440078a330c9a2d0c9348d8e801f1934495800f0c9a221c5a886390bae2dcc4e6889d164a403c4d68b5d16861ed46c745d796a218e42eb8b430c9a26b46c7876d8f6a0cac5ae8b7f1601175e5a88b151686175c8bd8b0105de0cf459a8bb716b9175e1a38ce289b31364423400f801e2d9a1bfcdbb1c0a0c4a10bc2570b01084e22f8d248233175c2ea80d6807b1334313877e801f1db43268d8f16a22c041748675114a22842c5917b042e201490c86b5168600f48bd88050f4218e431384650232478c92287ff06fe084c007476d8eda0cf46dd8b3502a22d745ca8b5099c734e44078739123a338a8e7ceab264d4636337922a9a5b19bc3388d2ca2ff0404377476d968619346c79333146514463c385110ed943ee25f8516990f326426484d1190d42be1a1902f814e130c0d9502b8d8607f48824ff59c3609da7f3c2ef03ae07549c683129fbb4b1c1894fb38c5239327bcc3390c923b9479c900110d13b267ee84a29d3b392c2f047d38fa61bdca0a4e7f8a3214da70ec0c301a60802701c1f903e646c4008816b1e6937ee174902e9a671af46994c9d9cfe3d2a215cfb5225a10ac8934c93858a0dd2646d225182f13843b948ad915a06d25eec5c927ca178253dc33d05de181ca14904694ef0bbc6dd8e051fe9280e6cb933d255d199e07f86668f4b0d0c3d2426584ca0a824f5c61f0c46508a46fc0d11405132e26589eb11be4a4c18a8e0293ef270c9aa44cb89962c7a20bc4170c924cd4772943109c205d2265c8df13d629dc60b84cb0cca2f7464689f714f632262328fb289970ce435e8de12776183c3048f790c0e39742f0801103f2027490f90450995305e53b8493239e2f766fd90fa94ef2f7446f89eb082e305c2d485a1091e04a44c189c3204d260e53d8a5114ee29e44c186390f69305e00f81fd28fe4a4c16c848f17bd2f7646f89eb082e32745ee8c89192618e43da89f4882f136c20b4bdf89822f7a008c011182d301e0088c068e530044394410f8022043a1fec01107f9044e00881129a6700446994e0980224632701c0111fcd0dc600883709bab0044701436980220da26b4c0111ba9352600893869a4b004474e4d0f802249ca684c0111a1133e60088d0e91ab004446a4c95802240aa645c01125153216008917e98ff00447044c798022349263bc01119f131ce0088c7697b300449f44bbf80223522593c0111d91298e0088a62964b00446394a3d802228f206bc01101ad00b6008802c93d72c7c5848b2713d62efc35c8c7f14522c940f2866517af3a7c2629328973f05448d549eb964e2efc35c862f11be31fc4f584bf28ba199436a87210e1a2f5c4d0866503be04740c7921717b2463c5cf4bd78cca260c53b934b14a127ae4f590ae9387048c08e89c293d731fc33286d50e4227ac1d38bd7093a2c8c26d92f097af478c6454b27977e) (ReplayFast.packedGroup 6 0x27d266fc1550402145a61dcf49227922b645680ad017e489215ec2ad05792e9e66f8ba718751bfe33c922888e31b3c8c58e2f0dfe11c236dc66f0db53fc68b6903b229d32b66568ff119b5406e2c78d669fe30e841d28cba995b0e8c1d28cac89d71afc2754fdb8cf249ca7a4cf4907d2450a686d32b1a1910668c184b2873710641cd4e6599fa0a7a64cc6830cf21a040368e6519313d6e2d485a1070928768138a1d1eb53f4e7f88149028e3f6a000d123213a442c8a4902700023f4a7a6d01b20293cce01483bc81733d5c8a3911f204241a405c90f49e4b42c47a6814720b9326e8a78f5307da45b205bcf331e4902be05780b6973b09845ce43bb80a20eea427c547109d32662228de2991f34845a54c8781aa07b24aecc871932323c64d46e38dc62572697ccf31a1613446975107a256477c7a145ada26a44b42d69106a3cb52348b64ebf8f86380499c4cf78b323afa5d3c261174d11862308cf6a24f44cc7a183ed224d1c2e385814e8a6f18ac36786ff074a14dc3008e2e81970e8406551bd8cf212f492551b582aa27f28c7cdeb28f64c028c0c64f1c3f201440387d51c3d391e04580871c8d45fe1d086648383179427e84f50bd6114c15981c124ad42fe0458087054d426e00c8d3a85730e7415c46178c2e35ea544c0c1273520263a088090551287e50f8a88a0db16ec9378f62a073151c708500fa55e21f43d25003996a05ac9f94fdf854e4ba41544eaf80f21d04780940c93032604a2289e494a3384463c8ce093ef19c47f549c3938627dc5284de7940a298a0b6c6291bcd0086010816c91673abc4594c818cf632027bbc4c323d9120e31e8482977f0dac5df4f598d8647f248fc4bd123d3d163388aec996b00a465a4edb8d764ad21b5c52906d53b160408f768347068c094422b8d0a1a04154822b054d3a86316918e975b19d45d645258ce2149273cc31527b5387e314943a9c13034481c400387d6000a27dc67109f537a616793589b0f19d473c4d0fa51e343a645d3e7191530563d28c15197134fe052804f088934a651d8fea985730ac7f5457f9c5a15fa55dc38f033127ee1d283a313f5014e0518052943b051483746d98bfa19c455b8abb0db2287268fc7d71fd5339640586d71fbe37da66cc2d3263d316624691388e9b1d34a204a8995123162615c00f0cea17cc2fe867114da30e436c89de91cb07f4260881d02062392608c6950d0218946608c1097b30cf40db4165817e0592172c29505c92ede8c0900f08dd2e1623484d117592de69d98ac696d31af4a2043098cde0c22595cd3f079d2c1e6728d1e82db0cec014801519162f64135816d01ad2c0e76d84e8958719d43388b02950333649998ab48407030410146e38dc6387c7a74a399bd227e62fe8472914b46f42e945958686492a2c5ca910f96174a1b5c3ad250505fe713817e860f027c220423194ba48b411f846f0449003e007836a807b1924a478ee4801f08c4119803d0c9219dc00786310c9a221c2c38527060e1aec4e6889d256a1dcc26d80d70216162c5618549073a16544c183170616229451c4983990a07fc19f83748b2b2974916846f1a11162e118800f047a161c29380510a921a5c01e83070d764ad4324877309b6005444e85e1002e09cc7508dbb0b861652183c00f046200f4326848d0b16260c183864d091a265e18b912e860f161c29388871586152432486770c621ffc7728f3915023ac419f8371160e265c70483070e5241cc9b589f8960f18c43ef82ff11412a0652e823f1a522a02561c6490d1216f42e48a5d245a08fc63b8a8184ae523a4c1c48d0a4e192433b8631110e161c96685bb250650dc45083ad04ae342463b823f005a1ca44de8111021a4f7c18b86bd0ffe3b948cd8f1f239646c421b85d90dde346c4c189ec8b17003c293803d0b0e08f402880430a921a2434b90fd18563664205858b221128e651d86ad1501283e024804d036d165611986270d5a2bb45e593970bea18e42928bc504c22e12118c36b001e18c429388870b2a33ec01e86770b0e32a41d58d0918ee0e7493885bb0d2e1a543448f810c921724118846f236a04449548dbb1476283c51d8a39150337a45704a399bd24a5c9cb86391515283e5dd89a693f3123427480bf080508c632488870b0e1ca42558dbb0461228629391e507124f0a2cac00f0b0e49c42dd8ca91b8e4fac34485271f0200f487e82730b0e003c2938f8124e21a5c6cc858b0b7632a4326848f22aa400c450811f0b2a2c7a4f9c6491d3a1784165831293df130436191ee91f716f47af46a38a82102a2c5c59515862cac1308af48a2b4c3ca26403d807a0dae1b586710b162eec5a9403d8a2a00f2087c10d061d00f600785270c9600f4318864d110e161c9388ca91f021a041ce86a3062e043c67d83ab18ee23ec46581f7021641cc0f78869147126f60838cdc91f707f446546a3801e161c654839d24e216ec34b86950d02149c7c0864b0c62221c0878cfb0756342463b86a30e522c9c8da811125520cc451c48cba4e21a543448ca90a2e26f428948a18b2a268239dc6950d12145a351c64b04ae0c32087d3eb0b2a1cec597403d821e00f216ec02b05b900f62c58b7916d22d4c337803c87e70404189436b8b162dd2184c67116f90b760148019245a16f44cb4259818223ea0bfc25b0586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b942628f390c920ce4434933504ba400420b87d3046a2acc0d791e713311f4e09485c30fa6281c6d5441795be359c57040cf82da20d4a168417019e4ec45648b931745033e5718639019d105ea168416819f033c57248ad8ce62e1a41ac16d0212189c41a8f390b8622b458088cb8cea396a456cee51e721924326833910d24cd48008129109612346e44835821205b43138ee5285a131420b8b0114662d445ae84691759105e1778835082d05b600788ad1a422cec5a58b7d074e05b2456cd2102122dca26ec4bd2005136673a84d909b920669998caa8db31954878880c88e7172c5f343b38b96179212ac58f159d05fe1a086fe821305fc2938255279a0e740078109076509661a191bc821305fc2938255279a16f48f991e10c96042400786310cf60bbc19d895b0fbe012c15382a904d60b8c05f82591b7650d4716425988c60e7432a88050f4211cc64742558c9a042418b800f02fe09648f982550d2e10bc919839d07650966007864d02120c5c2478eab1fd509560bf82552466003c1ce8655100a1e8462f4255801e042412c82548d8b0cf46cc43b3919622b212ac655100a202c3d086d7249627e20bfc3b3132e0d0c2de81090c9a1b143248255279a05fc31083170619095632681091032003c36c825513ed22b64568fea93ef0c5c62c499790320ecc00792c291ff475400848198d8a1aec76d800f0c622064694942d0d890dfe177837e84ab0fec4cb417f84aa05fa362c00f1a3e0ecc00782ef28561b1236cc109001e193424786d89033192433b82ef02b227cc40c810a918723fc7f546d98b4e0c5c89c44f18c920cec94e8d9884cb1e8413243b38212003c36c84f1076617cc33882f50c9e2a4c62e942d101a33543959278915b19d43388c3889e31b64278800f118622b431c92731fd6495c33a867114d9230e324833b1b3209ac74e86bb11864b6c32a880d0e56202c36b8aed24ae2ac427a85e5098a170c96b48c393ee230a456d4891159232e32a88050f4228e2461caed24ae2a82456ca6924ae2f12375c1290ce2273c6e544f18212003c1d985f30ce2193c576880b0dae2d548a19269168d0ece32886390c6e300454f9247198909667f585f30c9e20143288cbf22fe2ada084c25902120ecc29392330b3633ec8f98f8109e2032434a86810756192c29383410c623a546848c77137a304495488ad164e34ac12b831289e347cc34a868124660eac3258cfb0b36149c1a0863103fa39d44658bb71a110ece27886eb05b20ecc35e838c87674ad42788109068209649f38869266a058c1368e2702ce0ecc9e68613271d1bae27885bd02120d0431882a90dd619dc35e81a506e91bae12c810909e216f41a082a11cf60aa405092b504da24641d98529279913c696f88c325be042400792b1043a1bac2788846a5bf0424007902b25870324937c655100a45e6313917924dd3bc60648d288dd71f5c3754e9f9dca1ffc8f684e88213096474f85270b363e040844e9f8db23ce43ff85dd059221a461546d9801e50847f58d210db138b632a88050c9a124c3138ee90da113c699a816316fe13c212cc259059e003c3c64435886a01b2362c6c51fd5071666081c491871af43248f39058a392a1c6c6491d3909663188ef10a4e09641a088c30b7a0a8415493cd0142192c6e383b9071a0e2498e82271c5a1612461cef104b2193431392c30d7a3ce477287ff231640ac88293c5098a124c06481db03e6004453180d71be223fc74f88c2a5870964007902b2563032468f42599de2149c31892b10b7a0cfc15082a9279a012c6e383b904b20e3498e52b5801e347a958cef10213042461549eb85e2518a07fc64b03de09d407f8ff501aa27aa084c64b05de21a499a81ef021241ca68ecd1d00d91bae3758650997b32f49ab830a9de319342d38ef086e319241b852a587f6145a1d9c3b307562462939cbcb0ca149be5618650a4af048c77992c30c9d492e2fe8feaa48f048c10c523593ee2bb2919c59b195148a607782a89de3003c7788feaa0271af41ba91cd2026298a90ac4c5242932fe31386d11a4219c465f520589c2035a8bbc6990551317e51c8c8e93f311cc6908c5e84cb27e436842559c4e09541324fdd9fba465a12ccfd904b209e262fcc5f22ee2ea28fece27065d47be5058b0ca0bb16ec82e4d2b821638149ab80d3084212d2685c6e3080e132a65dc4af19c127166798d0b1a56271465d51e984d210f2643c71523d1199e07f82750cce034464351ed8c92034474e4c2b801e30aa8f4c6990d2e09a422251af84d205741524045808a46bc28b4e77891a100a3e9c7d31ced477e1d6906ca03750f48f442e595f22c0480d8af6809301241724e1b8cee386c6bd518b8d7a43f227dd18b151611a454641138c42044a130c26109f52ef62338bbca317119c2328a988a370e9c28d518385a62afa8a1ca2122ee289a5c9c6730cea2e4a89ec6bd06e9448e9028eb4a1631714292505d993a153a39fc73f0d99307e60f879c995b02ec03a45b3995a16ca81dc40f1c512dde324830f26ae17224a5cb7712963d827f9d235248d3f4e07f85e09e93494c0ea85c89a2313946884f1b91363fca64ec38f246527d60078fea8313077c0c4457f844e15fa26ec4dd01ad0fe67a68c9d028a0fe24dfc9bf028a3c1205bcfd3016e3c6a4f6c9ed254a) (ReplayFast.packedGroup 6 0x4b043bb835b0f7503de26180a70686365c0da81db01ed0c960ed832497cb18ac83a45858b7e16145284a0f8c62153c340862493d720bc50789eb17ca090a4f5c9eb048140c697886bf0a1a130428792111c3a28142ef4f1b98fa2f6c0918a788efb13343be935e983f418c3319060937f121c60f921c913726fc44d8f1aa05b42ec85983eb1e5d404e0078d30a0071254273500188be144a7fec241127639627f1d27f25313ece32691df021131466288c6c9f130d0431886770d7a2eda7bcc26d04de2942799c11f152e3c5e90c87a11e2d0dc618a83709e2f0bec302937c9dfb0bbc8fe837e976751245d947df8c9618c433d82ef0fbd2106325852706d64a0c1da93c310824132678ccf1162922764e68edb113a035a656c01319593bc639c87310e6a463a760c23d047600b2755c645062d20b6266882c860b0b2c18282ff0ae93a4e74981b69d332acc0f593429d2706cc081885487ff0ffc7ea4d0d8b323e0267ac1eb0ab909d60648274960f34345838cf49cff456489f86a522b5136e26d8846982b18a48e193fb0d9e0e7411987031829272e232923090571334232935f1396209c41587a10e564eb490b4e798b76499a736c49b245e10ea726c2331b0d34ae3188d2a92c310f44b08353036202a2700c5651c01000e07182af0005089668982249a1b2c1c686458b8fc2162a71bc4050a1a116c9fe46fb81aa1bea647c1b7191e06d2716d44f01a24c42701c0151e65366e2e586e895632ac458a4bad8c522eb26c4c269245201e209cc13900f134ae2dd91849a433fb47978145206d25de1f083df018625da275c64509d5174e3e18e010ba5347e346868b1d1e06d40e6885299f7192465e8ee4883312f420c4cf185a62b3a66ac99905a6267a4c1c26d130521f6153887d055106060c09079030238dc7f14ccd99da3b325decbbd1c5d1b6626486d8998b3ac4016823d177d0f662cf8eba87370f641cd4cc38b7a14ac11d854e997f13249068e6c995719e425d8ddc991f0734a274c7b8b9618ec26291ea98f318bc63c410f821e189263cc6770d72225a62fd3a91b124d1a328cefd0ca1157e2e1855e98bb191435f855a98b30e449179382876716341d9417b8d7a0dc40bd4c3983b613f21b8c34106e1304e7498c7a9823171c5a34725850243fa29dc62b0fee1b542e187250a752ff62668bfc980351b4917854897fb13d46c4923a97cf13146388bfc97cb10fc9f94bd5898616ec6cd4bb789860dba5d6c62b0c5a2fc25d1cc7908812e4e11a927c970f19bc3004b77a42e482c9d446019c5e18047d94b55867e0dc2584c63b0c7a2d4a55bc66f171e4c6a238c62908e12ac658683a516112a86576823515a508a6322862f04520c2a44dcf6111360a0c7fe4a6d93460e9c4d242f194da2662101c02705e22dda0bdcf390ffe47b474e925d040605ea54fc10b23ea050254ec2ef1cf24cd2549c7ff09d23b923f8c3470fe1146e314851a950f18f426886da8fe31fc46fb498d8cde2632542c66f1e2d2a06177833b0fba3a7231fc66f28d517ee31f85cb150114ee99c8465242911c623885fb0bfa3a6429d40658bf617f433293770b220192540c4cd0db529b611a899a94d316fc14b81ba9473514c1138580803b09b400e49d38116274a519c68d27b1028e26180a324c5161626180a324bd15f62c283f50af928b6271902c8c0f4bd491242138d7a0d0430387dd1cba084c2f045d589c617547c44a07820633724fdccdd088909261248ce093f30fec70849f78c224a6a4f6c10127e51fd6015929e8e7b08cc3fa4325a602507419241c1901a1cac40586d7100a1cf461481c093d70a6c61148df83aa237a4e4c2410171206621d839d1cfd0ef605283bc8db3133454c440f805205d20ddc40f021206ec542881917c9103e0dd80b90212103c00786d9139218e4328867115011b660078c1317aa1b624e4c10903762a745ff93331985103e4e4800f1746103a4e4c1bb021234b4a16940e881f003c69081bb0212189c67a8cf10ce2205432886f70bea103a0ddc9c9001e19344f589ed150e19c40dd49ed8432048c59849eb95da19c45dd8be29393003c4e083a7168e19c44fa45f7801e48d2207c5f70c92189c35d942d219a103c66691949383189c8c085f50be639324cbc66f0d99185e4fd89ec843308642f985ff243508b61168616930714bc4f545118cde1442465c45f1c05230e05d89828da70f9c36948919ef24cd2409c08b1025105e0e1903085cb18f491e416d82fa2702067c17d139102e60b680b9001e3ce432a880b0dae3b0205cc16d0d7a003c06787ff1dca3ce41a09105278a07cc0088d990172462c46180d6817305b4084800f019e1af49e28ee51e7244140f980110ffe40ac32685a3110e035c16582e5053e067c13491b11e721af49e287ff220a07cc06b82cb1dca32d49ab80b885cb40ac00785c11de21af465a817f0c1e00f2067c16d0212189c0678f390b86105c41a82e51cb520d63ff8ee51e72192419f86bd0cee4a3c43482ef266a3f9c1358f0d190a404c72582a90d1e1f4e2ba837e882f05b477284c51e721ffc06786bd1db650b420b8a3b0ca2189c2fb8639219a28b45d68afa882f4a3c434898300210b9633a82e4819f05b441a8f390b86033c20b93b10bca2afc36b8890882f189c4658ad8819f04240b68835019e)) (q (ReplayFast.packedGroup 6 0x26045274a358b8e1df2507c649067629da500cea1031d27ee0b9916693ef166403d8840845f166411749c78cfa1ce41af81db10d9270e31489378ce61b4247dccfb040633b2450c4bf28b9140e32085d10d4218bc33b85271d9a140c42088fb195222848f082ff193923ee52e922d08de0c149e142318a4e49c42a582308a073b3429386410ba21a8435d85af0c5e19dc68685bd24a2228418292f11ac23d9428191b291ef190435d82ef116727cc0ac8e4b1c0a0b249c448938046004c73d823e9013048c5f241f583ea26441e589c68f4b485c92483a11641152e6ba854a8f370bbc7ee4793a83e2dca178c2f11359120626185bf090107de0ff81f72316273406b46b79d7246fa32bc62b150918763a08e928c3718c447d4615801e195226dc4bf25b912de61d8f5d1b5a0fa48b186a522c912bea1b8d8888db0b4c56d4335896e12bc236878f066912de9a184db05a612bc19a8ac90c7212da26dc4db095e0cd42368ae327622b2226dc33508da18e449b44b7a48a2a82257ccf105be0c5c886446d801e0cd658c824112760b7c18b90ce837341f486090c521a206e481f403d8cf2130c35e83411f1200f46c2817f23363e845168d11066a07e40fe80d72316168c49583fd891a3bea19ac6bd007a38441a0837509860d0435e89f7243e04be35e8c2105c100f635e868f0b7e136c19a8de10c4611b4257927f043a38cc01e86151a660b0c6cf812f07f912be35e834106ea0cd430a846d0c460d0426181f903e63a5401e86bd0bc2046430d412f959a04bc257843c866b0cd48f8809d1dca12b421e4335898628b468884b701ae1af487e868f066a195c30e4335866a378230ecf890c3a24ac937468596de2c045678b9d16d9195e26184b706e118762df868f1f121af44958ad516f62dc45778f771bf62c1230dc6bd0596392a30cc5cb0b8e2dd2308c0c1058a36422a4c4951a75147e21c83b68a0713fc281829a8a3310f41a992e28a1728040f289868a0f18a440a44979ba2373c34d4481814e3b5222ac62f0d72378221bc589176510d6324948f25e110663188bb687fb47e451e43ad8d82167c3c9436d8cc6445a1b5ccc31d62167c6e3432da55e51a476542c18b1a4a02152c1490f35092612082df21b108be32185ae83eb270c10340218b7a01ec044863124e23d8c0108991139e19c40fa869b086e0a9c12e93f50e06520c36741f5804202247b1839d1f02184c2de9271067e07d44c889cf0b8a081c4e1858d22e608bca168172845f19c45de420794562b8408d89a483eb122c2d78317132a003c89c4021811204a47c086130a323d8c2de92711d6201ec3188207067e1a6c69590bf03ea10dc5df82db05b20a9c7ec8e9d04ba520c0108fed049208bc8104249849207844d8826fa4ee1492124cb6b18de1492010d1cd0041081e04481291ec616f403d863104920cec69581f5040e4d247f642498b7a49c47b1808902520e74810948315864c845a2858d163d08be514858d146907b600881ec8413147c85841f58d3610dc154407b8c323cac2de81f50a920ebc03d874104a501ee342825300ea01ec0608497054907d634185bd03ea08242a3829108890826342861d0c32184430d85bd141e0ebc404825283eb186479586850cf202242de81f5054e10d46df41f58d0616f42a38445013e186479591ad04a502263188343014e07d4044889717aa034c64c408983ea365c1a1902f020602243d2823d04110226124867f03ea365c1a1902f020602240538631045e3b041d694551972466419692a31bb108be0fa8d97068640bc0818089045e4abc160826f19f24f341d6802d04da0daa160d2af05820d0c0fa902f049219fc318816b197633f2124c67f03ea365c1a1902f0206022431886150c263cac1248bbf279a195c1d783ad1a12169a1b5d3152449092612481f51b2e0d0c81781030112029c76083ad28aa32e41b592a324490dae0fa8d97068640bc0818f790493184c79581f51b2e0d0c81781030f4a082611d8a5083eb07d40158029003229420fac0a70b7a3a34104826f09864f740fa845508b2106c06a92e103f601d4708863106864674117824906d6151c2a086fb1d96125c9738bb7102e204c28583171a12176435b913486d708bc8074249814e16f4746820904de130c9ee81f508360d0c76091c713f61e9444981b483eb07ec0fa83430b7a18c447b86ff0a0e31c44598ec11bd9082611780a709860d0c78482ad19c209241b58d3b04de10647588cc507fa05a468881b5289e08240828a891d950dae1d68e108493338420c836b09863c241b6822f055a092469d4419845e40e4807436d845e3b048074249845e0ab41338c70845f08bc81c824886cb19ec95192268493130c05392af0492365c1a1902f0206029c26185bd13f509261a185bd0c620d9430d86110c321874115843f141e009c66e81b4845f092405385bd1d620dac662822f002a24647ec4249811a3382117c36b068633141178d97020640ba117c4c30c623c7c2de81f3042a08bc76582d906ca0db41b38c850492184430c8385090201b42ad84550af6404a117c1f3014e0dac66288e5047a3ac426186311e3e16f411780d519c234ec1fe8169083108be48c822e8f7717f42ff8e6a86b718b43c391a10cfa076c16787311b2e475c95740f781ee045498087532432) (q (ReplayFast.packedGroup 6 0x2dc07b4381832204a206dcf2f01b63e1a131d0331e5a05147f441e38a1627920eec11f17c902be35a8afe80bb1334337877f0efa173c2e684f30c7a1334230869d0a76139c24a826303c2078c0ee805d09de07540eb8e19082e37ca02ec45708b63b74768808500ba0e0405742638d3a13cc29d817d04c638d229dc4cd1dd5118634e85c70db63bac2308ef48863167475d43a3937e064c70e42858c861cba11ac4870d7e167c2d78eab0cd507064ef81c113c608d44f041c193c2189c4ec8639038250b44ed800f0c9e201c7c141c193c22bfc14289dd13b218e44cd89d7091a070418b91ce86b7042417ec2330d5907068bd800f266625fc41f83571f1207044ea428593c2266c4ec863913ae119490388050f424a249e4897f13aa003c9d889b9014e16fc6744235846a189c137c6710da108d631a800f20f5081e103811d023e288a10cc84b07ca0e8c1d2861714fe046c5f041859ea6419c0a28ac281ef08d400d89ad0c5206144da864501ee0b0410c89aa81ef06144da801b135a03dc4d28a6d170d06160c28115003626b407b89a30c52269453692ab26e6099423889a90f8e0bc4a1684bd068626ac27e89b103b619c42184235803626b407b89a31366163c6b389a484332a144d34185803626b407b899b134a29b45f240f7933603dc4d98185022a46220c2c235133e03dc4d9801b135a003c32a880f0e72266c9d88999030a1cf4501418581ee08644d940f7846a267c4cd801b135a18a4317826f135612fc35f8185136a19bc142945d133a0d1c07b897b1de219f2142c185136a19bc13789ab0d7e18bc4cd801b135a18a41788d870d9a26748fb8f7725560bf20c2c26f13561afc317899b003626b40c2855112f5061613789ab285a26a425f86410d7e18bc4cd818528ba267458f89a4830b09bc4d5942d135219cc11a899f1336006c0c289ac84df14ec11a899f1336006c4d689b50cde0a144bd826f030b06144cc426f846a0a144bd89b50cde267c00d89ad0c524cc41a3899d05de38344d8825d0a3a09ba142c9b50cde08d44cf801b135a18a436686cf102a47dc1aa835b133a0cf41428b35235626a40a889b124ee1a9a142c99f1336006c4cc82f1050a4dd417c435b8cde266c1a38d8706b60bc229dc62f1336006c4d686b90a7615467bb8c79133a0bc46c3453b846a13cc9a4853b0ce226c229dc01b135a18a42ae4235907218644d98551136a08d45408998846b18644d98551136a08d44ce862f04f614ec44842359336006c4d682351b0d154630c89b3003618cc178899b153a1542319c619136614ec4bd801b135a18a465589a9153a267459789a68c3314ec10cc00f13364aac10c453b9336006c4d6853b05e2007c2a8cd87133914ee00d89ad136214743388c150b0e003c75d89b28583161c2c885d11341032e26085948037269c00d89b30c7249144d8401b80360b044da80cb084f121c9e540cb8a7626bc21389a3134e26841e5858d0196269229dc4271346006c16089b5285a26a433989a7111226844e589a4884f006c16089b5285a109c28189ae884f006c16089b5285a26a429689a10b7612fc2a98e6d134a269c2c683cb0c62517c33986410cee1afc4cd8427133e14ec4cc881718ea4aac4e8899c884f26a41a08f99265e25ec955899d1e92055c7f042c19512268c2dd801b097e14b44d089a70c7a19bc35f8631134a18ac23282c10b0e16644d78e6d0796172c4cd842713324a2c543897b13524ef40bf8550884f16ec00d84bf0a5a2b54213881702524aac80c8663201515464cf87f113390b0600d852d0b760b0411985510b7649441ce801b0a5a266c4fb884120b6205c4bd4551934e26842dd869d135e30041e5858d0b9627ea160c9a10d3a269c2a88859245e18640b982c1135d14b62cf86330dea08542964a89803619bc35f89a7134a272c4d0859f090e360200dc9ab134e006c4da8a351361006e4d289ab0c56006c4d886710efd006e54484c500352a264d589a5134e18ac5448bbf0b323c8454289b4977f26ac4d38a89135e2ff44da93cb1d7e26841e5915c951326cc5448109046626cc356899a95132a244da89b3135634e4406935d134d2a264cd89b3134a4ccc4bd80891f120c5c24682df19aa443a43ec68910fa3a3a4dfc1cd15110d9633c83648a5b22244df439b8a5a0e6a594c3e516512ef61ff91e891871b0c46142dd85ba1fd2297d42d1919085e2978216976b149c686415b8386056a516c4bb14592e16318905c84cb18ac1324b2f8ce62e122ebc6490bad232e0fe88ca96470bfc8fe484f80a2213a461c0bf11852c7e0918467176a3e9257ac4870f092b7608d93a29453166465449a195ba26845148af51642488c58f4a29965a0bbc3228a29067a3bf459a93ed164605440b18bbd165e132c82385038b32140a5decb2109a2464c58f4bb7823e1de2514c9a1163e2c84514866519112cb6596866513e9018e01a80631fc929f66528c8314f92e76417817496ab495c5a04a81862a2d52408c6b90c822a023a2c3ab1d651abe17786af102236ea145c62d0da906163a2823505a60a2c316875705fa0614a0d4745846a1d125bac631249d2dce19c864705de2dbe9cc837e96db3c3492d4b1b85a62c6a56ac7411faa1112564ccb30bfe4d2a364c4650d912b0e806866320392a260c98de694ef) (ReplayFast.packedGroup 6 0x10b64748c2f1191002e053800b0d5625a421689288d57002c05386ab129e1acc26889428d57021438089231c2e249a005c13b00150a3e494834711d5002e1a1862f01020214041909321120a4c147800b0dfe422c84c85e3211e197c84b444d8102020c4748a19119104ee0408085010604ec35c86ab02d61134487896312d22bfc6ae8e4f064d11360b580a706521132359c081124a258c4b48da3129d1aae09d86b901021acc4b18969129e171c35589428d67029c2268701085b0204042807f12be25342168c330d651c06042807f085a1b3c3cb91ff14c91abe226816b06530204042807f010610b43cb92c1065223f4488832712e50ca6042807f085a1e5c37b92c10102020c36785b706522412226c081010a020c4838929124e357470b87ed12461cd40b5832711d504ee0ce83430c5e04ec20ac2890d350d9620a813b06861eda0ecd2a325ce489209dc08500fe020c33d867903b204ec6c583651b2504ee0ec843f0cf219ec053813b04f201b406a8de2882b1afc042807f010610540ec92ef1b1639f49768d831dd9105603e87b7067a225420a88c91176231c33a862b00fe020c8c38286882b021403f8083082a047c6a0876311ea22f4474942d120a0a1c3a186f71aba23f220ac07f0106211441d8843185e1d941aa828680fb01f445a9211090e1abc1a081fd0982187404280830f6e19ec33c81d9082a11341b2d2e706c91abe03e88b50e0221fc0bc86af2422121c3618769067e1fc43d2879c8ed3020403f885d10761da4460417982f207623d2c62f05123f6c3d2883325fe21423d2c08100fe047c6a087a510e21ea43918c6c8fe312fc6ee479d810201fc433884912421da68918c6c8e0322d4469870110991abe35788d3109a1da4380c86b02361d8c3804769a422121c13d879c8d5f21fc90884870ed209ec357879d10651abe90884870ed209ec08f87630d5e1e761a081fd098218743ce87b7851233223cec08303b24bbc20a4769831a1c748fb87a30ed2048c81a476993363ad446b418d810201fc636818d023a266a353cc6d11c516e653a893880fb01f435385b910ae1a9c03e85b912b2238c49c873d823e35022dcc73d0b72234c39787bd0e6a30bc380ca9d11dd16e61448081010a020c53a92011a821ee41ce87030e02266c08e886106821da446784c31b0a2bb433b8c2511ce23742dc925111551da6042808124020e849c088cd07b22372380c085010229d43de87350f721c043db87a31a821b04317807f1572048c61788431066378421688488e7b1cf44a047638ec630ba39ec85111b224bc9118a9d11e91cbe040808514ea45d449646a780fa25944a7894308d2020404284a315ce1ef439a8c2f153a2bfa03ec07d0d4e2a74360862f0e5e241433788ef118e020403f8d7d051205fc431472f90fe02040418a188d4f01f4042808312f2238c4b886a7120630bc6bf87648d4f1a9c5bf88748d9f021403f8083085a354c6ae46a791c601f44bc866f1272020403f8d7c80fb020403f889f00fa238c3538903185e1d9c38686cf10ea31b449c46cf91c61a9c4818c2f0eca1c0c367896d184a25c2367c3410d7a18c433546a78d7a0ce465189490d4e21d40b588f11a9a344419985e10022232c8ab46a791c6020403f893902464bf4636407d90fe01f413d86a710b61b3c0948a9d010605b418a8cfb0cd23ffa36dc56719d91b3e353885b010201fc61787670e1a31b456e884c8d5f2a74431407d851218bc35e807d02fe1abc540885c8d5f020403f86cf031a1abc38e46cf8236048c42646af8f4647dc03e82fb0c0a11d454088be8d5b485c47946a78c5e1af41a0866b85121bfa22bc457042a2872327c64d066917962f2942509e918ce00793b10bed0496009812486f30de46bb46199fe63482207cc8b081e0cca30bc695048642fa2ecc6af0bc1173e10382f08b9b36d46db869a830b2a9426681848b17162c3e0452d897e14b42dd8ad48b17116c3e5859d0ed11576094826926263a4a2a8c129261e2974417807b112d12be7578695095d14ee2018fd512ee3fc2201c5d9245e326a1e8c26905460aa21c8c82f261d07fe2e391288373192419d8dbb1b324ca40ea88ff0bc106162638aae818f192435d85c90d7614ec0ff84bf09be154435d90fb0806168c57a82ff182e19dc3078621021650b40f6855d0722031c21e843b06a6101453187cb003246949b2817d1dc60f440c2824119aa0bc40dc40c783fe1aec1d483b1018e31da1c8c391071610122aecbbd213646b2201c79d04d203b46dc92f30805154628281ff090e1aec25f860f182e19dc310810b1256168c2ae85510b15031e0638e9c8abb1574808458b8c1e0c5c78f812f082e321c1ba455da0a642ac0a180f68aa31aec29dc0c11d3907fe0ff8693182e19dc54f86bb13e507fe60b86bb0cee14ec35d81ff09be17220ffc4bf0d1e4f742a8855d182e162c060868f0d7624ac2d184971d5a0c5c0ff88c31c7a0dd4120901f1cb235e40a482f08b171aec06b892b0b463ab418b8ee51e721414649455d897e1aec87d850d09be1574347858b0b461e722c5c26901da36e4105455d897e1aec28684df21f619dc2c585a30f3a03b42014551897e1aec33b862f090e055429dca9f13e5142e6f883f9158913be2b287c1267111861628ecc88af06dc13480b6882f)))) (q (q (ReplayFast.packedGroup 6 0x7947648469129906760058b1d010202140ce8b970e321c8c8ff8d4711b218b433e419d801601f4040808500fe23244868d470f7a1c8c09d4187810a385a005c00b030e239c0c380fd000e01f4a1688611192082457341878016067403e8917049a061c4b48b970e3a24f43d18123242e25320c3c1870016241419d80fd000e05e40ec419d830e03f4317800702f250b432086b9033a2bfc19d8dbb1b320bbc994817116da09ac2f084350ade3a720cec24d030e01f40ce88e911de2e5c091871d0f461ab20cec28901fa1ae4317833b033909360c3800b01fa18bc003887710c61ae419d8289033b31d46dd84a72651061e0038675030e218431687af185d061e0c3808100fe0934a168ae7033a2d02126c00b010201fc49e824d0ece1c34146cc6d11cd093600586aa830f002c0c380fd172e1c649608c2f11ce08265cb87230f9e4bc42628ff8830f001c03e808100fe061c432419d98a230ba0cdc6290cf9061e4648c2f0ece1c3409dcc6d1211002e005813b010a020c6ae87ed0e6a001c040819b064e061c431419b80fa10b20c3c085010635743f687350e46020403f8327118e03dc0ef8186827701f40058007010201fc041887311fa244419387670e1a327c576400b81fa001c0bc833b0276066c005819d12c6076625c828925b9067604280831aba1fb43f587230e1e30a4003808100fe219c42481df10fe061e08d8186801719bc0ce86cf0016219a0cec873124e2e5c5398c28801702140418b970e3e1c8c381800a833704ec03e89110d9e241a09dc66f00fa0214041813b1222357438183c1119104ee07e84bb000e05e419d85bf25ba04ec30f846b033a258c4a284cd0c7a066a0cec0850106357437b866f058e20543158d0f1e5624c209dc33b027617d42f680fd0976001c0bc85bf25ba19bc04280831aca067209dc13b098a03f425d800702f20cec2df92dd000e066e042808303b23b846ae413b81fa12ec0038179067616fc96e84b1033604ec0ecc87312c607945cb87230f9e13e20cec00710e6258c6ab8b96833712ec25880fd000e05e419d85bf25ba04ec4b184cd128904ee20e84bb010a020c6ae86f71a1e16fc052866f088a0ed45d6881481fb25c407e807d1226001c43a8085010619c409d86d5102a1c3437b8b971aba2594a168978827718b447140fd92b224e40038875010201fc3538081010a1c648ff85b8816b18ac40a4007916a01f41b28006814719ec312833123320444237401d8c8a3bf2004c11f1681001e00480070191002622680090102020c44288b9064e0d1c3b08777113e483c41b400b8b6e17bc33e4009a5e2002c00480070102020c00e88c5014641c40748f231ba9028e0418081210a020404182df21060d64445401d8d7219047e9400b8012501c9784009800e1ae43208081010a020c0048fd3210d002600380090d7219dc317819b033a1052004c6b90c82021403f80831fa63e7a003c00925e2002c0ec807f010a3edc04281d900fe002c0038fcb0412007400480a31f8d001e005807f010a076400e8ec51f6e0a3c10492431ed600247e3827b027611fc7de8fc5122a3ee405a8007160e03962de9250816b01fc042808301fa3e7a003c07f010a020c7cf8007016a154c2bb85651f2a3f2429a824d1f1e4b4c930828d0e9e1b747d6803701ca3c2c7c2804301da1f62147c209003a002c0ec8ec5010a01fc0418f9f01aa034c22741d9803a0824147845903b20a42147c009003a0824005828f25e22314149807f01063e6c1998ecb262a0ca2199c08300fe23149218f671f46468ca45847f02750ca6912802902064c446cb841e85270344303429180fe002c0418fa700124ce47d1801d0412028c7cd428f803a082496881d983b2002499c801d0412002c040807f1efa3dfc7b980a38d4a04ec4b484c712bd002600e82090016020403f8083001207547628f6f25a23b342734009841200740059405237618bc042807f1b263b149128dd90012009c31284e900fe02140418f9f01aa117c22d9453051e22aa00ec00b04120a441a1829309864eec040807f010600747b790af036a34fc4099391055a4b6200ec01d02ce002c14883430c5e37849dd8e1114a2028c027887c85274eec746429184120a441cc8425072e4e42148c00b010a01fc7e1428f9036096c7ca4209801608240b58ec50522247c0b58ec525ca2fd41474291897a0d0c0b581b308aa106c133828f897a05ac2598623232d08261048c7901122eb414782910102020c47e8a1915d90a46042808318a50a3e042808312de0b1c4b94209868618bc10486b90cd50826005808100fe11341048f7306520a3a104c44d0d5e0204041896915fe2d0433783270c561eba09dc90b129a0d1c479400b868618bc00586b90cd6082409d808101060a4c14888f514322362148c081010a19cc1488a748527020404188ef1432234a148c7270c521b5209dc2090102021409d88f912a6237461787670e4e29d4498413b8412002c09d80a706d61ae43208081010a020c9fb8d7b210d082600586b90276029c3178081010a020c14993f7210e384c70a829106662ed445582090b6a249a199c62f0276002c35c82930102021404186b312a638a44b542938686320414983328d67029c3148081010a020c9fb8e15102a0b1c8ff893514ea2552355cc2f11cd) (ReplayFast.packedGroup 6 0x6e405181110d16327421d4265872e0d6c2dd85270c2a201417c82330a9e0e741328af885f31854402921905f217da1adc35b0bed0be617c85ff0bf24e5a22dc2ef06722dba0e0c615100a486411986b50c9a0be40e085f926f608cc17c85ff0d6a2eec61a418d8bee149c17e818c88ab50dc7ea854e847b08f4795810888a305d49b480fc838b18c40e2442d885a1cca003c00708a1113e00386f8889b001c3694435800e4962216c0070d8d0f4e00383d2884b001c36543b5800e1d2a12bcf1101ed07be3258830821f2c6c56b407f934210942d4807f03de161c08789751fd5043e2d481ef021241b41da85631f6619ec177864b21f2095c087802c884b15ac87c864b05de19ec52e8e61026e4f4c883407f8cf60bbc03f895a83df192c9a98b1905be161c7428e871aed01fe0f7807e883b192c2c0930d0af5106e798825a882b137c0f6407b8b7a01ec68e40658d3a01921b7c1d525e10db6331910684f333f46898278866f01945ae8b650a0626a45af836f04620f945b28ebf066e16345a683cb082a0b7c149836c882b2b9435c8677019620445178afd02364c043a992f11d9a13142af436d86da44621b7c20316c90d964d48ae5167e2d349118afc866f0d945b2823107ca0cda1b2cb6528b60d5618a820280cb2cfc11883a50b220f940328600866f190475d83151dca3ce42d2856719790ca66828f3718d50b1e6078ceb1896334c91180f684d7333c9998aa684632d941638ae504620ca41b28355082a0dbc59685bd06760424723823d04760cdc3248d99123209ac3a2825b06fd0dbe20a833b01120dbc96686491b32389c3cd436f95ca02241b7441595ca106c044841506dd106e57282c728de2cb408482330836481c40292190d6a2bf220dc5bd0be61d5c20d44158b7a003c32a88052432105420dc5f919ce0be411991f2882b4914555933319a1103e35d86310cee063408486210c2614a4910940311490d565b2823106aa0ca21e0c0c1018631ca1aac355001e503c7f5435589962b941aa8a3b196d0d562c7835513820e6659983a7167d0d5619d8d9904da46ac1aa833686cb0d9457e8397801e52221b7cc7d1e364b121b5cb9d2669084e32482ef04250d9609d86bd03710d6608f80f686530ca45b2435582ce1612194c2c716c508c65b28ae5058e285c118800f05261e32118cb6515ca0b1c1188665192e0ca461682e906aa29e49648c7c86ab132c7c48e4d02110ca626583278c620ca2118cb6504620c9a19bca2f26662cfa118c63106522d8c57e8ee50ffe192435e8337152646c493f83750d2e47b431886770b3608c219bd0cd240e201490c86b5046604240c692d924410ca609d80c911210c9e5b18b5d24562082163cae5058e0ca419343339a0e222467f432981ee1ae43208b3f023e3ccc5ad88890ba2109c5af858716ba1d64915881115fa19d4174851b25922ccc63c8a2e864f0b1c18282c713ce0c9c1828c60864f2b2459f43059d760c542ce8202858f1ae45ed8641058e31f44f88f331922132c28182c717b631f44f886b90c823ccc6488b21244623dc61642038d7219042e48203199a32f2163c4cb0d72315ca2d8f39062a23ea149d38515950a4608f8f16851f0794a0d428d84fe0a0c86442819c1e37a414090ce85134fcc094428787ca4932126c00f1329082698b913483b3168c73c85a6833b12ec1b7418d9cf204220c5c6bd2316175406b418783d62d020bcc34101a2058c42f81b1036611f47058f3482773b6c79c8ee50ffe1924361833910d20bbc3ee801111864ada07ed25302ea005420740b5814e2072042d2c90c0a4a2a041c69708723dd450381b6800f22bc003800f01064aec3f340838ce2001c3138085010616dc2fa8b9a80ff0bbc6cc86c5066e1a34786944080fb48b469d400b85fe4e62003c00b027601f400580070e3a1e8c46489092512242a005c07f001621e203fc00700fe020c169828706aa1dec1af81df106d02063ba931e800f001c42d400b82f2002c003807d0102021403f80b511b223244308ae711a6119c0f28ec8816b062c0bc80fd016a002c03e8187031a048c97f876311e906364978b4112121cbc3d98b96831702d40bc80fd0016001c040808510e221ac53a87bd0e6a30bc43181878d7206e20bcc081010a062c38c91ff2582061c07e80b50d721904005862f000e05e446c8c2f11ea0cec70492cb1b764ca42eb8f0d060a17820c5c00b000e020403f813b031621c446c8c6d125d04ee003807d010201fc432813b1191062e003808100fe06740c5818d03be21320cec86110d61cf4419418794ea128c234892c816b002c0038081010a01fc05a895f10ee24f453a87bd0e460a3205ac187016a06740058b41129e0204042807f14ea1ef43918c6d15cd02d60058b1d0102021404180b50fd61c9c0ec82091c52002c0428083058e254a104c00b01fa1afc58e80b50fd61c3c3f68735000e05e403e8081010608244868327185223d4491833b1a5508260058b1d016a1fac39386f70102021425185f1102902d60058085010602d46ae81d9810202144aa84a5128902d68ff81d9016a24d20ecc085010635720cec007010a020c0ce87b90e063574439419d8016001c4388081010a12944374187800e067443b8873000e002c0c38870833b01f40058081010a01fc0ce895f122e)) (q (ReplayFast.packedGroup 6 0x2bc1a18125027603e4347860f0686130476d86770d76165432485e100923a744f982c924ba4c2c0a040f9815e19dc03e86bb0686049409d84c11db616543248a9f009202bc03e8343024a50b476d810907821aec000864d01ae05641658bfa80c7018c7fd90e901f24202031c1650396440c79e8063219505968468f2900c641fa09dcedb0d7650b487e89cd021231ca092c4c11d2902be03e86bb285a185440287a10ca602bc994833d1b7613140a881250c921aec2f085c302a2185440586d7100a194c007942d000233942f38a1f093e4e12092c6770d3a04941188ba5175617a49438ba108322eba092cb8b093d01f632486bb000204942f085c30c2a202c36b8805001e50b4313807d161a24dc6fb8ba480fb04ec03e86bb024a4ca4262807f0c2a200c3d58805001e50b4313869d02ca05a492b893704622a6492a8aa882d31854402800f00021aeca1686270c921b44672867317a505963138165115a1b4203ec6bb0c92049409b8049285a103c03e922082cb495c5248a4524aa28fa09dc615100a50b4313813b0da219cc1358c088277049400786150d7650b49678001100a202c36b86270d3a1b4470f867304620e942f39337161904de2fb82fd037504be49f842b274a2612092c109015f50b405741098002193450740fd85de1f4a051c36d0dc502661aa8ee501323aec2b38f3881330c541858cd726ad00f670782811f163ea2000c03d0002026419f86bd0c923ce40518c931d3900f60008099007a2dd42808ee4807b000401e86bd00fe3a7a04cc03d013202be51d89f481330c9c00040498b92117c2f04011905e02e2000c001068200f435e86490ffe3b9479c80111cea07f4815813b1db6324c6428109139100460008341015e004401180130c2e3a52008c0af00023b9402481f31e7207e4008803d0c9a31fc08c8ecb0b4602e404c87f505464d9c205866d1a15012605780011e723b943ff8649068200f435e8e63220a324c69281d5215e02e4417930f009204da057c615101a1cac40292191dca13140008f390ffe19241a0803d0d7a272406480af01fa4414649810989860d0493f812f147a027499193f881fb076c27b40af956602ba000c001001e00f46944001807a0ce4084800123162da49ea81d508a100060848339000200f49ea89c9024a03f40ba9439004e09cc0638e8a824b04249ea83390d7a3f8a084c6bd007a04240b281b882130ce401e86490d7a382474e409981321fd437683bb1a150236a0786d0800300042ac84cb126614ea000c64d0d7a04240b4817b00021a5c08481690046004c043808d048a46cc0dd40018c8e1af401e8169236e3d243338ee5001e15640bf8087017638cc1ba8125064200020bfc10902d2193435e817b83ee272424790fa82d304244e6918b067e3b6c46180d70046004c30b8e7b14d2395a0b2c9cd23162da494988c3240902a60548c848213191c2ac803d0c9a1af41ab8ee51e721314084817b1e9205a49b59073045a05920b4c6bd007a15640bd81091dca462c1ab816882f73b943238b731fce0dac41a4169898a191c3268f4914720596248800f229241bc84e831f221603ec57f80f7056e479c9a241099dca1ffc01e91d28153138472e403d807a0424615403d8682059477284e509c60424054864d0d7a00f4642947f03f2035c0c5864902b20b2c2d1832d196a02e4a4782150fea2a4463b80511a1500f635e8169278a02a44e4803d073a0d040b28ee5001e1394084818b0c2a201434287d51df22a843c741698682059464a83410152272401e84bd0c9204bc07591f1036e05a466e4165897a3a52084cca3067250b432686bd0cee19242f0800f10d20bbc77e837f16de09b436d83fd0ae902a6318942d0c9a1af40548109068212f47c4825902fe05942a2800f019232d4987848d0282070422b899a821350b4326848d0dd627d2054d42d0c9a003c0848f890b7604a405483af092605ec9389027132218dc328417b815214fc084864d00fe0762054c631021212ec35e85bb1f32193433b819d1f123c7ca168fa10a9e187c3098527145a386c22185c90bc2116c9ab817b06c200542ee8363018202a47bd8df11441116e08485bb0a9e149c31086bd13e5110ea16848c872f2d049118afe86f3186407b40af815e2b9a1adcf1d1e261a9478c42f9a4462c32132c59f0ba108f61bc875c84770cf496e41ef89e61ae45a08a6f17a252144f28129130208140f08da717ad06368e086051a7904de2e48bdd160504c6177942680ff0d6c051818d1082192c132845b0c9a0c5c326807f03dd028e3258527047a0994947863105de04dc39485bd031a17dc1ad8089026212fc11d928f067619ec17786250146465c706879b02224d049e9844284770bbc33d86310c4a2e1408891aa830b171c66841378476260a098c64d091216f433d8089038a0bbc19d8615001e0be41cb8131026e18d40c2846715162a6436c882288cf495c9228cc6830b2d5454d413795464ccc665413189ce16f433d8089038a003c0988b65026e26dc8124137898e04da098c4e70112003c09884cd026f2d540c241318c7219ec31882ef0c4a118c30a88030f5645f42428d4324ca04c41e185c30626465c0888b85193a04dc25b439789ce19342448b2112ba29f481287e51e350be619d85bd0cf618c417786251b76) (q (ReplayFast.packedGroup 6 0x10ea045d0f9001b0034009808b0046021c7298e328023361c57f400d8022161c16786910c121a4c343862f0d1e003409d8129027e0d9c69985cd132a26dc3aa89ce827f03c43f4413b801a04ec31783171d4504ee3178367027d003634886930276003402ac2691d25003609d8145001a356407b8e2102ae07da006c011027618bc02a8631001a24ec07b8159002204ec318862f12760c5c0b0858702ca2fdc6018be91236147457641658c5e2d245ab8b39023e1194a008b7a82c318c4349862f19e6336c60c91bf24461e7c62791ff0426137469789c4801b05143178055062e03dc318802d0172056400687930c6a18c4574876d16850036318802d0f2618d42c38161239200343da832b272a2dfc55f41618c662af20acc9f91b2e38e46b98165028e37e202ac05501ed05163488693247e308a02ac16100a904ee008813b025218bc0a289951a9603bc8dc8dc8828b04a4348868f01ee081c6a580ef02ba09a46dc8445037504ee0ac80f702521a4434986870d1e04ec6d285cd028e0c0c6ce413b828a052409d8e2a82b303dc03381290c5e05a40ac848d1c7205246e441698c12183c189415980221a4434381290a2e0fd428992a50c6218bc34781d726ae01540138015103e0c5c0b482c508be05dc64280eb041602e44ca815882d318c430586090c5e41520b2c6910d2638144f641619ac638ac34886930d0e1a3c0b2814903a61734080828880ab38ac34886930d0e1a3c6b1816502921dbc2e640118c5e004499f816f00a904fe0fe8ea8802301540b7801100aa003c71e813f1d7a1a4431886930d0e1a3c18181410ede39bc00a882f092e0aec8ee8e591af20384152401180aa00b416786910c621a4c343868f262a05a400786151d7a38f440586d7002204a424b884b136e04fc0eb8eff0d4a4af2008c00f1c7a1a44349801127e6074c09fcdfd031603da008c00f1c7a4c543188011105e058409f90af1cb237f40c582f082df003c756416981a60344304860f02dd0156304860f02d20344069931500aa05be1b3831b061d055e71086910d2605240ce8dab03a604fc144405582d205bc98a86930d0e0dcc318862f169203dc6c7811f12564c54348860f0d261a1c0ab907302e2157409481b702f2072c980875b0e422dc45ab853500a905c6318862f169203dc6c7811f1b85055e3178631169203dc6c7811f0d221824349860d0606074c0eb813f06fe4fcc2598b05025207046d08157058d05be31780f70d221a4c343868f1c7a062c6fe81d3027e4fcc0948995092d05a631781b90c6205bc49d817101ae0b8c0b987ff02d206e434886870c5e0f5c9b190011ced05ce31780f70d2218c4304860f0d261a1c34783671d5a363c5a4811f0b9a4d34187416f8c5e03dc0dc86910c621a4c343868f02de05c4171817306ce3ab47248d8f169220bc0bd417382de05cc0b8c62f05860b6418b817082e718bc07b81b90d2218c434980d703b24c0c41782a3261e308c0a08173132a05fa0ecc6910c621a1c3178e591caa24ac24683d720024d8a0b7c16f037318bc31880bf018603bc07880eb03b20b6c0dc81f301ee24ec7108d5903ef06740a4876f1b5507ce34886310d1e02e422281f305e2003c34886930d0e1a3c6bc8e3d0292051c24b93051bf907ce0078e5883b303c407780bf01ee18bc18b8e2b14b605240b2876f26b5072e3178b04838318bc51b416f8c62182c304862f24fe0874170816f0c2224aa0b4c92b02d106e63188e41190a09020dbc631036e353c6aa8d591ee2223a0dbc631033a375c71081451ee236920cec6310292051c6ce83911bb505960b28de483171a4434986870d1e051c0a18d7923b6125a0bfcd4b028e36920bdd30f023e17320b9c62f1bfa09346ce41718c12183c186416f8c6218bc7fe41698c5e05cc6988f0282cb358c0a38e2a82b324ec6d5413b8606375a09bc3470f0d049608e8b7681f3130407c41198b9637da084d3b50fed03e633d823a815f0b4c7d840a58d764ca476d86490bb1023606f828305ad01fe8109137202d00b603e8615100a4864313808d00fe192401682ef11660004326868d062e10ba046c07d0c921854402802d011a0cec2788b2306fd023690c862700ff023436840498cd2417a016c07f00fa189c0078615100a2034395802d0bee01241378ab4809300040248b55266649e4586402d805a132c0248615101a1cac40586d7100a003c057402d80fa04dc03e80010c2a201490c89f5011a00b4327408d8cea17fc3388bcb0ebe0bea016c64900fa185440286530c4e4a548d5802d01f2029408493290d1604940b7808c814b192403e8615100a194c01680f905de46ac2df86270cee4b5c0ac8f0d0d0e1a2c6e68441014a343c046402d85de383413691ab02a24a541f2869d081a00b496b84c5095a1284118402d867616fc22c813b0232027c97b8d1702e2338c016413b8cee1d340b78687280503e68d592950c9201f430a880507ca1a7407c810926521a2c092816f138608c2092c5bf060e0462084c2ef23564a542df86771fce3c3408c809f08824a4434885750f3503e617791ab0b7e185440287d5001e01f4324867725ae056478686870d16206431240af8c923b642f28b4080fb185440287a100fa2cd44fa86730bfa19c417a8c0d26fa285203ec615100a003c8bc404980fa) (ReplayFast.packedGroup 6 0x13cc99685870b3e0ccc6cd8bae811b01a45b18a47001e08c44d0805d11122aa40008a7114ae172c21b8aa70117167c9964069801e268402e8b63111208c4000823500d22a9c5388aa90c5218ec2e5808b14d60d1c8c6408b96c601a4000805d001e26841188889155208d455385890d7e19bc0388a830a362a32034c00100ba003c4d08889090e08c40348bd31816077c31d85cb17722f1c19d864509d62c8c3cd40698002017400789a100d208d408d862d046219bc03581df0ef20154622406b801e08c4337815680d3001c02e811b0d7e2cfc5f28e3f0732228457e4055973e4ab2007c05500d60004067800f17a6303c5f781df219a00b46a2920716ca201440693090e361c240c4814b038603ec7c8815e801f015494b800f073a0154067812900d60f940008c6b19a6077c7338291279e516417687050f52052c39181890386057c388927b2352123c7f78e1d00d1003e0358b6300aa033c00090cd005a2d943378d391d024a9c402880b101e08cc39c81bb001e164c9bf9449161a30dc5d281df0b7e0cec1af8cd1030a1ac2007c055019e433403592a704660f940dd800f24ae41b4667405580d6295c5568055258a2a32035c06b145d01a614887050236053c034814b029a0f9475a9223196604cc09a87a905d61c8ca2b815f0e2210941bd83c523964062035c12915ca046c0358b3f1b96521a035c00100d628bc0ef8b1080d72d34572808b00ae01a4035805500ba13cc0008b11145e0d9459f8319237e32cc1488ef308ca1e7c3d4860305d60bb438287770f5a1c8c0a58189026a057c38887170e26109437983c5073e0e1c8d3844b09aa0f4c1a4835c8117001c000812915ca0154806865d0cc60f940a7870524320bec173808b07c63c3c70e8e2300fd022e1f28085a7fe3fb202ecb5b010a00040458bd314e2309c02e8b65005a31ac0f78123017a318202ecb5b01160004538805d18c1022e572808516b628bc0f284fd0f8e486457e90c7167d02160468b65010a295c337898b257e2a32042c08d16ca0004045808515ca18b408b8c6b17320bbc0008e0d022231a412e8c670b8e1474292411796b62b94316808b011a02145b2866f00020bbc0f2815902c205941a58349232e38340a8825d0222255c68a85c704de14944b38329104e17d429085230242045c16a84cf0869044600382ef1c1a09b48cb92c70b7a4a3c19d867b0c8a1e6c1878b2310b2256c92881111ad10596337933082c307940b0835f0eee09bc5d8416180020a4a0accacb16ca19bc1778b5d0a0e066c37b8723232e38340a8825d15ba4fc450a408596ca19bc000808515ce2f4c147862b17dd0216337862d02ae0a3c0428b4082af00040428b0c811b2d6c045815702b202340f2816128de09bc68a4161800e1924177867b00023b3497884c509f21f3c39c835f052646ac706879b102215bc5b6408d94ae18b404641598f8e49e4517415780022c42045c0010c4e1854402808b02ae09bc634408b8c4e1854045880482af1854406872b100a189c13784fd03ca2aaa046c26f1555022e1378d0280e3001c450400180e251bc5b18615100e00044cb8b6480e32a741b240558236047c546400d8ea648648be8777123a1aa2003cee7001a18c43178055000e4d8c0464007800e100487c4055800e18bc1fb848e801b001c31886930d1e00340218241103e08848d7400d80aa001c00686310d2618bc3478269055224ec72840559d46001c02a80ed001a1a4431886930c5e1a3c1e882691b720c5c22289c880ab00b42e18071098a022c00781f100aa26da045cdc30252015600386910d260152038c0710c5e123477340718d221a1c289406188ba1cda003c007001a18c431781570aa6022c0308d5f1ce6397c92082b524c21b7403883e5086616a474d4071801a18c43f780711c8a00bc019882f025636c2030c62f0116055c2a98007001a18c4349868f00c20904417827b037e005c1068d6d248239a41578a9525a649843a786dd05ae0d5c0ac8071006604ac9ad408b82c24d04110881f00a200bc0ab800702ca35b43478691088a154c3188e691d8610a41f2808a82c3003474880619ada001c73481570c5e394401a85530c6241dc93086dd00c20566219815882af18c43178156800f18c4317800702af168c046c92b1ddd001e6b6815702de05640b08165011a001a0acc6310c5e0f940ac408d82d218bc318833506ae09042a98ef71da63944159803500c21b7437287830ea20f3c0468edf14be3652003c62f0c6205bc0b281570aa63bbc2b385a907ca001c769416f82ae15ac77741619ada3b4c0ab816102d3159c777416182ca154c318860b0c1218bc2bd85a907ca0584003c00d24823bdc76182b3000e3a8c1818eb7039237d20b0c00d0d261a3c0b082a914be394476f8035165601820b2c00d1d21055e0068e910b0e154c6b685e31dee15dc76983eb1342101c0ab816180a24de20abc00d248218c4349862f0d1e394401a88251dbe297c6ca82a90506095449d4145801e165a09dc7f52395022e157914100c10036045813b001a18c431793250b4235e209dc00d02ae126c348868f028a04eca3941458116003431883b7028905662d48eee82af003487c800d0c5e055c2478efa82af00344d0862f07d6123c76b4145801a2684317848f1d8e0fb477d413b9422))))) (q (q (q (ReplayFast.packedGroup 6 0x28c01cc3b700a2380c25f85bf174500860948007090e268413d80a30a8e1504350902d00fe26442c68013016e07d460f80391f81004e32086771db6042a003d42d000e004c06180eb004212fc2df935102e500860108487000e004c07580f101de030c05f80a91d7e1e9c24d91cb0fa22ed401492e50176130474440bb890e2684a1681750176198c09740bba85a000404b884b04321644792894b03a502a601084871342001c00980f101de02fc05191e119ba05041bc40258cc607b48064021800e004c07580f101de030c05f80bb08c21afc5ef886d0e761a641538021050a1a6411d402180423afc3d3822c8043268443686bf21f650b40008673189247840938e710282060468d8985130e272c4c44013800e1184009921105c5004e00380130d2a1a6427f90bf267200840698d4880431a5434c90bf08c2190472e931501ad004e00984df0135004e24389a108c200840098025195a472c05483b9014502a60d282e28043118432080d701524c52003c64100420a7c003877301e750b42708414800f03cc4e980c117be008400340f38c8203cc0dfc5050ee503ce0df802101e506fe060802103f20a7ca1686410cee1afc0df815903e106fea16848700ee006401081f927fe3c0405f8e89002a05d423780c10c8219dc34b8dbb037d074e4c9898f130e12744c2402183a6008434a86990542274c76d8231046a137c0fb423180421a5434c84bf09820a841e481d30462030411dd42d0c82389c33b837f03e108d6a0580d684631afc444822f076e08b644489a11e4231242b28ecc83db4e9495541d38042027e27f809b8c821dca04bd0211e763c52022c7c101450086022848713421d044e986410cee1afc04d812903da16fc04f8c17012e08b4010889d1652074c20b422d8cc6227410141ed93a6011404d84870e82190435f8c1703b2144c26f81ed00960edc8f085bd1eda050433193a501ed07b64d080a30fa23afc87e89a1014619dc320818528ee04a42ee8bb5085203dc1038ff31fd1076604c89fc8137121c3a086770d7e032c04d8c79076e018e24386410d7e22744d085a50ba61b8a022c9d30d3e138426f82310182227413486bf0cee08b4065869f09be138411880c1285a19040f680451e4216941f2817d0f0a484434e851703b2074c1d1835105fe03dc0318a12808b1afc022822d0cee032c0be89d3285a190434f84e109be08c406081ed1e42484434e889d0b4a0f9495283a306a2074c07b8ecd14260b2c031423194c621b2116d2110d7e084a112cd1b01ed084e8da851683f31a548bb40079db650b4320867703f246ac19d88111d9a135c00341f9853e07dc26f942d0c823b6c0f680c10cee07c20fbd031267107ce2de85270b3249442a587de81fb19c40c64007800e03f2052c007014907c6003827883df001c2a841e9800e27aa0f2c007044907660038e3683af001c6f741d3800e2a7a07fc00701fd072e0038aba8383001c6de41bf800e39920ddc00713dd06e60038ff48217001c08541b7800e517a0d2c0071e3d06760038de08317001ca2e4189800e1f8a0c2c0071c4505fe003857882f7001c2ba4179800e34220bbc00725a905ce003837682e3001c476416f800e24020b6c007112d05a600381a482cb001c3e64161800e33020afc007273905660038c74812f001c04b4157800e3d7a0a6c0070fc104d6003829a8267001c2b94123800e0e3a090c0070d35045e0038624822305b4533811f149902d617f8790811b3cfc85181472091019600389ef03fa020a02ec007098207f4361833f0b7e01c405a8897014e42bc69f843f04863f7a00dd10713410006000805d00365184088862d00ba019400d8ebb0b0e0004046895106e218fc5b2408d80ba006c18a808d1d4a01944d08121022e1fec1d94121822218b402e801b1d76161c36086450b562d9208bc72b09fa006c000834100ba0c543608b8e8223000402e808d00360d043608065062a268446d837116ca0ecc3fd946106e61cac61c8ae680cb000402e801b1d76161c18a86c1153a0d0403285991816311c3168675047a5184680406596ba0174046801b1d76161c54e89a100ca313429b8b3e80fb11549ff869500f9033e1a184ae811b017404684872422006e00d8b10811b03dc1f282310036033c5a6808d099a3192067cb4d07ca08c400d808d18ca2f4c586863d105646fc35b811f24461e8409a88290f8e0afc27b8453069e07a4123844e811b0f94118805d153a0c54a338b3f011a20ac1cb8ae6811b023491185cb181502362e58c4680d3121c275401b95ca006c07b8069011a19bc5c98b3e817b16344d04069817a2d6c034808c817b2b2c05e80cf1342006c046800116c250cc2c885c709021e2459940cf80ba22240008343011a033c1a3801d15f9033e02e86bf0002121c44484c1011a18b45848510817b14cc00d408d96ca019400d407d8d2e1872034c06b00d227fa035c66f0c5a07ac3ae40698cae283200dc06916ca2d7400d8b4d288e2cfa034c05d0d7219145ae806916b6006c7998b3e80d31a7419b805d800201f45b14001800203da007c3a513410006007823127160004046805d00d62f4a02ec0bd001e02340ef8069134201745b180010c8a174491582930b0e0d7c3bb87d5243214e48fd8ae4817b003c118808d03be01a45b189a100ba) (ReplayFast.packedGroup 6 0x3c92022c1df02362802021ccf301ee30645648cda807b02046f540258ac615a408b4021890e2684003802107422cea010c0f7090e268400380210bfe2d644e58b3a804300840038b4a8043001c9e88af08027028c02186630d7e004c28984bf0d063bb4012800700420f94700849b025200f42cc83e10382035480694790b5a273a01ec3e51c0200f2021c6bf00263bb405240258cb21974893402187ca1afc0098513097e1a54776800700420f7c9e09251004a198c01ec129201a26dc4e7821903fd009635f80130a261a5492884bf1dda001c0948097136e273c42582190b22171c8ad402187260e549c8401387ca008400986e30f824b941bc402187ca4d5c01480448027198c1f280a30f824b9412b40078042121c4d08025007a028c01e80250026008404d850509be138424380070f861f043e8802b00324b9411f8a2901ee10a47f98262807b026c26f84e10042121c656803d08c2407a01ec021090e1d0400380430cc64764028807900ee00f4060801704e5014601080430cc6008424387410136141400380771e02403400a805112f9010e01084870e820094009809b0a0a137c4d08007285a50dc031806100ee3c0400a80190086107c0d6818112fa3d3452040638042121c04a406180c2018c1f3911321ba0a0c7dd4063a23e43941418fce80c33efc88a828321bd014602181ac804b008404d8487002647849ab91550a0a1c541bc40138042026c27f8505090e001ca1686bf00260304230802500c2328406e88b700c646cc34b85bb227a380c9ab90fd1342512c028406380c2026ca16838a80c300940098021090e026c27f850509be2684003942d0d7e0184105843b25c601fa030c0c11342190434b8e091e92018424d8d3b003201d405140618252268428c89610032472c05140258026030401084870f2a026c27f8505004a018434b85bb0c3a018a03fc49b014501860128021090e26849c1820b09361d0405140258042026c27f85050cee019404181b701f200940d4801301821afc01084870f2a026c320800709fe141445b8ca1073a03cc23089a1285a000444e82030cc601fc81680f702924dcc56393b3168e3c1c57c40258042026c28284ff010650b460e40138042121c3ca809b09fe141426f84e1285a035c009809d004a020c60e4025813a10f49048acc8027004c01280210cc6001c120812921b6173c8064025804204a404d84ff09be121c4d08061014a328401240a5825202ec04b4061a85a1c5403b909b0a31014609480010ce601fc30c899112fa266c4a3858d02122602009c5bb00a2004c010809b194204a424389a10a5a009605d807e8027008404d81290a0a121c29f801308aa0092028c5bb0042026c24389a1000e22a492892e30f86028a01fcabd023e2b1a010c7851e4200fc76d86410cee3b34010876f0282042c1808015005214fc2b08165018e0efa010cf21007e0ffc35f80f70042346c09484c10a2d00863c29211000e4bc42628ecd1e4200fc010942d0002190433b86bf0a02381c028822f11ee150c0908799068a07ec0798c1d1be22b14569948317164652028c7851d9a3c8470392f10a02076c07b9211000e170c0108587285a00043398bad00a2438c9a18061018207ec0d785a50dd2159c4e38abd0bae28248c140618b86161c030889d0b4901463c28f211c0e03dc2e1803f0042161c90880070d7e0a14030805107620ea463b89f280a3076c2e1839d285a00040288bdf03f60b247128df115a62b3c2d88ac480a32eb4000867300a21ba43668abd159e35ac5104051962a2b6c5138ac1023614f201fc03f1e421afc05284bf0152143402880b7005200640958ecd1c02159406340a5807e1afc052822f084e3afc05440a5a76a00fc0108f210b0e1e149088007285a19dc35f80a5098203dc16f8edb00c21a7c26f80a90a2e468c05b81fb00324b940c48235015a142a052cbad007e3c842c39211000e50b400086730152468c76d80a503b202c42878019016d029609480bb1e9a2b143fb8b0a80c30a74440888d1766229a01fcf2100424844003942d0002190435f803f07064ffc989859f050a031c47b82df0cce01846f88ac524220b7c88d8cf1158e12745504043a85a19041b78e710a5e2f640ba403f8d7e43ec43686990982143c02180e5000e00fc09480a514c21bba072c015000e01840d7842700ed018601090e2808721b442a8f211db639c426080070d7e43ec01f80210086167c3778060808721b428786bf21f63b6c73884c509821a64003803f0e76008478086ef008601860d790e2808750b427d8007007e008490880010d7e08bc2a782df0c4214ac19882771be2292c52088d11491008679080070c8219dc52e922d0482151c02880a9042a05bc82c886c800f010c01080071e4201443fa80b700c24ce205dc207255502de35f858a80a31afc11784271d7d010e01080430152001c02880211e42151c121942d0c8219dc0f240a9989210144d04043800e50b43208677008607941218427286d00860038487286e008204fc3431845008624380211d7e27343d380e5000e121c0108ebf139a04ea010c641037e001c33b86bf004213041a181351845008600386770d7e008404f81348043001c33b942d0c82079424389a10042028c28180388043001c33b942d0c82079424389a10042)) (q (ReplayFast.packedGroup 6 0x1a4039418780fe01a40c3848700e73c0403b8079201a005405f814102dd01a603f8ea727fe01a4009807f27fe4c4c13482051e4621ec68f883d0b3a08a202cc05905a20b4c04986e700e6071c269815a830f13ac03f4127824e2d62087c01304821e4c08782df21ad049e5788ac901ed046e57880f71696047c07e8b7c819b0e9c40440999c6a4be200cc7a70936472c00c83931ba606dc02e404580262b843168b0d025201145a08205030e03dc08d8da723a1011607b801300fe001c570862d161a077c08d8b4b0cde1de457c93a100aa0114563402d80262c3469b8b40802701fc18a80130176004c094900c802701fc04c807f153a01fc1a080130c5a1b0409381fd01ee03340168ab7186907f607b8013005a30f408f80fd18a900b6093802d03b619d400981e98c5a1d72093c02d03fa004c5a08aff05d2049c50d8cb319dd049e01681fd01ee004c5a0862d023e4c048fb8996819b19bc95f8012805b01fc360834106e5004e103807f002607a45f08127005a266c0668ae703fe2fac415946708e507a603f81e915da049c01680cd15ce07fc51a83d9183507a603f8aed024e00b40668ae703d207fc51a8bf883ff01fc182802c83d32bb409383a708ca504a093c07f17da004c5f1802d024e0e9c1ec8bfe824f01fc01692111d76014603f83fb196100b603f831500fe01440949211091600b4093900900263b3a093c07f00a204a4908848b005a004c1db8cf715d648bc57181272015014603f92110916081c6ad401380fe48440ff805109160c5403f84c3068207a400984da80a301fc57181ff13360334573805115da080c5c1820b1712171441583051719082e218807e840701fc0668ae715c607fc1d68bad15da080c13788271b5e0862101c07f019a1b040ff819d15da0f1c10184311791080e03f82610b8e082a028c07f0d8201440b641ff80fe07fc10183d900fe266c0668ae717fe2fc452c812504330c1460d420380fe080c0ff945b15d1080e570807f2422080c003848a840718ac5788aeb15c619bc23285fb1a7a00b457341ff83fe080c511807f019a2b9c4cd8ae3024a082e1828af0840f0c5403f420380fe07fc529831500fe2fb44cd80cd15ce519c5f9820318be2fe2101c30500fd07fe05081ff001e2b820ffc07f2422122c0168aed1df21f6c390847915c107ee0b0851483ef013c82641f580fe51945b386631eae051c834405f80be026a0f8c0a115d107b605e8aea8013002457341b78936472c0d28029036d06ce09781351e9d055e8b081571ead06960d981ed03e204bc0d28f2683e3453424c909083db3d54097915083d33abc10d41bf837e44aa0f2c0c727d9078e5a0811f01fa2daa0ecc16119b9061e586818703c503460c88204812f0c74054408381a2484a03fc09700fe020a0e9c00f03a507561a3866f0cfa04dc39887350649028e2e380a280ff03dc08f80fd00fd074e050860080c70edc24d838900c507465a984d11a4506fe899813b1e8506ee2c38e5a836f073447041b3a12e45c424c916883633c54810813b202d060e7da908f030640320d7c1d101dd06967a884991ea9060685c90b5093241e20bac707029505ce63b811682d7116402f4111867a0cc41978151018e097481d40eba726354204dc16b2259023606380b701c9010e08880f6805b02ec36184c103fa144c08a86c3103a00b407593c4805b045440e8d5b04d20c5402181fd0d860d041ba82e1022a13040d881d5043a49d40dd8173058a0b0c40e8dff1eb2381407b88d5091e0234325802c811b0d041ba8dff01ee0c4c310857d005b026c04b808d023e00b20b9c6491dc505be8278143215105ae8988499211d0276782813b013905762c3932d125505161f2814482af0fa44d0413b87d6268209ac3e7134104be1f689a0824f0f2c4d040f3892a11ba077c49509d90006259800081cb12d400040d789520002063c16b000102e62358000816f12f400040b189720002057c59d09dd019617f8064815b001c53d40ab8c521cfa052c5270c9601d2051c0af068e17b42fc8322813b02740518f9d04fa3eaa051c28d0e4902862c889a0813f100c4d0409da1923e3413f90d2805b00b45d3409b805a34c204bc02d15dd020e0168b488103047c71f407f805a2dea03dcc71000101d633d82ef022d01b60618c98805b00b418489f480cb4e3411340638b7e11041de843a80c30d2c1a68bc080bb12c40004013a422268434b86950d0207f4032861d0025016e1d089a080a30174340834100c20aa4134805d0d020d0403082a126760aa405092af0cfe09ec211841300b60abc1ba867906ae02ac03683cd1bc64d8493583db00a10186340805d1fae0d0433d80631fbe018400b92fa80c709a412940618d061a0433d8fdf087e06ca02ec25302ba19fc1a0821506e9014622383b480871b0c02182590982186c03d84c103fa027c14a902a808740ac02e8043108e19e49b0806c8087014416d82d9098207f41a08157053206cc030800102a20a5c066805d0172010c5a48b7b1b522ce2030c4d90956211a028c4c106823abc0288061062a40ac02884c106823abc14c8f5b0375018626088a304360a640ab405180ba13040fe834100a2484475789a1076e004a028c05d068213040fe86c303d202e41db8e750366237c4728eaf01ee16842d485b30282) (q (ReplayFast.packedGroup 6 0x38c02b8ccd0db6389c12d811b05560c0c833914521c644248b781c9042209f495c4085859e022c042839100fe013400d800500ce167c20584070cba198407b92e502521efc09581ef0e9204040b081032632165429381a3035602dc3e5818101ce051c7139042810b01fc045801b059e001403380cb010a43d444382dd01a215042f190f701be2c9c0b081330cba102206fc7bf0115034602688b1048220bc1df82211d9604b2042c07f0cb6197c936859f02e2088c0429028819701fc10f8f71246e16f42a083ab0196190c0e281610686224c59340cb80fe087c026841b0c8a0582045c0cb023601fc06884c5000e022c6e08dc51ae21dfc5a040d18196046c978807e8197022c03080151b8a02569a580f68117371459e8ae3257e03da02fc07f00be025404590050196405409793251e29032e04a808b200a004c37d87a6812b161c80b81b1026a407438a90148117022c80a812f012a3c52045cb950bc6408a03ec013027d0186009807f01a201845a0801b01062d0c045809905be2de40658663223e02f45a2852700fa3d0409d812f222a444c1c493c118224482065c01300fe03440308b4101062d0c00d8eab09821afc11785af0a1a2d142c38c7a813301fc35f80990195034603f806116820054322809b80fe0b04316866f1c6238ec5a34099819e094a041c0451455018607b8013002a01ac58640158026006c00a80610106266c58681eb00a213cc34e9145216e0d1c1568bc305de0cf41988163018e1324077916a8107004c03f899b161a07ac02884f30cc234dc3e787391a322f0c177833d033a0cc45f08151018e2bb426492a080c3266c000801500c20b9406881db09fa1f1c3e786530e72004c5878d19013101860098015133613cc075848b01be2c3c31e84cd0efa119409284f5057e293c3e387c90f42194c3a392170136121403081430105037e075834b0692037a04cc013133613cc5e2809b14aa081404c40df933634dc3e487470f8e1e840f58ae3010701fc009801b0cc613cc34e863d099a1df48f191a7073a0f0c203826901ea020c2ed80fb21763e1c85280df089903ee00982bc81eb004c85c91711f9a38b422680df223903ae009899b09e601641a381eb1a6e42dc3e382050ca62b6404dc2ef27da054417b80c68133078408e8fec8003004c4cd8129022a005400084c9197e13d458687cf03d61ce468c8bc305de0cf40758bec8003266c094817d022a005404c800101a203d426684f50f8e1e8404d40f581a60d1c0f58d3720f21f246ef817481a7004c58740d180260b9485681eb161d000604c8129016e05f408a801503b613f43e387c90f421c1c0a58001038603ec0ad80d10e220b9493d813c8003004c00a84f3055a005427981db09fa1f1c3d0869d04ce425400084cd08c611d45f640d181f6056c388927b2322026e90b8ae08133005427980690132004c0f58ada810b151c0e5919f048101ce38584fc80d3004c068401595ce0214570801503e22ba400781e715d9005603f801315c2021402c899b0c8a1afc33780150b0e16bc0348129144601cc05d81df00ce04bc0d890151fda387448a406980fe004c5708ae308ca07b4293807d04a6205c16f8abd05a63d040978e2e802b004c03f899b15c2006c0348a23002a094c40b82df157a0b4c88d8663223d021603f84870d7e0a14322826502ba2eb431f8aea80f34dfc3f94073933604a4511811d03be021478a401580fe130435f801b1e021d04992943700ee4ffc09c80cf1d5e01e400b80150cc60cf406080bf04e205047c9906518b501a603f817d023a04a402fcac3204101660098ada80a3011452940418142003c810904522a500ce322807e805310e40b4401b81ee3a9c020802900a2505c89780330936006c66e9045037e01fc32c853f02c100ce01990a900a20104a0b912f0346016428283810136039202cc029091644ba028c0332152073c7028141021a44bc03f86451d4e0bcc08b8033215200a4020848b18ba141428480010136126c00d853f1c0500ce01480411e8605245b3900d260a006c3b780d325ca472a014c07f002601047a18029215205245b3912f201a121c080930f0ff201a43b7912521b63ed40be931505624432014c07f002601640e786451d4e38149a68141021600a48978487040a0ab47918e2d221a00cc89583f5063a15b41049132806701fc00980411e8640348978487006600a4028883d00be28ca028c07f01ea009c0208f4300ae16742cf805104b620bc1be90ed21b60abc107842c80b3004c03f80411e86191402b8ea7209e505c8978487040a3c8c71687bf0702067c886908f1f6a03ec0188059225601cc2ce859f00a2096c1be90ed187e0abc2168171041e436a039c07f002601640209417225e121c10282ad0d42101c1338cdd2262046c03d8be70992078a02cc07f002601047a19417209e44bc2438205033e3ed40188e2d11060e04847910d02fa0fd4350913328ea44c408d80590bc62c3c3be8b1280d3004c0208f43040a04a485481492019017e03f91330d421a2c05b84c30ab6400c3219131013607440b5855522690106897807f00e6061c13480690e2a1004350818302de4034020885525ca04a48d681031eea030c90f8c4300be01ea0c1c013030e09a403490a90ee2381480681ad030600240f58a7680e7) (ReplayFast.packedGroup 6 0x27456840958366055a046cf4b22a604ec8a540018036000c03d804d0116039c0008041a5ca45540f781f68003022c00187bf025200040b580990e91000600d800300f601340458129000e3c0408d8061008200042148e1100ce054c7a0812f223d000603d8007023601845a884650116000400d8003009a4b940948f011e96454c23b813b0f3e1ea48a587ab0e621f0424d848326020234580407b800e039c001808b00f605d408d904500cb01948a7407b80363c04129815b1e0201ec05480e702524b9426083dd0a1901ee07380f500e7411429f81d880cb04a40308429001e384403381532235013e97283de805b006c07780310d1a1a2c344808b00063c04129812925ca03147a9916d027604bc8ae914f009e26f481e905718ee256c62c40038036000c03d802d00623d4a016c07b000600b407d8f52805b022c016811b0002000c03d8d6f00c201940398095169d01ce001807301ed0196032928d01a500b607b808b025202b40038649000600b402c8ae700e707ac039407ba906000c045801b01ee056c094819d00f6001c0568161005a016403f8ae6805b001c0b882e926021d6c384872b029e0664659802c82e3001c57c80051e662bfa0b0c6750bfe2bec57c8cb315b101ee00d808b0f024b940ce812904d221540ad806d02c21efc07b811b000201840b8811b0cde03ec621807b197e4d2c5a7417182e203d402b8530833b1a2c346855c83332d3c0f580d28307060c1784013802629da03fccf500fd001e003807e832307cc03f41878026084a010c02100fd060e0098e988213042403f40f981f201fa00ec01d00fd06060098f2282f7004c5bc41778026323a057c0af00fd05d6117807e82e30a1403f416f80260e8a0b5ca2900fd05a60098cd482c7004c236415d938e01fa0adc0131d55054e0098cf08297004c7164149802609220a3c0131561051600991ee8287004c66f413f80263872056c0ad00fd04f6009876a82734a1403f413580262812099c01302a504b60099342824b004c51841238026214a090c5d100fd031600980c4822b004c156410d999201fa085c01327c5041e928807e820b4b7403f410380264c42080cf2100fd03ee243807e81eb16bc03f40ef8cbe01fa075c6b900fd039e35f807e81c7190c03f40e180262c3206fc0131615036e0098bce81a3004c51340cb8026080205bc013040902ce00989e8812f004c58b40858b3201fa037c59d00fd019e00982de80cb004c58940578b3e01fa026c66300fd011e0098b80806f004c5604035802626ea018c66100fd00160098af2800701fc002803500ce022c3228003080e337498281050625000e03f8013011600d40028003025205f497280f70c8a174403393150df60b7c716876f063a09ec2a98031005e01340238057006e038406d4037a0a21b7436f92612566093c0498f96806301fc009808b25ca390c3228c770625000e03f8003000a00d4443808b0c8a174401880368077004c17c8ada806f004c07b820514624292018d0eb22220aec0be803b11063ebc01b80310dba1b7c93092b30822092c04990d5041a0c4201dc07f008e191497287f918ee0fca01bc8831f5e00c4828400580fe00d400180050116006c07b80370c8a0c0c2e8904b223644440a38661214a04a40d1819f032251440be812111063ebc8458065220200ec86a8f710b7a48da01bc07f002600d400280670116006c32282ff006e01bc4de812312b605fc2048c050cc204a40b682de80df01fc009801b0116019c0028035006e191417f82c3080e4dac1ea857102fe04a4766816108c603cc037834305bd01be009808b025202dc17180f127e6031c08d80610fae34f202bd041028e427a01bc2c30f7e096a01ac07f0006022c00d86630b3a00d401b911b0026001403386fb058605dc12d89bd0056025a01bc07f0036198c879403580fe16742cf8587000600d401b85830fe617aa01bcaeb15d250446c64035806a083c01b872d0dc2498436f90510166092a01bc013041e00d42c3800300ae00dc11c4057841e00d42c3800300ae17ac3f992190c524e7c6bb4057802608dc01bc27b05be304a001c05700de01fc02b82af00ce022c00d92e50252021433180030722439406590dd080e00dc36e926104a2154c2ab8a9121cd032e00982cf073a06649578cf108e22de2001c07f010a006c33192e501ee191400280670196439444386f50bc6439c068804f137a0fc463b811721be2a3c001844921c1034603f840714522a42065c07f0036198c33087bf02524b9432282cf000a019c98787490202041c08281610b2a256c2a081a3080e07d454885e3217a051c835408580fe1914002806721c60e44987859f0d460582037c0e3006a0a1c7f2405781161efc0458057010a038c06590c3006a414436f92b301ee04a466e817d020201bc8218f97028e067c85040cb80fe0e740658ccd0236005403081dd01ed032e03f801301160b3c002801b025226f466e82ff12b605ec12f8ecd255e046c1848b79031a005202bc07f010a0014033808b0036037c02b840b080e197433080f725ca032c91c82ff0bc2046c337801500c203440bf846326fa1c8414540d1863a035412d40cb80ce101c87790c321ea00dc29a86e50de205142a985e3152243da02bc07f010a037c00d86630b3a43cc03f801b0cc6)))) (q (q (ReplayFast.packedGroup 6 0x2241ae8a0b1a324afc56c4013805200da008c0050032032405b40058032004400280692355001600c80b7002200140cb91aa800b006c0028019016e0044177801300fe0d0c085867b02fa04540c080e303b64fb40bb85df02a207346038167018e048c06c806d00420534079804f06fd008603f827b083a0da4017848b023603dc01090510dbe4acc0498f611fa200242649408804306f41ad87c50011004e0b793ec8023006400581db002201fc4c680231681004600c800b016e052c5d6834303b6007c337802100462bfc00880130466069c0fc4023975a1d72010c66f0eba2b9a00fc07f02350066005800501c6001c09085050a124ffc00c849b003e018c1a9802302de00ac400802d0042009c07181210936008c702805d01724f0407b842907f239fc0508b36805b051401d40279c0a126c013402b800a038c09085050a12006424d93ff0016007c031802302de38141a9825305de0614061813f027a031c013c0f708520fe49b98b30803f006c00280e30242006424d93ff0a12002c01881db048200b41ce8041260e380c48a83890f16019c9a780d5027e34d402582730056054401c8035004e007c9b98b428073226c07b4035848200f401c812d006a3fda01cc0070053046c07b8029157900b600280e30242006424d93ff0a1214140058253004607340b7843d005a1ff40ca85c1021900b609082ef030a04fc2e080f88033006c00280310016038c09093ff005a010c01c8e03269e094c00c813101fd006600d80e3000a04849ff800b006200b4021803900ce010412980b503ae022c0b2804b003200fc07b4035808e047c01a403d81c205ec0478b83007a2e42021c01b01c60484002803127fe00b4020800b04a602d40eb808b02ca012c1db82170a1204d4032897d031615fc081829e807744ec7a3812f228d00e698383b702da029c01c822a80571a5c28f81b4804b04ec7aa4019813a3e4a009c08103aa02ca005c00500160454293807f0032004c1f8841c8027002c2938019005601fc08a801303b63acc2a688990d2a1a5c119922d042a297406487d701ee00442108515269e406c0c983f9004a038493e80da804b0094315927d00aa4eba012c17b195e30c44168ca680330014245800b8036004c29380050062038c0ed84c102424ffc0218019067a002c052858107264f0a00cc01b0062038c26081210086001c00c80e30242001c293811b004a00ea021c2530b29009607b806700520b4c21180f7005207ec0124029957e2edc563402580be047c5a380a315f100663eb8ae10c561b543908ae308ca478c02b805b0b762b7a009c527000a038c05b813f000e0484282850900321072008c01115cd001607180f501ce04540c0814b0202177c8f2400380fe021403780050006019408d8083159e19bc0e940038006004c04280050482019c03f80330c46284c189802500920142012c01b067a002a001c01b002611ec00280850482019c037807f0066000c509831305de04cc07f8df08027006c042847b01de001404a8bad0482019c03781db00fe00cc043816f002600940298113021e00b4337856b0aca417c0af807502f209dc1cd82cd164a1d7403b4025803603a407780b7019612fc0aa401381d200a406e4005803601bc0778085012a11ec03f816d016e01f40388a130106004c803811b000a0d1c0128a24800b01640688005028e4f3a009c07f136e010c08e834700250256037808501230edc056408f80fe2d2a046c2f10271022602c80e1025a49f201dc0f7000a00ec069407f800e01dca4180f7011a02240708b470ce201fa046d48301ee3d1403f8058811303dc07580330522047c54b807b81fa025a03bc0f703c62b9a036c115035d01561698abc804b001c0228055004a19bc33a85ff188232cc5e64025804a011403681df000e066c08d8723026e063c56c808f019a077415c8af680ab009402a8007061101b60038d2d02a6001c08d8ae9290201545804065825202ec03280f704f6019c1698db3010601b40c68a2280db077c9bf941880cb03dc00d8065016e04a405d80e100b209ec09280d11fde013403680d3237e1b243d48233025a1c8c37a809101bd01b62458fee80cb038402c800701a2049c337948680af349c08340519be204ca016c01b01520134032402b80ae480a013c2ef03c9008e0d280e4802f008c00b8076804b18ac31680508047005c013812b004602fc0a08224804700ac06191cb01da008c04f8217004703b401280e900da03c4060802d01524c1c2a380170046009c67c8dc7073a00ac0198c77022e118c05b808904ea3ba46f88e2f00c22ea2016c0c301da02a49838543002e008c0138cf91b8e03a4036802b01ce46cc25f850d0a9200ac011801701ae00cc0b9402581da04040128085005a4c1c054402d81863da2012c0c101d60e32001c2ff004900060018001091600b2032c0950119013e17f817e805b013c000802d0036000c0ad808b1e0203d40ba904501524b9405780650235013e001808b00f6026402740ad8852453a027cf01009e02a204cc08b0036000c0ad8001005a01ec07a8f0104a601ca03dc0010006122a000c01b0006056c0458f0104a6039c03d804d02524b9400083df012a02348aa9305208a26f469581ef01124ef40d081a900ce06e404c81f502d2447a04cc067017a) (ReplayFast.packedGroup 4 0x47c070800903d6006433781e88033004c006811f011d005608d8c6300b1004e00a801e802301944be400d801a2b8403f811b0cde00346b88ae2800f16f4073803301ea048433d807105de05640c884ff016207042688006801b003403d80e0801b004400f8019001a2b1c57c8e8319b100360098b41003e00cc011801900262d0400f8033024201fc0418b3d15f2051426080cf068618f49808105001a0e1200cc0131682007c0198019004603e404140238b7a008604d8b4280372cc40888b4680330bbc01993ab00ca006200bc17b16861bf40508148802701ac00f40118f760632003d171004a457a002c04d0035000e00d8005009a01bc04280910036001403793ff009a11ec0108007000600440ed80650026006c002804d00de000c01084bf01de050c00b8187026a01f4008808507de1ec4a3e4021800602da00cc0451485004600d800500de0214077804d0b0e02dc032807f00e2043c0418acf0017003c5c340038036001403780850016380c077816d109e4ffc02680e300e600449a780028023019c0b4808c8017006c002804d00de4ffc05484c3093610f40cf801b000a01bc02693ff015200440c4800a8023006c002806f01de01343e091cb0a1a0452005c00301ed00160088005001603dc0ed807f023619bc5d686d10eee)) (q (ReplayFast.packedGroup 3 0x19c00780110236000c8538183023619bc0b18059290600140ae84c100c900460b18059290600142c38010801f058c02c9483000a161c007811b00233a5c084400f810a2bac02c8ae10b0e19bc03c8118800701640ed80030dd2172c575400d801a19bc00f400d800e161c0008ae100fe002457480ab238a2bac037800e8013046ca418007010a2bac2e581ba8003007c03083590001001e07b800d00fe004c08f8033001204840038011002e039c563801905de4ef400d401981c218b457c8a0b05d20c8c5a34007801200640068013023e00cc09080e10c5a02ec59e84c10686033c01081d5000e2be2004c00d0026) (q (ReplayFast.packedGroup 1 0x2b842c3800515d20024037800a80131a745758009002a0cec00e40098b9618eca41918c800b1a7433780010011000e000800d000e00142c3827b02c6) (ReplayFast.packedGroup 0 0x3e001c0008003157a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32958 : (runProg 6 (evenMask 217) (s32958,get4 s32958 0) p32958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h54 h56 h64 h76 h84 h90 h91 h95 h104 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32958 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R (R Z7113 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R Z805 u76 76),(R (R Z4861 u76 76) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1864,(R (R Z5385 u90 90) u107 107),Z1864,Z1864⟩,⟨(R u57 Z2945 57),Z6232,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7328 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5003 u107 107),Z1082,Z1082⟩,⟨Z2208,(R Z5670 u106 106),Z2208,Z2208⟩,⟨(R u126 Z3197 126),Z6484,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R (R Z7638 u40 40) u104 104),(R u65 Z415 65)⟩,⟨(R u91 Z1370 91),(R (R Z5109 u20 20) u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2484,Z5818,Z2484,Z2484⟩,⟨Z3427,Z6708,Z3427,Z3427⟩⟩,⟨⟨Z654,(R Z4738 u76 76),Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z5195 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z6036,Z2663,Z2663⟩,⟨Z3621,(R Z6936 u28 28),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R (R Z7165 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R Z4904 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R (R Z5414 u90 90) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),Z6294,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R (R Z4165 u20 20) u84 84),(R (R Z7418 u40 40) u104 104),Z290⟩,⟨Z1124,(R (R Z5025 u107 107) u117 117),Z1124,Z1124⟩,⟨(R Z2319 u46 46),Z5701,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3229,(R (R Z6536 u28 28) u95 95),Z3229,Z3229⟩⟩,⟨⟨Z457,(R Z4519 u107 107),(R (R Z7726 u40 40) u104 104),Z457⟩,⟨Z1464,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1464,Z1464⟩,⟨(R u57 Z2524 57),Z5845,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3456,(R (R Z6759 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z690,(R (R (R Z4756 u20 20) u76 76) u84 84),Z690,Z690⟩,⟨Z1723,Z5260,Z1723,Z1723⟩,⟨(R Z2713 u120 120),Z6106,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3708,(R Z6978 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3994 u76 76),(R (R Z7210 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4926,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),(R Z5558 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3045 121),Z6352,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4219 u107 107),Z7490,(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5060 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2390 126),Z5752,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3303 126),(R Z6600 u95 95),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4591 u107 107),(R (R (R Z7777 u40 40) u95 95) u104 104),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2596,(R Z5918 u95 95),Z2596,Z2596⟩,⟨Z3524,(R (R Z6834 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4785 u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1764 u106 106),(R Z5327 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6149 u40 40) u104 104),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3756,Z7020,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4059 u90 90),(R Z7274 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z4951 u90 90),Z1032,Z1032⟩,⟨(R Z2024 u104 104),(R Z5617 u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3116,Z6408,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z339 7),(R Z4306 u90 90),(R (R Z7552 u40 40) u104 104),(R u7 Z339 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2437,(R (R Z5785 u106 106) u117 117),Z2437,Z2437⟩,⟨Z3353,(R (R Z6656 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z626,Z4648,(R (R Z7825 u40 40) u104 104),Z626⟩,⟨Z1643,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1643,Z1643⟩,⟨Z2640,Z5988,Z2640,Z2640⟩,⟨Z3591,(R (R Z6896 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z771,(R Z4824 u76 76),Z771,Z771⟩,⟨(R Z1816 u107 107),(R (R Z5363 u90 90) u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2877 u117 117),Z6188,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3799,Z7061,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7129 u28 28),(R u1 Z15 1)⟩,⟨(R Z809 u76 76),(R (R Z4866 u76 76) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1869 u104 104),(R Z5391 u90 90),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2949 121),Z6252,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4138 u20 20) u84 84),(R (R Z7338 u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5010,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5674 u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3201 126),(R Z6500 u95 95),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4431 u106 106),(R (R (R Z7678 u40 40) u44 44) u104 104),(R u65 Z424 65)⟩,⟨(R u91 Z1381 91),(R (R Z5115 u20 20) u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2493,(R Z5824 u117 117),Z2493,Z2493⟩,⟨Z3437,Z6720,Z3437,Z3437⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4742 u76 76) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5203 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2667 56),Z6052,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3647,(R Z6942 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7173,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z4909 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z5517 u117 117),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6308,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4170 u20 20) u84 84),(R (R (R Z7448 u28 28) u40 40) u104 104),Z294⟩,⟨Z1128,Z5031,Z1128,Z1128⟩,⟨Z2332,(R Z5710 u106 106),Z2332,Z2332⟩,⟨(R Z3233 u64 64),(R (R Z6554 u28 28) u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4551,(R Z7747 u28 28),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1472 u30 30),(R (R Z5133 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),Z5852,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3471,(R Z6775 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z695,(R (R (R Z4760 u20 20) u76 76) u84 84),Z695,Z695⟩,⟨Z1739,(R Z5276 u106 106),Z1739,Z1739⟩,⟨(R (R Z2718 u84 84) u120 120),Z6112,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3715,(R Z6982 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4007 u76 76),Z7237,(R u65 Z67 65)⟩,⟨Z917,Z4932,Z917,Z917⟩,⟨(R u7 Z1990 7),(R Z5562 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6362 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4263 u90 90),Z7505,(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2404,(R (R Z5759 u106 106) u107 107),Z2404,Z2404⟩,⟨Z3318,(R Z6616 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z557,(R Z4615 u107 107),(R (R Z7792 u44 44) u95 95),Z557⟩,⟨Z1562,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1562,Z1562⟩,⟨Z2607,Z5956,Z2607,Z2607⟩,⟨Z3534,(R (R Z6852 u44 44) u95 95),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4791 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,(R Z5335 u90 90),Z1770,Z1770⟩,⟨(R u56 Z2828 56),(R Z6154 u44 44),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3760,Z7025,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z156,(R Z4082 u106 106),(R (R Z7285 u40 40) u104 104),Z156⟩,⟨Z1049,(R Z4970 u107 107),Z1049,Z1049⟩,⟨(R u57 Z2095 57),(R Z5628 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3120,(R (R Z6430 u40 40) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z362 71),Z4371,(R Z7574 u44 44),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2449 u107 107),(R (R Z5792 u107 107) u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3373,(R (R (R Z6675 u40 40) u44 44) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z632,Z4671,(R (R Z7835 u40 40) u104 104),Z632⟩,⟨Z1650,(R (R Z5173 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2648,Z6004,Z2648,Z2648⟩,⟨Z3596,Z6906,Z3596,Z3596⟩⟩,⟨⟨Z776,(R Z4831 u76 76),Z776,Z776⟩,⟨Z1822,(R Z5371 u90 90),Z1822,Z1822⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z6200 u95 95),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,⟨Z3806,Z7074,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7135 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z4875 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,(R Z5396 u90 90),Z1888,Z1888⟩,⟨(R u121 Z2954 121),Z6268,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z267,(R (R Z4147 u20 20) u84 84),(R (R Z7372 u40 40) u104 104),Z267⟩,⟨Z1108,(R Z5016 u106 106),Z1108,Z1108⟩,⟨(R (R Z2293 u76 76) u107 107),Z5680,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3205 126),(R (R Z6514 u40 40) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4455 u117 117),(R (R (R Z7700 u40 40) u95 95) u104 104),(R u65 Z431 65)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5119 u20 20) u84 84),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2503,Z5830,Z2503,Z2503⟩,⟨Z3445,(R Z6738 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z679,(R Z4746 u76 76),Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z5225 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2678 56),Z6076,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3663,(R Z6955 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3974 u76 76),(R Z7193 u95 95),(R u1 Z36 1)⟩,⟨Z859,(R (R Z4914 u20 20) u84 84),Z859,Z859⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5532 u106 106),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6324,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z298,(R (R (R Z4176 u20 20) u84 84) u117 117),Z7466,Z298⟩,⟨(R u7 Z1137 7),(R Z5038 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2342,(R Z5723 u107 107),Z2342,Z2342⟩,⟨(R Z3259 u95 95),(R Z6572 u95 95),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z493,(R Z4567 u106 106),(R (R (R Z7760 u28 28) u40 40) u104 104),Z493⟩,⟨(R Z1496 u95 95),(R (R (R Z5138 u20 20) u84 84) u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2556 u117 117),(R Z5864 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3498,(R Z6789 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z701,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z701,Z701⟩,⟨Z1751,(R Z5288 u117 117),Z1751,Z1751⟩,⟨(R Z2740 u54 54),Z6126,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3722,(R Z6988 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4019 u76 76),(R (R Z7253 u28 28) u44 44),(R u65 Z71 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4940 u90 90),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1996 7),(R Z5577 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6382 u40 40) u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4274 u90 90) u106 106),(R Z7513 u95 95),(R u71 Z330 71)⟩,⟨(R u56 Z1191 56),(R (R Z5068 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2413,(R (R Z5764 u106 106) u117 117),Z2413,Z2413⟩,⟨Z3325,(R (R Z6633 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z599,Z4624,(R (R Z7809 u40 40) u104 104),Z599⟩,⟨Z1577,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1577,Z1577⟩,⟨Z2612,Z5964,Z2612,Z2612⟩,⟨Z3550,(R (R Z6869 u40 40) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4797 u76 76) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,(R (R Z5342 u90 90) u106 106),Z1790,Z1790⟩,⟨Z2836,Z6164,Z2836,Z2836⟩,⟨Z3773,(R (R Z7030 u40 40) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4091,Z7295,(R Z164 u20 20)⟩,⟨Z1070,Z4983,Z1070,Z1070⟩,⟨Z2145,Z5636,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6448,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4386 u107 107),(R (R Z7613 u40 40) u104 104),(R u71 Z368 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2453 u107 107),(R (R Z5803 u107 107) u117 117),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3382,(R (R Z6683 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z644,(R Z4715 u117 117),(R (R Z7846 u40 40) u104 104),Z644⟩,⟨(R Z1654 u95 95),(R (R Z5181 u20 20) u84 84),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2655,(R (R Z6012 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3611,(R Z6922 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z783,(R Z4841 u76 76),Z783,Z783⟩,⟨Z1846,(R (R Z5376 u90 90) u106 106),Z1846,Z1846⟩,⟨(R u57 Z2936 57),Z6212,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3826,Z7080,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7154 u44 44),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R Z4882 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1898,(R Z5406 u90 90),Z1898,Z1898⟩,⟨(R u121 Z2958 121),(R (R Z6273 u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z271,(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z7391 u40 40) u104 104),Z271⟩,⟨Z1118,(R Z5021 u107 107),Z1118,Z1118⟩,⟨Z2310,Z5686,Z2310,Z2310⟩,⟨(R u126 Z3209 126),Z6524,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z450,(R Z4478 u107 107),Z7716,Z450⟩,⟨Z1447,(R (R Z5125 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2507,Z5837,Z2507,Z2507⟩,⟨Z3451,Z6745,Z3451,Z3451⟩⟩,⟨⟨Z683,(R (R (R Z4751 u20 20) u76 76) u84 84),Z683,Z683⟩,⟨(R u65 Z1704 65),Z5239,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2694,Z6092,Z2694,Z2694⟩,⟨Z3672,(R Z6972 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7198 u44 44),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R (R Z4920 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1969,(R (R Z5547 u106 106) u117 117),Z1969,Z1969⟩,⟨(R u57 Z3021 57),(R Z6334 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4187 u20 20) u84 84),(R (R Z7480 u40 40) u104 104),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5050,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2377 126),Z5737,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3291 126),(R (R (R Z6584 u40 40) u95 95) u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z515,(R Z4583 u106 106),(R (R Z7764 u28 28) u44 44),Z515⟩,⟨(R u126 Z1530 126),(R (R Z5146 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2582 u54 54),Z5878,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3505,(R (R Z6813 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z4770 u76 76),Z705,Z705⟩,⟨(R Z1760 u106 106),Z5297,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2745,(R Z6136 u95 95),Z2745,Z2745⟩,⟨Z3738,Z7010,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4046 u76 76),(R Z7263 u95 95),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z961 91),(R Z4946 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2019 71),(R (R Z5608 u106 106) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3105,Z6394,Z3105,Z3105⟩⟩,⟨⟨Z334,(R Z4283 u90 90),Z7520,Z334⟩,⟨Z1210,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1210,Z1210⟩,⟨Z2429,(R (R Z5775 u106 106) u117 117),Z2429,Z2429⟩,⟨Z3337,Z6644,Z3337,Z3337⟩⟩,⟨⟨Z620,Z4643,Z7815,Z620⟩,⟨Z1614,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1614,Z1614⟩,⟨Z2623,Z5974,Z2623,Z2623⟩,⟨Z3568,(R Z6878 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4817 u76 76) u107 107),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1803,(R (R Z5354 u90 90) u107 107),Z1803,Z1803⟩,⟨(R (R Z2872 u117 117) u120 120),Z6176,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3780,(R Z7049 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4123 u20 20) u84 84),(R (R Z7302 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1075 u117 117),Z4994,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5654 u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6464,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4399,(R Z7627 u44 44),(R u1 Z392 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5105 u20 20) u84 84) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z5812 u107 107) u117 117),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3388,(R (R Z6688 u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z650,Z4731,Z650,Z650⟩,⟨Z1658,(R (R Z5186 u20 20) u84 84),Z1658,Z1658⟩,⟨Z2659,Z6022,Z2659,Z2659⟩,⟨Z3616,(R (R Z6927 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z798,(R Z4848 u76 76),Z798,Z798⟩,⟨Z1854,(R (R Z5381 u90 90) u106 106),Z1854,Z1854⟩,⟨(R u57 Z2941 57),(R Z6218 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3830,(R (R Z7102 u40 40) u104 104),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R Z7114 u44 44),(R u1 Z6 1)⟩,⟨(R Z806 u76 76),(R (R Z4862 u76 76) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1865 u104 104),(R (R Z5388 u90 90) u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2946 57),Z6236,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4133 u20 20) u84 84),Z7332,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5004,Z1088,Z1088⟩,⟨(R Z2210 u44 44),(R Z5671 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3198 126),Z6492,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4415,(R Z7639 u44 44),(R u65 Z418 65)⟩,⟨(R u91 Z1375 91),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2486,(R Z5819 u117 117),Z2486,Z2486⟩,⟨Z3428,Z6710,Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z4739 u76 76),Z657,Z657⟩,⟨(R u1 Z1677 1),(R (R Z5198 u90 90) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2664,Z6040,Z2664,Z2664⟩,⟨Z3642,Z6938,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R (R Z7166 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),(R Z5417 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),Z6296,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z291,(R (R Z4166 u20 20) u84 84),Z7433,Z291⟩,⟨Z1125,(R Z5028 u107 107),Z1125,Z1125⟩,⟨(R Z2320 u46 46),(R Z5704 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3230,(R (R (R Z6550 u28 28) u40 40) u104 104),Z3230,Z3230⟩⟩,⟨⟨Z459,Z4523,(R Z7728 u44 44),Z459⟩,⟨(R Z1469 u30 30),(R (R Z5130 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2525 57),Z5846,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3458,(R Z6760 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z691,(R (R (R Z4757 u20 20) u76 76) u84 84),Z691,Z691⟩,⟨Z1724,(R (R Z5268 u106 106) u107 107),Z1724,Z1724⟩,⟨(R (R Z2714 u84 84) u120 120),Z6108,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3710,Z6979,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3995 u76 76),(R (R Z7222 u40 40) u104 104),(R u65 Z64 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4927 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1975,Z5559,Z1975,Z1975⟩,⟨(R u121 Z3046 121),Z6356,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4228,(R (R Z7496 u40 40) u104 104),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5061 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2394 126),(R (R Z5755 u106 106) u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3306 126),(R (R Z6610 u40 40) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z547,(R Z4595 u107 107),(R (R Z7778 u44 44) u95 95),Z547⟩,⟨(R u126 Z1546 126),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2598,(R (R Z5934 u40 40) u104 104),Z2598,Z2598⟩,⟨Z3527,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4787 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R (R Z5330 u90 90) u106 106),Z1765,Z1765⟩,⟨Z2825,(R (R Z6150 u40 40) u104 104),Z2825,Z2825⟩,⟨Z3757,(R (R Z7022 u40 40) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4067,Z7276,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z4966,Z1044,Z1044⟩,⟨Z2083,(R Z5623 u107 107),Z2083,Z2083⟩,⟨Z3117,(R Z6416 u95 95),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z340 7),(R Z4307 u90 90),(R (R (R Z7557 u40 40) u44 44) u104 104),(R u7 Z340 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2441,(R Z5788 u106 106),Z2441,Z2441⟩,⟨Z3355,Z6664,Z3355,Z3355⟩⟩,⟨⟨Z628,(R Z4659 u117 117),(R Z7827 u44 44),Z628⟩,⟨Z1644,(R (R Z5170 u20 20) u84 84),Z1644,Z1644⟩,⟨Z2643,(R Z5990 u28 28),Z2643,Z2643⟩,⟨Z3593,(R Z6897 u44 44),Z3593,Z3593⟩⟩,⟨⟨Z773,(R Z4825 u76 76),Z773,Z773⟩,⟨(R Z1817 u107 107),(R (R Z5364 u90 90) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2885 56),Z6192,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3801,(R (R Z7063 u40 40) u104 104),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R Z7130 u28 28),(R u1 Z16 1)⟩,⟨(R Z810 u76 76),(R (R Z4867 u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1870 u104 104),(R Z5392 u90 90),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6256 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4139 u20 20) u84 84),(R (R Z7348 u40 40) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5012 u106 106) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z5676 u107 107) u117 117),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3202 126),Z6508,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4435 u107 107),(R Z7683 u44 44),(R u65 Z427 65)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5116 u20 20) u84 84),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2499,Z5826,Z2499,Z2499⟩,⟨Z3439,Z6725,Z3439,Z3439⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4743 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5206 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2671 56),Z6056,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3649,(R Z6949 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R Z7179 u95 95),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z5520,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6310 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z295,(R (R Z4171 u20 20) u84 84),(R Z7451 u28 28),Z295⟩,⟨Z1129,(R Z5032 u117 117),Z1129,Z1129⟩,⟨Z2334,(R Z5711 u106 106),Z2334,Z2334⟩,⟨(R Z3234 u64 64),(R (R Z6555 u28 28) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4554 u106 106) u107 107),(R (R (R Z7749 u28 28) u40 40) u104 104),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1481,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1481,Z1481⟩,⟨(R u121 Z2542 121),(R Z5858 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3472,(R Z6783 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z696,(R (R (R Z4761 u20 20) u76 76) u84 84),Z696,Z696⟩,⟨Z1741,(R Z5277 u107 107),Z1741,Z1741⟩,⟨Z2731,Z6114,Z2731,Z2731⟩,⟨Z3716,Z6985,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4010 u76 76) u106 106),(R (R Z7243 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4933 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u7 Z1992 7),Z5564,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6368 u95 95),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4266 u90 90),(R Z7508 u44 44),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5065 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2406,(R (R Z5760 u106 106) u107 107),Z2406,Z2406⟩,⟨Z3319,Z6620,Z3319,Z3319⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4618 u107 107),(R (R Z7798 u40 40) u104 104),(R (R Z569 u28 28) u44 44)⟩,⟨Z1563,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1563,Z1563⟩,⟨Z2608,Z5958,Z2608,Z2608⟩,⟨Z3545,(R (R Z6858 u40 40) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4793 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R (R Z5336 u90 90) u117 117),Z1773,Z1773⟩,⟨(R u56 Z2830 56),(R Z6155 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3762,Z7026,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z159,(R Z4083 u106 106),(R (R Z7286 u40 40) u104 104),Z159⟩,⟨Z1051,Z4971,Z1051,Z1051⟩,⟨(R u121 Z2126 121),Z5630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3123,(R (R Z6432 u40 40) u104 104),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z363 71),Z4379,(R (R Z7583 u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2450 u107 107),(R Z5794 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3375,(R (R Z6677 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z635,(R Z4679 u117 117),(R (R (R Z7843 u40 40) u44 44) u104 104),Z635⟩,⟨Z1651,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1651,Z1651⟩,⟨Z2649,Z6008,Z2649,Z2649⟩,⟨Z3608,Z6911,Z3608,Z3608⟩⟩,⟨⟨Z777,(R Z4838 u76 76),Z777,Z777⟩,⟨Z1828,(R Z5372 u90 90),Z1828,Z1828⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),Z6202,(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩,⟨Z3808,Z7075,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R (R Z7141 u44 44) u95 95),(R u65 Z20 65)⟩,⟨(R u1 Z821 1),(R Z4876 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1894,(R Z5397 u90 90),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z6269,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z7383 u40 40) u104 104),Z268⟩,⟨Z1112,(R (R Z5017 u106 106) u117 117),Z1112,Z1112⟩,⟨(R (R Z2294 u76 76) u106 106),Z5681,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3206 126),(R (R Z6515 u40 40) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,Z4463,(R (R Z7707 u40 40) u104 104),Z436⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5120 u20 20) u84 84),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2504 u104 104),Z5831,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3446,(R Z6739 u95 95),Z3446,Z3446⟩⟩,⟨⟨Z680,(R (R Z4747 u76 76) u117 117),Z680,Z680⟩,⟨(R u65 Z1700 65),Z5227,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z6080,Z2680,Z2680⟩,⟨Z3668,Z6957,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3975 u76 76),Z7194,(R u1 Z37 1)⟩,⟨Z864,(R (R Z4915 u20 20) u84 84),Z864,Z864⟩,⟨Z1955,Z5534,Z1955,Z1955⟩,⟨Z3018,Z6328,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4182 u20 20) u84 84),(R (R Z7469 u40 40) u104 104),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5041,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2344,(R Z5724 u107 107),Z2344,Z2344⟩,⟨(R Z3260 u95 95),(R Z6576 u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z497,(R Z4570 u106 106),(R (R (R Z7761 u28 28) u40 40) u104 104),Z497⟩,⟨(R Z1497 u95 95),(R (R Z5140 u20 20) u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2560,Z5868,Z2560,Z2560⟩,⟨Z3500,Z6791,Z3500,Z3500⟩⟩,⟨⟨Z702,(R (R (R Z4766 u20 20) u76 76) u84 84),Z702,Z702⟩,⟨Z1754,Z5290,Z1754,Z1754⟩,⟨(R Z2741 u54 54),Z6127,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3733,Z6990,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z87,(R Z4030 u76 76),(R Z7255 u28 28),Z87⟩,⟨(R Z943 u27 27),(R (R Z4942 u90 90) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1997 7),Z5580,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6384 u40 40) u104 104),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4275 u90 90) u106 106),Z7515,(R u71 Z331 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2415,(R Z5766 u106 106),Z2415,Z2415⟩,⟨Z3326,(R (R Z6634 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z605,Z4627,(R (R Z7810 u40 40) u104 104),Z605⟩,⟨(R Z1578 u27 27),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2613,Z5968,Z2613,Z2613⟩,⟨Z3563,(R (R (R Z6874 u40 40) u44 44) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4798 u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R Z5344 u90 90),Z1791,Z1791⟩,⟨Z2839,Z6168,Z2839,Z2839⟩,⟨Z3775,(R Z7032 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4107 u117 117),(R Z7297 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R Z4987 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5643 u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6450,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4387 u107 107),(R (R (R Z7623 u40 40) u44 44) u104 104),(R Z386 u104 104)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5102 u20 20) u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2454,(R Z5805 u107 107),Z2454,Z2454⟩,⟨Z3384,(R (R Z6684 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z646,(R Z4719 u117 117),(R (R Z7848 u40 40) u104 104),Z646⟩,⟨(R Z1655 u95 95),(R (R Z5182 u20 20) u84 84),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2656,(R Z6014 u44 44),Z2656,Z2656⟩,⟨Z3613,(R Z6923 u95 95),Z3613,Z3613⟩⟩,⟨⟨Z787,(R Z4842 u76 76),Z787,Z787⟩,⟨Z1848,(R (R Z5377 u90 90) u106 106),Z1848,Z1848⟩,⟨(R u57 Z2938 57),(R (R Z6213 u40 40) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3827,Z7083,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R (R Z7158 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),(R Z4888 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1899,(R Z5407 u90 90),Z1899,Z1899⟩,⟨(R u121 Z2959 121),(R (R Z6276 u40 40) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z287,(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7392 u44 44),Z287⟩,⟨Z1119,(R Z5022 u107 107),Z1119,Z1119⟩,⟨Z2313,Z5692,Z2313,Z2313⟩,⟨(R u126 Z3210 126),Z6526,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z452,Z4490,(R (R (R Z7723 u40 40) u44 44) u104 104),Z452⟩,⟨Z1458,(R (R Z5126 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u57 Z2509 57),(R Z5839 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,Z6746,Z3452,Z3452⟩⟩,⟨⟨Z686,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z686,Z686⟩,⟨Z1706,(R Z5243 u117 117),Z1706,Z1706⟩,⟨Z2695,Z6100,Z2695,Z2695⟩,⟨Z3675,(R Z6973 u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3983 u76 76),Z7200,(R u1 Z41 1)⟩,⟨Z897,(R Z4921 u90 90),Z897,Z897⟩,⟨(R Z1971 u104 104),(R Z5549 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3029 57),Z6340,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4191 u90 90),(R (R Z7481 u40 40) u104 104),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5053 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2382 126),Z5741,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3293 126),(R Z6592 u95 95),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4586 u106 106),(R (R (R Z7771 u40 40) u95 95) u104 104),(R Z518 u27 27)⟩,⟨(R u126 Z1535 126),(R (R Z5147 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2585 u54 54),Z5898,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3519,Z6818,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R Z4771 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,(R Z5308 u117 117),Z1761,Z1761⟩,⟨(R u126 Z2815 126),Z6138,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3739,(R (R Z7011 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4051 u20 20) u84 84),(R (R Z7267 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R Z4947 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5609 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,Z6400,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z335 7),(R Z4284 u90 90),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u7 Z335 7)⟩,⟨Z1222,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1222,Z1222⟩,⟨Z2430,(R Z5777 u106 106),Z2430,Z2430⟩,⟨Z3341,Z6652,Z3341,Z3341⟩⟩,⟨⟨Z621,Z4645,Z7817,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5165 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z5980,Z2629,Z2629⟩,⟨Z3569,(R Z6879 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z758,(R Z4818 u76 76),Z758,Z758⟩,⟨(R Z1813 u107 107),(R Z5355 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6178,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3782,Z7051,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4124 u20 20) u84 84),(R Z7303 u44 44),(R (R Z193 u76 76) u84 84)⟩,⟨Z1076,Z5000,Z1076,Z1076⟩,⟨Z2202,Z5661,Z2202,Z2202⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6468,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4405 u117 117),(R Z7628 u44 44),(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R Z5813 u107 107) u117 117),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3390,(R Z6694 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z651,(R (R (R Z4733 u20 20) u76 76) u84 84),Z651,Z651⟩,⟨Z1659,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1659,Z1659⟩,⟨Z2660,Z6024,Z2660,Z2660⟩,⟨Z3617,(R Z6928 u44 44),Z3617,Z3617⟩⟩,⟨⟨Z799,(R (R Z4849 u76 76) u106 106),Z799,Z799⟩,⟨Z1858,(R (R Z5382 u90 90) u107 107),Z1858,Z1858⟩,⟨(R u57 Z2942 57),Z6224,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3831,(R Z7103 u44 44),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R (R Z7123 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R Z807 u76 76),(R (R Z4863 u76 76) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1866 u104 104),(R (R Z5389 u90 90) u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2947 57),Z6244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4135 u20 20) u84 84),(R Z7334 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5006,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2212 u44 44),(R Z5672 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3199 126),(R Z6493 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4419,Z7641,(R u65 Z421 65)⟩,⟨(R u91 Z1376 91),(R (R Z5113 u20 20) u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2487,Z5821,Z2487,Z2487⟩,⟨Z3433,Z6717,Z3433,Z3433⟩⟩,⟨⟨Z663,(R Z4740 u76 76),Z663,Z663⟩,⟨(R u1 Z1678 1),(R (R Z5199 u90 90) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2665,Z6044,Z2665,Z2665⟩,⟨Z3644,Z6940,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R Z7167 u44 44),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R (R Z4907 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),(R Z5512 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2964 121),Z6300,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z292,(R (R Z4167 u20 20) u84 84),(R (R Z7439 u40 40) u104 104),Z292⟩,⟨Z1126,Z5029,Z1126,Z1126⟩,⟨Z2321,Z5707,Z2321,Z2321⟩,⟨Z3231,(R (R (R Z6551 u28 28) u40 40) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4527,(R (R (R (R Z7736 u28 28) u40 40) u95 95) u104 104),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z5131 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2530,(R Z5848 u117 117),Z2530,Z2530⟩,⟨Z3469,Z6762,Z3469,Z3469⟩⟩,⟨⟨Z692,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z692,Z692⟩,⟨Z1726,(R Z5269 u106 106),Z1726,Z1726⟩,⟨(R (R Z2715 u84 84) u120 120),Z6110,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3712,Z6980,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3999 u76 76),Z7227,(R u65 Z65 65)⟩,⟨(R Z915 u90 90),(R Z4928 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1976 u104 104),Z5560,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6358,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4258 u90 90),Z7501,(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2401,(R (R Z5756 u106 106) u107 107),Z2401,Z2401⟩,⟨(R Z3315 u120 120),(R (R Z6612 u40 40) u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z548,(R (R Z4607 u107 107) u117 117),(R (R (R (R Z7787 u40 40) u44 44) u95 95) u104 104),Z548⟩,⟨(R Z1547 u90 90),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2599,Z5942,Z2599,Z2599⟩,⟨Z3530,(R (R Z6844 u28 28) u44 44),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1767,(R (R Z5331 u90 90) u107 107),Z1767,Z1767⟩,⟨(R u56 Z2826 56),(R (R Z6151 u40 40) u104 104),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3758,(R Z7023 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R (R Z7278 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z4968,Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z5625,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3118,Z6424,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z342 7),(R Z4310 u90 90),(R (R Z7559 u40 40) u104 104),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2443,(R Z5790 u107 107),Z2443,Z2443⟩,⟨Z3357,Z6672,Z3357,Z3357⟩⟩,⟨⟨Z629,Z4667,(R Z7829 u44 44),Z629⟩,⟨Z1646,(R (R Z5171 u20 20) u84 84),Z1646,Z1646⟩,⟨Z2645,(R Z5992 u28 28),Z2645,Z2645⟩,⟨Z3594,Z6903,Z3594,Z3594⟩⟩,⟨⟨Z774,(R (R Z4828 u76 76) u106 106),Z774,Z774⟩,⟨Z1818,(R Z5367 u90 90),Z1818,Z1818⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R Z6194 u28 28),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩,⟨Z3803,(R Z7064 u44 44),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R (R (R Z7132 u28 28) u40 40) u104 104),(R u1 Z17 1)⟩,⟨Z811,(R (R Z4868 u76 76) u107 107),Z811,Z811⟩,⟨Z1871,(R (R Z5393 u90 90) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z6260 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4140 u20 20) u84 84),(R Z7349 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5013 u106 106),Z1103,Z1103⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5678 u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3203 126),Z6512,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4439,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u65 Z428 65)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R (R Z5117 u20 20) u84 84) u106 106),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R Z2501 u104 104),Z5827,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3441,(R (R Z6726 u40 40) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4744 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5207 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2672 56),Z6060,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3651,Z6952,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R (R Z7183 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5524,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6316 u95 95),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z296,(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R (R Z7456 u40 40) u95 95) u104 104),Z296⟩,⟨(R u7 Z1132 7),Z5034,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,(R Z5715 u106 106),Z2336,Z2336⟩,⟨Z3243,(R Z6562 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4555 u106 106) u107 107),(R (R (R Z7754 u28 28) u40 40) u104 104),(R (R Z491 u90 90) u106 106)⟩,⟨Z1490,(R (R Z5136 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u121 Z2547 121),(R Z5859 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3488,Z6785,Z3488,Z3488⟩⟩,⟨⟨Z699,(R (R (R Z4762 u20 20) u76 76) u84 84),Z699,Z699⟩,⟨Z1744,(R Z5283 u107 107),Z1744,Z1744⟩,⟨Z2735,Z6120,Z2735,Z2735⟩,⟨Z3718,Z6986,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4011 u76 76) u106 106),Z7246,(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z4938 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1993 7),Z5565,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z6376,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4267 u90 90),Z7510,(R u71 Z328 71)⟩,⟨(R Z1177 u95 95),(R (R Z5066 u20 20) u84 84),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2407,(R Z5761 u106 106),Z2407,Z2407⟩,⟨Z3321,Z6628,Z3321,Z3321⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4619 u107 107),(R (R Z7803 u40 40) u104 104),(R (R Z571 u28 28) u44 44)⟩,⟨Z1569,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1569,Z1569⟩,⟨Z2610,Z5960,Z2610,Z2610⟩,⟨Z3546,Z6861,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4794 u76 76) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,(R Z5339 u90 90),Z1787,Z1787⟩,⟨(R u56 Z2833 56),Z6160,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3763,(R (R Z7028 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4086 u107 107),(R Z7287 u44 44),(R Z162 u20 20)⟩,⟨Z1054,(R Z4975 u117 117),Z1054,Z1054⟩,⟨(R u121 Z2128 121),Z5631,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3124,Z6440,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z365 71),(R Z4382 u106 106),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u71 Z365 71)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2451,(R Z5796 u107 107),Z2451,Z2451⟩,⟨Z3376,(R (R Z6680 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z637,Z4687,(R (R (R Z7844 u40 40) u44 44) u104 104),Z637⟩,⟨Z1652,(R (R Z5178 u20 20) u84 84),Z1652,Z1652⟩,⟨Z2651,(R (R Z6010 u40 40) u104 104),Z2651,Z2651⟩,⟨Z3609,(R (R Z6912 u40 40) u104 104),Z3609,Z3609⟩⟩,⟨⟨Z779,(R (R Z4839 u76 76) u106 106),Z779,Z779⟩,⟨Z1834,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1834,Z1834⟩,⟨(R u57 Z2933 57),Z6204,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3809,(R (R Z7077 u40 40) u104 104),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R (R Z7147 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z4879 u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R Z5401 u90 90),Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z6271,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R Z7389 u40 40) u104 104),Z269⟩,⟨Z1114,(R Z5019 u106 106),Z1114,Z1114⟩,⟨Z2295,(R Z5683 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3207 126),(R (R Z6516 u40 40) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,Z4465,(R (R Z7713 u40 40) u104 104),Z440⟩,⟨(R u91 Z1427 91),(R (R Z5121 u20 20) u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2505 u104 104),(R Z5833 u117 117),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3447,(R (R Z6743 u40 40) u104 104),Z3447,Z3447⟩⟩,⟨⟨Z681,(R Z4749 u76 76),Z681,Z681⟩,⟨(R u65 Z1701 65),(R Z5231 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2683 56),(R (R Z6082 u40 40) u104 104),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3670,Z6965,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7195,(R u1 Z38 1)⟩,⟨Z882,(R (R Z4916 u20 20) u84 84),Z882,Z882⟩,⟨Z1957,(R (R Z5542 u106 106) u107 107),Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R (R Z6329 u40 40) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4183 u20 20) u84 84),(R (R Z7474 u40 40) u104 104),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5043 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2345,Z5730,Z2345,Z2345⟩,⟨(R Z3261 u95 95),(R Z6580 u95 95),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z500,(R (R Z4575 u106 106) u117 117),(R (R (R Z7762 u28 28) u40 40) u104 104),Z500⟩,⟨Z1498,(R (R Z5141 u20 20) u84 84),Z1498,Z1498⟩,⟨Z2576,(R Z5871 u117 117),Z2576,Z2576⟩,⟨Z3501,Z6794,Z3501,Z3501⟩⟩,⟨⟨Z703,(R (R (R Z4767 u20 20) u76 76) u84 84),Z703,Z703⟩,⟨Z1757,(R Z5294 u117 117),Z1757,Z1757⟩,⟨(R Z2743 u54 54),(R Z6130 u28 28),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3735,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4042 u76 76),(R (R (R Z7260 u40 40) u95 95) u104 104),Z88⟩,⟨(R u91 Z954 91),(R (R Z4943 u90 90) u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2016 71),(R Z5583 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6386 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4278 u90 90) u107 107),(R (R Z7517 u40 40) u104 104),(R u71 Z332 71)⟩,⟨(R u56 Z1202 56),(R (R Z5071 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2425,(R (R Z5770 u106 106) u117 117),Z2425,Z2425⟩,⟨Z3328,(R (R Z6636 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z606,(R Z4635 u117 117),(R Z7812 u44 44),Z606⟩,⟨(R Z1579 u27 27),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2619,Z5970,Z2619,Z2619⟩,⟨Z3564,(R (R Z6875 u40 40) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z746 71),(R Z4815 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,(R Z5346 u90 90),Z1794,Z1794⟩,⟨Z2868,Z6172,Z2868,Z2868⟩,⟨Z3776,(R Z7043 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4115,(R Z7298 u95 95),(R Z190 u84 84)⟩,⟨(R Z1073 u117 117),Z4990,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5649 u117 117),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6452,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z387,Z4391,(R (R Z7625 u40 40) u104 104),Z387⟩,⟨(R u121 Z1279 121),(R (R Z5103 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5806 u107 107),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3385,(R (R Z6685 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z647,(R Z4720 u117 117),Z647,Z647⟩,⟨(R Z1656 u95 95),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2657,(R Z6016 u44 44),Z2657,Z2657⟩,⟨Z3614,Z6924,Z3614,Z3614⟩⟩,⟨⟨Z788,(R Z4843 u76 76),Z788,Z788⟩,⟨Z1852,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1852,Z1852⟩,⟨(R u57 Z2939 57),(R (R Z6214 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3828,Z7084,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R (R (R Z7163 u40 40) u44 44) u104 104),(R u65 Z26 65)⟩,⟨(R u1 Z830 1),(R (R Z4900 u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,(R Z5410 u90 90),Z1902,Z1902⟩,⟨(R u121 Z2960 121),Z6284,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z288,(R (R Z4162 u20 20) u84 84),(R Z7393 u44 44),Z288⟩,⟨Z1121,(R Z5023 u107 107),Z1121,Z1121⟩,⟨(R Z2316 u46 46),Z5696,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3211,Z6528,Z3211,Z3211⟩⟩,⟨⟨Z453,(R Z4498 u117 117),(R (R Z7724 u40 40) u104 104),Z453⟩,⟨Z1459,(R (R Z5127 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u57 Z2512 57),Z5841,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,Z6747,Z3454,Z3454⟩⟩,⟨⟨Z687,(R (R (R Z4754 u20 20) u76 76) u84 84),Z687,Z687⟩,⟨Z1712,Z5246,Z1712,Z1712⟩,⟨Z2700,Z6102,Z2700,Z2700⟩,⟨Z3677,Z6975,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3986 u76 76) u90 90),Z7203,(R u1 Z43 1)⟩,⟨Z909,Z4923,Z909,Z909⟩,⟨(R Z1972 u104 104),(R Z5550 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3030 57),Z6342,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4199,(R (R Z7482 u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2384 126),(R Z5748 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3294 126),(R Z6594 u95 95),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4587 u106 106),(R (R Z7772 u44 44) u95 95),(R Z519 u27 27)⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2586 u54 54),Z5906,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3521,(R Z6825 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R Z4772 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1762 u106 106),(R Z5309 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2816 126),Z6144,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3741,Z7016,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,Z7270,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z4948 u90 90) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R (R Z5613 u106 106) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3107,Z6404,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z336 7),(R Z4291 u90 90),(R (R Z7541 u40 40) u104 104),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2431,(R Z5781 u106 106),Z2431,Z2431⟩,⟨Z3351,(R (R Z6653 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z623,Z4646,(R (R (R Z7823 u40 40) u44 44) u104 104),Z623⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5166 u20 20) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z5984,Z2632,Z2632⟩,⟨Z3570,(R Z6880 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z762,(R Z4820 u76 76),Z762,Z762⟩,⟨Z1814,(R Z5357 u90 90),Z1814,Z1814⟩,⟨(R (R Z2874 u117 117) u120 120),Z6180,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3783,(R Z7058 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4126 u20 20) u84 84) u90 90),Z7309,Z194⟩,⟨Z1077,Z5001,Z1077,Z1077⟩,⟨Z2204,(R Z5664 u106 106),Z2204,Z2204⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6472,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4407 u117 117),(R Z7633 u28 28),(R u1 Z404 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5107 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z5816 u107 107),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3422,(R Z6695 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z652,(R Z4734 u76 76),Z652,Z652⟩,⟨(R u1 Z1663 1),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6028,Z2661,Z2661⟩,⟨Z3619,Z6929,Z3619,Z3619⟩⟩,⟨⟨Z800,(R (R (R Z4859 u76 76) u106 106) u107 107),Z800,Z800⟩,⟨Z1859,(R (R Z5383 u90 90) u107 107),Z1859,Z1859⟩,⟨(R u57 Z2943 57),Z6226,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3833,Z7107,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R Z7124 u44 44),(R u1 Z13 1)⟩,⟨Z808,(R (R (R Z4864 u76 76) u106 106) u117 117),Z808,Z808⟩,⟨(R Z1867 u104 104),(R Z5390 u90 90),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2948 57),Z6248,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4136 u20 20) u84 84),Z7337,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5008 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2285,(R Z5673 u107 107),Z2285,Z2285⟩,⟨(R u126 Z3200 126),(R Z6495 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4427,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u65 Z422 65)⟩,⟨(R u91 Z1377 91),(R (R Z5114 u20 20) u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2490,Z5823,Z2490,Z2490⟩,⟨Z3434,Z6719,Z3434,Z3434⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4741 u76 76) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1680,(R Z5200 u90 90),Z1680,Z1680⟩,⟨Z2666,Z6048,Z2666,Z2666⟩,⟨Z3645,(R (R Z6941 u40 40) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7168 u44 44),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z4908 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),Z5513,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6304,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z293,(R (R Z4168 u20 20) u84 84),(R Z7440 u44 44),Z293⟩,⟨Z1127,Z5030,Z1127,Z1127⟩,⟨Z2325,(R (R Z5708 u106 106) u107 107),Z2325,Z2325⟩,⟨(R Z3232 u64 64),(R (R (R Z6552 u28 28) u40 40) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4539 u117 117),(R (R (R Z7743 u28 28) u40 40) u104 104),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1471 u30 30),(R (R Z5132 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2535 121),(R Z5849 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,(R (R Z6774 u40 40) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z693,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z693,Z693⟩,⟨Z1729,(R Z5275 u106 106),Z1729,Z1729⟩,⟨(R (R Z2717 u84 84) u120 120),Z6111,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3713,Z6981,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4002 u76 76),(R (R Z7233 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4929,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z5561,Z1977,Z1977⟩,⟨(R u121 Z3055 121),Z6360,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4259 u90 90),(R Z7502 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2402,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2402,Z2402⟩,⟨Z3317,(R Z6614 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z551,(R Z4614 u107 107),(R (R (R Z7789 u40 40) u95 95) u104 104),Z551⟩,⟨Z1557,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1557,Z1557⟩,⟨Z2602,Z5950,Z2602,Z2602⟩,⟨Z3531,(R (R (R Z6851 u40 40) u95 95) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1768,(R Z5332 u90 90),Z1768,Z1768⟩,⟨(R u56 Z2827 56),(R (R Z6152 u40 40) u104 104),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3759,Z7024,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4079,(R (R (R Z7283 u40 40) u44 44) u104 104),Z141⟩,⟨Z1047,(R Z4969 u106 106),Z1047,Z1047⟩,⟨(R u57 Z2089 57),Z5626,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3119,Z6428,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z361 71),(R Z4311 u90 90),(R (R Z7560 u40 40) u104 104),(R u71 Z361 71)⟩,⟨Z1235,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1235,Z1235⟩,⟨(R Z2448 u107 107),(R Z5791 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3372,(R (R (R Z6674 u40 40) u44 44) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z631,Z4670,Z7832,Z631⟩,⟨Z1649,(R (R Z5172 u20 20) u84 84),Z1649,Z1649⟩,⟨Z2646,(R Z5996 u95 95),Z2646,Z2646⟩,⟨Z3595,Z6905,Z3595,Z3595⟩⟩,⟨⟨Z775,(R Z4830 u76 76),Z775,Z775⟩,⟨Z1821,(R Z5368 u90 90),Z1821,Z1821⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6196 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨Z3805,(R Z7072 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R (R Z7133 u28 28) u44 44),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z4869 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5395 u90 90),Z1879,Z1879⟩,⟨(R u121 Z2953 121),Z6264,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z247,(R (R Z4142 u20 20) u84 84),(R (R (R Z7357 u28 28) u40 40) u104 104),Z247⟩,⟨Z1105,(R Z5015 u106 106),Z1105,Z1105⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5679 u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3204 126),(R (R Z6513 u40 40) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4443,(R (R Z7693 u28 28) u44 44),(R u65 Z430 65)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R Z2502 u104 104),(R Z5828 u117 117),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3443,Z6733,Z3443,Z3443⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4745 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5222,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2677 56),(R Z6068 u95 95),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3653,Z6953,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3903 u20 20) u84 84),(R Z7192 u28 28),Z35⟩,⟨(R u65 Z856 65),(R (R Z4913 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5527,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6320,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z297,(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7463 u40 40) u104 104),Z297⟩,⟨(R u7 Z1135 7),Z5035,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2339,(R Z5716 u106 106),Z2339,Z2339⟩,⟨Z3258,(R Z6568 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4559 u106 106),(R (R (R (R Z7759 u28 28) u40 40) u44 44) u104 104),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1495 u95 95),(R (R Z5137 u20 20) u84 84),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u121 Z2548 121),Z5862,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3489,(R (R Z6788 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z700,(R (R (R Z4763 u20 20) u76 76) u84 84),Z700,Z700⟩,⟨Z1750,Z5286,Z1750,Z1750⟩,⟨Z2738,Z6124,Z2738,Z2738⟩,⟨Z3719,(R (R Z6987 u40 40) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4014 u76 76) u107 107),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4939 u90 90),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u7 Z1995 7),Z5575,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6380,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4271 u90 90),(R Z7512 u28 28),(R u71 Z329 71)⟩,⟨Z1182,(R (R Z5067 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2409,(R Z5762 u106 106),Z2409,Z2409⟩,⟨Z3322,Z6632,Z3322,Z3322⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4623,(R (R (R Z7808 u40 40) u44 44) u104 104),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1574 u27 27),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2611,Z5962,Z2611,Z2611⟩,⟨Z3547,(R (R Z6864 u40 40) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,(R Z5341 u90 90),Z1788,Z1788⟩,⟨(R u56 Z2834 56),Z6162,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3764,(R (R Z7029 u40 40) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z163,(R Z4087 u107 107),(R Z7288 u44 44),Z163⟩,⟨Z1060,(R Z4981 u106 106),Z1060,Z1060⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5634 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6442,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4383 u106 106),(R (R Z7607 u40 40) u104 104),(R u71 Z366 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2452 u107 107),(R Z5801 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3378,(R (R Z6682 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z641,Z4691,(R (R (R Z7845 u40 40) u44 44) u104 104),Z641⟩,⟨(R Z1653 u95 95),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2652,(R (R Z6011 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3610,Z6920,Z3610,Z3610⟩⟩,⟨⟨Z780,(R (R Z4840 u76 76) u107 107),Z780,Z780⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5374 u90 90) u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u57 Z2935 57),Z6208,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3823,(R Z7078 u44 44),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R (R Z7153 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R Z4881 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1897,(R Z5402 u90 90),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6272,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R (R (R Z4152 u20 20) u84 84) u106 106),(R (R Z7390 u40 40) u104 104),Z270⟩,⟨Z1115,(R Z5020 u106 106),Z1115,Z1115⟩,⟨Z2306,Z5685,Z2306,Z2306⟩,⟨(R u126 Z3208 126),(R Z6519 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z446,Z4467,(R Z7714 u44 44),Z446⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2506 u104 104),(R Z5834 u117 117),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3449,(R Z6744 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z682,(R Z4750 u76 76),Z682,Z682⟩,⟨(R u65 Z1703 65),Z5234,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2690 u20 20),(R (R Z6084 u40 40) u104 104),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3671,(R (R Z6966 u40 40) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R Z7197 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R (R Z4919 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1968,(R Z5543 u106 106),Z1968,Z1968⟩,⟨(R u57 Z3020 57),(R (R Z6332 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4186 u20 20) u84 84),(R (R (R Z7479 u40 40) u44 44) u104 104),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5047 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2346,Z5736,Z2346,Z2346⟩,⟨(R Z3263 u95 95),(R (R (R Z6582 u40 40) u95 95) u104 104),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4582 u106 106),(R (R Z7763 u28 28) u44 44),(R Z514 u27 27)⟩,⟨(R Z1499 u95 95),(R (R Z5142 u20 20) u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2581 u54 54),Z5874,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3503,Z6795,Z3503,Z3503⟩⟩,⟨⟨Z704,(R (R Z4768 u76 76) u90 90),Z704,Z704⟩,⟨(R Z1759 u106 106),Z5296,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2744 u54 54),(R Z6132 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3737,(R Z7003 u95 95),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4043 u76 76),(R (R Z7261 u44 44) u95 95),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z958 91),(R Z4944 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2018 71),Z5590,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3102,Z6392,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4279 u90 90) u107 107),(R Z7518 u44 44),(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),(R (R Z5072 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2427,(R Z5772 u106 106),Z2427,Z2427⟩,⟨Z3335,(R Z6638 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z609,Z4641,(R Z7814 u44 44),Z609⟩,⟨Z1606,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1606,Z1606⟩,⟨Z2620,Z5972,Z2620,Z2620⟩,⟨Z3566,(R (R Z6876 u40 40) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4816 u76 76) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R Z5352 u90 90),Z1797,Z1797⟩,⟨Z2869,Z6174,Z2869,Z2869⟩,⟨Z3778,(R (R Z7048 u40 40) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4119,Z7299,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1074 u117 117),(R Z4993 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2161 u46 46),Z5652,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6460 u95 95),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4392,(R (R Z7626 u40 40) u104 104),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5104 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5810 u107 107),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3386,(R (R Z6686 u40 40) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z649,Z4730,Z649,Z649⟩,⟨(R Z1657 u95 95),(R (R Z5185 u20 20) u84 84),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2658,Z6020,Z2658,Z2658⟩,⟨Z3615,Z6926,Z3615,Z3615⟩⟩,⟨⟨Z794,(R Z4847 u76 76),Z794,Z794⟩,⟨Z1853,(R (R Z5380 u90 90) u106 106),Z1853,Z1853⟩,⟨(R u57 Z2940 57),(R (R Z6216 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3829,(R (R Z7090 u40 40) u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R (R Z7164 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4903 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R (R Z5413 u90 90) u117 117),Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z6292,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,(R (R Z4163 u20 20) u84 84),(R (R Z7406 u40 40) u104 104),Z289⟩,⟨Z1123,(R Z5024 u107 107),Z1123,Z1123⟩,⟨(R Z2318 u46 46),(R Z5698 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3228,Z6532,Z3228,Z3228⟩⟩,⟨⟨Z456,Z4506,(R (R Z7725 u40 40) u104 104),Z456⟩,⟨Z1461,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1461,Z1461⟩,⟨(R u57 Z2518 57),Z5842,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3455,(R Z6754 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z689,(R (R (R Z4755 u20 20) u76 76) u84 84),Z689,Z689⟩,⟨Z1714,(R Z5249 u107 107),Z1714,Z1714⟩,⟨Z2706,Z6104,Z2706,Z2706⟩,⟨Z3707,Z6976,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3993 u76 76),Z7204,(R u65 Z62 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4925,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1973 u104 104),(R Z5551 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3032 57),Z6348,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4215 u106 106),(R Z7483 u44 44),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R Z5059 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2388 126),(R Z5749 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3302 126),(R Z6596 u95 95),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4590 u107 107),(R Z7774 u95 95),(R u91 Z531 91)⟩,⟨(R u126 Z1541 126),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2589,Z5910,Z2589,Z2589⟩,⟨Z3522,Z6828,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4774 u76 76) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u106 106),Z5312,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2818 126),Z6148,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3754,(R (R Z7017 u40 40) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4058 u90 90),(R (R Z7273 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R Z4950 u90 90),Z1027,Z1027⟩,⟨(R u71 Z2023 71),(R Z5616 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,Z6406,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z337 7),(R Z4294 u90 90),(R (R Z7547 u40 40) u104 104),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2435,(R (R Z5784 u106 106) u117 117),Z2435,Z2435⟩,⟨Z3352,(R (R Z6654 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z625,Z4647,(R (R Z7824 u40 40) u104 104),Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5167 u20 20) u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2634,Z5986,Z2634,Z2634⟩,⟨Z3589,(R Z6891 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z770,(R (R Z4822 u76 76) u117 117),Z770,Z770⟩,⟨(R Z1815 u107 107),(R Z5361 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6184,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨Z3784,Z7060,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7316 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5002 u106 106),Z1079,Z1079⟩,⟨Z2207,(R Z5666 u106 106),Z2207,Z2207⟩,⟨(R u126 Z3195 126),(R (R Z6476 u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4408 u117 117),Z7636,(R u1 Z405 1)⟩,⟨(R u91 Z1369 91),(R (R Z5108 u20 20) u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2481,Z5817,Z2481,Z2481⟩,⟨Z3425,Z6702,Z3425,Z3425⟩⟩,⟨⟨Z653,(R Z4737 u76 76),Z653,Z653⟩,⟨(R u1 Z1669 1),(R (R Z5192 u20 20) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2662,Z6032,Z2662,Z2662⟩,⟨Z3620,Z6931,Z3620,Z3620⟩⟩,⟨⟨Z804,(R (R Z4860 u76 76) u106 106),Z804,Z804⟩,⟨Z1860,(R (R Z5384 u90 90) u107 107),Z1860,Z1860⟩,⟨(R u57 Z2944 57),Z6228,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3835,(R Z7108 u28 28),Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32958 ok32958)
