import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38708 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080949681804935196) (lf 7453205264187376533526) (lf 155653)) (node (lf 106113677910173) (lf 7379562406379015110684) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 126457259802696) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 134702523777060) (lf 15369789603) (lf 15369789603))) (node (node (lf 614411) (lf 109960223178824) (lf 8191327234213792120864) (lf 614411)) (node (lf 12416508041) (lf 9150485875051465343020) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 136353669906516) (lf 1630279) (lf 1630279)) (node (lf 13503521126143398363182) (lf 1130512370872401982) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161191059) (lf 125353654567012) (lf 122057602613296) (lf 14161191059)) (node (lf 11879702699) (lf 8486457135990288580660) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 16643981418) (lf 130305886871749) (lf 130305886871749)) (node (lf 1121531563521802424) (lf 7969714090555602108424) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073868947) (lf 13422362648) (lf 1071975465952804952) (lf 120409073868947)) (node (lf 16577454265) (lf 9150593969139103825978) (lf 16577454265) (lf 16577454265)) (node (lf 66526426882073) (lf 1103492969312894996) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 96766418878476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 837768496066019380) (lf 999900282413105174) (lf 1204363)) (node (lf 11208532131) (lf 8412670146501176623132) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 1008918473831350348) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099004218327990436) (lf 1103490771497566246) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552835717) (lf 1026932874287022156) (lf 7969903257133114802212) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 8855419034664868462636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035941177416278150) (lf 126450951569494) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192107185) (lf 1130514570432561222) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 83418980732527781374738436) (lf 16107266160) (lf 999910180299456586) (lf 83418980732527781374738436)) (node (lf 62126769446929) (lf 8855419039062914973748) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893198023) (lf 1130514566271811592) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 999900281473581064) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 131948912230424) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 8043735284817523802176) (lf 16711622837) (lf 16711622837)) (node (lf 123159866671304) (lf 138001058545686) (lf 123159866671304) (lf 123159866671304)) (node (lf 131950724382727) (lf 1071933684510949388) (lf 131950724382727) (lf 131950724382727)))) (node (node (node (lf 4630814725) (lf 1080962875676033076) (lf 6272613645666841002010) (lf 4630814725)) (node (lf 12148056227) (lf 123155772080156) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 136353133035596) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 1130512369530224682) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302667) (lf 1080980468130512980) (lf 8781650069469870669862) (lf 1302667)) (node (lf 24741830492172) (lf 9150666019036560490540) (lf 24741830492172) (lf 24741830492172)) (node (lf 119310502125705) (lf 1117012562409242714) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007251) (lf 16846094424) (lf 2007251) (lf 2007251))) (node (node (lf 84023517438318590189256710) (lf 94563771711512) (lf 8191264200311683235902) (lf 84023517438318590189256710)) (node (lf 12953460881) (lf 1080962874132480052) (lf 12953460881) (lf 12953460881)) (node (lf 981901281160872082) (lf 1130496974353940492) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277079) (lf 122054918258696) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 1080990361923141656) (lf 4228128799) (lf 4228128799)) (node (lf 103916399583387) (lf 9150666030031676768320) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331803290) (lf 1130500273828397082) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 119856096296984) (lf 6272631656766815633428) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1122439) (lf 1080966174479351866) (lf 8191327230915257237530) (lf 1122439)) (node (lf 1324083581831888902) (lf 7527082324569524437036) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 117111747322053) (lf 1008922871877861460) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076604459) (lf 1130534360165761072) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 1008926172358901850) (lf 111062083518506) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 8486403092794760036404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99740291233317385788735498) (lf 9150621013826612281444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007221) (lf 76974940848136) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 1116991671687872536) (lf 13288407110) (lf 1269787)) (node (lf 1482805) (lf 9150485882748046737466) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 1103469879568367636) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 7453160222693544607756) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 1117002666804428872) (lf 12685058221) (lf 12685058221)) (node (lf 6510329944) (lf 1130507970812559392) (lf 6510329944) (lf 6510329944)) (node (lf 864776899690758172) (lf 999900282278887444) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 548883) (lf 837764098019508268) (lf 90170020102166) (lf 548883)) (node (lf 123705863938193) (lf 105563585773596) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 9150666034429723279432) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 1130514568150859812) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 1008916276754251848) (lf 828755800930730020) (lf 1663115)) (node (lf 12416589961) (lf 112161729380396) (lf 12416589961) (lf 12416589961)) (node (lf 56630151028807) (lf 1080983764853276758) (lf 56630151028807) (lf 56630151028807)) (node (lf 131957436235982) (lf 16845881406) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 15301959780) (lf 104465953521726) (lf 12013756563)) (node (lf 11745452199) (lf 116560312827956) (lf 11745452199) (lf 11745452199)) (node (lf 129756131049668) (lf 1130484879457419272) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056429) (lf 7231871349203642138632) (lf 2056429) (lf 2056429))) (node (node (lf 8043618171440365453450) (lf 116554004594712) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819161239) (lf 1035930175990972474) (lf 12819161239) (lf 12819161239)) (node (lf 66526426865737) (lf 1103500665894404116) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293511) (lf 972878683977744396) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 918833289358835764) (lf 107762206408726) (lf 1597587)) (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 869299194036617376) (lf 1026932872340865100) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029942616135) (lf 16845684774) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046280383705464964) (lf 1117004867103031372) (lf 7453250308979743342630) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 1008900881645305900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259987013) (lf 868438) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175186096) (lf 1130525565549002822) (lf 16175186096) (lf 16175186096))) (node (node (lf 99516339626117) (lf 774704900767711256) (lf 1507432) (lf 99516339626117)) (node (lf 11879702701) (lf 8486511179185817124916) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 1130525561388253192) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 104462731952136) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 1117012562409111576) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 12885606464) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454554312) (lf 1130512368188047382) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 94567328481304) (lf 7969669061156398088212) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 13221568645) (lf 12080734260) (lf 7453223280784909303834) (lf 13221568645)) (node (lf 12148121765) (lf 125354795368476) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 116555346788436) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1130525563669954602) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 14227767307) (lf 792726999885283370) (lf 1433735)) (node (lf 97318390292621) (lf 8412553066105004310580) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514207752328) (lf 136354072559706) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023635) (lf 16443621486) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768341) (lf 94565113888792) (lf 7969885260326791331908) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 131953475846196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48384216547348) (lf 1130511268005314572) (lf 48384216547348) (lf 48384216547348)) (node (lf 3244315) (lf 999873891047030792) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 136347495776280) (lf 6375596059) (lf 6375596059)) (node (lf 9224227824150620029098) (lf 9150503904843137646664) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034767) (lf 1130512368456482842) (lf 53332690034767) (lf 53332690034767)) (node (lf 126452897726488) (lf 90169885884436) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1122313) (lf 954868683179196480) (lf 8781388857392947822624) (lf 1122313)) (node (lf 10847144907794593103878) (lf 810742498040643628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853765) (lf 8486529211176512684116) (lf 117111478853765) (lf 117111478853765)) (node (lf 58830449360938) (lf 138001998348358) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 10805715081) (lf 119853881704455) (lf 8191327239711350259754) (lf 10805715081)) (node (lf 8707709976289488437388) (lf 7822338320538517733428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410416439491) (lf 15301689444) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986798679) (lf 7969660047360073564168) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 1116994970222805016) (lf 8781650087062056714310) (lf 50031738707987)) (node (lf 29140413874196) (lf 116560715481146) (lf 29140413874196) (lf 29140413874196)) (node (lf 65427317907479) (lf 1103473178103300116) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195179) (lf 828747003226963980) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293663) (lf 810733700605444124) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 119860189937736) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 1130514567882424352) (lf 123710025179297) (lf 123710025179297)) (node (lf 954848891969896476) (lf 7305793440084505690132) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1138821) (lf 94567328825388) (lf 6494019608349008805910) (lf 1138821)) (node (lf 1008894837821505680) (lf 109961632350236) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4362469408) (lf 954875278302806092) (lf 4362469408) (lf 4362469408)) (node (lf 57181383442500) (lf 134701181108260) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 80999653353768227677749252) (lf 109960223342664) (lf 909828290805055524) (lf 80999653353768227677749252)) (node (lf 101166211170440) (lf 954857686116761644) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217821735768226848774) (lf 1035951066443415638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080995317645164718) (lf 1130514570298343492) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29138736029715) (lf 1117019160485757030) (lf 1071964475802632260) (lf 29138736029715)) (node (lf 16040452263) (lf 1035926877187522612) (lf 16040452263) (lf 16040452263)) (node (lf 129756131000460) (lf 1130493675550572552) (lf 129756131000460) (lf 129756131000460)) (node (lf 1941693) (lf 747672311913824264) (lf 1941693) (lf 1941693))) (node (node (lf 18143888236557) (lf 1035944469373550616) (lf 18143888236557) (lf 18143888236557)) (node (lf 855785096216887446) (lf 12483117114) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287234073) (lf 1130534358286712852) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 1008905281637974068) (lf 7969885235038023893014) (lf 872488965)) (node (lf 1351717) (lf 1116978477548617756) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 8855473095452583051340) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 137999850209318) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 647185) (lf 116557561380948) (lf 999900283486847014) (lf 647185)) (node (lf 837765199679471754) (lf 1026915280154820652) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57729259986953) (lf 9150593986731289870426) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 1130534361642156102) (lf 974899) (lf 974899))) (node (node (lf 810733704834072708) (lf 1035913683047514136) (lf 1071975470918910040) (lf 810733704834072708)) (node (lf 16174686383) (lf 8486529193584326639668) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 1130484879725854732) (lf 5839167571) (lf 5839167571)) (node (lf 3162383) (lf 8781532959386884407304) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 1117015860944044056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 9150611986836148224064) (lf 1531963) (lf 1531963)) (node (lf 51683154083914) (lf 1130525562327777302) (lf 51683154083914) (lf 51683154083914)) (node (lf 105562444922904) (lf 84672327663636) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 11074183301) (lf 954865384912748602) (lf 12349292570) (lf 11074183301)) (node (lf 15369412773) (lf 126454307012636) (lf 15369412773) (lf 15369412773)) (node (lf 55531042054213) (lf 8265123246295321624660) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642343) (lf 138001058758704) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695919) (lf 125353654517846) (lf 999900283755282474) (lf 1695919)) (node (lf 130303739125901) (lf 9150449850652492824628) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 126458870415456) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 138003608305758) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233367) (lf 900818886352863256) (lf 118760409858116) (lf 48930482233367)) (node (lf 12550840499) (lf 864793390150582330) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 16845471756) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211553) (lf 828743704692031500) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 16643981336) (lf 10805829787) (lf 10805829787)) (node (lf 9224227823600260169882) (lf 8265096218100487585864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195679) (lf 137999044902938) (lf 123710025195679) (lf 123710025195679)) (node (lf 136348502523928) (lf 7453250299084138692628) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 9740205143287027277830) (lf 1026926277485690944) (lf 999900283084193824) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 8043618180232095678508) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 125358553464916) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 2056376) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 14630838362) (lf 101166881767472) (lf 1204243)) (node (lf 4228259887) (lf 918833287144243252) (lf 4228259887) (lf 4228259887)) (node (lf 981896882577490058) (lf 1080990361923174502) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2039929) (lf 82472499068936) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 12885426200) (lf 8781650089261079969866) (lf 85232590957989897410068490)) (node (lf 103915996881045) (lf 102261695627322) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603593) (lf 134702523645972) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326251) (lf 828750301761896460) (lf 3326251) (lf 3326251))) (node (node (lf 35736342700049) (lf 8855247889082935050268) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732417495893935505438) (lf 8486529204579442917448) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709958062240) (lf 134700912672800) (lf 123709958062240) (lf 123709958062240)) (node (lf 1008892087498440732) (lf 7969903248337021779988) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 1138823) (lf 1035922481624170540) (lf 828759098526138390) (lf 1138823)) (node (lf 1335331) (lf 918820093004709916) (lf 1335331) (lf 1335331)) (node (lf 106115691389089) (lf 13690912844) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 1130500274633703462) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479126669) (lf 954875280517398604) (lf 1071957877390688292) (lf 112710479126669)) (node (lf 58827831877675) (lf 1035922479141011500) (lf 58827831877675) (lf 58827831877675)) (node (lf 127007486189767) (lf 15033172054) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584202856) (lf 1130522266879852612) (lf 7584202856) (lf 7584202856))) (node (node (lf 46731190542357) (lf 136348770959466) (lf 108864000032838) (lf 46731190542357)) (node (lf 35737416622125) (lf 12080300084) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 134702523547656) (lf 7449731147) (lf 7449731147)) (node (lf 3219847) (lf 96766150443016) (lf 3219847) (lf 3219847))) (node (node (lf 17594132414476) (lf 14227767320) (lf 17594132414476) (lf 17594132414476)) (node (lf 1107989974287171734) (lf 8486403099391829803072) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136904298930389) (lf 1130494776001740822) (lf 136904298930389) (lf 136904298930389)) (node (lf 3342703) (lf 909804097522712588) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409392645) (lf 1035926879402246196) (lf 909809595080851478) (lf 1409392645)) (node (lf 55528894275589) (lf 9150566931048665137180) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 1117004865827848268) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1130500274902138922) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 1026937272601968724) (lf 108862791794726) (lf 1187975)) (node (lf 24741897609229) (lf 126455380754476) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 1035947768177016922) (lf 57730333745161) (lf 57730333745161)) (node (lf 64877763379250) (lf 134703731245130) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7822230220957683957892) (lf 10469212184) (lf 7453376422963449479230) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 125356405981236) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 1103472078054785036) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 111059801817096) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413179532) (lf 1080989262411497496) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 34088820293674) (lf 126456722931776) (lf 34088820293674) (lf 34088820293674)) (node (lf 122610245001371) (lf 1130491477735243802) (lf 122610245001371) (lf 122610245001371)) (node (lf 116557292929048) (lf 7453205263087864905748) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 73735) (lf 1026922978950807610) (lf 7453340374375221149722) (lf 73735)) (node (lf 125905692565637) (lf 9150666010240467468316) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 9150566961834990714964) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454227529) (lf 16443113520) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 136348502523990) (lf 7969876238833885413418) (lf 2214731789)) (node (lf 130304007577741) (lf 900818887292551220) (lf 130304007577741) (lf 130304007577741)) (node (lf 58829979607107) (lf 9150666047623862812768) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 6051162634893771505672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48929945329673) (lf 1026919677798285336) (lf 1071964470836527172) (lf 48929945329673)) (node (lf 1466531) (lf 900822185827434554) (lf 1466531) (lf 1466531)) (node (lf 1098997070630109332) (lf 1130534357749841932) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178789) (lf 6051207673089068548108) (lf 3178789) (lf 3178789))) (node (node (lf 10671579287) (lf 8412490002516081475612) (lf 10671579287) (lf 10671579287)) (node (lf 12685107357) (lf 1026930672914841672) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 1130496975696117792) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 774704907143184412) (lf 891813891221798932) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 900799099506311300) (lf 12885426187) (lf 8781505950983259668512) (lf 900799099506311300)) (node (lf 12416508069) (lf 9150449846254446313516) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 1117009263874359380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 16845832296) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 123154631311456) (lf 107763951239216) (lf 5570256915)) (node (lf 7449468971) (lf 954862082821095476) (lf 7449468971) (lf 7449468971)) (node (lf 5167988804) (lf 131956831289446) (lf 5167988804) (lf 5167988804)) (node (lf 8121024600) (lf 84671522357256) (lf 8121024600) (lf 8121024600))) (node (node (lf 120407060603027) (lf 1026930672914726936) (lf 14899019870) (lf 120407060603027)) (node (lf 9002857884217955877012) (lf 981886980462428218) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 1103489670777962516) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309873) (lf 828755799320117260) (lf 3309873) (lf 3309873))) (node (node (lf 87046200935750735069642768) (lf 8264979100320919928860) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691405487) (lf 125357748158536) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181475939) (lf 1103475378200330276) (lf 7181475939) (lf 7181475939)) (node (lf 1035913685262712860) (lf 972858890352525332) (lf 1035913685262712860) (lf 1035913685262712860)))))) (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 7969714098252183502870) (lf 286725)) (node (lf 123705863954589) (lf 8043645193033766928412) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325087) (lf 1080973869248757832) (lf 12819325087) (lf 12819325087)) (node (lf 15504007363) (lf 1130507971080994852) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 109960491614280) (lf 999887085186564128) (lf 1155211)) (node (lf 12416589989) (lf 109962706092076) (lf 12416589989) (lf 12416589989)) (node (lf 43435608825923) (lf 1008926169741606998) (lf 43435608825923) (lf 43435608825923)) (node (lf 13503516619794991923246) (lf 1103492972131467326) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403111059) (lf 1117018060974129252) (lf 8191327243009885143088) (lf 10403111059)) (node (lf 11879702695) (lf 954862084163272756) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 136355548954736) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905573990584) (lf 6272631650169745866760) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6862900449933387776138) (lf 1035940071326973976) (lf 1071978764487688286) (lf 6862900449933387776138)) (node (lf 12416508055) (lf 123157785346106) (lf 12416508055) (lf 12416508055)) (node (lf 53332287332425) (lf 1130514567077117972) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162439) (lf 792710507210866700) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 864790093830291508) (lf 101165136936982) (lf 1335435)) (node (lf 11476967587) (lf 8486457122796149047324) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305118384) (lf 9150593979034708475980) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074083391570215076) (lf 1130512369261789222) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552966797) (lf 1035940073810214988) (lf 909817291662245924) (lf 112711552966797)) (node (lf 102816082665643) (lf 9150566939844758159404) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035941177349128326) (lf 1117019159478976598) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175186156) (lf 16443293766) (lf 16175186156) (lf 16175186156))) (node (node (lf 99516339626131) (lf 16644104312) (lf 111063023288394) (lf 99516339626131)) (node (lf 11215908654132681342992) (lf 9150566944242804670516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 16442785800) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 101164197412872) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638235) (lf 136347495612440) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581241) (lf 9150539929242110165056) (lf 1581241) (lf 1581241)) (node (lf 136354476007636) (lf 1130507970141470742) (lf 136354476007636) (lf 136354476007636)) (node (lf 85770966892568) (lf 828744804740546580) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 9463472261) (lf 1080962875944468532) (lf 828750302701420570) (lf 9463472261)) (node (lf 15369281699) (lf 8486529180390187106332) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 1008922871206690900) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 1103492970789290026) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433739) (lf 1117009265149542484) (lf 828759099868315690) (lf 1433739)) (node (lf 26391299260428) (lf 131952938975276) (lf 26391299260428) (lf 26391299260428)) (node (lf 119310502109321) (lf 14630600794) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007219) (lf 16846143582) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044682629126) (lf 1008900880973791256) (lf 8191327250706466537534) (lf 10256777031044682629126)) (node (lf 16174817457) (lf 1116991671688314932) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 1103478675124649996) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 9127657480) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 1117019159478976536) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 131954281152576) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126020317460381850) (lf 138001058578458) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 123154631229464) (lf 6493992585651732906004) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 1237127) (lf 1116994971498381370) (lf 999883786651680794) (lf 1237127)) (node (lf 10847144907794593103878) (lf 7822230229749414133804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 8855446078252865290324) (lf 125907840344261) (lf 125907840344261)) (node (lf 60480320979018) (lf 138001461477438) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 9731940489) (lf 1008926172627337306) (lf 7969903260431649685546) (lf 9731940489)) (node (lf 8707655931444491223180) (lf 900818888634728500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813212455107) (lf 126459138850916) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023543) (lf 828743704423596040) (lf 2023543) (lf 2023543))) (node (node (lf 32437539397651) (lf 12080021528) (lf 8191327255104513048646) (lf 32437539397651)) (node (lf 29140480991253) (lf 9150503897146556252218) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470487) (lf 1130491477332590612) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260711) (lf 82472767504396) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 94568469331996) (lf 14966841503) (lf 14966841503)) (node (lf 12685058205) (lf 13422477384) (lf 12685058205) (lf 12685058205)) (node (lf 53332622901280) (lf 1103489671583268896) (lf 53332622901280) (lf 53332622901280)) (node (lf 900805696441352220) (lf 101165002719252) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 548899) (lf 864785695783780396) (lf 7453232285785140805654) (lf 548899)) (node (lf 123708011454621) (lf 8486403079600620503068) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362584112) (lf 131954818023496) (lf 4362584112) (lf 4362584112)) (node (lf 57731139264549) (lf 16443015204) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1155085) (lf 1026930675263766600) (lf 7453250307880231714852) (lf 1155085)) (node (lf 828759099600830600) (lf 954857684774584364) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630687899719) (lf 1117012562409111638) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436235950) (lf 1130525565012131902) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161240211) (lf 126450951569419) (lf 13154844740) (lf 14161240211)) (node (lf 12819226795) (lf 981883680853770292) (lf 12819226795) (lf 12819226795)) (node (lf 112713499443340) (lf 1130485978969063432) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056381) (lf 7305658325498614562824) (lf 2056381) (lf 2056381))) (node (node (lf 8043618172539877081226) (lf 981901273039798296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16577454247) (lf 8855473085556978401338) (lf 16577454247) (lf 16577454247)) (node (lf 48933972287513) (lf 1130525562193559572) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195211) (lf 999900281742016524) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 954862086109429812) (lf 8781532967083465801750) (lf 1597603)) (node (lf 12013887651) (lf 116558702215196) (lf 12013887651) (lf 12013887651)) (node (lf 869298094524989600) (lf 8855464088253328293964) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029942616103) (lf 1130522264866586662) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980976582794) (lf 13691314252) (lf 891813892429758502) (lf 7527046286980976582794)) (node (lf 783720904639398026) (lf 8855446056262632734764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 40136939708425) (lf 1117024657037197398) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175169712) (lf 134703462809670) (lf 16175169712) (lf 16175169712))) (node (node (lf 117108525670533) (lf 918820090991050776) (lf 15973417070) (lf 117108525670533)) (node (lf 106114751783085) (lf 1008905279691817012) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 134699302060040) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 107761266884616) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638229) (lf 14630469656) (lf 103914654638229) (lf 103914654638229)) (node (lf 136902151184565) (lf 119859653066816) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 1130514567211335702) (lf 1794139) (lf 1794139)) (node (lf 98965106622488) (lf 6272586620770541846548) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 10000375941) (lf 864793392365174842) (lf 7453250302382673575962) (lf 10000375941)) (node (lf 11611185285) (lf 1035913683316555804) (lf 11611185285) (lf 11611185285)) (node (lf 55530505150531) (lf 1080980466318360660) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243941) (lf 134701583761450) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695879) (lf 14228217940) (lf 909828291207708714) (lf 1695879)) (node (lf 103915460059301) (lf 837768493851426868) (lf 103915460059301) (lf 103915460059301)) (node (lf 972888033719779464) (lf 1026943867457142880) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 16846274670) (lf 2023603) (lf 2023603))) (node (node (lf 13745439023113) (lf 1080958476085461016) (lf 891820485338775620) (lf 13745439023113)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 46734747664404) (lf 1130512367516958732) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277083) (lf 1071931485487693832) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 868376) (lf 4228112407) (lf 4228112407)) (node (lf 9224227824150620029082) (lf 112163608428616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913153249393756454942) (lf 1130514567479771162) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 126453166161944) (lf 828753600833699860) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 9739988966106397196292) (lf 954868683447631936) (lf 7453250305681208459296) (lf 9739988966106397196292)) (node (lf 1368227) (lf 9150395803058917769260) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 1026937270387376212) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177957) (lf 134703731900490) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 119856096428122) (lf 1071950177185366058) (lf 11879456905)) (node (lf 1433647) (lf 918833285802065972) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 9150666049822886068324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 828744803935240200) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 12482723864) (lf 118760812511306) (lf 85231410240267290920763402)) (node (lf 3557064724) (lf 981886979388653626) (lf 3557064724) (lf 3557064724)) (node (lf 4353854988144777773078) (lf 1130494775867523092) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3244331) (lf 7453178237092054122508) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732825) (lf 8412526031313100505116) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356244527) (lf 1008916274808094792) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101313240) (lf 16442982432) (lf 15101313240) (lf 15101313240)) (node (lf 954848892238331932) (lf 107762072190996) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1204357) (lf 981879286095626284) (lf 828755799991205910) (lf 1204357)) (node (lf 1008911880453079196) (lf 7822338307344378200092) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 9150539935839179931724) (lf 106115691421873) (lf 106115691421873)) (node (lf 57181383442468) (lf 137999715991588) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 81000834017446539126980612) (lf 1117002667811340360) (lf 972878685588357156) (lf 81000834017446539126980612)) (node (lf 101166882275464) (lf 8855392013067104190508) (lf 101166882275464) (lf 101166882275464)) (node (lf 98531217821735768159698950) (lf 123152416637014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407076245678) (lf 16443277380) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29139004465171) (lf 15436177510) (lf 13289062470) (lf 29139004465171)) (node (lf 16040583343) (lf 98963160743988) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 1130494775062216712) (lf 1695823) (lf 1695823)) (node (lf 137455329968316) (lf 6494019600652427411464) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 15944730714125) (lf 116555346771992) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974287270054) (lf 9150666026733141884986) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769369) (lf 1130488178931875862) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244399) (lf 108861046964236) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409359877) (lf 1008905281906409524) (lf 8191246163922941165590) (lf 1409359877)) (node (lf 29140078338083) (lf 10469687324) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033746499) (lf 9150621000632472748108) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 1103512761730449446) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647215) (lf 981901276328181844) (lf 101166210678822) (lf 647215)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 123159932829786) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 16443326538) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 85769020735512) (lf 122058139566174) (lf 954848892909928580)) (node (lf 132504104607919) (lf 1026919678201331764) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 1130485979237498892) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 7453376393276635529224) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413228692) (lf 15033171992) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34638576115739) (lf 125357211287616) (lf 34638576115739) (lf 34638576115739)) (node (lf 51683154083866) (lf 134700241584150) (lf 51683154083866) (lf 51683154083866)) (node (lf 109960223064088) (lf 8781343814799604269076) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 13221666949) (lf 102263910219834) (lf 972878684917268506) (lf 13221666949)) (node (lf 15369281669) (lf 1080949679992946716) (lf 15369281669) (lf 15369281669)) (node (lf 55531042086981) (lf 8486484175180238897236) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 1130507971886301232) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7600842271574581133446) (lf 126452897726550) (lf 101166479114282) (lf 7600842271574581133446)) (node (lf 103915728511141) (lf 105565196386356) (lf 103915728511141) (lf 103915728511141)) (node (lf 50033081294923) (lf 1080987063388291168) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 1130534363252768862) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346057) (lf 954862082686615576) (lf 122058944790596) (lf 48929945346057)) (node (lf 12148170915) (lf 9150449853951027707962) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 1130525561656688652) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244321) (lf 7453151215494289850380) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 6641602571436743295004) (lf 10805829783) (lf 10805829783)) (node (lf 12953559227) (lf 9150539933640156676168) (lf 12953559227) (lf 12953559227)) (node (lf 123160269373646) (lf 1130534358689366042) (lf 123160269373646) (lf 123160269373646)) (node (lf 136348770959384) (lf 828759098391920660) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 9731907717) (lf 1035933476740448320) (lf 101165808025632) (lf 9731907717)) (node (lf 1892519) (lf 9150422824656682041388) (lf 1892519) (lf 1892519)) (node (lf 125908377182341) (lf 8855473099850629562452) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 134704671424600) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 14630871130) (lf 1071957878195994672) (lf 1543675923)) (node (lf 7449485359) (lf 8855355988668131672116) (lf 7449485359) (lf 7449485359)) (node (lf 981897982089117834) (lf 1117019159479009382) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528373178456) (lf 7969669054559328321544) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 102815008792731) (lf 954873077803057176) (lf 122060286967896) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 1116994970223034426) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 138001058529300) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178801) (lf 7453205258689818394636) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293657) (lf 9150395794262824747036) (lf 53330676293657) (lf 53330676293657)) (node (lf 1432179870104141854) (lf 1026930673317609544) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15101264032) (lf 137999447556128) (lf 15101264032) (lf 15101264032)) (node (lf 1008892087766876188) (lf 909808495569223700) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 1204359) (lf 94567328989228) (lf 909828289865531414) (lf 1204359)) (node (lf 2617548835) (lf 9150503880653881835548) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 9150566957436944203852) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 138001058676774) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552868493) (lf 981896878281670732) (lf 7453340379872779288612) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 94565114232876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927851487757353094) (lf 125351439925334) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129789796400) (lf 1130525565414785092) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 29138736029701) (lf 1106026) (lf 1071965575314260038) (lf 29138736029701)) (node (lf 35737416605713) (lf 8265123228703135580212) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989319) (lf 138001058430984) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 909828288926007304) (lf 3227907) (lf 3227907))) (node (node (lf 15944663597068) (lf 123151745466392) (lf 15944663597068) (lf 15944663597068)) (node (lf 1107989973884518550) (lf 109964048269376) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136903762026697) (lf 1130496975025029142) (lf 136903762026697) (lf 136903762026697)) (node (lf 3252619) (lf 122055186694156) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 1035926879670681652) (lf 10067181590) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 119857237147676) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 13691076684) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 138001058709546) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 1035944471588290644) (lf 8191246172719034187814) (lf 1302673)) (node (lf 26941055082509) (lf 1080958476085968940) (lf 26941055082509) (lf 26941055082509)) (node (lf 468422744657674308) (lf 8855473103149164445786) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 2023669) (lf 138002266128458) (lf 2023669) (lf 2023669))) (node (node (lf 954862087519248516) (lf 810742494416699416) (lf 108864402407486) (lf 954862087519248516)) (node (lf 106114751766673) (lf 8855473082258443518004) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 8191264170624869285896) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 1117018059967332376) (lf 1302559) (lf 1302559)) (node (lf 34088820293658) (lf 1080969471202246720) (lf 34088820293658) (lf 34088820293658)) (node (lf 120410684874907) (lf 1130493676758532122) (lf 120410684874907) (lf 120410684874907)) (node (lf 116557561364504) (lf 7969714097152671875092) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 188423) (lf 1035930178205564986) (lf 108861986488346) (lf 188423)) (node (lf 125906229436549) (lf 131951865233436) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 119860995244116) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738633) (lf 16845766704) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 704519) (lf 7453376411968333201450) (lf 3288473613)) (node (lf 103915460010125) (lf 8043681235024925491252) (lf 103915460010125) (lf 103915460010125)) (node (lf 99739700883462732043010058) (lf 131956428636256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 6272523563778688778248) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233353) (lf 1035926877187244056) (lf 111063962566726) (lf 48930482233353)) (node (lf 1466515) (lf 8265042167208377647162) (lf 1466515) (lf 1466515)) (node (lf 9002984002601856041108) (lf 1103464382010146836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227941) (lf 6272568601973985820684) (lf 3227941) (lf 3227941))) (node (node (lf 12819095707) (lf 8486276978811053899804) (lf 12819095707) (lf 12819095707)) (node (lf 12953559221) (lf 1035937872303800392) (lf 12953559221) (lf 12953559221)) (node (lf 123160269275294) (lf 1130500274231050272) (lf 123160269275294) (lf 123160269275294)) (node (lf 810733703893778460) (lf 909828289731313684) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 106507) (lf 918844284206678088) (lf 8781532972581023940640) (lf 106507)) (node (lf 11208532105) (lf 105564659515436) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 14227947604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929895) (lf 134706147819630) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 1080987065200279648) (lf 108863462883376) (lf 10134659219)) (node (lf 4228243495) (lf 8043735278220454035508) (lf 4228243495) (lf 4228243495)) (node (lf 5167988748) (lf 136354877866086) (lf 5167988748) (lf 5167988748)) (node (lf 136905775325369) (lf 828750301493461000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073885339) (lf 1035937872303685656) (lf 15972810856) (lf 120409073885339)) (node (lf 9002857885867424645268) (lf 9150566947541339553850) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 1130511268542185492) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244351) (lf 7305676342096147333132) (lf 3244351) (lf 3244351))) (node (node (lf 87046201075363972919820304) (lf 8412553052910864777244) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405471) (lf 1035937872572366920) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181492323) (lf 1130496975964553252) (lf 7181492323) (lf 7181492323)) (node (lf 1035913685531148316) (lf 828747003898052630) (lf 1035913685531148316) (lf 1035913685531148316)))))) (node (node (node (node (node (lf 548869) (lf 10470121500) (lf 6272631657866327261206) (lf 548869)) (node (lf 123708011454623) (lf 8486367050803601473564) (lf 123708011454623) (lf 123708011454623)) (node (lf 864796144299262110) (lf 1117002666804592712) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 1130511269615927332) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 981894678989979720) (lf 8781650066171335786528) (lf 1269899)) (node (lf 11879620745) (lf 918828889097732140) (lf 11879620745) (lf 11879620745)) (node (lf 47833655337027) (lf 1035947767908483158) (lf 47833655337027) (lf 47833655337027)) (node (lf 132507192058063) (lf 1130514569895690302) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 1117018061242564708) (lf 909831590682116158) (lf 12013723795)) (node (lf 12819243183) (lf 8855392017465150701620) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871693) (lf 1130480481410842632) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056411) (lf 6493992579054663139336) (lf 2056411) (lf 2056411))) (node (node (lf 8043492070650799079562) (lf 1117004865827602456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16577405079) (lf 9150611983537613340730) (lf 16577405079) (lf 16577405079)) (node (lf 66526963769429) (lf 16442884116) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227975) (lf 909828289194442764) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 900818890580885556) (lf 1071957876451164182) (lf 1597579)) (node (lf 12013838499) (lf 954848890023739420) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118368) (lf 123158993305676) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099008066820014244) (lf 1130514568285077542) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 6346382602072256233604) (lf 112159515033676) (lf 122056797306916) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 119858310889516) (lf 102815948431523) (lf 102815948431523)) (node (lf 1646665) (lf 15435874390) (lf 1646665) (lf 1646665)) (node (lf 132507124990128) (lf 16845946950) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525670547) (lf 16643981323) (lf 1071967774337515594) (lf 117108525670547)) (node (lf 11216124826914795126800) (lf 119858847760436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 16845438984) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 1071957875511640072) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 704536) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 116561118134336) (lf 16711688377) (lf 16711688377)) (node (lf 136354006204616) (lf 1103489670912180246) (lf 136354006204616) (lf 136354006204616)) (node (lf 85771235328024) (lf 7453160227091591118868) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 10000343173) (lf 1116991672963498036) (lf 7453205266386399789082) (lf 10000343173)) (node (lf 125905692565667) (lf 1026906484061798428) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 1026937269984608340) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 1130514568553513002) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 14227767303) (lf 7305703380186586021930) (lf 1695883)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 118760746303684) (lf 9150666044325327929434) (lf 118760746303684) (lf 118760746303684)) (node (lf 2056439) (lf 2007144) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 1026915279751708696) (lf 1071961172301643838) (lf 10671546515)) (node (lf 16174686353) (lf 12080463924) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 1130500272888872972) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162395) (lf 972852293282758664) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 15435874328) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 136352327729216) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1130507970409906202) (lf 1826911) (lf 1826911)) (node (lf 125353386082328) (lf 7231862348601457147924) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 1368199) (lf 900825487919087680) (lf 1071941381092343834) (lf 1368199)) (node (lf 1324114368157466630) (lf 8264952087519248678956) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 112713432342661) (lf 9150593983432754987092) (lf 112713432342661) (lf 112713432342661)) (node (lf 60480320978986) (lf 134703329247300) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10805715085) (lf 1026940571136852058) (lf 909820590197129258) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 9150485879449511854132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410416455883) (lf 1080989262411546724) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147495) (lf 7453151213295266594824) (lf 8121147495) (lf 8121147495))) (node (node (lf 50029725442067) (lf 1035930175722176536) (lf 972886378143219782) (lf 50029725442067)) (node (lf 3557179428) (lf 8265096210403906191418) (lf 3557179428) (lf 3557179428)) (node (lf 65427317907527) (lf 1103472078591655956) (lf 65427317907527) (lf 65427317907527)) (node (lf 3309863) (lf 5903651734897633214476) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104918) (lf 7379508363183486566428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12684992669) (lf 8265123239698251857992) (lf 12684992669) (lf 12684992669)) (node (lf 6510329888) (lf 1130511269347491872) (lf 6510329888) (lf 6510329888)) (node (lf 900805696709787676) (lf 1071957876316946452) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814492802809900) (lf 7969741119849947774998) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 900805694495195164) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362584096) (lf 136352864600136) (lf 4362584096) (lf 4362584096)) (node (lf 55531981545509) (lf 16845668388) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 42333143932933) (lf 1026930675532202056) (lf 765702103586127908) (lf 42333143932933)) (node (lf 101166882275492) (lf 8043735273822407524396) (lf 101166882275492) (lf 101166882275492)) (node (lf 98530627489893313900199942) (lf 14630469718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080995317645164718) (lf 1130534361105285182) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7748434236364146507923) (lf 126453166194790) (lf 999906881764573252) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 1008905279020646452) (lf 16040452267) (lf 16040452267)) (node (lf 129756131049612) (lf 1130488177992351752) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007277) (lf 91268592222216) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 1008922871206674456) (lf 1286173) (lf 1286173)) (node (lf 16577454231) (lf 126456320278586) (lf 16577454231) (lf 16577454231)) (node (lf 66526426865689) (lf 134700107366420) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293515) (lf 101164465848332) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7158066364012550996100) (lf 954862086377865268) (lf 7453376400973216923670) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 1026906483659030556) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 9150611993433217990732) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1130525563401519142) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046286980775231620) (lf 13691347020) (lf 12349390886) (lf 7527046286980775231620)) (node (lf 837765199746654346) (lf 9150593961442522431532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 57730333745223) (lf 16107044950) (lf 57730333745223) (lf 57730333745223)) (node (lf 974947) (lf 138001997692998) (lf 974947) (lf 974947))) (node (node (lf 117110136348821) (lf 85767678558232) (lf 999917876880851032) (lf 117110136348821)) (node (lf 132503030849709) (lf 9150593965840568942644) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978770998051014) (lf 137997836943368) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3244301) (lf 7969876220142187741192) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 1026943867054456856) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 9150593972437638709312) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 16442900502) (lf 52232909840411) (lf 52232909840411)) (node (lf 98965375057944) (lf 828747003763834900) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 11074117765) (lf 900822189384204346) (lf 7453277323980437848090) (lf 11074117765)) (node (lf 15369347237) (lf 8855473069064303984668) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 1117009263874195540) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 138000118644778) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 119855827861590) (lf 12349423658) (lf 1433759)) (node (lf 95119232770189) (lf 9150422829054728552500) (lf 95119232770189) (lf 95119232770189)) (node (lf 118760746303624) (lf 9150612004428334268512) (lf 118760746303624) (lf 118760746303624)) (node (lf 2056419) (lf 134704670769240) (lf 2056419) (lf 2056419))) (node (node (lf 48929945346069) (lf 1116987273641295896) (lf 111063828348996) (lf 48929945346069)) (node (lf 3959857203) (lf 7822284280641524072506) (lf 3959857203) (lf 3959857203)) (node (lf 48384216432660) (lf 1130514566540247052) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293467) (lf 5682263784414951669772) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 1117024657037197336) (lf 6375596055) (lf 6375596055)) (node (lf 9224227824150619963546) (lf 954873077937373256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913148743045081579550) (lf 16845586458) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 9329000472) (lf 6494019607249497178132) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 79791760533807327459983364) (lf 981890277923356679) (lf 8781415878990712094752) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 98967589650476) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 8855464092651374805076) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 138002266783818) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 1080983766665396314) (lf 12349472816) (lf 11879587985)) (node (lf 3288719403) (lf 8265060178308352278580) (lf 3288719403) (lf 3288719403)) (node (lf 927853687049044106) (lf 131956697071716) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040055) (lf 7305586267904576503816) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 105560230330392) (lf 122059347443786) (lf 85232590831888008332066826)) (node (lf 99517816152213) (lf 1008908577555529786) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1130496974890811412) (lf 1777753) (lf 1777753)) (node (lf 3260715) (lf 6051252709085342334988) (lf 3260715) (lf 3260715))) (node (node (lf 53328528777241) (lf 8486313007608072929308) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356244511) (lf 9150593976835685220424) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709958062240) (lf 16845635616) (lf 123709958062240) (lf 123709958062240)) (node (lf 85771235803164) (lf 108861583835156) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 1335429) (lf 1008900883859898412) (lf 7453250300183650320406) (lf 1335429)) (node (lf 1008911880453079184) (lf 8412634117704157593628) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421857) (lf 116561923440716) (lf 106115691421857) (lf 106115691421857)) (node (lf 55531914428452) (lf 1130534359360454692) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 81000834017453136398098442) (lf 13422878792) (lf 999900283352629284) (lf 81000834017453136398098442)) (node (lf 101166882259080) (lf 9150539918246993887276) (lf 101166882259080) (lf 101166882259080)) (node (lf 113812943986883) (lf 1080987063388209238) (lf 113812943986883) (lf 113812943986883)) (node (lf 1974385) (lf 16845930564) (lf 1974385) (lf 1974385))) (node (node (lf 46732801122323) (lf 131948912394247) (lf 972886383511928902) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 1080962874132316212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302214727) (lf 1130496974085505032) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 7453250292487068925960) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 1080980466318344216) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974287270038) (lf 131953878499386) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426767385) (lf 1130491477466808342) (lf 66526426767385) (lf 66526426767385)) (node (lf 3285391) (lf 111060070252556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 1026919680147488820) (lf 111060741341206) (lf 2483101701)) (node (lf 55528894275619) (lf 8486484144393913319452) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 126457528238156) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780391) (lf 1130534359494672422) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 81605370723245044590002182) (lf 1008922873824018516) (lf 1071957877524906022) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 125355869110316) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 9150612001129799385178) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 16845979722) (lf 811059) (lf 811059))) (node (node (lf 954862087519248530) (lf 1080949679992307736) (lf 1071978769453793374) (lf 954862087519248530)) (node (lf 12953460909) (lf 8855464075059188760628) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 1130488178260787212) (lf 6107619411) (lf 6107619411)) (node (lf 3244303) (lf 108860778528776) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228684) (lf 1035953265466703896) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 34638576050203) (lf 1035933474525855808) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033282596890) (lf 137998776467478) (lf 50033282596890) (lf 50033282596890)) (node (lf 109960491499544) (lf 6272613642368306118676) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 13221798021) (lf 981886982677020730) (lf 999900282681540634) (lf 13221798021)) (node (lf 99517413499013) (lf 1116978477548781596) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342723) (lf 981901274113589332) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755017) (lf 1130512369932877872) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187857) (lf 131950455947350) (lf 1071957877793341482) (lf 1187857)) (node (lf 97318390243469) (lf 7527172400960118521908) (lf 97318390243469) (lf 97318390243469)) (node (lf 50032947060803) (lf 1117015860944126048) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 134706147213416) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 98961818288152) (lf 13154189380) (lf 18143619751945)) (node (lf 12148170899) (lf 105565599039546) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 134699570495500) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277089) (lf 81373255860236) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 7527046286976412385308) (lf 12819112095) (lf 12819112095)) (node (lf 12685107381) (lf 116561655005256) (lf 12685107381) (lf 12685107381)) (node (lf 1008928926708908190) (lf 1130493677161185312) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1105944) (lf 7453277320681902964756) (lf 1105944) (lf 1105944)))) (node (node (node (lf 13490004101) (lf 105562445267008) (lf 7453340377673756033056) (lf 13490004101)) (node (lf 15503515811) (lf 7527136367765052981292) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 9150621005030519259220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 138003608961118) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 1026943869671735392) (lf 7305766433879904206896) (lf 1812111379)) (node (lf 3154468903) (lf 9150503893848021368884) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 15435907174) (lf 1679437) (lf 1679437)) (node (lf 8121139304) (lf 675614717875765256) (lf 8121139304) (lf 8121139304))) (node (node (lf 120407194837147) (lf 109956934729752) (lf 14496366680) (lf 120407194837147)) (node (lf 9002857885867424759956) (lf 12482953274) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603545) (lf 1103486372243030036) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211569) (lf 7453223273088327909388) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293649) (lf 98966515908636) (lf 53330676293649) (lf 53330676293649)) (node (lf 1432179320012783646) (lf 8855464086054305038408) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1859683) (lf 1130534359092019232) (lf 1859683) (lf 1859683)) (node (lf 1026906486007955484) (lf 118757188632596) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 1335431) (lf 1080958477897957420) (lf 12349259798) (lf 1335431)) (node (lf 2885984291) (lf 112160655638556) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171361) (lf 119860458373196) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008066820260036) (lf 1130507971215212582) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 95118293049477) (lf 1008918475777507404) (lf 108862657576996) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 1116987273641639980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 1117018059967332438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584202800) (lf 134703328591940) (lf 7584202800) (lf 7584202800))) (node (node (lf 46732801155093) (lf 1138794) (lf 13557497930) (lf 46732801155093)) (node (lf 62126769446957) (lf 8412697181293080428596) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 1130512367248523272) (lf 7449731143) (lf 7449731143)) (node (lf 3252619) (lf 12349145096) (lf 3252619) (lf 3252619))) (node (node (lf 17594132365324) (lf 125351037157400) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526453) (lf 9150503900445091135552) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930377) (lf 1130500273559961622) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 8191327223218675843084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 98965107064884) (lf 8191327228716233981974) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 1008892085552283676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 9150666036628746534988) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1130507971483648042) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 116557293109332) (lf 111061815083046) (lf 1433745)) (node (lf 26391299309604) (lf 1116987273641803820) (lf 26391299309604) (lf 26391299309604)) (node (lf 119310502125765) (lf 126458467762266) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056437) (lf 1130534361910591562) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 918828887084204056) (lf 111063425695806) (lf 1237015)) (node (lf 132504104607917) (lf 9150620987438333214772) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 1130494775330652172) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 8781559980984648679432) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 15301640216) (lf 2214846491) (lf 2214846491)) (node (lf 32438948806682) (lf 1116998268758081600) (lf 32438948806682) (lf 32438948806682)) (node (lf 1126021967331868874) (lf 1130494776270176282) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9060401176) (lf 8191075026037589147668) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 319495) (lf 102261695397895) (lf 111061009776666) (lf 319495)) (node (lf 8412526040113556504708) (lf 136349911810076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 8412724220483030745172) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 1130525564072607792) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731785) (lf 1106006) (lf 108863060230186) (lf 2214731785)) (node (lf 130303739076749) (lf 8265042163909842763828) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 136354475212896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 6493884492663606050824) (lf 2007269) (lf 2007269))) (node (node (lf 396334361072549908) (lf 98963160465432) (lf 118760544075846) (lf 396334361072549908)) (node (lf 12550824099) (lf 8412616119798322495546) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 1130485979774369812) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162407) (lf 6493929530858903093260) (lf 3162407) (lf 3162407))) (node (node (lf 14966579355) (lf 774704904928591900) (lf 14966579355) (lf 14966579355)) (node (lf 12953559213) (lf 109958277021768) (lf 12953559213) (lf 12953559213)) (node (lf 122610177917086) (lf 134702523744288) (lf 122610177917086) (lf 122610177917086)) (node (lf 810733704162213916) (lf 12349243412) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 221195) (lf 954873081225707592) (lf 108862389141536) (lf 221195)) (node (lf 12416589991) (lf 8265042159511796252716) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172895966150788) (lf 9150666041026793046100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929871) (lf 138004682702958) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 1117015861950873696) (lf 111062486171696) (lf 10403094675)) (node (lf 7449468967) (lf 8265096207105371308084) (lf 7449468967) (lf 7449468967)) (node (lf 42336164282380) (lf 1117024657037197418) (lf 42336164282380) (lf 42336164282380)) (node (lf 136905708437720) (lf 7453205256490795139080) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 120407194820755) (lf 1080973869248479256) (lf 999917871512141912) (lf 120407194820755)) (node (lf 12819308711) (lf 119859250413626) (lf 12819308711) (lf 12819308711)) (node (lf 66526426882121) (lf 1103490770289606676) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277119) (lf 7453250294686092181516) (lf 3277119) (lf 3277119))) (node (node (lf 87046201075363972919787536) (lf 837755299711893532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953575599) (lf 8855473093253559795784) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 1103478676735262756) (lf 15504023779) (lf 15504023779)) (node (lf 85770967531548) (lf 7453178242589612261398) (lf 85770967531548) (lf 85770967531548)))))) (node (node (node (node (node (lf 286739) (lf 810742500255236140) (lf 6493992586751244533782) (lf 286739)) (node (lf 106113677893777) (lf 9150449837458353291292) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581121) (lf 13422641224) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 1130512369127571492) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1400971) (lf 981894679258415176) (lf 1071944679627227168) (lf 1400971)) (node (lf 12416491657) (lf 9150503889449974857772) (lf 12416491657) (lf 12416491657)) (node (lf 47834058006599) (lf 119853881704534) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192058031) (lf 16443228222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 15301927012) (lf 972881985465417790) (lf 14161207443)) (node (lf 16040468655) (lf 9150539922645040398388) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 1103463281693196296) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056379) (lf 6272640657369000624136) (lf 2056379) (lf 2056379))) (node (node (lf 8043618172539944263818) (lf 13690830872) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819259559) (lf 125356808634426) (lf 12819259559) (lf 12819259559)) (node (lf 53332287332377) (lf 16845537300) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260743) (lf 12349177868) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 900818890849321012) (lf 7453340372176197894166) (lf 1335443)) (node (lf 15235063971) (lf 8855392004271011168284) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305052832) (lf 8486529206778466173004) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892455) (lf 16443031590) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 1080976070084001868) (lf 1071946878650482724) (lf 7526974222789667537028)) (node (lf 102816082649251) (lf 8412724198492798189612) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964805) (lf 136347495776342) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507124990128) (lf 1103500669249847366) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117110136283283) (lf 16644137080) (lf 14497022040) (lf 117110136283283)) (node (lf 11216124835161333678096) (lf 8412724202890844700724) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972615) (lf 1130522262853320712) (lf 14966972615) (lf 14966972615)) (node (lf 3293449) (lf 7453340364479616499720) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 1035947767908483096) (lf 103914386186389) (lf 103914386186389)) (node (lf 2039993) (lf 1116998268757917760) (lf 2039993) (lf 2039993)) (node (lf 136354476007624) (lf 1130511268676403222) (lf 136354476007624) (lf 136354476007624)) (node (lf 94567060045848) (lf 82473304375316) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 11074084997) (lf 12080701492) (lf 8781370839695903424538) (lf 11074084997)) (node (lf 125906229436579) (lf 9150611967044938924060) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 1035944469373567060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720617126) (lf 16845717546) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302663) (lf 14228185172) (lf 7453277332776530870314) (lf 1302663)) (node (lf 103915728511147) (lf 837768492509249588) (lf 103915728511147) (lf 103915728511147)) (node (lf 972888033719779464) (lf 131956025983066) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023651) (lf 2056296) (lf 2023651) (lf 2023651))) (node (node (lf 86871553228934) (lf 1035922479140667416) (lf 108864805060676) (lf 86871553228934)) (node (lf 132504104607889) (lf 9150666023434607001652) (lf 132504104607889) (lf 132504104607889)) (node (lf 48384216547396) (lf 1130507969470382092) (lf 48384216547396) (lf 48384216547396)) (node (lf 3195163) (lf 8781623031379431981064) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 131948912394264) (lf 4228112411) (lf 4228112411)) (node (lf 102816351084699) (lf 8412634141893413404744) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 1130511268944838682) (lf 53332690034775) (lf 53332690034775)) (node (lf 125353654517784) (lf 7453223277486374420500) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 1630343) (lf 918839886428602432) (lf 7453223284083444187168) (lf 1630343)) (node (lf 1324114368627269638) (lf 8412526040109193527340) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125908377215173) (lf 123159530176596) (lf 125908377215173) (lf 125908377215173)) (node (lf 60480320782378) (lf 134703463465030) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 11879456909) (lf 1035947770391609434) (lf 130853293113386) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 109963242962996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410282221763) (lf 1117018059967381604) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147479) (lf 81372987424776) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 102261695397912) (lf 999907975907491910) (lf 50031738724379)) (node (lf 3557179412) (lf 9150539925943575281722) (lf 3557179412) (lf 3557179412)) (node (lf 52232641372183) (lf 1130493676355878932) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 7527082315773431414812) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 8855419050058031251528) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510280736) (lf 1130512368859136032) (lf 6510280736) (lf 6510280736)) (node (lf 918820095219302428) (lf 7453340371076686266388) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 1106053) (lf 954857688331354156) (lf 8191102048734865047574) (lf 1106053)) (node (lf 864779649745649808) (lf 9150485866255372320796) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738289045536) (lf 954875276960628812) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731139018789) (lf 1130525563267301412) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42334217805837) (lf 1035937874786959432) (lf 792723701350400036) (lf 42334217805837)) (node (lf 96768164659336) (lf 8265096202707324796972) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217785703672605851654) (lf 1026943867054456918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436039342) (lf 1103490773510832196) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1220629) (lf 1080990363466727526) (lf 107764488405060) (lf 1220629)) (node (lf 12819226791) (lf 1026919677798563892) (lf 12819226791) (lf 12819226791)) (node (lf 1062962225558880396) (lf 1130491476527284232) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007229) (lf 7969741112153366380552) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236565) (lf 1026937269984591896) (lf 18143888236565) (lf 18143888236565)) (node (lf 16577257623) (lf 1116994970223198266) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769417) (lf 137998642249748) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277151) (lf 1071957875780075532) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 981883684142137396) (lf 108861718052886) (lf 1089541)) (node (lf 8338730055520019054755) (lf 85769021210652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 125358016593996) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365639) (lf 134701315325990) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385041) (lf 116557292945492) (lf 972878685722574886) (lf 385041)) (node (lf 837764100167843978) (lf 123156845821996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933166964745) (lf 16643981398) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 1103512763877933126) (lf 974931) (lf 974931))) (node (node (lf 117110136283269) (lf 1026906483658555416) (lf 118759604682840) (lf 117110136283269)) (node (lf 12953460911) (lf 123157382692916) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 882780300735184904) (lf 3293453) (lf 3293453))) (node (node (lf 103914386137229) (lf 1035951066443415576) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 123158187999296) (lf 16711688377) (lf 16711688377)) (node (lf 50033349713947) (lf 16845553686) (lf 50033349713947) (lf 50033349713947)) (node (lf 102263909990424) (lf 7453178241490100633620) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 13221601413) (lf 918836587893719098) (lf 909828290133966874) (lf 13221601413)) (node (lf 12148056197) (lf 9150620974244193681436) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 14227783764) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 1130534359763107882) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 123154631229526) (lf 972878685991010346) (lf 1695903)) (node (lf 103915460059277) (lf 7527136372163099492404) (lf 103915460059277) (lf 103915460059277)) (node (lf 118760746287240) (lf 125359358771296) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056403) (lf 134705073422430) (lf 2056403) (lf 2056403))) (node (node (lf 18143619768329) (lf 11543085080) (lf 909834883848290372) (lf 18143619768329)) (node (lf 1482931) (lf 8043645209526441345082) (lf 1482931) (lf 1482931)) (node (lf 119311307530437) (lf 16442818572) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178785) (lf 6272559594774731063308) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 16107044888) (lf 6375858207) (lf 6375858207)) (node (lf 9224218816401005428890) (lf 8043735289215570313288) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195727) (lf 1130525562596212762) (lf 123710025195727) (lf 123710025195727)) (node (lf 131950724382744) (lf 828755799856988180) (lf 131950724382744) (lf 131950724382744)))) (node (node (node (lf 9740205138888510980100) (lf 981890281211904064) (lf 972878685319921696) (lf 9740205138888510980100)) (node (lf 1433767) (lf 7084387488397454164012) (lf 1433767) (lf 1433767)) (node (lf 117111747289221) (lf 9150611997831264501844) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 2007224) (lf 16175177901) (lf 16175177901))) (node (node (lf 792721505079361672) (lf 1117012563684425818) (lf 972878686393663536) (lf 792721505079361672)) (node (lf 3288719399) (lf 8412634130898297126964) (lf 3288719399) (lf 3288719399)) (node (lf 981897982156300426) (lf 136354743648356) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023655) (lf 7453160220494521352200) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957989897477251082) (lf 1116998268757737496) (lf 8191327257303536304202) (lf 85232590957989897477251082)) (node (lf 101716973625493) (lf 1035930175722405946) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 1103478675661520916) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309867) (lf 6272613637970259607564) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 810733701947621404) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893935505438) (lf 123158724870216) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101313184) (lf 1130525562998865952) (lf 15101313184) (lf 15101313184)) (node (lf 981870490002604060) (lf 111060607123476) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1597573) (lf 1026915282369413164) (lf 8781415873493153955862) (lf 1597573)) (node (lf 1008911880453062800) (lf 8486421093999130017820) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691389105) (lf 1035940071327055948) (lf 106115691389105) (lf 106115691389105)) (node (lf 57181383196708) (lf 1130496976098770982) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 95118293082253) (lf 954875280248963148) (lf 101166076461092) (lf 95118293082253)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 127007083520195) (lf 1117015860944044118) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856913457) (lf 1103500669115629636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 131950724382826) (lf 999907981276201030) (lf 29139004497941)) (node (lf 1450033) (lf 1116991671688151092) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 1130500272620437512) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 8781415865796572561416) (lf 3195139) (lf 3195139))) (node (node (lf 17594132414484) (lf 1117009263874179096) (lf 17594132414484) (lf 17594132414484)) (node (lf 1107986675349635222) (lf 136351925076026) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123709622493385) (lf 1130493676490096662) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309935) (lf 7969903243938975268876) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630585349) (lf 1026919680415924276) (lf 7969903249436533407766) (lf 4630585349)) (node (lf 55528894341157) (lf 981870487788011548) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1080976068272013388) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 1103478677137915946) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 1026937272333533268) (lf 107763280150566) (lf 1187979)) (node (lf 26941055131661) (lf 9150620983040286703660) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 125358956118106) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 1130525565817438282) (lf 679987) (lf 679987))) (node (node (lf 954862087049461892) (lf 1116978477548142616) (lf 130854232637544) (lf 954862087049461892)) (node (lf 11879686289) (lf 9150611980239078457396) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 1130491476795719692) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 7969885227341442498568) (lf 3260687) (lf 3260687))) (node (node (lf 846763051944411276) (lf 125351439925272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 32439015923739) (lf 9150620994035402981440) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 1130534358420930582) (lf 122610245066955) (lf 122610245066955)) (node (lf 112159514787864) (lf 828750302298767380) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 7231862348606289805445) (lf 1008908580441292858) (lf 101165405372442) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 10469851164) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853827) (lf 8855419056655101018196) (lf 117111478853827) (lf 117111478853827)) (node (lf 66528037642341) (lf 1130514568956166192) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 131950724382806) (lf 7453340383171314171946) (lf 1140957193)) (node (lf 103915728511117) (lf 7822320306140008218676) (lf 103915728511117) (lf 103915728511117)) (node (lf 58829979623499) (lf 15033253984) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 138004682096744) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233365) (lf 1008905279020367896) (lf 972885278631592004) (lf 48930482233365)) (node (lf 1532083) (lf 7822320309438543102010) (lf 1532083) (lf 1532083)) (node (lf 1098997070630109380) (lf 137998105378828) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3293473) (lf 8781316788803793485836) (lf 3293473) (lf 3293473))) (node (node (lf 14966595743) (lf 7822194192156302082076) (lf 14966595743) (lf 14966595743)) (node (lf 12685107373) (lf 1008916274136924232) (lf 12685107373) (lf 12685107373)) (node (lf 123160269373598) (lf 1130494776672829472) (lf 123160269373598) (lf 123160269373598)) (node (lf 1138712) (lf 855785094202769428) (lf 1138712) (lf 1138712)))) (node (node (node (lf 13490069641) (lf 1080969473014235200) (lf 855771897110446112) (lf 13490069641)) (node (lf 11879637157) (lf 8486367059599694495788) (lf 11879637157) (lf 11879637157)) (node (lf 7822338331541218279556) (lf 126458065109076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080994217999302828) (lf 16443179112) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1812127763) (lf 123154362876000) (lf 7453340386469849055280) (lf 1812127763)) (node (lf 4228243499) (lf 112162266251316) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 9150666050922397696102) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121139288) (lf 7453178234893030866952) (lf 8121139288) (lf 8121139288))) (node (node (lf 102814874558611) (lf 1008916274136809496) (lf 130856380121176) (lf 102814874558611)) (node (lf 9002839869819446395028) (lf 8486484160886587736122) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 1130507970007253012) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244337) (lf 738667311682322444) (lf 3244337) (lf 3244337))) (node (node (lf 87045020344130017658339344) (lf 8043618171436002656284) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953575611) (lf 9150611991234194735176) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 1130494776941264932) (lf 6913040483) (lf 6913040483)) (node (lf 1026906486276390940) (lf 9932963860) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1597575) (lf 1116987274916986924) (lf 972878684648833046) (lf 1597575)) (node (lf 2886000675) (lf 954848888681562140) (lf 2886000675) (lf 2886000675)) (node (lf 106115557105825) (lf 8412724216084984234060) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820260004) (lf 1130511269750145062) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 112710479093893) (lf 1008918476045942860) (lf 111061680865316) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 11543429164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1035937878814244998) (lf 15301640278) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584153648) (lf 1130534361507938372) (lf 7584153648) (lf 7584153648))) (node (node (lf 46732801187861) (lf 1117024658312331376) (lf 972888582535184458) (lf 46732801187861)) (node (lf 62125695672337) (lf 981883681927544884) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449862223) (lf 1103492968507588616) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 972878683709308936) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 126450683002904) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515701) (lf 112163071557696) (lf 1515701) (lf 1515701)) (node (lf 1117015867454554312) (lf 134702523662358) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3219847) (lf 999876090070286348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 98965375500340) (lf 1071939182069088278) (lf 2483200005)) (node (lf 11611185315) (lf 9150593952646429409308) (lf 11611185315) (lf 11611185315)) (node (lf 14161600707) (lf 131955086458956) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 1130511270018580522) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695889) (lf 116557561544788) (lf 999890383721447462) (lf 1695889)) (node (lf 26391299309580) (lf 11543593004) (lf 26391299309580) (lf 26391299309580)) (node (lf 110514274869385) (lf 1080983764853407834) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007267) (lf 16443441240) (lf 2007267) (lf 2007267))) (node (node (lf 10256524826167014998022) (lf 954857684640038936) (lf 7969903271426765963326) (lf 10256524826167014998022)) (node (lf 132503030833297) (lf 126455917625396) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 1103475376589717516) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 118756383326216) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 126450951569432) (lf 2214846487) (lf 2214846487)) (node (lf 103916399648923) (lf 12885770304) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126021967331868826) (lf 1130496975293464602) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9328836632) (lf 8781370836397368541204) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 581639) (lf 102263910383674) (lf 909811794104107034) (lf 581639)) (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 8486511196778003169364) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801099) (lf 138000521297968) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288473609) (lf 1138774) (lf 8781541985277836836906) (lf 3288473609)) (node (lf 6936768500368374268044) (lf 8412616116499787612212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291233317385855918090) (lf 8855473108646722584676) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007253) (lf 7453115184498247565320) (lf 2007253) (lf 2007253))) (node (node (lf 396334361072533512) (lf 1080962874132037656) (lf 122059079008326) (lf 396334361072533512)) (node (lf 12550824083) (lf 8486403096093294919738) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070629994644) (lf 1130488178797658132) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211559) (lf 828744804203675660) (lf 3211559) (lf 3211559))) (node (node (lf 12819095703) (lf 8855211860285916020764) (lf 12819095703) (lf 12819095703)) (node (lf 12953559197) (lf 1080973869248593992) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 138001058627616) (lf 1843297) (lf 1843297)) (node (lf 837755301926486044) (lf 972878684514615316) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 352267) (lf 954873081494143048) (lf 111061412429856) (lf 352267)) (node (lf 11879637129) (lf 8486403088396713525292) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172896167501956) (lf 131955623329876) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 110620845065368920025317422) (lf 1130511271360757822) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 15033524320) (lf 118759067680816) (lf 12013707411)) (node (lf 7449600047) (lf 8412670159695316156468) (lf 7449600047) (lf 7449600047)) (node (lf 5167939596) (lf 16107044970) (lf 5167939596) (lf 5167939596)) (node (lf 136905708437688) (lf 87970057289736) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120409073901723) (lf 1117002666804314136) (lf 8781650096957661364312) (lf 120409073901723)) (node (lf 12819308695) (lf 8412724206189379584058) (lf 12819308695) (lf 12819308695)) (node (lf 48934106505241) (lf 1130512368053829652) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309887) (lf 765688909446594572) (lf 3309887) (lf 3309887))) (node (node (lf 87046201075363972785569808) (lf 102265050841116) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12953575583) (lf 9150620998433449492552) (lf 12953575583) (lf 12953575583)) (node (lf 15369789635) (lf 1130500274499485732) (lf 15369789635) (lf 15369789635)) (node (lf 85771235967004) (lf 828750302432985110) (lf 85771235967004) (lf 85771235967004)))))))
set_option maxRecDepth 524288 in
private def p38708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48dc1924635a50a3b2c38291dd1c4618a471846339d9623a41db87050c5618cc8ee8eba8c673b2c318c6370c563ab2317c7051b7a372c31b91dd1b910ede0ef923b11d24a1476583b71b7a18ac6e843b79d96391c0ef88e9250a18c433092d71c5a4b4471186330c5e19841db46319d96391c33088e90c6a18c41dbd2dd0b5e1ae41db91aaa5bb1c1466152db9d4a4b4476152d78e0a16b466152d58cf6330a967c04d014923a694288e9122a391a963c0b50e6a1c743b08266922b1c1c043830b055a0ac411f92c691d3077c96792d124763b2c72d82f3250a23a496a8661197e36f448a8e2c997f01fc02e821f257e0a743af8cb98f3e1da248acecb250a4b3c96a86610e0a1b3436285ad0c8232e2474c07f25a21c148ee923b05e6245434b831f11d2372c7128eb70392017495f851f248923a638286611d8632fc02e92d711d132fe28c8ec300fe32fc38e8761257e38c296cc20b085532fe39a80b50392373248ad2d124760bcc96a85190cc219fc3c9871d0ec22454716805d257d245638486a50e0a245465f92bf25af16b46de52d58e0a4b4e8ee8eb4a5a3149c95452bb8e0e4aec67852cf8e124a1436286cd0c923b2c72d86a7254e33e2966ce251a424afc06f91d49487020c02180a493b7276c4f6823714854a563838b8c949b1c1c3828cbb1716059c52647898a321474750471f8eba1d9438a871f0e421e2494a52cb8e6a02d2964c0b50e621cd438a871d0e421e1494ad29500dd4b1e1bf828ca58b1d943c88788a587017402f8e22a583086415852bf843e098a95ec1a9041d4aee14c8b8aa5731b443628396892710cc2b38492a56f009c15852b5a4e6376a959c62b1cbd4ac638285190a3a395c8ee8e54a55f034c0108146a55b03ec0a352ab8cc210cc2d684e0a477021491d52a98e0a1772953c6971d8d4a968ee8ea8a54701ac000813ea5431984736529f81220c8c395929d8f3e1dd294dd29701694a663cd873ea52f1cfc3cd8734a387053c07b8737238604fa3bcc71f0ef14a56002848ea52719846d5529180fa01fc6df528f81be3492946cdbf038a366a945c083035248c2944c79d0e79359e041818d031e02940258d66a4bb016c92e528780b600d406e814f246b01ac05a92350e414a161be8e70a50703846f6528186fa38ea93fc6971c9938163ca874a9a23381468884ab1c0d49f63838229056149ee05a87350e3a1d8491f5279860a1c1c19a8404a4ef0bbc02e924ba49602d2929d2530eb949d60e2813ea4e7068493151d38646474c13052718f3a1d72937c3a3085549b638587090e0e0b941748087061649ae11182b0a4d3148c2ee47838f3a1e0a933c79f0e6549960ea8707060a106c202524ba4961ce2914c70b0e0e48a2931c7070e0a48ce04281869ab348cc0c880831ab1498638a872100d5497e38381d50832101292ec0f7016a1cc439987350e2a1c6438e874f0e8e1cfc0fc816d0b8e050292dc1db244149663a087950ec5495e09f806b24ab1cf4929c79d0e4149463a8873b8f3e1cea927c7072487021c921524d81a217728ddc0892375492e13092498e3e1d92923c5f90cc549163b280b50e3e1ce291dc7070e0a48ea921c30b05594906042923aa47f087c130523d8bba3b4a91dc103031548e61919237816a1dcc91ac79d0e6148ce0c6818f032236446ac923180960292917c7050a36145c916ceb123ba3af2915c555026d48a605e80eb08561012913c2730c81489636786bd08ce155a911c25123b548863838705243f02140c5521d8a4e177290dc57d153d486638383130d26033c20252178e1248561a186aaa4271b7c2308556a42307b42f1520f88921442906c6e50caa1bca905c167032d480e3709202a4130c5c20552078a621522902c6ed0dff1b6c1d286fea4070d3c1ba520183c610148ffc0d10bb51c063768700a3fb1b6c37f51fb83e6178a8fcc1f3081947de29a85b2a3eb07bc20647018db60ebc38046fd8db61bf28f9c20b0be50d1e38383cb079a0d741554333868e0ccc06951f1804e00a430351ef813208240da51ed8d9a1afc8d051eb86160aa28f4c3090555479e338846d0a114796009802908ed478e1128223239d47861e591cf010e088c18582aaa3bf0db407f8130a3bb0224290843d09e5476e37083a907b60dca8ecc0fb026130ae61591d90c96195c61951d9987a19346184c2b985a30ac3288c26a3af3cfc7a184ad1e69475619291d38eba47463ce8772879f1c1c1eb83cea39f1c1c1e745d58a4e07842ea51cd87ba1c4a8e5c0bf019e08428e4c0670935471e03080e900f147163c391c38f2a1d028e0c3d506a20dca8dfc0c5019600b2113c225044e1b628dec0670a42126a8ddc52309e546e607491b783a6083a8dac6a30d560c1c8d9c52b01a546c60808540a35f03a403084c300f1085e07d81328427085c05d82128e07167438151ad8db61c0a8d5c707172146a61838690a34f34842d68d288baf1b8412886248ba7175c06785d2a34b096c123802ca3470f9438951a187be1c4a8cfc4d70b61467611482a8a337135c33351998d9e1b0433a8712a32f1b5c36481d903b60e528cac4d70b69464e37391918b021bda64ac10b0309318e8c88c630ae632528c8c5790b0a312a8c7c5390a7600b28c6c6f723171ac41b25189863a1a7a8c3c5c70a6a16c28c2c31d0579) (ReplayFast.packedGroup 6 0x8dc30f8ce8a51b48ec1f4928ca57309e41cd5295a4761b443628394a51b1af436886cd0d8a1c241ca839b074e09e41398d010c3e33d43728ce90c9a1bd2914c70b0d7a1b4436283bb069a2d141cf83752452384c91d8394a4531b4436287071b8a469c914840503be4a141cb528b9d2210aa91dc1d9247549de04287050e0e49da941c0850e0a1c1c01880331a8e35dc93bc0fd034a0622918c51b0a2e30c46e552298746370a8d3c313060a0c7a756c1db24761b443628707062e0c7c1898715080a3ab41cb4e9181ca4a2a698c14f0296358c9398d309aaf36fc3308dca8f1b02ec07492288eef469c68640b1a49e355c7488317063e0c4c36886c50e121c1c1cb81df080a101c058852909b71aac34740b1a4764a4472692c30eee035405880db1c8e485c06285250a564a3c7148d511b9a3b0c75a8ea5247e010c05484330b5a1d9427a87910f1a136a90bc6cd0d8a475632286929c9b0bb41778e168eef4b0c19187770f361d84726923f1c3539369618e171c82099c3168e4c9d230c5c18f83131d223ab613992170d153a4613992189aaf493c18b8d57063e0c4c92f837f0e2a033c0dd81db03c61a4c34792910d2a09cc38286cd0d8a366470b8dd71c5a191402d82ed01c2477491b85171c490ede28d8517076d38c60718a429c2703f492d4db5817603049184d5f9b6a357c698818f1a69357e0ca81911abd36d66b18db9032634da6abcd5719e20c4c92f924f25060c4c177825f00ba1b343628715019e078c349868f0d2a076c3229291090236d491b8bb50a2e392238ac7070e2936d618982ef00ba087c93b85130d261a3c313869523aa4afa6abccf106261c1c0dd871499e30c5c18f4bb58e0a39148ee8e4084d3087c31b826897171e6c3b04ac39b3635b468a8a4d829604fa48ac75312171e6c392471980ba245233fc7050a3214741dbce2523ba388a0a1c05b016a4a5c0a143218e0a0c8218fd285063e38a2190c5670bba38b218fc3b7250a1b44362839700ba0c8418f83b71d96396c17992850e121b34362867f050e1a9432087191b56348475d86970c5627040a78de924be0c2c72292bb25991c6611887070e0a47743188719157209249538b8b16761c761a683648e331c148ee86310e3a33e434b92950532393233fc321063e0edc72d92851d961c2c38486cd0d8a1a94320867f1c12384c38e86970c560b846fd92bb157119fe36686bd0e12187c147870b0e3219fc38e82e112161a5c33d8e4d056a2ae2485c08915860ad415d8e411a82393431b80e30086337c054860f0a0638fa38ec0890e0e1c1418582b1005613cc06787158746101233fc21b00ba0bcc38587090c663aec33f826315721a5c3ae82e10e2a0c2c3b98635064a03846f4471980c21c148ee8ebb0cfe1a5c3158ac319be49b430780e300863a4425f80788cff0acc15a924f1c890c861db8ecb1cb64a141908db51b310c869428e5b063e1b1476587050d9a19fc8ee864906421c243528a4c86434a1436286cd0e0a3b2c72d831f1aae0edc190805b0cfe4774324807f05e6087c91f875f0e321da414e87090d4a2efc96f831d1d5a18dc678467f8e121b343628e250d4a190496f8eba86433b2c38392b906423914712808706160ac431a8405043237a40dd81e303b6038475b8dcb0a3e01f493b432180b63b2c17987050d9a1b1404491dd0c9238c4068830b09e6385c72080290a3a18dc92d8bb51216099c94687610e3a1cd43c980b5064219fa718c70523ba02243838405019e078c279802b056238c470b52b98e0e1c146d58d9b01120c2c15884050056033c2794d57876e4a146ab4e319c82392431b85671941355e1d192b898631c145ddd1dd1d4929363828e251c62477434b8e230c5233c2474c0e101be343a18fce5b250a3b2c47492dd149a198461880e1063e1064971431f986223a4526821f1d96198402e80811cb60bcc384923f0ebe1c643b4829d06360c7c3528bba98633b2c526866125c24b7447485190102396c1799285186206ec0df81c525ca0adc97184190e121b3436286a50c822efc18e8cf10c56355c9398dd0a5cb087c02e829d0ed21c643af923ea5c71c2436686c50d4a190496f8df29863087c93b4a4d949a493c7234a4da5c24b74474805d1d96146404083b71cb60bcc3858709056649b452682e1050e393468a869701be48dc0dd81bf251a49cc6ec4a4da4da020c97088e91d96146404083b71cb64a1438487070e0a1b34362830b056218d4013821924b64b8c93b80e11b721a943208df30d2e18ac65d8a4d19e2135c0518c30a5c706fc0e28db8a5c323a4765851901020edc72d92850e0e4b846cd808706160ac431a80270432365492d80e11b2606f493b52e18cc236d294ec769253a0c926dac7090d9a1b1435286411b6a4b7e34b862b19e14b7694283b725714b5e02291c691d34a144748e1a922b00cc03548e99d964a1472d83e911d2375c20c87090d4a38c434b840d178523a676592851cb60edc4748e170cc2366402d851901020bcc38480e1037e1a947188697246e0ad46fb82871a26053c4e348e99b32016c28c808105e61c1c043830b055a0ac4159802724b636f40e286351bae038491b86971c6118d636886c524be0e5a1dbd285122a0eda319ce250c6e3a821dbc8e9250a0edc31986351c491cae3cf872aa46f)) (q (ReplayFast.packedGroup 6 0x4a0c9518dd6a507147c9aa81bb00b201f405a87350f361e149ac935b0e6e1e543c787310f3a1c8439480cd01821c1c9ae85ad1c8a0ab498e82b3250635329aed355005e074c0dd85cb1c8e097c066870b0e0a4c7498781b5147607b40c88d3d1a754d6e06780cd01820164382870709a213cc015842d086e0ac471f8e1726ba2ed29acc51f26aa06ec02c807d016a1cdc3ca877d005e077c38286cd0d8a4d648ee864926b54d7631b8d9ca6b700bc0ef851f0376016403e80b50e6e1e543be93590e0e3a241da8b8d186218dc714535983761c149ab93511d094d5e1da83f4a6a71c1438393531bc14d5601781d326794d4e6f483b50cc216b45bc5245a48a098a017c02f1b5d4d462d6934f8cc2330a9a6c1e103c63942996c7050a321474996534b85fa016406f80b50e621cd43ce879b0ee61d8419382630cf62efa9a4c1d703c63782017c13d0da21b14017839aa68b1274252806e805f00bc09e80cd0c6a37b299fc2b305354cee6e781d71b7134f602c8d3ca5830ed41f7529b81ee01f46dd816aa4fb033406087070432087c93e407180b201c26ddc7050e8e1e7c3a8826583f2177c2e9402f829e037409e825f0376016496082651b7a01f4983873d0e821e743ca87210e6e36ec05a802f1bee34f601a806a805f037405d80c100b201ac01780311a7a4b3c0528e19059a3932941c031268936ee36886c5076e4a0a132c14f01ba097c0dd9347253637041328dbb261e4cec6df4265829e037412f81bb019e033402c821b24ae1d0c17e87911ba61d94132529b83764d1c94d814f01ba0164983873d0f3a1c8499f8d45006201aa9a3c14f01ba0bbc92b533f80b2053c0dd93070e821e543b1873d0f3a1c8406e80cf019a4cfc92b806b05fa000c01a934104cb09943138692a68b064404853419c9e4c3c70a533f829e06ec06e933b85ea495a97bc6931cc14b06714870b03ce097c0da929b80b2053c0dd929b260e1cf43ce87210e821e543b1814f01ba06ec06780cd00b2495c03582ef05ea0bf400180351bfe099498e86270d26393a94dc14f01ba097c0dd80cd24ae0bbc17a8dc1263a36fa941ce2d03c60e6a12fc6d10d8a48ec0ed839b019e0334989933b24ee097c28f851b245e18f6349863d1d4949de03f8e4684bf097c6b1d3131c8d097e12f81d103b648ec0dd80c100b21c14383933f25064bdc0a78ddf1bc249dc6b182f7006203f405a81890e6206343ce872901220adc9605283a67e097c0ed81bb00b24d040009283027e0bdc94d534385ee0bb4729534183b606ec02c933f24c202d417b8e88a4c3016493052779a6e49dc6b1533f83a24cf606e8deca67707747615339819e033428a85191d523b4c99bc63d0d254cd63308eb6a66700c40198d3d24ee35aa998c059006e12dc03643b78e0a0eda994c2ff1c9d4b0613e8dda9a23033c060805900d21c1470491dd09e6381c21684370ace34442464dfba50e37ea6cec4ab091d097e91d81dd1b624ca40ed8da304be36649898d9b05ee07446ca80dd0376016403f80b50e6e1e543be83f30812368413e8d9ca54703340608707247e09849608dd8a4af01643a187910eca0984003800324ad1d0e02c87270e864a8a997c51f245d097e91d81db0da21b1412f839aa65b37a48ee8de6a6571e543be5261a4c21cc2994c7050a2e146c6d591dd1b5149ae28b80b48e9303dc0e2807f076a05ac98392990e91499e00680b524ce1c5a3b7c7910edd37fe3838dff1c72021c9355327860e1a4a991d3231ba54c3e111930ea64b018c0f08146a6470ed4727532189e6395a98dc1c700fa4c6a98fc22305c94c76041870705920ab298dc3ef02d61dfc3c8874ca6331ccc05a5317860e1a8a98ace39076a394a989c08725e14c4622c91a4a61f1c1c04382c5055d4bde0a592f6a61b24540fb52cd8d9a1b14966530b876a05aa984c90b0e594c1e07b813ea60b14d42e385b2a6071c1c0ed9301860a101297fc07f05354bf618082b0a5e31c1c97852fb80b203740df81f7027e4be694c87529a631e543b641878e1602143828707030e488407e81b9011648ec6988d5d25ef05546ca52f58ede1e4439752cf8106039c16a92cea5e749946e052f184520c2415852efa5de045c08e8a24a5df264c08f8932a5db12ac6e352eb8f2a1cda974c53325cf16342a452298e7202d28e8d23b1b8533d61a683668e2b48a467a871523a23732972c4f31d094b7638484daa4fb0ac471e51d1a4764b7438586d10d8a1c241cd839504de49f413c82e1157d1d9e3b391d106454b8e1a683bca5c3464c65452df8746108a96ec70b0e12021c04182e51035394636886c507351c5667a87151b9933d69148cf499ff105c6e14cf59ca2469c35e86d10d9a1b143848707157e0ce419a8cff080a076c0ef92dd19ea0e5a728c6bd0da21b3436287091ca22afc19c8cff25ba0e4c67ac27704e6374430f8cf50c9633a296ec6bd0d9a1c2414183a71ba2187c680865719d14b3632086450a521a3a914d22923553ab613b83929ca31b44362923b072a48ec36886c504fa0e6a38ad1a703b63ab438a8e509cc7398c13c827d1c060ad472952bb98623a12946ce850a323a32914d229251a1af43668709259a36ec96e839f25754b7638586bd0da21b34384837325754b366e1870905060e8c6e08bbf063a1aac67f52bb968a) (q (ReplayFast.packedGroup 6 0xbc38586bd0da203ec976813104fa0dca97bc0cf0176030438284ef014e35342d68d52a5db00bc9898491245e395412f92910376014c02592c91a9137960179313092248bc1f48e5504be4a440dd80cf01821c146fa8dd91bde4b249a98de525cb10dc2794e7984ee00ba69dcd3b0962359e13e8e789a77097c0179313252239540dd8059092248bc05a87330f3e1d1c398879d0e420fd405d827700de0004018803502d637546b38d3aa59301648e252bb9b62362c6a980f7032605aa94dc02f2626097c6abc7151aae374a270c66109c149fe12f802f262636fc0dd805924fd4a0e01793131bb2097c6df81bb00b21c2c6a081b5032228ec724927f83c249f46cd4a3b8e0a16b451d522f85ee4ca28e2c0b51cc71cc43ce872100b2397e01b84ab00dd3956248851d1d9537160a7929a892312041fa802f2626097c0dd80cf018201a435e87050d9a1c2438384910a3614547618e471b9a3b1c75a81d703c6078425884ef09e637b47448daf086e0ed40a784c90c3a3a54288929b16ba063430792cf1c1912462488ec69b87075c7614491819e06ec017931304be4a4406686930c4e12442588e4705ee197a248c02f04be12446e2837d1b85124676384911d1200bc1be81d51bbd36769a48e8b03aa37ba248c49103c63a22248c02f09223a2c1be8e74892312c406780cd0d26189c0dd8e8903be367407b84909b3b079c017825f03ca34d61be8da0892301640a7849087eb00bc1fa8d35250a394a248c567028247142484d3587ea033c06687091a6a4ac426d8e609a6b00bc98983f51c72097c6e083b5019e033438287071a6a39548ee8e57266e39846c9c6611721136617b83b50012002c0b884d9054134d612f802f26264a441fa8e3905ee06ec02c80b50e6a1e6c3c280cf01821c1472f84b11a6a123c2168433264134d606780cd0c4e18a497b4b758ace2dd21fac0cf019a1c2426d83f48cfb12c432fc059259115a628c856887eb00bc98992850c5e19f412f92910376033c06080590e0a34d41fa8dd31bea4c8c0e981d71b6e3b4c07b922f016a1ccc39a879f0f361d1c3c281710b5a3af48ee84f31d6210b421b8567091a12ac74f43f580b2097c017867d250a4c4c3178d35252206ec06780c10e0a398c72386610ad202d439a879b0f0a0fd46dc933b1b96074c8ee84f31b26372421684370ace4bb424645698e0a4cb428f8d9c87eb0ed412f802f26264a440dd8059016a1cdc3ca877d07e90ece07b85ad0cbe05c42e683b30ad2158c35c4e638e2a391c1da91aa9b3b14740eb8d9c9baf477475b4d35a6264a4438293491bc237147468e3d1d16074c6d180f726a22f0e0dd8dd70e0a3a148ee8e810287159c0a14b55805e4c4c71e825f2522033c06080590e0a00d410e800d053a10b433092e48cfb00bc942867d08123a2233ecd35005e033c066868f250a1c2c0f3842717862d54989862f1d96097c0179313252206ec02c92390cfa2efa5aace89063a2efc18e870716aa033c066868f04be00bc9899323053249fa5e1c70b03ce00bc69a9285084e4a0c7318bc2a54b053c97d4e63a62610247318e3ca50700bc98980cf019a34d434792850c5e1c2c0f384271786102474692830a32147495d528384be00bc98992910376016491b4d358e1234d4352527d829e4c1a3c4c7891d62145475e4e9b9d1607846d14d35805e033c06682730d2529be20483b514dd18be9a182f11c7900be714934d1d8634d406780cd0c5e1a4c313802f03a6097c0dd80c100b21c143838e9b1b720374918927d056200ac10c84f3248a02046e5527da52236fc10f92449d3700bc0e98ded00fa34d406780cd0c5e1a4c31381bb0182016438286cd0d8a1c1c06e86450902477474d8219043e0ac45da8517258d3a6e9228dff8a2e3ad26ebc7050a2e146c74291dd1d0134d606780cd0c5e1a3c01781df01821c1c6eb82fb05de0bd471e8d351ca5375e06780cd0c5e1a3c01781df01821c1c70e82f705e2385c70c8d3586720ab2317c02f03be18bc43cc87905fa0bfc70e48799c6a0bec746462f9d964d5401781df269a097c382862f1c5a3a2c6e788791c920ed469a85190a3a36769528eb69a6b21e4724821f04be373c03e81bb019e030402c8705016a1ccc39a879f0f361da43c282a10cc23adc8ee84f31d5210b421b86371b3a3a6a43cc25f1b9e01f40dd80cf019a031c06080590e0a1c1c158802b0432088c2798e0f1d6e00d428c9245016a189c31b87311d521e74951462fa6aa00bc0e981df0376016438587050a3e18bc2138d3510f201f405a87350f361e149ad8dff1bae387471293451c3137fe941870b03be074c21380cd01821c143838219043649f41588dff1bb239149a2c4090b5a2eaa941c51f0376492e02c807d249521e6385802f03be074c213851f04be06ec06680c10e0e36f46e28db91b8236fc20482b110f208649a54d358e1600bc0ef81d30c5e109c28f825f037601fc9ac8dbd1b8a36e46e0821f08124d2a317c51f26aa097c0dd80cf0182016438292830e2a36f469a92911b7e355c05a866123ba13cc39a862f1b9210b421b879b1b8e1e146ce4d3584be06ec06780cd018e030402c870705624c7401582191a6a01ec01880b5248a1cc431386370f3a3724951c72126894a0e28f9355005e074c0dd805900fa02d439a879b0ec2) (ReplayFast.packedGroup 6 0xbc989816302d2097c1f881e51d960be431e929103761c142d6878723ba37a435e8daa8f0f058c12f802f26264a440dd8de71b521af60a7925c8b9b097c01793132522058c31e81bb00b205a41f881e51d960be405a87330f3e1da4382818d02ce17344b58ea88b9b059c0c6825f005e4c4c94883f502c618f40dd805902d20fc40f28ecb05f202d439a879b0e7e1e14399879f0ed21c142d685cd23ba37a46d5818f0322360c6a692cf1b6a0acc68845cd82ca059c0dd87071bce36a497d85c70bde2e0a0f2c02f04be07941be8163019e033499b8e6887e300bc0b1863d262605a412f92910376016438281df091a0ed417b80b50f0e1ccc3cf87470ed212440b58001000e0a6c15082b307e23aa476991dd26690fc612f802f26264a440dd8059016a1ce43c887970e6e1e543be87310f3a1c840b183f50176033435e86cd0e121c1c2d685cd07e2101c1a482771ace1a54037861f0d02193c5c3463d819e0334382863d265e3aa499c8dd68f0f0634017931302c605a40ef848d05ee0ed412f92910376016438280b50e661cdc3cf87950ed21df424887871d523b4c4b5cdef23ba063c0c88eb71b16354c3308db505660a7a3c3c48d05ee0ed438285ad0b9a0fc43c38de723ba4d4a3c3c70703d625aa2e6c705245912460b1802f019e033431e448d8e0a3a0474591dd0b5a3a120b4cbb50b5a39220b1c25f005e4c4c94881bb00b2124472a81631ba636fc6af82f90169058e382816902c61c1c5be816902c635242e681bb0f0e12340f193491b8a368a246c1691a923954248825f005e4c4c94881bb00b23b2c5aa80b505f2123407b8d9a96ab05a46bd478782d2352472a849102ca2d540f1848d16e905a66a485cd092200bc989870503ce07546ce8e3d1d1a2f0c6d185671d0a19842d68c8682c7058c6a485cd1caa124412f802f26264a440dd805902d234d405a87870e0a34ec7654d359a92173412f802f26264a440dd87330f3e1d1c0b680f71a6a368a0b4c1631a92173472a849104be00bc9899291037601640b48d97016a12343c3c1e30e8338f417c8e8c891b00bc98981bb019e030402c87051d960be46ec8d9b1c92159c2d692fb1c8a1d042798795085a10dc3c3848d095638fa6cbc5cd03761c14398879d0e9e35ec2e281e32692099674d814f04c935ee39a879b0e7e3524017825f037601640f2837d1bbe49f46a480cf01821c146d885ad1b5613cc73184371b4d35262e68e550922097c0179313252206ec02c813d03be3a6c71e8e8d05f202d4399879f0f162f0c9558e849787097c0179313252239540dd80590b9a12447468e3d05f202d406780c10e0a13cc73184371cfd058e2e6849104be00bc98992910e0a059c0b18d4903ce074c0ea8d9d1b4638f4746856705f2321c3308bc29a932d540f1849116aa3b2c0ef802f26261c145ba8d3b85f2366c724856719192dd65aa81df005e0df472a825f26264a440dd8059016a1cd43cd873f1bbe368497d85671ce92d560c685cd1caa12441fa825f005e4c4c94881bb00b238f47468de105f2063c0c880b51aee351c39992cf1b6a1e7c70182b30e2e1da45aa45cd9caa12441fa825f005e4c4c94881bb00b248bc05a87330e6e1e7c3ca87470ed21e3c6af8d3b03a6075c2e68b751a9205ac6bd800701ea03dc14d8d5d056609dc7488d97057234ca6a4c02f26260ed472345cd8e0a1c1c5be83b51b3639242b385cc96eb063412f802f26264a4472a81bb00b2124491780b51abe34ec0eb81d30e6a1e6c3c287330f3e1da43a383f502ce35ec6a48dd504ee2dd46f282b30536344410e8d969bcb033c05d80c10e0a1c2405280ab002e013c279850896eb1c1c95d8b751a653756383808b03264aec5ba8d5c9a9306ec017825f26264a441fa8e55092248bc02c80b51abe34ec0e981d71af64b2439a879b0f0a1ccc3cf8769019e0304382870904ee3754976932325ee34441598db51a924b942864d1184be00bc989929105360a7c10e8e151c1e19846884dd5819a00bc1fa849104be4c4c9488e550376016491780b51abe34ec13b80bb0e161c2404582e71baa081435183489bab00bc248825f26264a4472a81bb245e00c49648dd5094a12bc7608e950aaa16826eac25f005e4c4c9488e5503760164248922f1b8f02d4398879d0e4201ba6bdc7071b362dd47244d5f8922097c06780c10e0a4a6c2798e63086e371a69dc02f2626391c6af825f005e4c4c9488e5503760164248922f016a1ccc3cf87690e8e0fd41da816b000e0a6c1598d3a9abf097c0179313252239540dd8059092248bc05a87330f3e1da43a380bb018206346f28dd51abe39e41da92c902e2001c07a829b1af60acc02780a49cf337640c78d6c9bab37940c6825f005e4c4c9488e5503760164248922f016a1ccc3cf87690e8e0fd405d80c123860ed473c81711baa001c976829b056602946a851c39ac600ba6f2cde50bde07849968ded031e470c6ae532d9bca17bc0f0802f2626097c9488491245e39540dd8059016a1ccc3cf876902ce0fd473c8dd5031a4c8c6f691c384be00bc98992911caa06ec02c8491245e470c05a4de58e0a174c6f2532982960502991cd9b1a66365c6da9321843a4cfa97dc059029e05026eac1911bb2375410e82b9053537961fa825f1cf206341f481e51bca063c0c88d8707ea)))) (q (q (ReplayFast.packedGroup 6 0x1e7439480931aa2140c98e856882d309940448171265e072403e80590e0a173406882eb09e610dc32f9313060605a471f8e39006e12ac06f8dc68cbf099404487050b9a0344279802b05d61c1c7238301055e197c06f8e5a8cbf05c4362870504ca47743668649011213cc21b84ef265e072403e8059016a1cc43ce87210cbe15a638487070a221a9c051856902ce2e445c6867b1729197e02c8eb11cbe3a7a2e6c63d1ac6173231ec0df01ae391c72d931d1aa117360b883e910f21b14382826523ba1b343248089265e072403e80590e121c1c05a87310f3a1ca47658e47055a0ac4159802b09e213d42e6816717222e3433d8b950d4e4c746a880938062024a2e6c4f50566016405a87310f3a1ca436286cd0c921c2404a8d51263a028c353856994b6295c33d8a5089c318fc5c644df80b21c1c04392f10562389400e802b0432088c17e8e09016a00d439892450f3a189c951863289bb016491f44d992161daa24dc0df0a2a19f20b8c1711d85124606f80d71a890fd606f851b0c5a19f20b8c171060e0bac06880c30b5a072403e80590e0a3ad48ee84f3086e396c7528e9501be146c8e243f18956197a1d9c7090d5505c600287050e120994044852509de13cc00f8170853f0adc537417181a610dc0b8851084cb16b475a425f81e2051a0ddc01f01a505c607392dc82c7039c35540b38d2600263139244800b097c6e680050e0a1c1c5be800903aa13648e14005800a30c475a80090b5a370a017ced30ace36da002c00903ae074c0ea802f262636bc72380050e0a1c1c7448ec3076a159c5b54005805e4c4c723800903aa3a241da800903a600140678daf03ae120406b80c100d21c143838ec31aa23b1c2d6856709623ad45ac84ef0a061322004d33d000b00bc12f80cf019a1c140b180051b92477499b929a800b058c12f802f26264a440dd80cf019a0164059800503a607540eb85690c7a02d439987370f3e1e543a387690f161e3c13293370e0a09948ee829f0012126c07b8171076a4d3c74240099b6e0024746429f8e0a38f45da8d9b1c92393c1d98cc284cb36a47208e81001303dc1da8170800b02cc0b1825f005e4c4c94881bb019e033402c87050e0e00140f181e10ad21244004829f23ba09941f887470f3e1ccc26f80b487e305b40b780f7076a368a132c0cd019e00bc0b181e30ad2097c9899291037601641f884dd01690026248800503c602cc0b187050e0e0634004826507ea477426fc77d25190fd6618878884cb06340048491019a033c0178163000a078c2b481e101660fd412f9313252206ec05d80590e0a02d4399879f0e8e1da43c5874104ca477424d80f702e213661da8e888937368c6d584d909c1099674083b50d79002624880cd019e00bc0b1800503c615a40f0931307e21732002c02f2626001424880cd019e058c2b48ecb05f24a02002c491005e058c31e80b304be4c4c94881bb00b202d4004837d03be3b2c26f82651bbe1c148ee825f005e4c4c94881bb00b202d4399879f0f161cc43ce8721016636840a7800509c239b2002c0cf018e016421680050936129403644df82c639a2132c02f262638ea004c7370f2a1e3c399879f0f161da43a3929103761c14132816f02da002472383b51d023a348ee84e11d0909960dd80bb01821c140c682650e821e1c7408de123ba063c0c88e851aee351c330804b09be13d405347878e0a1c1c3bec3b516f91d066fa8e8d1ab20ed41598171000e0a6a132c7051bb239242e581ed135502ce0b1825f005e4c4c94881bb019e033402c80b303aa075c246856902d218f405a87370f2a1df49ab41e5876a1c1c6c941659b6216b46d540b382c600bc0dd80cf019a1c140f281e303c202cc2b482650e820a7c8ee9337251a0ed43c38dc502c91e1e6db85191b550a7e0f081e302c6097c0179313252206ec6f38da9053e053c6dd4741a626390499b83f08ad315a417b82f91d024cdc7464569a62638f47209337245d099605981e503c2078c0b1825f005e4c4c94881bb019e033402c8705016a1ccc3cf87470ed20a7c8ee933709ba09940b5800701ee0a849498db684cb079405984dd0e621e743a781e30b8a06ec38283b504ca378226ec7350f361cfc017931324fe376214fcda91c823a0407b930a816707940f0829f092202cc0b2c5691be902ce017931302c60fc4059816502ce06341fa825f2522033c0638059031e06447658519186236ac6c18d4d1d42053c9678db51c120acc01a821d05361dac3cd871b0e4a0034036842d094a126a1f8cbb50a32393a14fc1e503c2078c017931307e20a7c9178740853f07940f181e107e2059c0c6816307ea097c0179313252206ec05d80c100b21c1405a87330e6a1e7c3cd87470ed21e2c39f85cd0d7a47743c38df5269237a426c866109ba0a7c27a808f056602ac69b478782ce06340f083f504be00bc9899291037601640c7819124fa357469992cf26451af60c68de7031e06446bf8d4b259e36d49908e068b9b097c0179313252206ec02c80b50e6a1e6c39f816307ea2ed46ec8d9b25064b3c6fd43f1831a058c1fa825f005e4c4c94881bb019e033499b8de71b523904740819105ee352c96792871c0d07960b1825f005e4c4c94881bb00b205a431e83f103ca3b2c17c80b50e6a1e6c39f85cd1b6249f46f745cd8b9a) (q (ReplayFast.packedGroup 6 0x73c6d8923b1b9d024e05980df1cb6024c05980dd09b5024e04980b301be035c38287071cb63a243be8170816702cc26f831f0166050c26f851303c9137e26f875c8ee710245a744df89be050c00287051d121dcc75291dd1d6a145c96d47738166050c28987370a2a146c75a878b1d85137e26f875d82861c14765851d0a324b4c7524739a562398226fc1430166391c193c51309c1050e05984df063e137c69a80b31a660bb4193807d1c520e2439b8daf12d628ec07b81c502850c9e69a8d3305da001426f870706261014203807d00b248fc3b2875d0f221e7439c8773016a0c9c0e4869514761a3a699c4df062634d40028707080a101c02c8e47010e4bc492782b11c520acc10c82ef23a5137e74484df1a6534ee34b8cc69a67358c69d80b301261c246a38d331c69351e6a3807d00b234ec43c80b301261c1438486a71d964b1c96a8bb49a930abc15992369a77351c03e8059016634ec9a180b50e6a1e6c3b0923f1c51351e0e38e889a771c1c7148e471d120bec043830d0562071c10c924a9a6b02cc72d4d338d4a1c1466186cd0d8a331c33d8bc38c8232f239bc7090e6d2ed63828cc696fb393417a8e1896d7189c52dc6ab0d1525ae2948ea4816702cc942896a947714ac761496b9d12024c38287070efa358c059478788aa13223acd2f903f918ce382870716f917360e381c91d15137e0498786816702cc3838305000a25aa26dc005060a1c1c202841724ca377a17fc2f5247d02ce7448093000a1c1405985130bba144c38282ff265e3b4c28e85191bae2f0a17fc5130e0a1af48ee8dff1d8502ce059863301261c1436686c50a4e14ac24682ff16d638a2059ce29038e01f402c8759016621e405a80930e0a1c1c26d8ecb0efa1c148ee8481038e01f476185cd176a0c0426f45cd80ce024c002870511e6173406983011c8d17360b0870b01ce03b40b88ded036a064451d44db8126001438286cd0d8a19245e184db01261c14383877d0b9902ce00286bd060e1a3c0338b951c52391c17d821f01651d660e3809300fa01643828707018a034452d8879016a1cc43ce87290e421d645be83b51c8e05c498782b1055a00c47068015004e08641598d3d047602441b08117031a04c46c34a5b838e01f402c85250a523ad47148ea508660bec05a87350f361e146888a5b091d34463168ec6990f021c18080d2986302242774bc38e0a1b3436287071d62192465e8b7d198623c433d83b5198e39041808b958e0e021c156833f867e034a5c4c0ed04212dd6210820e96d7192426dc6371979050605a929702810796384831309b5024e0498705000a07942ee4b598e0a29be04484f283cb0794049852b1d120c7c00280d10e0e0794744896b880a105c73841e5812600140f285c525b50bfe2938ea483cb024c17f80dd01ae354404180df1cb605c41da80d5000a01a438286cd0d8a1c1c24081e50bb22d5435e8a6f1d9619242778ded1c52140c2f4863712d6131c5af4b5580ca0c0c06941e58126148c0f24a6f89021af4132ceb51d96198413241719aa205c472346bd8d9a1b1435e41e585fe035c06f8093091a3ad472d8d5102e207947234a5b89623b1a132c4810d9a1b1438382651c511e2e04487050a4613cc21b878a92d712bc2558e988f170bdc02c8e291d2a00dc255806f0e831c843ce875d247d0bfe3828093000a49a417f465f88122d42004c059001102ce02c80b285ff0bfc32f81e51d691cde18884da8d7b0c1c8ea463d8e0a1774246c52b1d950bfe04982ff0e0a001493442ff81260014246863d1ac60bfa319c00525510bfe32f80931c8e18cc04981c700fa0bfc0028705243a388a17fc2ff00b202d40028705249a021c38382b104321cd43cd876105fe0164130463385fe01f40e38059016a1cd43cd876109021af4712863304cd1af603e8059016a001438284330d7a493404387330f3e1c5c398879d0eb21c8403e80590e0e0ab415882b3002a009c10c82231bee00d4006823b00de03d41b084af095635ac715922b1c3d1af60438059000a1c1438386370bba03441588219248919f607685f28cbf024c2468eca8c7b4b443c445cd8e6a1e6c3b08e4f010e4bc471a83e910f201649a0821b04c115a617882fb1c311386384830d09b51236382800504d10bce38282698a561772049c0931d8509963248637171105c6180931c800f0a84003816a82d305a434b8ed082d3021c17f80b50e6a1e6c3b08707246e0acc157821904c1024e0b8809304ca05a413492851d1109a61da870523ba3b2c134870523ba3a943148ec684d31b34362870709c105a60b4826901ba037c7448e5b24ca37b2134c171265e01f40e480931d960be402c80b50e6a1e6c3b0870504ca477475282f900b209a4714416982e2099404983b505e605a21f8c43701ce1442179c70717221b1438291dd0d9a19245c6867b172a1c2435141699c6a1b1438291dd0d9a192438291dd02d23ac20ddc1bb09e505a63838b8d0c5a3b5a049c16901264c4c9428e3c812705c40b48ecb04ca022499781c900fa1c14723809301a20bac185830109e6123470e8e53086e18dc06f83f11cfd024e72381711d96099400287070c7a024c43c82f305fa101470c84171c35024e38280890e0e0ac401584f109ea0ab415986c523ba1b34324932f039201f402c80b50e62) (ReplayFast.packedGroup 6 0xbc761429b8da21b141c9416581c601740e3807d1c8e0ed410f83f10e661e7c3a3876905360acc52183b7031a05bc0b580f702c90fc672d8ded1d86038493543b781c601843858a43255a06ca190c1d3073509a602e874883cb14d48cf40938126070e0028d2483170cbc06941878662034a0a1c6450d15024e36886c505120e4a017c5ad0c650026966868a800b00149428008800b2b0c0178009063e0024002923b0e0a1c1c18984050c6a101c13487050e0e0214002818b01e2498c0c6923b0126050c95281cd1bdd050e6ca81c31b6102ce29586bc8127002494280090da21b14059809324760c840a0d303082e0e5a049c0df01ba002404992f31b7102ce00480050e0a1b44362870701660bac20284070282021491d9263031618d41cb818d004e03c420b82b116fa2e520a0c707001200141758405012636f41778cff1b8102ce0178009063e02cc2898009005e0792059c0091586469c3828707010a00140c580f1004e498c0c6923b0012016420286350562101c0c38b9500fe02d439887350f3a1e6c3a7873f03ee04fc6ca402f8012024c00286d10d8a1c1c1828405082e47441cb40099d12050c04980050e0a00245269313093600bc38291dd1d4a1c14044800500b21c1c0598ac303160c8401480f101fa13cc2898523028249dc05a414180b21cd43cd873f1b5e1df476140b3a4762b0a017d269016500260498715001200bc9898783247625ac004802f26261e0c3828707010a00140c580fd02860c8491d922f00b205046d58d831c8a00cc0a5807f24c202d4289932f0bba3ada0a0c009005e4c4c3c187050e0e0214002818b01fa050c190923b245e01640408141016a144c28b851924790506049871526260edc02c87310f3a1c840a0866109be35b20a0c7310f3a1c8402c84df1b2100be0048879028600bc51d8093000a374c3c18dc11b9637246de80810a32050496880b28283037c04380930e2a016438380b50e6a1e6c3b092c704c219ec10c8d48805f00240a180930e2a2934989878324760c844b5922f005e1c14002848d0bb900be3c187050e0e0214002818b01fa03c491d84810f12024c38a80590282020405a87350f361cfc1db83f10cc200bc9948d9087e301646b687851c910ede3c58db6828301647228dab1b063adc03f814b0ace0502181ce571c721984730400982860fc439b83f109220fc400287050bba050c1f883f5010a48ec00283210e0a1c1c0c580fd25ba0c342b480590012385c9998d991ad638b403f814b076e48d2004c14307e20c0c1fa80852476001419087050e0e062c00d80fd25ba0c3401485690926136c25184dd043e01fc02c862700124afc28b87651b62362c3c8814b0e85136e6d484db1afd124e6b684db1b350fd62b48093000a1c146e58dbd0bba024c2708dbf0102370406f80590166373c918927a86070fc40a1873707e20fd491d849102860c843828707010a00140c580fd0ad2124c18683031c4a13766d58d8309b7052c92b44918126001438285dd01650c8600280dd01be4ad424843038a2a02042b487050e0e0214002818b01fa03c491d8059016a1cc439a879d0f361c8439f8761060613746cc8d6b06424ca2181c7050e0e0214002818b01fa48ec6b68d9b0606385a1fac3f10286024c6e587370286024c6e080050e0a17740498dbd01020bc40598dcf07ea3742249c481242d0fc60a18093000a01643828707018a0344289852b0a521d740598ac32476062c01380fd0562126c1f88ea11b5235fc0408033029648d21f8c1430e0e03440628705000a2b0c0c580270562126c049852b01660fc4313849289374d0c3178e3889273b1c7238eb51cb601fc24d43f18e12296a181c14b0e31050e7448143000a1c1438484db149a4c4c18184930f06022427784f307e22d52526c6c50da2293456144938e161c1438384928f07024c6ab44db89b61e0c5614b959b364a946ec4ac38126373226dc093091a02cc06880c502860014382870710f22b0c6e6923b0316009c07880fd05622eec3ae84da891b034406280930e2a00143828707091a148c6e68eb50316198401382b11c8d2b0e36281430d9a120432480931d9637347148ec30c6e48ec6d785671949293691d839a89b7144c049871500b2136c03f80b50e6a1e6c39f8ac30cc236ac5268d82958701646db8a4d1b21136e28980d1018a016403484db010202d494b8ac2947748ec728496b839636dc6d5878b8cc2366a3c1d23b0f051e162b393288f071b44362827d0729050e744875d060e024c002870b0e0a1c1c0a18dcd09270214931818b003603f424980d28ebb024c00280dd01ae37b46a892731b99050e049852b016614a428980c502860bdc03f800500b21c1438380b50e621cd43ce879b0e421cfc3ae8dcd147648ec0c58daf01e203f43bec5672652361a3aec093000a016438287071b9248ec0c58da901fa35fc26fc033029601aa0a1cd630285124e07380ed037105c63c1872082870c1c00281430d7a1a3c0338b951c8d050e0b8830701260314292852b0a52137c0a184db01660bec249417181ae05c2249c0810a26024c02c80b50e6a1e6c3c28dcd1476344491d84931b5d050e04980050e0a1c1c6e481431c81137e04980050e0a1c1c6de81431c2d136e04980050e0a1c1c6e58e4502874adc0c540b38396))) (q (ReplayFast.packedGroup 6 0xaba1e5c7070795156636f85588b7f1c142df45c18e0a17022e1c7050b8516f638285bc893b019c24e407980c201e2053c083014d029604180a48157020c055414780c6051a30ec6dd0c39189636e86248c431b7431046238dba188a2afc6df0abd156e36f855a8aaf1b7c2ab455d8dbe15721bac6e106e90dee370837a86e71b841b943d18e0e0f421e6c70707990f2638383c88ecb021464a4185810a06120c1c085030506260428188893f019c24f44a180ce1282059c4d101650bce04382f28ec31bac37e475d8dc247023aac43d23791d3e02491ae8e9700146944749800a349a3a3c0051a411d160028d1c8e87001468b4741800a345239fc0051a251cf60028d0e8e7300146854735800a3422399c0051a091cc60028d0c8e4b00146964633835218ca38cc76705391af607082ef00ba05543a087188cff19c4389465fa61a01aa31ec0df0e3118d6389867107520972319c0e50106029c052820f0c6619d41ee82e08c67039404180a7014a19d4318c2db0e25098e02e876b04c61da2317c0f101f60edc2e5c5cb0322063c7a945cb9ee6064c7dc4569850e3dd2191c2f101c2102419143b780fe071c1da83b702d5001e03f87550ea21e543cf876d0e8e001a279d09b050e441226ed0bd09ba4382277c6750a11137617884dd043e01fc02e923f0ec21e6c3b5829d056a13868248287209d137610f807f05e20ed4150876b0f361d8426e44df8c5a40b226ec05d05e248fa26dc1c700ba4c1a251c0f7038a037c39087250f3a1e6c39e875325f6461c0fc449b83ae17a4108449380ce128a248c1d70bb90ede1db82a0891b17a420bc1d70bb50fd68e585da876f34c43a543b38f221dfa0b2c2fb00ba071c960923f0ec21e6c3bd41418396495a059c02f0da21b14059923b028102ce01783050da21b1438383b3072e077c20280b3066a493a059c3f5005e0ecc932870b02ca06d405987150e0a330c8d5816714ad059601786c50da20e5c9328165005e077c93c4165805e077c1db40b3805e1b1436883b3072e077c932870b0e0a1b3438481b502ca4b4405986491d96355c3308e171bb2350472081910c6e28d426b850d142d05966e6802f0e0e0c1436286d107660e5c0ef84050e0a1b3420b83430012190476581651769105e2d68ec287eb0ecc14f43f18f3a1d121d9c289038500be0179295005e48ec36886c503860c96140839a84c71e6c3cf875b0ec21dd411e82630643192c192431581e6052409f4303805211f2179c70725f90a7e0028d1a853703f4016402f805e070c1408e7084bf074c0694219805611f2017cdcd005e3a2205ac30d0d2500be7148093043200bc05a87090d4e075c7658e5b0d9a1b1432092a725a218c467c41698a4e192205ac219012602d475e8e571c4a1b343628709060502d614f802f0432024c12f80b502d238b436686c50e121a9432082f31da105a636686c50e1205a212fc569038e01f400286d10d8a34bc71a8ed300c201742d6829b050e0e6c70a81d32372086c0c682610eca1e443a6825f02d90c0e35286411d760bce34b862b19f10a7e049870b25bd05a6352864102d1099615d80db247105a638285ad176a330c0b2c67b197902d672e85ad1cc2386438286cd0d8a4acc5e1402f9d6a00bc36886c5082e1c2c0498427043205a405a8e191bb61ce472e805d02c905a63858093084e086472383b504ca05a46fa93531bdd05a6204816884cb1c143838b4f16a216b43308ed282d31c1c18187391cba21740b2402f9d6a024c0178e5b016a37b42b48e2901c210240e3807d0e0a18f428c85dd00ba021c38380d1055a0acc91c40b58e16024c21382190e0a09940b48409016a38d433f8e2d0b5a21b40b241698e0a1c246fa8def0b5a1a9469d8df2816b02d4070805d0a321c2c21381650a3201740e3807d02d102d6070805d0ad2071c03e8ed3265e02d414d87350f361d84143826104363852132c0050e0a343c3bb8409175507c602e826282cb15a40e3807d0e0a16b45d589ab03e607c42e580b525d61e3a017c70b0126109c10c831505e600bc0b28061053e020c07180d30a4e391c1da8264853f024c10c870b084e0bcc0da829f005e1c142ee83b50a4e09961328ea4853f37646a08409032228220b2c0050e0e34bc68a8d0f0cc20ed432f402f81261c2c2138e47053e0fd42b48165005d0bce3838303262a2e4210cc0930e161c2438382f3010e0c3415682b1003a088c174821901ca0ecc10c86d10d8a0c821d9c0d3028714a436686c50e121aac0a1421985e61c1c1868087055a0acc0498569038e01f410c8e251cae37a402e840901c20c9c91c421981260bcc1868219019e4b7210cc7090e16021c1868707055a0ac411182e9043200741598569038e01f4002832707e214ac06980e30766345a1f8c569038e01f472d83b301c6034c29492c31c5201f40e3856907e21cd43cd87610e122dac13143b3800a344c68788e900ba102491c42f385e6033c06683b30d1d105e0f0839a8767024c1d942f385e63ad214fc70b0e121c1c17281b5082e0ed424684910b5a37bc14f8d5289231c143838b4f14e2102415b8d36891b1c143838ddb1a8a39740c885ad13ed105e3828e391a8237647248191081216b450143f5800a1c143838d151a2e343c3bb83b50ee500be1da802f1c590bce1798e47076a) (q (ReplayFast.packedGroup 6 0x1dac94c833523720a2488284db20350ca60c680050ede0ca47938edf076a1e6416b83cd12cd0ca67ca818d06511e6e0e381bd20e91e660c68e31014a3bf4025818f1dc91dbe002876f0eff03341074329865238c23b7c32b08423e147188f1a8e5f101c1f746318cda1c4a2b4c1d5041d13861ab91ce89130f9433782e687730fec069432183c6038216ec133027603fc1b942638062064432f41c18a4e124a070c3132365025629384a080e324540fc4005a23a001487e403d857221b2002c071038242f4177800501c200f48258f6b043e0adc14e876b12160dfc7fe80951dee00c40a7806a812b0384825821f05de3dac15b829d050e412401d826320bd00f601e809506fe1e0480a423d869a0ee204ac2ef043e3e5401882dc807b038401e8f7d1e2a064414380950076422a04ac2ef050e4394845821b05760244396872f0eb62e2c3bc823d064207c201ec4891e7213840c8803d01c20adc10f82ef053a1dbc39784f90129138627085688913087c07082ef05ba3b7c2b4821f05de0ad414e82631f310b760708191056e2172002c00521c101c687e8a430e8e070403890a91c863c5416e8fd106fe4054244878120d512260ea842c85bb00cc82580df06fe40540a5879680e3417416e8005217a290c3a381c112da0dfc43c80710c6105b621a847680e30dfc24482b30f32012c06a8eb3213e40d41b78949031a02640d7816d00d601c401b84a50e26453430d825d0d7b00ac23c4489837a038410f805d05da01fc14e877f0ed632e4313890b263201c42898489094a12848ad46318d7a3fba16ec005217a290c3a381c112da0b74025804d06fe2b0c0aa814f1f490b76070879f06fe18c475c9039029e1e6485182dd035e2df403580370e261e6c8a7463186fe18c443cc14f206918c63cc8631056602940d7909f01c22df49988eb310f245325bec21f05da2d3a52dc6db0e251e7e3cf86bd1fe51e7e0f3879f02aa053c1bf8fa48f3f18c4159879e948743f4870806912d9280e013825c93ef048c120802c92db42f45018f388f3f02940d9871107be25b418e8a4285c710d42494005800a1e7c85e81c101be087c03f83e905c63e5231ecf8506fe1dec7b0463181be087c176877f053a296c3b5865313ed0016002907e85bb0dbc4a482dd0c6100163cf90bd0382001431e911c96d7089c12e4b51a4a60bfa31ec0e503aa106410781a906fe3fbc0a59034800b075431e800490f31e6c3894005800a087c1768e6b085a2d447ed479981be0bb415a88788c7b03940ea821f05da106410781a915862d3c0728799041e06b40d480050c7a36043894ac3843e0bb456182b51f8e2d4631e8b4f8e4249c41304ac381be087c1768879053a3f1c3b5890b0c791e7e79c90bd0f3e0a34501c21f05da280c26e479f850e4472171c2b70f3d0b7e171871105bd29c6230850894b70bb494e829c89c3087c17682b509c10b6e02680e505b629360d680a494871aac4e34a3b804e051a51ac027020a0dd412e4a1788c619c48f6861c8ef70bfc92c877a94070ad4143909e89c30a7410f82ed09c127de485807092d7242c03544a3837a063c019865e87e310d423d416d81ee053c0de872107e2128c0b64949809604ec09880ad004e479c12e4879843a00d414e84d900d51e162e485b08e330adc176807f0f0a000c38c486d8076087442ec09125ea0a723cfc40d0e311e7621d84390db11e6e02682dd0a0e02a23ccc2dd0f32252418e896c8f33013416e80a90cda271a3cbc06b24aa1dea3cac23b0eb61daa0e0d0bd03821e523c5c3b50f1518d606d803b05761e120e0c1c121c118ce07d8146890711342a341c1a17a087c17781c109063dac15b84dd853a1dac5c582fe8907087c17784e105420a741da82b71f21070685e879503824382216c04b0c65070685e84dd085a44f410f82ef05fe1d7c3b18cb926560a841da9045081207041f9442d843e01fc177805d005e03943cb8f2720b23a0c06f82ff0ebe49245c58cb90e4e0a7415982b51d22426c7f3804d01ea00cc31e80a9014a1c5c037814b02b206b48139105227e074c21692cb039218d48a0442d894a10b42898483239244e23cbc21f05de0bfc3af8cb905420ed482e4635828e17a401386350429137685e84dd0f2b43dc82690c70f230bdc3c7c3b5043e1e2e15084e18ed60e665c5826087230e44365839889bb138426e90d68f134b1424744e1a17a0bbc10f82ff0ebe32e4150829d056a44f41da84e08e330bb438c478580f64a7a132c07b04c91c7e02f871e876f0bdc1db47838e0e478218ac1bf0629050e06881428f0306fc9a3477f85ea32fa3bbc0050eed1c0e36d870280df0164037406b80b201aa036c05900d905ae03e816a84c30174130429d80fe0a720b6c07d02d9123e02f848e812301ec048416f80fa05ba133c05d04cd04fe02d813e812b01ec04a42a180fe0a82006c79b00191d6e3cd875a8efb1e043cc471b8f221e5a38bc79f0e2d003638d800c8e2f1c5c006465f81ba016432f43ef876a071c17b83ee85ff017417f477b81ee016c93a4775810e47a23b9c08723d51da602891de89d7022427540ad810602b2054c0830151187e36e861e86ef1b841bb43798dc20de2276c08909d913c604484f08563021c15842a9810e0aa2155c08705550ab604382ac8ecf021c8ce42af810e) (ReplayFast.packedGroup 6 0x37561f08dd49bb319bc1724dd78106021c0428f67208206547d54433806214542194dd584920b9a68dc6e11a350eee1a683ba9ad70f746b54dd38a6615226e8d255027d373e02780a89b9b08ac11686d89b931b6411691ce9b8b076c1e281829b8703b46e0c1d501a536f628087129b7703b40eb80d29b7314a42504db786020b146dac223055136c6023807897fb196c32b8bfc97eb194432a864d17e936be32b86169b5717e430a48a19b46034c04291ce9117222c43d84511141222e229844d11151df618e840a8ee31df43b84da980a204da6d3d3090121368e043830b01a5368606f806a81ef03cc07b8f4c89b3136497f4d9d80aa00b26cdc21d05724bfa6ccc6031b2f1bbc36c4d95817e02f43474d9381360b926a5c5211a9536461a783e306e9362e04784fe9b0f10141e1803c9b070b6407380a89b030fdc6bfc357079135ee05181b89aef14c42b785489adb17dc3094d6b866a10aa6b3c24906e5358e37691fc827703f40c141358276004c09a4d5f8dda1bf26aec4490a8d3566369861c9aaf14dc9094d538b9e13b26a8c5370aad352e21e849c9a930eb48d6447f8cd61aaa23ac475002e11fa6a3c6cd0e25351602785031a7710dc23b4d378d8e187a69ac5370ab134ce1a891ce9a6314dc2ae4d2f814605ec0db4d2d88da1572694c3430d49349e233855e9a4b0f6c128837a9a4303b42f581d72369347e369861f0c3a015421c84769a3b090c0164d1b87b61c4a68bc34f06ed345623686229a2717142df4d118ada17aa687c6570de934362b985489a17082c2124d098b261bda682c17b0b7d33fe1a5836699f318040164cbf8e221a8a65cc343085532561858404978715245ddc6af0ded2ed60f985e6972b04ac2ae4b7d8c0217fc0164b75a41e151a19fc5370b790cb6196833e969f0f5c3894ac38dce1bda521c5ef12db082410180d292cf03b410749498ada1bda485c1e70bdd21e6096837890db047c0cd485d8ae61bda3cfc25106e51e6e1f4840c8f330cf4353479784460aaa3c8c3a90eb91e3e040807f0ed91e2e37186f68f0b0cd4211477b83ce109a3b7c1ef03311db62fc86688eb714cc2da472f8106039406947298e22142231ec435097a4722317c04f014d17566188a6f086e1442247c0d701be3e02219c433096205c6247817100dd0c5601c805b01b2175418a92890e5117560ca80908b93010c053451b83b2040c0c144f38db2089c01685ff04b9137607e81d1033e060a16ac1832466042c2de4005800a438207cc0ed05aa4af2049c6df0e25001e35d8712800b41740028093217a03e400344db83be051a150c03500dd03e607c82a103be136a150c2a10c66136e43c907e876f45b428d915a85433fbc0aa907e800b417400290bd01da0a8407c42dd8c0e1b6216ac41f08423a440d4804b05b20b5416e86df03590b5e16b814b02b240da16bcfa502a63fc2150c3050836075401e820e81f31e4489e4093800a024c79c40d58cda0d22057c441087e1b6201dc3e306e5001e870905d000e00ec06b80af217a03543c7863d1f21035606a80070076037485e80af20fe087c26e8e9081ab42f406a80f9223908ee3ce847681f30dfc3bd903481ab001c01d80dd20fe001c05780d5217a03e400241ad883e1c4a0b7c1ad0e2503e610f913d1fde0ed407a82a1076e1dac0c6929909b640d40b7911c8077001401d90bd000a03e411d429da36a17aa11dd0bd000e02bc002823b043e0a7211dc289220a087c057878a838f4cac1f74007800a001c0e3823b2196412c1bf90150506422c01a87968477001c8658007217a071c002823b21ad09a6076816e84770bec141908b04362d3c69e41f9869e0dca0e3c007000a3c5414490ca800f42f4002800716a234f488e8283213d05be0e98b74800f42f40028007007603e6049877b1dde0dfc78d40938512447201ec40507b21382003c005000e03ac79c4007800a001c01dcef70512413a003d0bd05ea087c03f805d000a024c0e3879b007600f47938efd076a0edc00382a101f207e43b68cb91c0a4c643c2816e807b0bd401e82850512424201dc08b05ea087c0c681910b963bf483a8045076a0a843b592990eb6136c800862f050a04c4833836100760ae411d41c785ea087c0e38269053b1e2c793426985ea00f43c884f2838f0bd410f818d053a3c9c1da82a10ed61db494c932b09b61cbc8db8eee812742f417a821f00fe01740028093038e1e6c16b8f271dbe3bf41da82690106001c1508eef03f21db465c80630bbe381498c816f0a2616ac2e48f3b03c217540698f33060e147479e42d7a17a001414ec79110b9071e04990bd05ea087c0e38f271dbe0ed41db8269054203d4777876d1dca074c99581a90e5e083a0e3d0bd05ea087c0e3878b1f21071e04990bd000a0a2416b81c705390b5e0028289012642f43b781c78352441410f83b701ea3f6a049c005012642f40e3879f1a3e3b7c3cc82d705b21c4a3cfc79f05123e1242ec28922091e7e10f82f5031a38c426ec2b309b90ca619a8e30838f0ca40c690bd05ea087c03f805d053a3c9c76f83b5038e020c150876b19724a6498c84db0a263bbc12fc06304bd0a7685e82f5043e01fc02e800500c20a747c883b5038e0a843b58cb925324c6426d85131ec2074c8dc80d30f5e107c1e6429d85ea087c71882b3053a))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc2a347238ebe07c21ccc5b90309035636486d7073501ae033911300d63e94797406b8c8e3cbc06a806a8283086c177814107321cb20a0c2bb0121035606a806700ca1c8c0a5814108323c9c2f490b921f6457c17780df039a495a0a0c72300ce019485c90fb22760bbc06f81408e47019c031902e89b30c7420840d589b21c8c06a44d98842129403384d90e77451c25b916089b3032405c801f001e3b941a486750ce611e216cc2830c3d035606a842100ce01843a280c9018e02e4031801d041e1c4c1ec83e505520a0c817909d1f2643740a582b90f4d0356210806700c21d1426c80d50e4605ba06ac0c901720b6406a416f818e02e40b7820e8e4712940338f991d5612dc74744d9894a02e4033800f014e360c05483e51fa21b7c36e8f9911163a3a035c06b00ce41f2038c1bf0cbd01ae26c8f2f0c8e018c033902f037e03cc0aa80dd006612947d5806b00e21c8c2ef873b0242150c2d044d99e5e191c0aa80dd018e02e4033806500c6006c007818d032a063c85c902f1f26416c0df80a503060acc1d88f33259e0b2484e90dd1a7a086c17a84d89e67018c033902f00ca42e492b806700360bbc17d82f521ea3714862496b837e0374038475392d61d4a38bc07f043e1c5a797c06100ce3cd2788c6d30ab93c2e23688cd9ab21572323cf330c8e10b603380611e6a018421687c91e5d10b62548f6081f303e474882d10859222e252888a8eef171406580c700c6018400f801b0e0a1ce45ac92210ace1ddc4664ef589523bd2784cf0b1e1212a47884071829e01c40354f339fda12dc7a68f329fdb3d343238067228d3f9e3358e529e9b12c4255864722a93ce63778ea88c8f3e447d584a5003e006c00786470aaa3ce423d813706de187c3668f4c8c8f3f9c32380611dcd3f9e0338fed00ce01843a28fab094a3d3278dcf1b1dc53e460308fe71f223c727f3c06722253f4603380610e8a1c4a7e3c0cb0192007c5ac925f005d23562b388d50cba23627bccf79229212e48a54f79896a3de27dcc4ab096212bc8ab4fab80ce01847d58fb91f4a3cd27dcc4ad095e3d0a7d5cfb91f563e927dcc06700c2475a7dac23706d53eae25891749f4b019c3e84f2d9e6e3cb42548f449f33007c00786df0dba11ea7a6c5551e9a3ce62aa8f848e8f006c00786e10dbe04da059c0b30e8d225e79c84f71dc1222e4458897089e22da7cac0c70bb93e4625891289f0b007c007847b0ce211da79ec4b11e793e0679b91491ef312dc8b24f758d620d9a3e8d15d097245823e4c4a91e551f163e886f7241a1be437187c90cb61f127b0c0611e853d3e2fe861e9e9b006c007813702661f6e37087da9e7b12bc8ba4f3b89564552799c06722c13aee75d87128c8f12c47fb46438c8e1b1c3214f27818e02e410a4f1b9fb212c47f14f15897212bc88c4efd896244ba77bc67501461442772c01f001e19b433584789dbf0f64202400b8196007c0054171846e185a005c66d09d9000e005800302e13ade1ec8eb69daf19ac30e4ed18bee1842763c6730e253ac637683a11d613b0e78f81511dd53b060a48eea907320e40a781551f4520e67db814b1ffd1fe641c87db0ff13af60a790709d77031c05c821507be084275cc6911ac7358c85f90bb0c5243026b1cd6322ce18ac8b44d638c5a18dc8c143a7874e358a6bdc3e51af53ade0bd81b29d6b053c0aa8fa68f8b3aa43e24eb387aa1c4a3edc3e30e251e8e3ed87a29d630194031834f072d3aa603380651d4b17f4322471f8e3e07c2750c6d30dae08ba74fc3d707953a6e0ec814685fb0bf40f84e998086038c03c4e95819e02fc10a4e8d817e02f434944eb886e13aa745c0a51d130f643894e8581ca06840524e83888a1b62740c525088a13b26c0c5d50a1928861d18424925f051c1cd47b987a636023d5c7ab0f7224bc08e8a208f73045c08f898e8f5725644f5811915fd1e8e3d187b9023e1eaa3edce810fb604743f44e818232045c4154e7f80c64aba73cc08f033939c638383d30e2539b637286f29cd7166c9094e6988a2398e2fc86109cc3184c72fc6ad0de939760ea8da29cb73b2c189868a9caf1c4472ac1b50366012c0544e538bfa187269dc61f0c3a015469d4e518cf617ec3314e4f87ca19d405182e49c9b1164235802c8607004c1814e49809e02b2723d1111e4a12ac88d42578106021c339825705cd39160418087066a390e12482de9c83163c37b4e3fa1a63e3415b90f09c7b04646f74e3985763de271ac089010a1702716cf6309ee40a2131c1bd04c538ae37591fc9c531f042e387c29c4b16343e64e2388a6184270fc66b0e25387611b871c9c37094430f4e199f6e3eb40c88f509c2f161437b4e158112021429785330b86204a707c66d1c0938360878df69c13165c2ab4e07849a0b7a6fdc3dd0106021c19e8dd88a330f7c04180851bf5135628c86810e3648a2269c4d309aa499a702c08901061432701c5f90c2537fe14c8dd7810e375c6ff819103263ed26ffcdd70106021c7a7818f1edd37ee10581b49bef16145e14df589ae198a6e9c5871ba5377e04480851bbd37ce6f98df50f5a047c3dd4df58232045c4164df38f4a1f7408e87ea9bdf14c42ba85489bdb0a6426b908a9bd317e414c8de789ae19a26f2c5330b0e04742a44de1810602140da4ddf8a6e170a6edc5c50b65) (ReplayFast.packedGroup 6 0x1c1438982cb0b760584273829709a2246c3b68b831a6e0a5c0b0891b16d202242688dcd05620324016810921461b62860ca59023e31f26e2c6dd12361db45c1d2e3170d246e9718b90920f13942738705052e022426883d70e26241c152818107ae2e0a483c6dd120e246a41ec83d116e371485fc5ef03a2083a85ec8b70bde07440c1802700360ac46439074a17707440694dc58e0a4734361808909ca20f445b8dc50d76146c184839a907b13942738705052e022426883d703020a94389883d17071fd4016809b0bde14440768b82907b1b7441a876d107942a623885109707015417443c784620daa164c2c902c20f1c597829725c62e0a5bfd2e316fd428e2fa8668a13f047c1b5482580d6209284dc6e50ded42461268624a1171db463849078eda241a46cc5850ade23627fac24d05d121f6035887c8f471e8c7fa507d83de065a164c3c7116e2da41645075861a1a92184c22906120ac25b4c01500260ac40668182916f02f405d82b1004e060a164c3c709ca139c38282c90dba1c4c16588b6827303f409c4b4d8b0616142b78be0916f02246e28d37116d27fe2c1856f12e922de36e851b0b761c140448b688ffb168437e42c989ca0b2428883c702c21c1414b88b7058e27fc3fe8b4c964f15e44c447fd89ca058427389ff0b761c1414b905b0ffa1c3c2248161052e047c593907d01fa41d283ec11f0892058414b813920eb41d42b6854ca0eb3fd42c2856f25c62dca5b4cdcd05620324184802d02120e6a593d07f08f602243768dcd05620324184802d02121b643038643097a1bf24ffc29709a20ef45a249f986721aaa45bc0890e2627e418088b693f31aec3618dc50a360ac4114839a916f02246e287130d86146c174822320f90f1e16484e509ce1c1404483d703020f1c1e282a50e2622dc3fa802d0a22015419b82e8916f1aec031806507350b2627284e70116140c16780a101360b2404481610e0a0a5c26887130dba1fc43fa88b713f24b8c5b249f982c20a5c4ff811f25c627e24ffc9ff019a04ec6c249ff8562009c09c8d84916f2c9c3b68b2a8feb0a8c0bf80d28fe320c43f8886d11690b2616782c9059a022c3fa88b70c4a0a5c26889ff11792d369718b6893ff02246e28161052e27fc3fe92e30ede2d326e2c30b1b8a076c00d80d293ff058414b842703ce06643fe48bd95fe1db458148b7852e02242688181054a00b445e876d0c4a22da3fac2cd0c4a022c3fa907493fb15244fdc6b706cd1ff697189fe8feb058414b84d10fea21b497189fd0eda27ea3fac161052e022426882a302fe034c3fe886d0eda1fd23fec86d0ff941fe186868ea0eb0b3c3829075004e006c0c0810302fa04246d1907d85620c2483e43bd8cd21ad42fc83bd159141f638986bb073541d616787130d761b0c6e28089108e00b411482a50a360e6a835c5830b0a2b92833c5850b0e258282fc1ef0bcd3a2e3838e8a93ef093c4fb4a3581f628d27dcc64d05f903e638480f88e33036c38c40e18106038238bc05d0e2d1f2625887c89ef33ee47bc4bfd8c9a2ff26e1c3051b8534be1ec8d2ea0b719b435544a382aa128a3d3c1dd0f4d0e660ee8398a0b3074c0a34e9b82063a6a692c64b1ad91dde1d48d248e8b031c03080670e8a1c1406587770bba1d2a797c3511e5d095e1f082568ecf0c243b3504f8cde19b4826904f017e02ac0549001002e13c2827c66f0cda413461884ed2002005c056504d9fda40dc054504b809a0972824cc3109da14dc21b855ca07730c4276802b08863414157503985121aa281bc015002e40b615580d109d9409e35985b4a02b05ec2e050018e223ff60bd8ff38b7e1b5c8e74ff19fe202a405680bf1ec230c27f8c017009634c42784fed817a02fc155802b09d93f46295830d01a53f1e2fd86689f57149c31e4fa588a613f27ccc10f06d53e462cb85ea9f0b082c2f74f6182f622ea7a6c35707253cf608e8dee9e731bac37f4f338b36155c36486fc9e5f0f541e44a4d81ca2932786c6d50c893bfe36b83968e3f0d441ea83ca8007000c38f4ee5a24644dc33090d29d77114c6d547d3a31a27d23ddc7d30f7615cc3df4e8f8dd21b9c67d4da18dde127a69ec6590ca619746704bff980219ec6034bf1a3ae1f4679e87d0922330042278c34921f31d42298c3291ab192c32c865717fd234e5fb8bf517e1038603080e301c1098610d82fb04c1172607185c8917714dc2df488b83ba04ea3fcc6d90f3a1f56302802c8eeb08a43ba47a78a4616e42ec468b80663682344c68901a21a2a3afc04f014910b62ba857b0b02319217ec6e50de905be31b82fc80d7018c030816f1de201ac0b78063096240ea0b7c06b085a12ac258816f22a91bee0d080a6885b05bc21646478a66151a0b7cfab1f2201ac32380610ebe1e9c0a587d51ec20e9c0b78eff094a3e6403280611e1a18b4488865d121e3b9475d85e911a6159c7a0416f829612941d38f6100c205bc7728eff0b4e17a446a8f4082df129400f800f02de3ce423c416f894a3e640a586fb0faa1c4c1d3854f00c2169c77f80cb018e02e400f85e9083a083c0b781a30a1a1f162df8a6e8df71f547cc801f001e11ec7c287c51d521bec2d247d580c23f1c39e47c580ca01847b087c50c5a3c323e2c8bb023a04643fc47a7874e3eac2b687c48ebf191c0a487d48e5b)) (q (ReplayFast.packedGroup 6 0x6042df525787ee4b7a516c573145927ee4fd854aa4ab15b46af4d2f99ce326c6978a44a49b14c4925c4530a8d492638383571b31491621e852109d9364e262804909992366292869290d3093417047e9830a138209cc3d705921fa409c47f19756461c5d447e986ae1e8e20183c882730f5c1648139239e1b0c8aa41398272061401490e114dd08961969249048a0b8209cc2c907ae3fcc0bf818102c213942738089247e493409c8225116a4912112c3d7044a21a43f4925711b108961eb8089065a364c92482e1044a492c1e4413981120b2427283d71fe605fc91f924d02c21c1c52d9255001e04e446c808b0f461fc246cc33905c91e8e46c85a30f4549361eb85ef22aa1b0c1e4924d0172083a92cc3130d4d495e045876ea4ab0b241eb808909ca3fcc0bf8357079249361968d9324970c4c3545249865a00b405082e4a48b0cb417082e5014208fc016523f867a1aaa6c9c32d1b26034a91ec079051d43161ee90c4a46b02248c785570ab210dc918c125005948be04484370aaa00b40bb81b6a45b1b7c8aa47f581121fd4016522b88de028428852298a4a1aa214dc0890aae156421b829aa443327c8c38cb6a277004c00b9105830a033c53750f7802e1fd621b87f4a17b196430b4e41802e10dc5b44dc588de2e525bfc3a307212da62ae8b5d81fa04c25a7c20f0bdd246e23088bd01fa1572116c5370b7e2d3c27288b71b8a08b4013817d0562321c18686a8845b14dc2df8b4f16d222f427384e50dbe1c1404490f71b9a1b8c111822d1a2a058414b84d10e2642f416391052276246c3b690cb16ba39045bf4b5da5c62d72882c6eb22092d3e38286df169d224e0358892a38701ac44848bd88c21fd6098855c877b060415287f5005a026c237851085930b241de83e5014622f48e19221243e06dc6d4813705d2005418082b0a443009c01482b1242f034453751c3819a033c8e1520f83b610128f6ccc309a2456c66b51df821e33d28abc16125c52e465a1876d166d28de013921e917b0ef41648b910e0e0f948ab91df117a028c1f2829709a228dc33486b5204e05840db810f06cd47ae0878548a3bf477c63d51e18d6e16d28efc70707ca455c8ef51d3a3a6272a8efc8bd23be330c8f08ce90cae1be48f4c58d139547868e989c69abb007c6ae51df8e0e0f948ebca5b1a01475618b8410a3a704749744b9185922e441de514b82c21d6a5c8cb912295474619c82e8a38b04dc0db519d84e6190a845c029002e04da45ec70707ca455c45e4d5d819629ba644c44514dd2c7610a81b4917b0a5c26888bd09a20a5c58e853301460f943ad8161036e043c2a58c5588923bda5c8c52514de10dc77b4b1d963e1db458e43bd8592357414b84d1077a2e44845876d233a409c0b38b8697230a5c268908b146d2de62988c88946f1db465b43bd9aba0ef451b8a57052e2e440b392e2946f0b246ae83bd16f228dc62a90e5823e33d2813d0270cd10ef61648d5d077a422e56482b101a229bc83ac44521152b2e1809074959308b487243bd852e134445e8acb0eda0ef45648b1d02ce27aa565cacb163e27bc0b3875aa3870ac40158a6ea38316148dec573192546ce3288e6c9abb46cc6ae51b988c6394a8dbc4490c3946ce38383d722af1b7438950a38b8e178a845c4370c3935768ab82c9052e13446ae90a3211535765a28d5d18f546be292868ea35715cc517519d8eda292289dd13b1689466632b86f8a2db3dd437a5169a30e32b28b3c463212145962fe914ea2c707bc0ce515d8bee192c308515ba30e32a27fac3351fe9455e36d915587ae1c1c38950fd94ae31ec87e8ca8a29f1bac31f514d823e047449c49ff8b0e27fa8a5c3390d4d438629290dd86721aa283fccc919f63034657848b0b8e458a6aeccc30a6635726e1c1ef0bc534be29890e0859334bc1644a438616290a686c5311a1934be04484e7014634bc6e183e5036e16fc29f907f05d2088c02890f6a0ff0c041588015026d370e69784e509ce05e40ba80a307ca370c83f82e89b8702246e1507f9b8a0cdc6434dc5803a03241584dc38446092c87b4d2f81460f9427284e7011205ec1528d2f036a16fc08086d71d3e370c00781369b8700b46e1805105d133b6066821485930b242df86c10d921b4c29f90dd19da452c63d84e520fe0c242738297011213448458dc521ee088c31184632392192463f8667227319ec63b4d378af22b0a676c2c921ba0c242df853f0da61b2436084e509ce02242688d37229641fc89c82970c821db46768ce30cf6199a8a5c7050e260b1c82d51418446188a89fc6f3227b1b9c58c513b8eda2ce269bc2c91a6e16fa89ccdc521ca43da862c33505d1357652b811f218934de6ae86c10a5e1c1438982cf22721b0438982cf0bd614442248d36a27332a49078cd70ade151a882c0b50d4d43f608f8d76a1ef0ac4064802ca1eb16742f550e1823e34326fbc11f1bed3576360852f21c2466416785eb0a2215b46ae50e19626438459550e58446187a870c56f0e0a1c4c1678b74a1bb16fc3608705169d428e85190cb21af15cc56150cb8eda33ba862cca91a1a3402851c76d193d2f762c1856f17b9119623285109b8b11c4165c2590c450b2616582c89a6f15b45c1c54d0a8e047c2988a2e920f118c264483d8d6a0d9a165c83d120e134414b81611b8a) (q (ReplayFast.packedGroup 6 0xe943ba8392a4e7047c22985f90c221534326856d0e022b12904c4530e22047c2688fc7052e3fcc2a6854b02c215b4298907d0bd6326281bc66d0cde2a22530c66b0cde2ad2481c3430d5116ee377870701124a143dc85bb206e3734924802c811b240c16c866f0cda400416c866f09a20ec4335866d13a6299c0468a60a0032bc4800490389a20b64336866b15ee3e9459c46678bde332a199c3450d550b6633389f905b2240c1998b751455347613e91fc92070ccc16c808913f2199c92e890309ce21f467c818d0d564b3c68e8510943b104450e82c299f3189430f847119f142fe1b286b5069619a433182970cf239761e486a907d24822520d1d50d4d28760ca836a8667134416c83328d670d0c211433398f649d463842d993f2199c1998b750112497448186dd1ce20b6435947fda62e1aaa359c9f90cce0ccc044925d12061ff43594a118d461f4e99386aa8d6727e4333833316ea022492e89030d6629045088a5d0b0628747a782310fa50b662f585ef10da0b625bac3d924ba13940bd8d2f0b7e1b4c36b87830796188c185850308e20aac0da877b003a3972481c70708c6240c30e862507b205ec4ffc6d50f051ace33386b30bde17ac19986dd1ce2063443680890e0e27e492e890305b3169485f86ab0b7e1b2436982d923f921b607686aa8e5b1bbc1cb46b386661b7473886b3023e1cb45d78d7717511cb6359870713f2199c044925d0666063448184d10e591ff637687fc8e5b1cb466b8aaf06ae21b2396c9ff03de047c0cb92930a911ace38389f90cce1cb4044925d0666063448184e509a206345a58b2f168a2b9c52d8583197e1aac33c83070cc61a4c3598f4f259e2dd28ebc5490a9a1adc224927b06d11cb6396811f01121c1c4fc866724ba0ccc0c689031bee2f0c483c5730b122f5a396c0890e0e27e4333925d0666063448186dd0e0e2cbc573858506ae483459f85fd0dde187436c84490e59240e23185110c3a38c436a890700ce240a68ec4711a39292e377927c92071b7423185110c3a189436986c7009a13ca199c9030666199c4fc8707252249cc52583d923ad292e4f789dd14aa08dc525844920b6144418b808b058549ce3838ce7148a0f6452d51c1874e291a481c3330cce13944fc8903252247042f591c50ada49ca955c34320b5470692e92ab07b205ec69785bf0dae0f2c18582ab002a00743bd8e5d0366043c8e052ab947a16149395291866613448e29289a4ea29228e2c7072389240e1998707120647144f749038666199c27289f909a2240a8e2c3d902f64a42481d27512052bfe1a286a893d7039c354490386ae49744f5883507b205ec69783cb0616100c15588a1002a1dee04c91c4866727e457f83330ef6240c9449299846e427a944c3a71579344666a8d77194d240e1d38ce68ef7047c6fb8bc30ada15cc2f58c92866727e43338aff1a22134493a811f09ca1c1c044928925320f4c94283f714b605840bf8903032e0ccc3bd5299874e2ec2944c35709a24a24436c11f06d60d9c35a8669052e0ae415a886d081605841f483d0a5130e9c5594d1195fe047c688928186d60d9c35b86b10a96183c37a4d1195fe047c94c8d1117852bfe57f8b4496070e9c5a14187868a061a57fc4d124ea2ce237ec59d0df9199e9408d2f0cce28ac93189f90cce2bfc5488c11011e2c0c635823725120b0a57fd2630cce27e457f52a9809a02b257fc4d1255249d457f52a9982a2a5c63892a7811e08dc94fd247058619e48d5c3170d512766354864304fe1322333d2811a5e27e433389f513b228644ee8e1724c6291270bc23708a6385c52a8a4b8c2a1acc2fb8547149615b43b04e178c2a1acc8d5854693b3498c4ec4a1d94a229043728e1693b327e49408d2f0cce27642688a1d1f4a29224ecc4d113b128b694f8fa5145a49ca94fca15046e3ed49398ffd8a8a36aa4ecd27513b13e96229876d09fa0ae475d4d2f87b23ff2333d26313f2199c94f84d11a5e047c92284d115364a9c0478fa509fa11242268bf3098a326c2b69206a54f1c1c61c86db06ae1bb493092a389da3a0e2218e8295372a1455884530a9614c454d4d2f8de2047c0c692a3254e023c27e84531a5d4a9e7da8c28a547047c5428ab108a615342b98a9aa53f13449318a688ccf498c333529d9e9e190c13b86a8a05b08c47a746678cce27e4816529b87a6296a949c52f02c216fa816d293023e4a5c047902d10d94a4e2689292a53337dc66752979f6a30ba94acd110ded4a4e93a8ab48ccf199c931d07524c51e562928cbe811b02343b6466793f20ec4268866716722bdc046c453248e0be427e8ebb011e023410e87951b354a362689275a4ea491a816c1612059199e3b6866715de299c33c808f057e0c5c3534af195e240dc826928ca52316fc3608712a51b0f640bd91c4a5130c5c35552878a4a034a942c3d306ae0fdc1e552838dde3d32940c9f924c213b40158acb95960aaa93fc08f058140b62df844324c52bc60138029205929a65348b3315e2114c04784fca38347045e14e6d8c9a39b293ec2730c8949ee1188624a4f3047c4fd527782c221b293ac6790d4549ce37b86af0df246342a3860f149149ae3738ba8a4cf1114303526389da498629286a2a4bf08c41b24fbf852a17241744fb3a0ea13b27abcfb31f7e06447ab525d8a7e) (ReplayFast.packedGroup 6 0x14dc2df816109a225144b3856d0aae34d4224810f1cc636ac83e81970cb608dc0f385f114f9259e8c686f9046e196c54149458a6e16fc0b089670bde17ac0f3856d0332065c208918d022e0aec4a249678a6e16fc0b08a5f021e15642b6896694bf066c83e836b06ce2a9c35a82b90cd1259e37b8ab5199e1ab40f7876f0cd20adc2084771811a3d848e0868124ba1dc452489590ada297a4acd18d046e278a3b8d1c10d02023429b85bf1ec249740bf90f70ee225c48c98ba88ee3023492e8f6109a21dc4923867912b2297c2b6896694bf14dc2ab8d3500a604c24b3d18d046e2aba4acc1ef235610423b8c5370b7e05842688771183e49d455347718a6e16fc0b081ef0ede41f4208810f0ab215b48c682bb15691a060468f6113ea47040468f610a6e16fc0bf925d07621a043b88ad2923719b4230891b0aba012c28847718cda14dc2df817f1ec213443b88835248e19e459786a712ce17ba41ac95923262c3a3b8c5370b7e058492e86df011241f408785590aba15b4224846f08c21dc4731865b15cd1dc6383883515be48341ab87f916611a060b0869509a243dc5328a5f0ede41f4533810f248e1db42ac855d20920be42b684490a2639b46d586810ee2366a52fcacf24ea297a87bd27b21ee13b293dc0bf169d29965328aed24eb023c939c4fd03364826224810f0ab9299e577808f14cd1f8e007806b12361f8a8e9c56d0aad4706337922d0119453e83e811713a133fe0878cfe8ff31bbc3fc514b8ada1562870c53720030154512c0510ab904563359074811b023408a8c7a811b4384512808d0cda49848008a6ea28319ac35150e1811a289481bc4f12003110c2228fe98db61c1c1ab86ed0db1385e70b82aa9f93193453047998cde1e627e2d1ab0815289604682c11449317e33591dd0bfa4a7430e852508ba29ba534ca6918bd2a46335907509e1289608a8c81011a04545128a910cda4a32548d1dd186214948ce8a909d17461c6264e8586ae0f42727d187189d2a467dc8c7694d315e46234a25822a31c216cc53518990b2633686a2858319ac1604115811a0454388866f209e19ac33684f10052005c74282c921ea04dc16c84f1002e00ac12e8b4509e21114618852523ba453c21b84d1144a29a411b8a9102c206dc8a6836a95232a44229875b1f8a04744d54a918eb63072534ca69023a26f2512cab515122a7c4a78ab91506114c245811d1fd10b6604681151d0a0b24727866d09e2005c0148c31026e111429291dd229e19bc068802b0cd60974067904f0e2213442f5856d1f920b642998a2520023e148a68a909c9f19b433585eb0ada3a2a164c08d1c9e023408a87110cde19b4742904f0cd617ac2b684d11d1617ac2b68fc905b214cc8008237231a0b22800d24b15113f2665b85330a921d6c087811f02c206dc5244e8b95ee2ce45928e8988a6191a742c08d022a19b42788c310a4a19bc068802b0556005c01480cf017e413c38889030fd2085409b81b885b32a947d28c1c822b045474282d90db6293452b4e85811a0454727ccc3168a474c6804e178c02450264dcb45157e340464d8cd6822b045416c808d05821b6c2689289149b1c1c744413993c2298452341158272045404685ef24c2290e6ae808914de175400b80e5149a3a2c74280a50d86473c52183ca944b289414b87e90eb6058401e83cc822b023416081149823058414b91ce9257426c65e474d850a1aa238dc44d0a3f160c32344e184e64a0a0b5d1871631045609c82d9011a13446088e17022a297486583d912550456299869507621384923876d25020be408a85b10eb6147c0e4816b0e9a1c6c7dc868089c3292466783d90b0a1bdc356875b0cd2058414b84e09c2f32cc6648cb7154a326e2c28c6b846e4632608c9f516722c941ec876d12570a5c1ab892a966700f41a342c999de2b147d28c408273023409c90e1186104e609c82c912792ac62b98c98953704745e14a758b8e327a49ec3391c9d0b6604682c105b224f453a8b44952308dc7e44a75823e33a47da8abe927b02340c681391279152e229854a94d330bc64f8ce317f2122c2268fe885b30b6408f84d10d4619e441ec83d0cc5298611b8e02945b03940524a258eda3f1c6714a158232258a4f7c6bb0d7e18fa4eac7fd11b124f69308c309257452c8e742d989a249d416c4667997e1fa216cc08d16720b0683a926114dd023604682d90cda19ac33787112002199c4958c11144a2a440478c6b046e0b0414b8ff302c24bbc0cd492b85b219bc3369001011a28ac333808d05b219b433584d118e224ac11b8c15011e4a7a495c66f152d199e584808d85b219b4335866f09a240040468667148a27bc4ee8e171431199e336866b0cde199c534811f1f6a047c54d466798522ccc558808f023e067464d81e71aee199a046c4d1127a24ac7d282d90cd619bc336900113aa023449e91c109a228b24eac92b127a023c26884fa925724f404682d90cde19b480089d50cd619b450a823706d6047449549d5811a24f416c866d0cd6047c94b493d85b219bc336900113c6298449e808d023e114c4fd493d94c20b64337866d2002023481b800b0e221c344ea811f24ba13443b682971fe605840cb85bb14ea07ac49e4a6194c20b6281bc66f14c240dc4f1866f157248249398a7a874b0d5c3dc83f70dda)))) (q (q (ReplayFast.packedGroup 6 0x199e0058a01058305ac1608b2d00162c8c2689187162d0b061608667014619b4046800b2456357449e8ef68ccf0b041ec808d02d6002c3338acf0dae14bc1ec84d115722bbe608876c959f1b5c297808d001605ac33684d119de11b456791cf02c22ae62da8cc88ccf0f6426883570cce33bc2fc876d052e2b148e7823702c20da48f08cc893d71bbc30286d88ccf0f64336846d159e157428881a5239d0b06046866d02d6002c160922d09a2491c3b68679052e27ac29c853b0cce29ba4f5c4d1248e19e44f584491b562ad611b8ac494ff012c412c0e701490b060b5800b09a20b0465a8ccd230e32720b5c00b14fe30c42928903001629fc2788437088600ac61880cf01a2023436f8707011220940b5429b8cde18720b5c29b001605aa53fc00b011a251414d85bb02d713440b54a7d8eea0f220b5cb2502d62cba53dc6d3157129de300861c94cb02246e2802d086e1444520c1a50ab9259e8e783cb06160aaa14dc00b011a259c14d4a099f0a1fd24b3c94509e200ac21b8443002e35744b38a7d2469259e4a284f10056110c00b80291aba1fd24a2c6df0cda39c2412c5ef02721fc62ae819f07b21c4c33782ab16650a6e005886d104a0234005866d0fe20a6c9168a411aba4774504846f086e140c2308a6514de14947dc894512cd282693591dd1411259e53b8967173128262fc8a7b046e1bdc504856d098a2e6a520c3d90bf219b46ae86df01121344923876d0cf20a5c7dc8ab51b8a2a9c224850308c229943088dab0cb608c411b8a4105ce29fa55ac3d915dd24f653282a51279282632d861292b31b9c646429b811a19b49168a0909a21db414b92470cf202346ae89590ada3f141f48cbf156a0f341e4913b06ba0a6a412c08d001620942ddc66d0dbe29342dd4b298dca2522412c00b104a0232577c6d71cb9209626888250cda11b462f894915bf1b943738ca4929335644a44acfa0ea485c70b4ab98d9209d43244a6587b248bc91a4a418e0e009c1ae87f8929325242ab47f180161fc4436c4f1086e110c553808c8fe30634005808d0dbe19b43f885bba2aa16ea3f8c86d00161344923867921ba1fc24f5c66d0a22157402589eb01491fc62688a650fe2134492386790cda07bc5204ab58dae14e429d910507a12a9e2ab8a7d8aba15b4533c10f13c9299626892470cf22ebc5578237197e42fa502ce310a2121b6005886d1862149486e8a04948707bc2084a0590da0634500c4f1005630c406882ab00521494333c0cf0ccd21b604686df0cda455443649db8a2238c4264486d831a16ec26882c1104b488466745bb8cda17bc5218139819e49ea005c08d0dbe134429b8f610b7e058409c8e710cde19b400585bb13e62bd493a8a6a8b77002c04681390dbe39c43358f6109a220942dd8a46904b002c04681390dbe39c4336866b209e19bc92e8f6110490da61b492090c29209629b84d1158a31046778237011e13f4224844f0aae1574606859719ba274409881ed002e438427691cb1ed9002e0468f61001627d4005813909a2023429b85bf02c21b7c738866f0cd619b44128a6724e62bba005c139011a002c36f8e710cd63d8452484d1104b491c33c8902801704e4005808c8b771db414b87b8801714dc2df86df1ce219b4335800b0cde058492e84d1104a16ec36f8e710cda19bc43692a71f722ae2436cc351f922a22412cc2f24ea2ad2116c5370aae34d421b805308f104e609c886d011a14dc7b085bf12361394273822d02724974044882511260892412cf61178a2974335846d0a6e1574412810f0b7e058483e8cdc877b1804121861e845b04e404689db045a3d842368fe70a6e155c2b685bf12360ef4500920d14090ef623685370aba043c2df866b02c2066c0458510844b19ac0bf83d7077a0892116c08d0a6e11b42ae810f0aae15b411689e59eea1bda116c08d08da3f9c29b855d021e155c2b68f610b7e246c3358161045a2094532907d13ca48344f64a659652483456e48258bde3a44288422d811a14dc7b085bf12361394273866b02fe497404483d7045a20941124a0f8dca30d24edc13910db19ac93146818c02091430f4139811a3d848e0853724ba16fc0bf868113b613445328a7d123621b45078139248e193c33c8a4f04e61d54321486d978a3d8429b85bf02fe1dc40b08aa7155a08dc29b886c954f41f408785590ada417a53eca65011a3d848e0853724ba16fc0bf868113b643dc53e8a3f140e278411b8dab0892155c2b685e703e624da53ec08d0a6e3d8492e85bf02fe43dc53291c10d02276c2688a7d173a2eb453c808f046e13f42248ff10aba084c4b7813103da2a9a53ec08d0a6e3d8492e85bf02fe43dc53291c10d02276c2688a7d155a308c11b808f09fa11247f8855d042626c409881eb154f43847b64a7d8a6e16fc0b0914e94cb1a0467749db82c2134453589db14ca1dc633687710bdd29964f98b3715a22cb45c881ef032e066408782b90aba297e2248daa93b727cc568816121ee2bd4596808f0edd2516136864290db36ac904836a8fc71bbc139839a8ee321b41074681a38202343408771128a1f8a4b3c65b14c11f8e0468f610a6e16fc26887e3149225643b68fb90ada0a5c2ab844908de36ac14d823113b60d741368605045d251629b8f610b7e246c4a28bb314f6298432d8b9a928b) (q (ReplayFast.packedGroup 6 0x2a9c66e8c990a6a2b3c66d88cd184a135c2da8e5102c233442fe862104621e0c1a58364963f06944ff4acf8cd6296a553ccd719660f645678cdb148a309426b8e5119a217f466b8aa70a5e1b5c8ca8af182c21e0c3104acf8cd63f9c5948cd09577187455cc6d30c0217fc918855c9553497c31048cd8ce2143c1ec89ff034a23324ffc61d13fe1892466c67111992a1608783c68f4f0d5c33586dd0e0e3d3c2fe86ef0f061b64042918f04ea176632286410a5247220b5c3d9011205ac29187a70bb228f606681e3068d05ae1b0816a943b19c48dc416b943a05ac1128a3c92370f6448d4a3d9ec247742688a3d13ba10048d79165150a394465e918719492a168b48cc6947b0f6436e870709a21c4c33884f1088610dc9248aa71a06394467d4a1d844a28740b5491b877e1b4c48d4a1d9ec2336c8ee83d9143a134472889dd080246bc8b28cd0943b1b7438387130ce213c42218437154e33724eec6ed06ae24be1ec83c907961dd40b98177125d17d6338846d1ca513ce1f481e7081d05ae0b584f30bea31ec50e8ab9074e277250ecaa9147a4a646654a19863a2872504c10f03ce06ca2fac16b19ae17d450c84431a0a28223bdcce908a630ea2fac16b07b247b40bd8d2f24ba13942df86d70796259c1858015003a1dec20188a089e713cc22484d1166617d4279844902d6118c5428c7b17ba11245c14ab99bee295a542cc6124f228f2529c65d0d3d291636e8671149928662788af11a5d283618e8a4289e713cc2fa816b21f9277652a811f1a2113ce8f685f502d602242688c61155228f42798c21011e13ea279c67124ba277466a867111ee1b7438383570dda144430e8625009a1b4c27949dd823e46f48eb47f587d2102a333c5fd0c4117d60b591ed0a0334bc578867116e905ae8f68f610a6e16fc0b086df044a13440b585f50fea112428086770cce13e450c450188921b7c280846113ba199e738866693bb27745298a45157228323fad1ed0a6e157408785f502d61fd42df8161150a2aec1d2866695772af47da8ce6950b47b47b08a568beb05ac3fa91ed1ec214dc2df8161044a13446698aa919aa332c2fa8e6b046e2fac32c8a85089205c2542c5371cd63d842df817f24ba2da48708c930eaa051c85290090ace42720b5d1ed1ec205ac224846d18762afc6c58a5682d747b47b085370b7e05fc92e816b248a3fc461d8abf14ae023c0a38ca91f363d8c2b38f9282d747b429b85570ada3d842df87f502d61c1c3388d0114ae417c94d8bbe93b30aec1b5416b82c214dc26885f50ce205aa3fac22523da3d8429b85bf02c213445678aa70892276455d84f918521fd45424abb986e2aec93a8a5293b3112423089d919d205c455f4acfa3da13445678b1f08922cce27c8c3a963f47b429b8aa6959f14dc2368aa6957308dc85e4a658b8e32a2517c43709e1282666184d122b528063388d5893b3276432b865d17e52766672865b180525160b09284927b15e465449338c3a246e236855d0ce2357436a8601088a259c53780fd019e29940c2486d8486463a3fac2371b5d1fc62af856d0df11fa637386f48ee3012c05243bf88da0a6e338861c844b022404686df044a35741df829b0fa617bc61884f101a2033c0158029002e110c21b87f5055628242ae83d9033e2cca1dfc3bf0016089459584d10ee22c7a3ccd15322be12ac7a043bf844a0efc005879909e2110c2228fe91a011e661df822510d91dc68c38b12877f02341df8225811a0894160808d0dbe1f4c29b85bf02c23d8400587710f322954517919312651e664a287e88ee3023411285370b7e05fc92e8f610ee243da112c3a70449199e3338bbe844b023400582250f323d8452b85370b7e058436f8e710cde1fa629b84d1187649d455f479980161e645a247d38cde45523ccc00b011a14dc2df8f6114ae335c5df81610ccf41f408b89ca8beb308451e9275155116ee2d38556844b002c04685371ec216fc48d84e509ce4974044822519ae34046748c070cb6163c37c42258a6e246c8e1866d08da08947f3855d0a22012c05280bd01ce1a4c35442c18b3217aa005c2c1011a002c81b83bf9aba1b7c3368a4d24c229bc0158029002e110c3fa42c1811a3d8400585370b7e3904160924509da14941df86eb0c86347435443bf811a002c16092451ec214dc2df8e4109da14941df859b235a40e426643bf811a002c7b085370b7e0b042dd8e4109da14948a083bf08f116ee29b8e4109da14948a08b69077f00549338fe88583023429b85bf0dbe002c383866d0e260efc26882c10dd61b642fa86630cf232fa160c08d09ca1b7c383866d0e261f4c65f416b88da18948708b688017023436f87070112002c6ae816b0bde0a6c61884f101a2033c0158029002e110c21b8a090fe21fd214dc9450b7505ae0b58b4b001605ac16084f1086e11142218017005630c42928d5d23ba023426886670fd21e6491a855d053624f414b89d90eda19a42fd8ce0927b19bc19c83d7019e0344172893d034a00f249ec3d705ca06941e647e980160b04618866707ae13c401480cf02d613443f482972196002c1608c310a4a199c06784f100520f5c3f4866f086e111431182c50d4d199e00582c102d6199c278802b022a30c406882ab09a233bc3dc893c93b327642d3493d87b22f145628237217d) (ReplayFast.packedGroup 6 0x31e460984d71d151dae68e8bba843b0874006876b25fd2eee6288bbb1b35385e13d84ca977716145dd85850a8e112437b86b10dca32f42fe8aa89bef088c5004d9b82d6316a641c58d153531460b58c5121ae320a68eca451a3a366c2c28df706ae14cc2a4810f1a2205849829195195137de1ab85850a6615240878d1102c237da688c3d91a2137de9828c189b370d5c66b853307b2309426b919502c2473c14b86690d6a366a6d7c66b1e9d366e1ec8967002a0d9c6cbc10f1925357633586249a3b357468e816b18f6135c7274d5d82d63052697c1f3082134760b58c668907160c2414a53863a294a672c3d90a6633942a48161021e34464b38015192533963ad8af719a7135c5a24ae398462b8c658919519a9332e579878312ce005401584770c41324e0d981b701ca02a2630c75b1882135c6804c5f8cd62bc261dc533232930de024828e9843135c8134c1f8dba17f46cb4bd197de32cc5e885890c8d300e129862497a330942268bee969b18745a0c6010bfe2eca595c3d915e619c430e861f08ba478c5d94b1b96362b6a483c585120d2c86338809f21512c6e2c3858b17d92c562c9899895e71b54300896695db04dc6014ae3996214cc6324add95ba2b945968583160d2b7656e906b0b1e2b5a56ecadd0b122bf256dc9b112fe160c4cb4a3d818228f256ac4e50a112226042801917d522064408b4d1256265c2168c4c91032224483888092af2b24448c957176522266218c650afa2f42442c0850046259a440cbed0ae2325a046c08d0a1121ee94283f702e621b60a3839090833574284416b874e2104571847308ce117c23683d902d60d440968abb06f2091c5d9806b10f62244444888509ae461c440416b908211b4233870707b22b8c478845f09e211240b58aed0b4e2b6c8b5917510da2d0c57a84d7164521b64368ad495db2c6c5768aa716552b8e29b8f6102f6170c29187a690db2b8c32e886c95e3259c56491ce95b72b6c2c78577162d2b6e572857915b12b5658a8af3164229945a04ab98bf619ec33248cd8b8e2c5a420c3d9119a2102423c5230bb521061ec8841108e2ae41a8812d06ea157455d8379075614e429d825b234a02e47938bf2957321040b58b2f15723ccc56a89510af62b6256ac5910aee255255cc16b165e178448dcb250b8e2c62436cad515b2299456d48479236479a420c35710da211c42085570b4e0fdc095812507b20f2c042819f157230da423c16b10da04b44238b4b025604941ec8bd715e21b5c36586d506ba155c2d38c1f005a30ec5a4865118422cfa61dcb4b11e644fa610c4970c8a18fc2238271235d2bc60b5886d025a2d2c47983d917ae04ac09288410aae169c5788ab98c0217fc2fe8ab9237e124c03084c895e31b74383878b0db1255e06482aa90830f643698af1108123ce61489570b022c32420c86d0dae1b4c364852f02d6211c09688f307b230845a58c290c421e0c0428840986f18842128283084d30a62c9857912a9308658d8aed232a2caa436c55f0b4e157429d85390da60f6455d884702d6188443691a5183f018403384c890db2d2c364856d10832104754824310d9304658a919312bd210642091b3167d300e1ec8a67079607540d9486d84a6463a420c253108221b2571cb410cba2b8a423c16b07b219ac30e86250da61b5430085ff0aba1e0c092812b025a0214423802c97e702a40dc4beb87960f340438ace97bb25342bd8a9c97af02dc06082151bc12ece1ec8acf005a2e460bb896692ef25dc2c0859517ad25de4bb857d13352c7e05f8dce959f0d741af802c9577021404181b694cf06cc0db80e50429299626b918694030c04155494984a618824a2c447005924ce35886f691e70f643388a010aba23cc58f850e91e719c449948f18dba387a0b5c3d902d6233629b8ddf1ec205ec2e18523147a176a3d3c46d09f710dc276416b919a0f6427d816b089211b422f846708e61e9c4798c1d199223c45f48c8d09fe15dc04585e703ce06e40928553005a18047f447a78f4e2524233846d089225142e385350aee467c5e5494988ce301c2bb8ca88f4f11b42248a650f4e2516553846d18311e9e4a28a6682d713ec0b587a7199232344d5857b0bce07cc1d28baa8f4f0f643d3856d0abe04ac4a4856d0aae1b4c2978abb1832237446f9195231e05848f186209577171c2bd919f130d2526654857b13951e9e4a48a650f4e251460c84d7195e32b47288f39194925164a293048f4f299c3d385e694cf171c8c385e309ae2e7c0f9898692930f643838acf1882340426b9187195d05ae0b591e68f4f2ea40f989a489f72e4427d844908da117c233847312561e9c233892b14ce331c4a48be894cf119c495846d08922a9c61f8bcb1293197437c492b8af2163c5f147a787b2299c4a48abb11e21e9c4954abb89ae13f404581b7141f058437b86af0b6925263358a0f205a463227dcb9112922ecc27d89590ded13ee5d983d91586306426b85e709f6079c0458a6703712526338816b0a1e2aec37389489577237404f80830ce22aea5d9c5791733164c4d24a0f941e1bda5c8d2e11395299653285e0970716445da4b7587b21b743838e1e96d3448488684f71f152cce37782730bfa1902594c56d0abd233666b8cb3119a11242368c25154f135c27c48cd99ae32cc0b583d90e0e))) (q (ReplayFast.packedGroup 6 0x2bbe57785b4837702240dd43698a5e0da25e8cf3919792efe0b081b2977701445014ba18ade49325cfc4d71f492b4e2e38ad29707043c118837887431bb41d091fc968305842d94b1d823a0daa579c4d1063a0b0c0458dab0892142a578c31d1a5d2bb6224861495a715ec2f149ff92362b4c8fd8962930f19b452d49338e0e37244b348f782f60f6468285c3147a211a470cdc508b62b3a466c5f90cc9231e1a4828e916b29bc285489d87b22bb44b348418a4a3a0c5374831846e0d92415c4510c8d15063838967239e009c2a047f58d560a14264471b815e124a2a0c02b0a8237322c1c015004e39aa241c1b3036a0d1e025813682d71c6c241817b1c9e05ac2c1882b068d1c6e2c18e4f0e36120c418817b068f27fc1a34583890605ec1ec83510b06120c1ec835102f61e0c3ae91cf0e3e1b7438387f50e26210451e8c5115fa0852420c5c1207641347f680cf16391c6e38d8e40868f0d1c5794501908e170a1a3c16b0a02233438383d914b605ec51e85db018a034405f8523068e395c2e184190d9247f238dc48302f61c6c44e8ac5090605ec420889d07b20d4462f878306f2043c38f83e90e36102c18e8d771955210642084830e360f641a8817b0f061c7c8e7875d0dba1fd45e2889d87b20d443c189869083120c0bd83d906a2160e4b3801d0b051c6e1ec848302f61bc446683510f061c6a3fac17b07f610647388e57017e3fb42ed90148f3f16445e9476b873e1d7238dce0d06f1147e0b08dda8907291438d83d90f3e1bc43b58351090605ac3fa866b10822bc445a889d11c2147c47b47f582d61c6c3cf86f10ed60d446338cdb0fea488c5d747f5955e335c18e893302c21fd438f471b948a1e7c378876b02d61c6c1a88c7b0b0a231c9118bbe918f2ed44e5471b82d61e7c378876b06a21c6c62d8585118e488c5d548c7976a26aa38dc16b07b21e7c378876b06a23c9c4428b83182a231c26b8b410e3613e25c1c5850a660d441ec8a538a92262e0878957873e0dd23cfc79f074e34023cfc79f1992393c4ab8b248f3f1e7c66e8e4f12ae2cba3cfc79f13161dac1a8922293170e943cfca45090605ac1ec879f0ed6249c5e28923158a320463081610e3e2eec1f4877d1a051e7e727816b07b2262c3cf8b089317393c299895715ee246c8cf495787b21e7e1a8879e90830f641a888851e4e2d043358bbb1dae210430f48ab8a4630c23cfc3ad0f3d21060bb93108e37112427ac2510c41120e241876b06a2488c52284f48b070f641a8867115e205dc79388851682187430f845d234913d60b584f518ce13d42418bd119b9147e0b08c3a89eb05ac27a8bd5174a2e0c4cc44f589ea2eac5f48b83135513d61ec816b09061dac1a88f271996147c3358161110a13d42c1871b11562d048db86468a3f0d4466581610a3e33245d58be9154a294c663451f89ea1c6c5cf8c41187e294c54444f597422f2a241ce4f09062c843388e051082117427a8b2f09062c843388e051082117427a8e4f02d62c242418b210ce23814420845d09ea11247278b250a3e393c57344f58ce2255c1ec8351239e05dc27a898787421d7227aceb12349120e2418c2502d6120c60a8483183a48142418bcb0b062e7c60c89870b8e47ea241c16b0906319c4c58be5089a13d4736498b8a662fbc226854709eb15c42c5899a890713d41ec816b1c9e120c1a88ccb02c2262c72e8e8ba60a313a72ec16b09ea0f64727848306a2332c0b0898b174330ec72e498b82d64814745898b17413a2e7458be89e4f04a412d83789d1711342c18e6d8a8e14c46464483965e2c94584853309062b9a735c1371925397638d8c069c9f0d847204bcf99262bee02781b693172f3c5c1898a95e705ec1ec88cd02d62bcc1ab8afb1fd12d36726861c90832c843388841169939061d388cc9413152450485e29c3f02bc3224d9b8cf6347618e869a95db00540138aec99cb11ac3104b2b8892189257dc53f12ce005457649ff8ce20f644ff84711c0a2caa554c11d06cd24ce6128c3b196523360b58a450ed623344998b07165a419c57d4933955205ac1ec876b02f6233428085c5161224cc58485850bc531461ec8a3d1cae2bf605f85da955305ac57e88cd8ed605ec94288cc9267079c70681b2919b2334554893295f705ec1ec85e70bc2079c2e281b51fe641342e04aa982d61dac280816b1902171468e85e09267233466e48ff8a4613b2466c3d90ed605ec5798a4502d61b743838501119a2aa438988ff15f60fa44998a97174a1df463f4afb87b205ec51e83cd010e47fc1a348ff87b205ec55488ff175e2abc66d831d08160fa4208834703ce02f472b4aa995e619ac76b8af108d6116436b835d06be46fc27685c2919b1dac1ec817b15e6291457d88cd126716144998bc3021e324c0db804f155114060bd85010b8123364668bef175e2abc5298cda919b0f640bd8af302d6233257dc3d902f62bcc0b588cd17aa2a5c5d28a5318fd23363358d3b1a3e170a3b5c76b119a2c8c0b58afb21ae2c2a466c16b0ed631445838a4515ea2cb42998b43119a467a628c76b02d63144584858506ae05ac522876b19ca2c22628c16b15fb2bf486b8b0c977719ac57889ff06ba0d7c726476b948a1dac6648bbb18a2337468ec56f195d31465dd85330a92043c630816106ae34425ddc16b18ca) (q (ReplayFast.packedGroup 6 0x30ec7278cc30ef6191a046c6eb001613cc33483a50dfe2a947448a890cd20e9455285330c8e112404646ff80161bac27986690dfe14cc7448647089232cc0468af68dff002c37584f30cd20e943348c6b164919a61ec86e118762e0c37b86e7183113ce375800b0cd22a5c0058c6b16110e9627983a48cd3393c62d86e1187617e41ec8c1509ae19a414b8a0f239d1bf65a28c6b157d1bae375800a8ddb1dac1b946eba33216d637b85838dce32b22a0c45314a5002e1ab800a87f7004409b8aba83eb2b0411b8b468017002c1d38c8103ea24f47448c40874b0f640bd858312cd07d61ec817b12ce07d42c1400b874a002c0b5820b17220f641fd82d91f0a17146e48b4109050fee1fd8c59191637244708b228017002c68044f38cda05ac1ec817b0a8200744b3400b82d61c1c5628923195e320429884f30cda1f6c5a582370a82002c04c816b124619b438387db18760f6444285b502e606848da85ee801719b4286800b0a4617522dacb4b19022e441ec878312ce00544e88137023a35922a0c3d902f647141e591cf23de173c2e88da289e72b145e283d91a060c742a08cc90a92043c27981610b6a2bcc118823706f22d2a2a0c16b07b205ec1e591cf052e0c2c53885d1202a13443b643a5874a1bfc37586ed07b205ac63d85ab0db615040b085330c8e11442d98aed180d1bae376870707b205ac4c386ff13ba1bac37e882b1815277637686eb0b561b6c0b583d90a82058437e8be5150614cc5f289dd1bb643d24eec533173615242da810f15e608c411b837915cd1bae38383d9130e31fc4ee86eb152e232463b49dd8b561b6c1ec854102c22a5c5d28c4f0a6a16d45798231046e2c241d683728dff1c1c1ec816b130e277410583fb0dfe1bac5d58cc3151a2bbc65d89ff17cd2eae2ce85f295df2a944648bd0951b2bbc5464b9f817e1772577cc5711923ce462943fb87b205ec1e583f907f629c24eec70707b2261c4ee83e90802100c5388bab154a1df46634aed8b8a43d2538c3d9110a05ac0bd896723de007406984e50b9e4052529c451179127fe228864f1cc524f661f8c8a91c33cf44d444f387b20f2c27981b285b314cc16c48c98c9619ec62f475b8b02323a0f4c5fb0cc905ae3ad81e902d61e4664f919313791d6e0f487908b6323842ae40f581ea4c6a0f4c35703d2335c49e875b119216c41b081e907b2174c5778c990dce1bd4687865b19b6294c5f747d58c061f524b8c66d14e124f61d381e919b921ee36489568eb721ec49e875a90f721ec3ad48f793d600b2479c581136516c60f48cd711ee16c44b888f30bf215b41ec812d06f2157c1188aec92e323dc2d8893d83d22ac463348fd88b6157247bc5b110f707a45618c988b6307a41d38b2d03d20e9c1ec875b025a0de447e8b91110a21ea0f4c1e911ee24f44ff41e991ee27fc2c985790b6207a44a0856d046e0dac6d5810f12e127fe2d888f7118b31ac5618a9e8b6316c447b89ff118a30a24ffcb9f118a16ac4ff4a7d87460fdc53e4bb387461aca5cfc1e9119223dc69b8c8c94a719b40058a70941308dc4ab498b8b8a178a4abc36b06ca043c35a8aed0ab923de47b83a712ae4a140b0898a86d308dc1b486b892af0e9c47b895702c20e9c4c5d305195d25c6224855e92af0f6470683ca91ef1d6c1d38cc9119314dc47b48c583d222761ec812d12ad21ee12782410ed6463c2ae855908ae169a3b5c241049e00b224bc6ef04e6180c24b864483d307a42d8c7b90eea2e441d1887a89ab126432241e98eb60e9c0f4876b0b0a135464d889d0a6631843238e8908922bdc046919916910236336808d0a12171426885b0913b2a946598b2489ab1dac2c283d90df2193444e84d50a66294a26ac9ab197a07cc37784d4913b2eac4b8898b1ba50c3e189830f0c851dae54b876b161208dc58a918c8ed7316c0fa81611d15135620683e918a107d61ec8e5c83d31d6c1ec817b0f0607a42c281f5157e1dac6358b4483eb1d6c0f4858507b205ec8e782970eda13442e190150a5e171450441e987b205ec8e7829707960fa43c18ba511922a5c4628c7b0ed62c2411b918514c21db4206840b0c9a07d40f4831909aa23323adc75b0f230e9c0b58cee8eb70e9c66e879119961d6c1d3889d15c705ec9424791874e332c3ad8791113b2d2c6648de513a11e463c886d711ed1e463ad817b11391d6e1a886e119960e9c1ec8e41173e34bc3c8878302c21d6c66c8c3b15c51d6e1a883d90f0605841d38d2f1962335447e888517ca1d6c5f684d109ae0ea4120824f18460dd45d981a508aa142a5cfc3a71c823354556835119960f645d68e6919622e7c3b582310f0636ac0b084490eb613445798cd90cda1422735c66d0a2139a61a88e4f87b205ec72e4e419b923902697c3511a5d39066658351074e0f647278e409cbb1e0c3b54e41999239044ab4e4f874e05ec38f8e0d87d23832720c10f1ba62742706c9d123f22f126e4c35117221ee41ce877510f534be1ec817b0f06476a665c3a7190132ce11b8fb51ffa4632630c585231a191c30786f89707114c75d8b830a99317e701869b056a2332628c39f14f92e7e66a8cb1155a2e7c6114c3fa49a306a61dc66d1499309633b8712983b19647314a7d86ae29f47a64be58cb239a2577ccb31932309429a84d715dd2e461ec80271721) (ReplayFast.packedGroup 6 0x14c09b4c3f8d4614ac3494c29805a05dc5f542a79d1e0a9a4bbc25b12ed301e1f181b9036a048c6034c25869e366215ec299057920e684b8f8d0572434a399c8391df63b047714121a4a20482058c74301621cca611c48b195d30662368510982b117c29c855c980f02140164be7810a021c8e74be59f2e428415c90e297a3430c71c9088946f28dc1544bab9d1a1aa22c7c0890b1d2e960f183ca973f0f8c0bb8123036d045608a8b91a45229ba5c1c0890cd633e40bc8cbf03690b660bc82d886030c041564b798bb617025b2c11509d92d6e18082a88e833a3435240b1a49e02c415b87408447088c1574b5986a20dd25a2c1db243d2d0e14c92e28f672d143d947458e8a06d40dc8085168603f47098053005e163e21b802c8b13163c5ad858916c9163e2c2858e968b2d147dd8ee9029e3ea25abc33d05d12d165a28ef302aa400a5a2c14902963c021dbc517076d0c2e18582b095172a2c5354b438056009c382921f24b6033c5a0cb59005d136e1cb84db07250bde05d8b9e81eb0bdc07a497787c625da07ac3b501e92cee189869295072a0c5624b1b89ce1422204d081228610248814af39e3243e425590fa95db14fc0bc8aed15df23fc2e14aed8b7a16fc2768179237d2b6e0ba85be9327174c4c94977a34a0d544bb4ac98dde297c36c4abf8a9a32024bbc12306e924ae49589768b1f163c5ab4aaf872e2a9608386d8951b02f405d840495172b3414c8b429507340414c8b9694f7048c016435586a60d540164a5f86b2297a538caaf154a171c54f4a5f86b600b2529d219005d28f62e38c4e8f3f2c6c56d879f18c9283e1c98a0f072d28860179265260606ca507c1df080927fe56482b093bb463c01681250ab1264e83f8cdc92af2e5c9718b4a9283028c28649338dae0e4a497cbc5177248345cd48e19356171c4d2488580a611dc09b834f0f3921ee0f0839081ff03fc08086d88cd30d6c1c943f9a43e06c21e2c21503610ee604b81b485b314fc2df42a78dca329200ec3f90771002e005856d003a47cc0b5401d801615b40b583d906ae221415382d90cda17cc2f582090406138c0d08967003a46d216cc00b0ada05ac16c85710cd223841e24669801615b416c816b0ae20f14334892f10f62316656857d181521ee462865714c10f160b5800b0ada0b642b883c5181a32bc2bf89d085b3002c28f82d88dfb149c26642d980160b6492a8ac485b3002c1e282d88be347a443d42a786ae0a9a28fc51f0ae616344d2458b8b02265228fc9990b02313a16cc56d06ae0a9c6648c8105b20d5c2b6816b07b224f4499831d081610441f481e70796147c2f842a787b205ec8e789670dfa0a9c53843c5a4aa002a1d2c3c5074a162c2ba8be0927b31f44e68575195524ce5d3857512dd138e28685d509c646ea497d21b1505238660388c78afa32a2462cae70afa2c6237fc5890dfd22d601083fa912322442b9858d128122465458581127d21ee624858113251bfe2ca89888dfb05ac1ec8a3d040617c22b8cd570dfd0f1662689970afe2f4a1d2c97f0ae2268a1c0ca95153a15d44a6400b874a0d5c00588c50701002e005887b07021bf4448913f0c9a196c36f816b187616c41e28ae704063e442ee852b0a4e1aa4266827f0c862cfa448c16b0b2e2b9c32d913e90f70e0437c83810cae16d23fcc64d0cae2cea37fc4612426157c29c85f30bd606a48dd850a8dd705ec2e143c58be605aa1c0c3c51a02002c1e286fd07022d2c55a86eb14be157a375c6fd078a2d2c55a8f988b6305ac1ec853702f6259c01585b0878b357c1c0c6fd001605ac2cc835716962ad41c0887b125d0e0600586df02d60e0461d8357078a34441ec859902f634040b981610dd606e437f804f0aba14bc664919518811bae0b5800b0b32079c1f4840d178916c67b08d530b850e0600586df07b21c1c61283c5001605ac2cc85970702224c2d8438187b205ac1e28abb0702002c2cb83cb079205ec3ba86eb125e1b242ae845b1122088c15387f903723a6404c88c68ff308248e388c68dd7005400b846f013e0aac06888b4878b002c2a8816b0b321bf41e2438186ae0e021e2cb4b156a255a1c0cb9107b22214005816b0b32165c36f87070e2619dc3758dc5080610045388381239e248c1e2855d08b636f428387f903721a2424f85e90a5a25b21e2c555033e06942f792690a150e062008dc502d616642cb86df07b21c1c1e282ab23de24cc01589eb00f20e046d088e10aaa141c0db48e18d1234046818c0d19f619ec72346eb8e0e05ac00586df07b21c4c33b8b910b32165c36485390a6e154449e8173028e100447081b91d3217bc04f80990bba48748df83490a5629ec375898784d60e5a375cd0106fa0a3c11886ea91c31bf40b5800b0b2e166436486d30a6e24f40b98b91028e153c1f481e70342142c4c38d0102d6002c2cb85990dfa1b241cb89dd081a23824eec2730dd5261e20091af23ba34041be8649158a2d2c11b86ea927b05ac1ec878312ce473c8f78015054e1dd41a4923c91c32b4411b8a78913b10d424f45b18dae0f6455d85b0837714940dd482b852636c4146477b8c9e33da37fc1b901522e7c2f746fd8cd2002a375cd0311aa380a334c351113913ce2998b78874b05ac10583d907ee2882046c3a91971002e1ab86eb0016023463d86fd0dc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cbc64384228433015410c825c9c37015412e4e0d8b32357a6f2c3d506f1376e12885fd1b930dcc6e3c7110c3d2a3e0968d90888b1b4c2df85c3088a23fa4a1ca8f1286161449f4dbd952a2ab42c3894c951f164c2c68a8e870322441c04c258dc230926d0c0e90421359e8c78556847b0a5c11e4d5387fe10a2697c3db1a5d351e1ed82511a5d35161d183dd084534ee1ce92029a5f0e740fc4d1580aa163a688c1ad041d33de0e8818299db06840e8818300361cba66bc0591b8d335620a8712999711846e74cbb81be01ba1b1c3630d7132260878d3098af408475e8f2082df147410d816e922b11842ae41f782ce4c12036c0dd03ee24540364c3f88ce3b5a61dc6510de92e0e36a86c7072d2dde2b68ac296b3029c1744ad58dde319436a839a93b319ac4c9c4671ca525261ee8ff481f31c3407c43b78b8a0eda046c3db011924be3399090920f19c468a40e183c60382340c6730d0123661ea8b588f1303ec82c414181ae0502269c08109a505be31b878902dd0cee4ec841086570cec19580d29127014c8f28132910309347a7487d808a01e23d9c3e11acd09c613886408f3f18741de8e4c8f2b0f84389447780a611da2d6c2a3079916a61a6811706cd1626299854982321522287c3071b750fe62fe8e1a854f0d6c1ac86ef1d5217f424b8e4d1292297a064cfdf1e3e052c80f40b9819a033c34740638dba19ac03183e304a2315a031c66b0006018c1f280a3049a4742031c0030172031c2368062818f01ac44a40b98cd61ff43518fe711b21422031c66b0006018c70786ab068a16942f585f3040646d2031c00308e219ac1de8c3b193602e423689570c4a187436986d50d8e15740928115005a018c06380c9080a2b7208ac0830112143a05cc003193611c42d481150036018403180b9018e04dc10a887d112601ac48387b2822b000c61d8c9b08e219ac1de82a70c4a187436986d50d8e17fc08a83c5005a0b6456a85db03c2480456e43c5810a02242e141158cd6000c1538c3b1936045428443859ef23cb208ac66b0c3a322408a80d1125d0a9e0018c9b08e219ac1de845d078a0e1436985fd0c320a9c16c81790b86351427285db019a075c3498b82854f127c2d48881054e264a1c2cc3b070a000c33583bd08e2326c22e83c50a7e05e42e184e505b22d94335861f0bb6480406681450d2630fa1c2c66b0c3e08c461d8589000611745b28c3b0cd60ef415783f9000611c464d845d078a16a436e85d3093e1e7c08380fb020a1e540a28a670e161b641c2838d071e414c89790cf225a4454883911f215e0ed42d6862d16ed1e7e001845d187619ac1de82af07f2187c2388c9b078a008422486dd14be1e7c36486cf15ba32ec1418277155d32ee92c803d019e1a4c3524adda5720e523cfc10d021e0a9c55f43f98cd6187c1188c3b07f2162656e879f0e3a16221fccc3b000611740b083f916ca0a9a61fc6a9050630fa1e2c02d1892021404180b701820f123cacd450f2a06da659c27b072d1a1e19886870d511e563ca8a6e88e319ac2388c02993719ac90a4c3b80061b7461d488987b2021404380c1018600f444440038cd61b7400183e51917093462bcd470c3d2dd62fe8b658dde09cc2ec4a2181c602a24abc5ff08be1872219c3df041632e2065c0d70865000e33586ab0cd6032c7a782771fce000c22f85fd0dde1762065cb750602032c3a2c601048609ac1ac822e81970d143358b7506860cc44978dcf0006032c239845f06021b744ab81250aaa154c8df8b650e8a06ac0d385ed0b8628847ca802c944328844938a9191061f5a510ca9110c621145108be584621c72548d09b1225288640f88a911de246426b8be48e8b1c4c3a29265005d255e3358b7506860cc449780cb000611cc22f849f12ae28842b68c5715da2a4418082a7181a33ec6208d01199232bc54184d70916436a62bd1bf191528862ac86c90da61b5c2f9861f040609dc14184050725255e33586dd0e261c145488a20925f189430e82770506315a065cb7506020cc41a283430006117c23980cb093a322c5eb892f024a155403c8bf1112a297c4ab802c819711cc22f80c50196297c4ab80cb08be11cc06285a713b9322e3498cbe987f0e4413b861f141f1b543638394925f11cc1a28343125d255e300824304d608ba441c5810b2a220a497c0a9192606e40e882148c7726242ca8bcc800719ac355866b0006187436386d50c4a2dd41a1833104ee0a0c50740038cd6000c35543f99506255a14ec63b0db108ee1ef820b0371000e14e800316ea0d0c497856d07f21c2c11d429d801e007c23b423b86620d141a1866b0dba17cc1018405187e187c36a86c70476004414e4c3f8406479413b828310d924be001834302da0c5c2cf81e7082224ba2cfc5a50be50fe68f2866b0dba1c4c3668c491a762882153c2a70ded000e33586ab02da2dd41a28dcf0602000a0b6c66b1e9e17f41398c6504a605b2001c66b07f2094c30c828504ee0a0c23b8d3b086a167c44080028a2b078c2024003a25e44548678f891e3e447c8578515096218b406b82f500050fe6198834323ca19ac68f86dd0c3e1b3436a86c70476014c35186931d0230fc2de83f898cb1bbc3224c618a6e14ec90f4c5f8da20e4a62bc6d50d8e283a629c0bd19d931460e8921e87f3033c74a83f89893) (ReplayFast.packedGroup 6 0x440428e350b86051c36486d30dae2de410585e9111210147ca83fb0e2214341cd839515ba09cc140861f0926284423e8bf109962fd44474f95818603045bc820b004a00444448405010a02242e186d70d9200840a3839f07293e4e6ef801901060094010801100463de60998c07026d3dd600c8083004a00440118c069ee30f647824f6d867209727b4c0890106118c2854b79818a0304044808516f138ae15c82b71f852f9e1e98be693f319d48d14665867227e46ec43ad875a38aa2fdc5fb0cf60a643324dd98106021c6ec4f6387b2378239dc4b10e753d363388e0491d7215414c88ea9e0b0d5c5f34edd87ca378276dc087010a0d5c1e74ed99db63c1476c82b51db93c1615b82b91e093d0614086449c0f020c0438e069e1b1b2c7864f3386720b7a796c3a7124d3c4e04380851e251e161ee87849e270f4c1e64d33810e02141ea8d329e07207448b829910c13b6e76d8f0305763c4a788c3b510c539fe336850c8ec31d844824cf98ce233e24fcc71113f1372636386cb1b91397e19c8b358cde1aaa598c46d1e22241a58bc0290a7a1d662e187590b790b2e33984730595287e0748db093131b6c36f85a492ab1c3435547f98ff22cc43288b34925b037c72c47bd96aa190231dc6b506c9086e10d87bd0a8a18ec08e892d0dba2674308ce5f0c2124b636d89a28c771b6c3708b170dc20bf62c6895484371b7c3708af904361b6c36f82fd0b26313217ec6df1311086e36f8c4304361b6c36f863b1899086e36f898904361ef436e86bf0d761c3c36d86df0e1a05340ab8159189a311475e889105fa311c73b8db31be234ac10481d305120a0414382e118ca190424c830d1cfd0bf636f86db189a1ef417e421b8dbe1b844968f2d0b1a287c08b8af883e3086c17781f09e5b1b6c3708b170db61b7c626811f14613ca636e86df07e1348636e86db0dbe293a4dcc651137131ce4b08237137531b62c2858d135d31a6514811d13e52c56087870f0dbe1b8455d8df2949f31bc63e864b18e9266e36e86df1336194432b8c6893371b7436f8c6d0c9a31ca457ca4f0c9629623dec6db0dbe1b843de8b171e523132198c33104de0a4a3dec8af0b1a1b743de899d0cae26823dec8af0b1a16142b686db0dbe266c3dd87bd1a4122be2b686dd0dbe311445888af0cae312c6908b15188534863868d208a1f143c3514d218d5634842f94f29823a268a4d9c58d133924b636f86e112aa24b408f898891c323844d94f278dde0e6a783c1d117113c061d486b29df30ebc3c24ee99d360e6a2dbc6df2345110e22185b714dd3b9e36f8ec387260e5c0ef8aaf028d3b062e1888b0b793af611b8e609d6b0a941e746bd802a1af2758c04b01593aa62fe86710c3a117450e8b649d1f0934745c6730c3d3a2623685568a1f14ac2874ba583ba2e92738c47d0b2e11e2651c03119ad016602c805b00be3bb260ec7110369288636f89338e0a1c4a021c0431441220602985568ea719cc44041ff8a56056a0c7c75303fe063a485c6710c4920b607e81010b7d1d5e1cf81f88ea706540c747519946270c2ba8c7485f70bec133472b8d9224ca1f9c0d700dd0fbe18682b087670e8c175c27305190aa62278610831f3dc40c78f6883ff064c82141fb905a203c11b88b882b70c4c34741219d86056c0a7901e803b079c00e85550be5038e013813081b303fc098409187be06d201ccdcd0551007649c80d901c6007401c85430bbe101c09081ff12163bc474d9325250a009c77c81bd03f61d443ab872b076602441598f1d06fe0e0c79483ef07e60bac17d82a91e0d07fe2ef840701b224e401c801d02aa1d4c0ff493987463f720fec75303f91cd623c802902610cae1d591ac803f1664380401d83ce17cc2cb8599003e303436f80d901c6079c2f985970b32155400f87350e2217bc0ca8191031a022c7d881dd065619cc33a801c8657036407181e70be6155436f8599003e1cd42248939065611b433689bb139a30744e44939832206547d88e9b12711cd60ca873503ce17bc0c8818d011639c48e68fb103ba3a6c91985b90a1a0cac49cceb51dcd0cae4c2808f1299007e0f385f30aaa15b40ca819101b2038c19583a3003d007600e8719830603de00980f686572b0c4d2401f8e323a6c7d6401d83ba02143398675065611e400f802900390cae0ee8085001e004c00ec1850b9e0cac077801d084d1d660ee81828e33079c3994717818a377c2ee40e383ce1b7c74480bb01d6038c0a383a306b6009c21584290e160f6c1ee838d07122abc14686191c35038e1d180e2827f0bd438b412181e6048207bc02908f1038e0f38e890be601242cb80e30aaa153c2f780eb0bbe1c643ac84071ebe3a2c07b813e824306fc0a48195007204840fe47599d12038c0f385f30aaa08ec49c901c8e33079c21583d307ba1c2c388823b017602f420385df2466060c2dc8027005203c4084850d055211e460f8e8d0eb21c6449cc9391fb904fe0df813e9273052449c47199f4e065480c901b2026409433087189273065449c47599ebe06fc745813f8eb204fa745c1491ea13a260f38e81809201e426185f294cf299c0e981b29cdb01148ec4e69808a04da72ec521087a124a727c4450b8616fc3108723886e23fa38bc7170e45391e74c828a9c831c443554e398b9e17aa643c3d3003a)) (q (ReplayFast.packedGroup 6 0x3140618083010a19847ab836b046236bc34942339e5a000c119431b8112020c04285cb1f5d00260018f2d06360024119c3610022008409b8083010a06c46f989e480133cb4004865d0ca20c6c1fd82331bbe0d840108011026210444f2841f022e1f343da87cb143a19943df87b71c52079220fc7e50ffe1fec50e86650fce1fcc26b91870fd910463f787c1081f045c4f243fb86363cb4004865700061f1c4f28083010a043c08b81b10fed0c6e79686f1063622c43dd43ed8f8e163445c431b9e5a002432e865706c20084008823302620c6c3e3858111a10c6e2b68d2711061ed218cc46d022908ce79680090ca2000c0418085183a06c46f0810f07b20d9c1a6836b10b640b438b40099e5a1f3c3318003000a020c042810f03621eb2002c9e51e59000e00180051e5a1f3c8c988d6800b0024001800503560fec79680890106195c32e865104661f1c446831911721184285431999063cb2119cf690f6a223c44385fd05361124236853310fd06ae79688430cae19743288837104e287441d4005800600241fd81e71e5a022404180210022103c0028843105e20a432b865d0ca220dc413883b0bfa20fc74784d7100e06ac10581310fba19940478df31ea506ae411831d11310016207800307f6079c79680c1016e107c1078005021e2aec1ec83e50356195c32e823309b21ec44388865023a19944354233821e1ea424d880d023a199440741ab8112020c04387a110ee1f3c47688a710c22074208811b02221c7418c831b081a0ad415d823307da134c7be40058006107c06080b7041e00141b3834d1ee21c5a002cf2d0006107c1fd81e7000a06ac2a58867114e194445185fd1d1e1364544454b9e5a135c43a89170ca2243420885fd063a3a3c40d41ab9e5a21bc476865111ce17f474784d9102500162a5841f1e5a000c0448087010a06ac48b80050ca209cc48641ab9e5a000c0d589e50cc7160446b41ab9e5a000c06080b7041e079c0618089010e1944331841110e617f4747834910163f5486381ab05323c1442546638d2e20f22a5c003083e0fec0f387b10f9e1f043db87cd09ae0d9c20886b50d2e198a20fc40f0416152c20f80110042002409880031e5a37cc33287ad0cba1ed408b87e48f5b1f3c08b88008ccb165c693441f80220084004840f041604c41fd8089010e02141d18fad1f9e3f6c332841b083e0f347eb83b510aa213c26b885e8ccb020c7a880891fb6021c7e78fd31c0e0adc40d881309ae2a222a5c01100420024207820b0262000c2a587cf1002045c49c454b881e082c1fd81e71e5a195c3e387f711ca045c1b3920b06962f9c42c440f8006205c06080b7042a103c04184898ce62522207cf2d018202dc10882150012079c20784890f86464c46744898fae0f7c00880850b26365c4f2440f90661eb42c985e6800700241fd81e7018202dc70780030a96083c33283171182122420783d911321044456886691331044411440f8012152c3328e0f018202dc10780031182122418b83fb03ce004404380851926043c20783cd113222b44598806915b0224043841110de21c4405884b10ea08dc6f6440f818202dc2a5820f001202143328011000623042448e0f1926043c18b8f0507d2079c207840d1045103e456840f1015122604180870911230600880231ed9199606080b70a96083c00180090022008c332825d07ca3762332c0c1016e152c10780030012020c04382df0cca043c0d58f051166201c67a880891672124456c367069a0dac11b8858913320a467a884e8ccb383c043808305be030405b854b041e00440428e411925191e2cb85588a970d0c0018011004600246fd825d17e9000e64d866b018202dc1078e0f00120fec0f38f2d0de2031400186ab14220c5c7f3844908ce10443d8886f10d614ce2c686468013031406180c1016e00943708d330012083c1f188c10a6619ac2028b410e2514ce1fd80c1016e002410783e3157604b44608e0f021e22b479688f50a6622cc44c88bf0cca37a4407453387f6002406080b7041e0f8c55d810f1182383c79688cb0f821edc299854a919716345e148c187f6002406080b7041e0f8c55d810f025a3cb446588f50cae1f3c47692e9118123d63e388e525d222e2465c3fb018202dc004820f07c62aec096810f1e5a232c3d8886f25d221aa465c009018202dc10783e31576043c096825703ce3cb446588c109b2203a465c8cb09b22482465c7a91c2a4b9a456cd331e5a21443d792e910a91c5e79688590cae2182004cd2f1a8e08c41ed8d3b018202dc38b8211025a002447a866d1212232c48e8ebb115923d61ed8d3b018202dc38b8211025a351c08783fb1e5a23d432b87cf11da23ec6e988c0801334bc722800891eb1f1c47288f51ba622e238bc3db1a7634bc1ce80210022082c0998f971a8e1c5a7cbc0c10042106c13b886c8e2f02dc38b882b04e62424796865b0c9a223a38bc0c10e2e3e4240bcf2d1242195c484449b9e5a207432b88168013030c04480831a3600bc20d80b104f60c7c355800887f7030405b80210022377c1fd820f0266126c7cac3db1a752fd606280c30d520ecc349449b818202dc1fd820f074602dc1fd8085011217040108ddf1be6126c00881331e5a1f5c7ef88b18b02163445843fb9bbe3cb406280c30182022404180250042) (q (ReplayFast.packedGroup 6 0x37023e5c06109862772281c503145d1f1e3e390c90572423a3e3c2bb056e42323e1c6750a211f064698bfd11aa30223dfc3511bc91e9601a87a4887f10fc2ae463985623a7c155429d8c720a723ddce9f0eea0f423dbcdcd05611ed629484928f630f8490147ad81da097a082c10515491e96929806e8f43018407580d284cf494c13347178f3a3672221c52308851ae68a884ab1e7d1ad61b9920300a204ca332c9bd149231c42c48cb68cc716342c98c5c831f063c70c4637a0de3bec0a98ffe8c17182c15c82b51eb9182e7ac82b7200d172e4a18dbc8a97095c4cc45338a66152c4eb811d13a5152e08b811914c514ce49f8929023e24ea27acfef09ee3d52269c90f19c1107e76a8eab0c6e38ba208c8c105cd0fee1fd862b0c5a3aba1fdce330c523882027c04f1e510fe60bf871e863724c4511811d13d9095e8a68a1513e908ce0f59076821304240c141fb9a360f7c09a41ab81d6012403c401d86860a52002c12d0009006630586b8801309cc149400587c62aea001cf2d01060214001800503f6134c0048019003a20bc421883f1f2619440d8883b0fba17f46eb8e8f0532201a00ec00909a607ec0018f2d010600840088085003a3e4c1fd88ed0cba194444388e71e9e199c60e846702650076269825700320ec400481fb00063cb4041808503623e5420f8651003a09441fc87110ce20de436b83c50fde204c437889b011e199200cc0090006006469988551f263dd47ca87df0b96212a00cc00903f6001400180c50186020c042882f104220fc6ef8f931d6e37cc3ee831b1bae19843478f56801300140018021002216ac00c81ab104200247b181308357006426981fb00063cb4041802100220214699886110be1974328884d10b6094450e8f4f0cce213c60e846709ae1f7c0998232803316ac00c84110013000c0418085036207ec00281ab0011104600180190762134c0fd8f2d04ae107c328801d07f21c440cdc2510ead0076041808503621fec4868dff103100660fd80050006006404180250022008c00e819b1086301c400419b803a134c00280031e5a0064041802500420044011865d0ca2066c7bc43fb84a2134a0cdc083010a066c3ee883b104e30744c9419b825a1f943fd8251032f119c333401d821e0ec426981fb1e5a0084008818d02ce04c4099825706320fec328920b033600743db808f0f51007618c85ab032e07b400e8d470821007612b8819102a202c2fe801d09e90fee40e8f0307f6229a18cc6710631134e0fd8816832f07ac0cb441f810602140d888011e06375a0fdc1fb0022000c0418023003200946038003010602140fd81b11f2630740028021002220bc76e8de1026e201c1ec8821107e0a6420f8837063220a426b919b1f8e19e4599883a883f20fc79680890cb637a44138971105107ee0fd8005109107ee00181fb1f26107c29984d30b96152c331839f2405198e1f087a905321f322a5c003010602140f5854b073e063a2a5c0031f26152a2e5c0031a663e4c6ef88510f5e04640f5854b873e3eda269c4d303f514ce00181fb1f26375c269cddf0fd63cb486b87ec883f3e543f08dd71a66212c2a584d3053221d2208c87510de219c24d884a83f7000c70781fb0822107c2a58d3309a6023443a886f10ce21c46f4884a89a70234405441f8006383c0fd84111a660224042854b0b96107c544881b10261ea42698808883f107c3318532883f021c042889b109e1edc20f816703d64102331c083010a023c33286630f9a217c0f581671ec9199604180870f8223ac0f58f6e8cc7023c04480831bd2135c3d781eb1ee5172e3f787df0fee1f9c3ff8de90fb1152e04180870cde3752299c089010a239442c87c71202134e0b381eb09ae411224dc29907f51046707800500060084008841083f7383c0028003004200440fd8411826200220fdc66b1c1e000c12b81fb100a34cc0018089010a1044544881b0f52202426b81671b9641140f58d1b1015104669980030112020c208841f011e126c3d7885f09ae3dcc6a681eb1a36212a24dc003010602140b382990e2a3d943e681eb1a3621d220fc84f05322292208cd33010e02141fd884f0f6e059c6df904103d6346c43343fb8112020c0438085011e3df47b384d702ce217a0fdcd330106021c3e087ef1136204c04788eb1ede35040f58d1b10dd002641787dd105220fc26b8232800b00241b080031e5a0224010801103f6377c002818d026208cc20883fb0cda0c644b887c70cb61ed2208c005022e3cb400481fb002200841b0818d0262000c11989e51bbe000c7968e0f07f6164c20888e311f2135c44f44118ada17ca1fdc7c10f6e135c3e642338112020c04285cb063641140ca8f6a800b000c7968083010a001411981b11bc2043c1ec83fb19ea1eba1fdcf2d000600141198de107b2020c04281b1021e15b42c985f319ea215a119c7a50b021fb2002c00900063cb40418085046600140d8918d213608c46d787fa846700240018083010a08cc00281b087db165c2f94005821e0012119cf2d0106021c3fb8c6b231a1f641188f3283f70d840088021026e0fec0018083010a06c46f98f2d04660fb41b3834d250221441b58edb03f50fee1198f2d000600241b08011004204dc0418085036237cc20883fb0f4a16343f544119c4a22fa1fdc31b1bae) (ReplayFast.packedGroup 6 0x1bb24a0c98d128107ee38881fa977f31440dc4b7788b6155a5abc837035204c409a8101242529ee030812914f5248e01382a518a104160828146885f12ac85b4061874e01820b7c42f02dd23761d18292912b19b404947e187be4b62035c12d0fc21b5c2ac40678ce616da030c92311ba2ddc035806700c2133444a4b4d88923b425a0c12d0abd2cee1f282e0965f0f94051867505d12c9e09683e31637157436b8374962f0f543184afb80a62bea3b2c5370ec92c4e7a18f3b22c12c0e37f914495db19c478549f788c60a6a085c10b1925006e014801b129227dc3ab4adb89de38c248dc0852175020648d8b2e80f701ec0408f6a95770304699840495630f5c1e44aaf8b2e157a216d18f0ab90566216815895531c1436c8aa58a7e14f40164a699c5a40d2531c5c50bc128d62f981d70bd507fe0ff802e94571b9461d4a2798c63364655856f18f91fb663e87ed168d288e2d3822c942b3d0c34b8f1893e301bc1f980331ea927b63b392430725162e2b9858a93d714fc086481181060b7c40843c3810e3f42084c1db078604224f2c5c717c524d64038935023e257a4ebce2b1ea9274e8bb869721fd266e67d8d030c9633ba4cccab71582192c559445588aa2c6a4c6c92b17da15ec4bf495d8d561434073875e92930e7c6c84945875210ca4a1c6d70a7214ec3b587e0928324ac4d18be10b22325a3afc50d0ebe142249fc0bf019e083a49dc3e514b919264248648926314ec09848eb8a7623aa494ce890da6241a490c26b052124762c38588922f1c446c0490f867211fa486c08305bd242618984048a97172416f425784ae152c515811716112406010813091f71dec89748f9847e092c016411991f231a408c8117160d23e64cb8937023e258247bc80b139923d61a68aa88dab1b541ad8b4c91db1c44222862291d7028409848e785620b7a45bc8b705bd23961268d5c91c7058468948d58d961b0c36886d70f6d234e2738b1691a30f7477c48b1804e22c2005c609001515c62cb8570919f19d48b347eb8cea1faa058d26d0161232e4cd8d2087e700c41f94889804a2222305c66f0c1520de0d488369183076492048bf8d8a1b3434486450a521c148ee815b005d22168f2888491730f6461448b386b62aba458c01315d922b60098a3491130044444460b87ba2d5a1d2c60b0749229e1ac89ea887f10d421f48a58eaa143237dc0e50df5228e098813500a6354244fc4130e251ae63648efe896b19ac34284992539129e25a86b9095e129c79544b59f02451c25a8f34913704ac09287d4913319c42318508911f166c6af488d8cde16da443c87f02d5220e338846d12ae3b5c36986010aba3714918487f8cea293231fc3df0682081c21542e3899e0b8c26643f583ae0fd2188c5fd1d4a18fc188887490f309d4117485b90b62c0a43bc1670b65216e42d8b1290eb14ac3474873821e2efa438c5fd120d21be1398b7e90d719d48aa48698dba3b1a2a4c5310a91219e33791cc8553193c2fb82a882db05b47f3486582323432430c1191cf1216e8c9895c90b319cc1ee833510d10cf61ee833c909743547c782b721e51bfe67d8d030cf63402305c60b0afa1bfa305c60b0b0216345e6460b92e615cc4ba450f8a1e1aaa10fc84b0c163d6a10ac0ed042904fe10f813e8e8f18ec309400f801e216443083df07461a861a0842a873b014414840c7825615544a2400f8626078c42d886107be06e40f1852b0bb6384c1ef83130a561d1c007842b0d421a3a007c00f01fa031c1ce83ed026d218618981e310b614ac202817b0bb9217e2958b3a90b706d40488ede90b3078c189852b0642368c0428091007901c60a780708d431a8438948578daa0d6c1ac8e4d1dad2156407860723e20054098485181da3442427c463121521360c1818903ba16f2425c08b0c16401415d9010909302bc8e44847802a009c099477f817a1dfa421c36f1b510c6e18d88430232047c4ad48439322045c580483f81ca02aa41ec1b5009606ca05ac0b516760f2241dc34f184a23da0c2c0fd030920de07288338096029a3e0c0af093d1dee3e08d3d0ef6196c32a8cde8ef734f43bd8cea905f174456d477b8c1234f43bd482996fa188212ac12904a9209e29c8b648f3f1e7c1de8b7d1c9a300a1f0c66f247d0de61f0835506f1208e31086250daa1c441bc446f88de1572410c5fd19c920761ed8d2f00a234ea40dc1eb08190cde19b828e90330f940d941f98c3e1c440fc4817a212434c1da9056902b0f8412487568f7f0f6c1a78d2f073a3ab4211425584aa1efa409c6d91e4e041c0a3480f8052005c0984807900e046408e89f0900f289c08b8b04885b10b4403858d0b26310a032c08900ca0c44943480d98da29a23e3c7c71f063ddc15a8f7e9017296408b8b4690131c442114807885a325c2168587189920168bc8697220120062e38cac8fff0f4c21247fb83a236823fbc55d0b4505663fb89b1132e15bc4d140c981921fec7d181591dd51fee0a9814d1dc51fde3fb8ab113191fde2c28b268fe71b2436b83948fdf0f7c685433d867a108a31bc07b05da0adc91b41ff83fe3b2a090c1210c6d1fb608f854c8fd71c143cac6e10f291f9e38391a708091f96230855e8fc30f8c43c47df87b234143758ba5108d1f760f185da8fb319d44a047d78daa1b1c1c947cd8626)))) (q (q (ReplayFast.packedGroup 6 0x1e4416a83d307ee2eca16ac7910d0e000c23e8dd907fa0ffc1d1834307c210cc82d8c2f1972083441f80d30d52217c29285eb05aa17042b684cd1f2a282c6ce85551c262b0c32a84f7178d2b0e27b8c2694171a1c56144cd8bd615b45618d9d17f2193432d8a0b16be13342d48ae0958719943268ac2985f0d0c7204903802602a223ec7910d0e1bc44818dd907fa0d0c23e8f95011a1374355866d0d2614ac29291cb0b8204b40ac8c35193e33a465b8ccf14ca30ba61ac64d194a31dc9268c3488fb1e441f083431bb20ff4481868715be11f4355866d0d2614ac292833f1b2626f46848cce9b2719342668b39958616042c98c9095872b0c65244cd92ca251c4d389831bd226fa23ec6f10f221a1c4818dd907460f841a183fd0b461aac720866d19721a4c74685290a5614948e58b391b26131426680a9060611f421c8e690b7a2efa59cce13167137663c883a306863762481c9030f21384e326865b12f637fe8c98bda97f32fe432a8ce29bf722ec2918dcc9be71e241c840d990aa036241ec83d015202426f6c20108491c6669887191175376672084229b3b000c1f68d9d1f21373629b8ec09b832ea41cb4afd81762bf26cec20d08360c843544d9784ea326269bc6df0e0a14dc36c4c998dbe301c564429d853a1aa261bc2a505c12ebe38886a48e6f100420180d2853b1cdc4aa829c97530d3c1bf814701f60dd2301c6d30c062c3c2ac4b998cda257233ec00301a619f43544b0f825e373256cc5db03ba170a440c8810ab12546001866d10cb17ac28785f290a3015461b46878f221bc45d7868710a22c3c56c88650afa2542587c2730dde2c3a428c3610d0e1e445d78b990de221942b68ba9074a1b7c41385590aae203c0298b6508f21b343368850975315b41398003074a209c2ac8557113637624a9c59517c521963438ac319310bf617e89530b022be217ec57305f91a1e6cb8791175e2e645d486ef04e634dc3438dc112c62c64584886513e91a1e3c88273175e2e645d48d9700061a1c69b896d07da2c6486b8b089813045c0f58c0890a3416c2f98a3510a1365e3c882731a6e2ebc5cc868717521bbc0018d970ada36746e0851e9b3b25b42f94d978f2209cc69b8baf17322ea43778d9d1b2e37067c883ed1b8212426cec79104e634dc5d78b990d0e000c4b683ed1b2f2b0c4d28c83189d34de34284990c852ebe13986ef00060e8c1a183e1076600240238baf1bf6287c046825c975f011c1d182730dde125c6cb8dfb04b92c3e1a7839f1be52b6656c865b161d2ea613986ef069e0e7c6ce83971bda0e4a5cccb99175234dc5d74c99993e196c5f14b999bfe23ce4798b99193123ce2bc88f29bff2b0c4d28bb51931368e29b8da29bf7009c1ac83931b7a0e5a6f9cd9d07260e5c54681df260220aa6f6c1df0d0e10126f2c4570059321e64380d2831303f40c44dd996ca10d463247918f22376432b8cac9bb31e4432b8ac30b02273a6ebce5d0991375636b8a5f172b11a45ca4dd3a326312a265c0af09953736093802c98e308341d1834108511ffe1fb87fe970f16042b9898e96732ce463889bd11ea2e1a6e5c5811379370638286df0b2e355c69a88a301fa111407f4dbf8b9e3e124f5c17913d536f61ff81469b77130c2ae4da38dbe1c148708b6a9b430494030433780ee0cda270c3f7074613821cec39d026136763ae824f102a0f5437083570e0e000c3778273072e22b437687d51c3d242605c89089b2f0d3c7ca8d9101f60e5a6c8c76b1a5d323e64791931359360610686a09acf03f40994b77980e2dda6a6c35107521eca6a0c3db1e0134f605181b48033006438e4d3b92861562693c3351c8e43124b5c03512d51eee1ab81e103ba1eec1cd4d2183de39e268ac6df2341344e38e8b609a2322340b54c09867606725efc44922b92ca6224810f165125f6604897d23262f7a686c82d1145342e086846f0059210636f86d91082153c2844897912e3caa27bcf87223a13dc8854bbf977e06da682d21f012117962e385e492a32b944a8858115b125e65fb89790b022f625e6c3e5179933e61488cf9051906ae14881ab051933e6075807894cf0e6c74d8a66904f1b4c41346498da61b5c3244c059c063012672c74f1d3206e266fc12d1291324e052850a83170d040c54c87841a17ca216c0e701550186030842c878701841e1491b80c2246a554c06115512a960308aa4928701844a148f980c223e236ac0610da9226e030889a8a1f0184287488380c2220a0c3c061030d031e03080c690530184414485780c2215a1bcc06106f11f5603087d49077018441d471780c21c5a636c0611a291f3603087cc959301845644b7d80c22df20c5c061031531ae0308d6698d30184643479f80c21e7a45cc0611171163e030858e92ef01844bb49dd80c227721aac06106a9297e0308a5e8ed701843b54acf80c22b3a5f5c06117d531760308cf898a301847264c4380c236ea61dc0611b45228603088a0865b0184196472f80c21cba4b6c06112d90c860308320985301848da4c2580c24692069c06101a500b6030802c980f01848c74b178dc22c5a601d0d715b125d686b897497fb3a6c1ca4bf5823e481a424c6e1069e21225f6c161052e4b8a5f3c2370e8d2f3633a80a305cd2f0e26b9246931b114c8ae454197a615045fb46ed80c2) (q (ReplayFast.packedGroup 6 0x1d6a4d6c3e30752082c3f087ef10460cd41a08029002e19dc0548d1b24b606d24d0c5971aa2355c71c873b08ae13b212dc25b10411d6e152822e8d0f094c410458b8b16312c2c689a08b2719c434345798af2164c3ad4579933a15e44d64a0f88ce35724cfc4610a212646234898f80a2157a4bac131005a115c030417f82fe25d42e086d7174925d60bf85c292e7005411f8b5892bf3a3457f495b8cda11844ed89708b0b203432686630b09042608481db02760dd24a8c12d1a75208e424824f0482208a42ec6f102b121261f1803b06f604a41aa482387c629ec1aa83748f2f0d441ea875d0f2e0f223e4c7111e9d1cee6e68d348cbb19d4049465185ee17ba2ecc73b0f923cd22dacf1d0962444a2c1ce99052915ce53a8cb68a8f04d47aa44f38dba18644a844eb8fae041214dc45d053512d607f8132838307042f544778bfa3a9421a85d886fb0a541be828e85ab0d1423f41f988be12d2059c2d5016607e4275847708ce13cc2ad8adf0a8e1944588919112b511de27581f901660b5423b8b490cba2b9a23bc39f04a2345c27984770aaa24a2279c251104513ae0fc80b305aa15cc233855b09d6000c42b84f30aad15ce2b985470cba19440fc82d50b06117c5ba8dfe8b0715cc2a3865d0ca237fc16a81f9016609cc5998827117e307c67f855c8ae7151c32880b305aa15cc2ad89c48ae7151c32e89808a8f02cc2a385830dee160465645478166273a298c5971c12215c279c5390a7625ea0fcc5310b6a02cc16a81f90ca219742798547073e0d3c6ed9193188d151e580855b15ad13ce29882d50b1a2a640fc86510b6a2cfc0fc85b50cba0b54059855b180507e60598c7f016614c416a858d0ae60e7c1a78d4704a21d7468b803b033607e46e487110da6175c2248053026603f407d8a0f072e09bc28a85bf09e6151a2b9c0b30b6a2d22298c0b3109214c44ca8651132114c642482d50b6a15cc328895b13aa267c1cf82511a2e14c48f548498b6a02cc16a86ef04e62ccc2ad8ea5117e14a4424885d160a197456b485d85aa02cc2ad897501660b5459986ef04e63a9429488bf1092257c2dac85d0b6a19444b989d5131d25ce42e85b50cba02cc16a855b19062f5242ec85d0b6a19444c8865d01660b542ad897290bb16d44ba8adf10ba19444cf497581660b544ba855b966609cc45f8003054e156a4bac65d12e916d62da80b31ba615ca2dacc830ae702cc4ca80b30b6a15cc4d045b5816616d254dcaa50b792a661cf82511a2e066c0878711165615324ecc3a3134f0cd43f0498f953631da23bc4770e221d5a4bdc253048600b22adc5fd0dde1b7475286410932156a4abc10118910c4633385f3062217ba42bc6210da6155a411c0030c42208c409c5ff0c022c3a358c6c70735195632a84c88c4b1ac437b455b8dde02e40ad881286233eac18844b58bfa11cc64c416d942214ac09c40b385aa19ac059816d0d561a8c00188570ffa12d456f8a110a564a5225ac3450cd61e7c3778daf096a09cc141855b01a505b60b686f105aa018c059866b0d561a8c64d83450c4a196e067852b169d18963358a110cd6255c5ba45b18ba217ba2adc145072d05b616a86f102da2b7c1d286f682db1bbc7f385fd04e605b422e85d881670b5433580030b620ef43cf80130166119c603855b024a15722adc0b30b620b5433580030f3e004c1de8c0708ce196c2eb86250ab615b44ec8a0a8cb702cc2d882d50006215c4ec846709d6196a059c0b311071bc40ac8a0a8cb7357426782870cd618746ae84cf0d8e32ca275c56d141502ce2d882d50cd6000c3cf8013077a1bc432d88570dba394c3778daf0bfa12d41398449155208c4441825109d602cc60f852f02b2151c4bd46b18d621b941b28b3e93071ed4351497ba31a2c22059c0b308fd25963738c4e910712fc13d8ea48cb719ac2318a1d0a12196c72e84c48cb7118c3358a1d109e11c484889650cb6000c44185a292cb19ac288465b814a4b3c5d546559cba142a2d8c2d50de2018c2d88c9b1256196c32a898118022fbc3728d0888ef0ef4001839f069e09442eb861f06ee17fc58784768cab1954528905f19a125462a786d88c4b03ec09880510c49251e47f82248c4b000c312861f0f2311cc5be46b79e3e3f7c0aa906e8d0f11b46ac8e888cb72ee432a8b9a8b631bc416a866b00061bbc7f38daf0bfa01542d3892b0b62255c2ec827504f61d2464c45b185aa05b416a8fe70bfa11745b24369a3e203fa16ac68705aa338c64f89bd0b02426a16ac98f15c21e44343864d05aa337c56f8e131cbe3e442cb85c512a2196c37b858116222a6460b8ca1046e1c745b783570b6232148cf86b706d1196e4c1895b128e267c4df82370e3a25941ab85b103ca269a16ac65b0c9a2b844c782d50d0e1e4456f8b5f17b646444bd4b5f80060fb42cb8a35127e061c1f686a90efe1a4a570c68715c22b7c37b89b3970e26cc6224b399c92010c26749d593aa311c2c0899095c319343438adf15c2311c8c88990962f1c1c58b4ae195be193437b89d58b1a15cc4cf495d859219b44ea895c95873a8403043698bf20da24edce5d13b526be4d791931921263e5618c8f15c21b945618d09137916164d68585131d2b86561868719c52b0e343864d16722712505cadf0ded13362c98579133d11f622b89dc85ab) (ReplayFast.packedGroup 6 0xe14096806b044215621c2c01d00c601941d284750e9219b468d406580ca007404683ab164e0cc64a285a0811b00742d287770b4d01961d480650686272c6dc86a880cb00741d491f306562c9c1d283851f2a02341a189cb06620a4c1008207033e1aa403286930a5617044f2917288f345bc8bf866121d100761d4801c84431b3c29c8055112a11e200ec01d07b608845d5834101d210aa2c1d28507ee12d674d839089572e1c25a437587b647f48d686cb0aaa0dd2110c2211a5d0a7681484ab0fa10886110801d053a160c1ed86e11f2a20741a78127128218dc2a985550f7e1f5423c8d41068610ec05886d907160a4a3eac8f108be1c940018c248f7f19b451087d48c6f088414e83db0b063e544a08e6b011a0d0c6c089cb040a0a4c3548db900ca176427b8bca8923071431b4221844200747ca81270922186c22f8c251a36000c3924491803a08847ca8553024e160c14e80550f7e3524120882318da1ee43ac89cb0ef61c9468d867708b617cc2f591bf09211efe2aa8f948443007414e8bb30aae1b2429c86d30d9e35441ed8b1b06da049c09786e11d861efc11083ff237e2d62411c2ab055e02f406680d110452ece00e83db053a2c6c2c1894104a216645d987550a1619dc0e18d1a976717646018bb317f1300e1398bf98ef61a24589917a92834b3c945429d853a34ba3e8cef51dd90a7600e87d1240a169c0468d4106862f1c8e581d5042202dc57386a90ab21a4c1b6829c8fa300744a08c03240a1644128877b17f23d14600889d0fa125060048277176516462c889408b07160c00e4c03a40a169a600c9410d122c4c8c04bf99aa22fe42c8917497f325044f285d322f91646495859094af0a1450f842a8c5318a4315862d223518a685586292169271e7c590950572434225ad1151dfa3c7a00ec3db14ae12d400e808d07524b5c1bd401d896a295c1d4801c896b295c1ed84b5050e287c65c44b58752271c19583a50e92295c1ed86e11a820d0c128824f05263e5435a8009071647c425a49c7a40a16924dfc2cd239d10be2178f0890a7214c63d49b7938e26dc4df4a5794ae1bc41d285a501662fbe1d4912e97b73e5440e8d6725092f56014801702652f1e05e80cd04210b161628df697670f6c1a786ef07260ffc1a786ef1b8127965f489e517dd10be21790b896272ffc60545d98bb22c4a255c4ab205d209633b88250a15285650a8f4a975736c403c812f06f52d7e22d8b5e8b232eac2c8857713452eae4d8857f192d2ea6895911d0cc243325cdc3db15ce155c2ac845b024e0d4e1a986ec970f3c5478e4b758ce2024a4e9c9d322e9096e12d8cda94af295c2b6832b0749295e1d492050b4a26b44e5c3db069e1bbc3df83ff04e63702400c9d119ba07b452e43738ef644da12dc801198d085e1b9837500a2085a123c46704b6199c1b78246936f34944db49ad8dfe26b22dac5b52251214e4e58a570b12330a298c4670a611ebe42985810f5d2bbe7c884c5146a487254fc94f0b022a7a4cecdcb193d16562ca857d1339255e23089568fab138c2f5478f8a6e2bbc21b85c28edb0d5c4698a5e8c9336643ea8ac8882334d43248d30848f091c03042f98cde021c041841105c9087626b878f248e1db417c821c89e713cc2ac48e39b86238c83e4b6f80560ce447c866f07ae30da5afc35306e92bbe29b8aef11752cc63738a98932b46ec1124935825604945be47d99dee163c3ec4807926a201c4ca49ad8d1244c24bbc251109d18e631c83d092af382439484431f2123f6236890a9027241c18c881316610d4e36b83528f77100c3dd48d58e0e3442408c0871021006e1f1801a83f71c2c0fd429b85363172458c55312ad212601488b0853717fc14d407b80fa01ea179c53911f90b9e385870905d20bcc17340c78aa2031a0a0c031028118de06d863690771b8441d46b5869e1ad23e5c0490f95208e6998c688ea327543a847b192ee21223bbc12d0eee00141d48823128a26b22c1c3a90f6204bc6a6833511aa0c242c14b598bba17aa5a7c66f01252d263aa850891ab1ecc124828b1d3201e472180bd11a92cfe6e684ed019e04ec6fd4719819e1c622c1c2490b06390a595c3a50b4a44ba432c66d1c1e21924a1c6d70a7614e43b583769047250c47e882295772b84704429da3960844074829d052525462cb83ed134217ac49f849090fb0c04146464988c2169a301c0c315750dc6301837088df0d3c377839f04e60e4c1cb81df08dd0dc61a786ef073e09cc1c9839703be02cc1b8846f87b62ea21b8c34f0dde0e7c1398393072e077c1b883d517510dc61a786ef073e09cc1c9839703be1f9c3709301151a1014068831308de2ea432483710df21bc42b68559074911be1cf8d1710fa0a2a1aac00512a10d4e1a98b0f08de0d52301c0b30de2180c1a786ef073e09cc1c9839703be2ea41ed83d507c62a342029301041e0c4c004919d098244bc588c56d0be60562582c1590b4644ba580cf4109912bfe2b68ad68c07180c1d486ef069e09cc7ca8393072e049c6de4ae787520f6c36b853b0a721bb2570c46908ae2c3c60386468c0702cc30186f895af02cc37c46038ada1bbc1a78273073e0e4c1cb81df0fce3b9c30281470042180a54cc0b30de929d6126833505291d6e105823b01fa0242085c7090db203fc085426d84da))) (q (ReplayFast.packedGroup 6 0x487a31bd2471a01184e1188612888f1b243638446817f02f405f86908b43185c6774573860e0d222a8cc7f227231ea2a4cc67189e461c62d44918ef62c0a226c491089a31ba27acdab09e9148630b8d6d122113d663c8c39249a329a228ccdd195e31045d08c80889b11342288c2c8923113c2288c1288df0bcc3ac84e9209110e66578c810a9229721edc1ed03d62eb21d4c64b13990db66038aba86a7116c1a9422d845a3732198c67714410c0e06680bb069109267018d2519e5085e4e489a912d226ec4c28de9129908463258ab68213252c4ef8a931556247455040b199fa380c67540ad8dfe44d2046c43904b500161ed8005075202b46c080b108664aac1a18cb90d662cd423f870303ce1aa433c8d2f0462090431b810904221ad401083210bd615b490181010b7e085c04689c9130a265c75d89ba811b092404685f906063aec2b98a1a860731646fa8c1284932af452a8c7910c230e210bc0b310a6380c3324211815a0ea41ed80b10d6600141a186a91a5e090421986370cf21c0c23f92ab0b2e3e4410889a110be0dc43b0891911de2f0c45440b19f2a0f6c1d480ad1b0200143708d2f048209241b680b102461fbc3f0820b0a3229ec1fb83ff07fa09dc142814701a60e5c24a85ef0d8a13243c385cf2342373c5a28c1c81634814697836d04a20924120823107b60ea40568d811282208c05886b5042e00842a883ff07fa034c18185f30bd6106c43a8527233a11bc23d430387b60ea405886b5004202b46c08d2f06da085c2a883fd07fe034c1819205048209244118941021e15b44e58a0b158a0cc42858449157d0cc637f86890a4617bc20d884a86070f6c1d480b10d6a008400280ad1a5e0db410b855107fa0ffc6c080d304a20c0c19885a088df124450543319a5e0944124867707520f6c1b680b1042e15444e5868906620c7c68d43319a5e08c412880b107520f6c056836d042e154400289cb048218dc2b686b5060600841fe83ff1b02034c1248941240a0c5c142841b0992148427a89b714162b1415e8968816302b46978241049e094412483db000a0ea4108846f0112000c0588d1b0cee118419840b1816200ba31bcd3304222f6a2d0c4c50a4e17aa2b9c589183515462118277072113de6208c8110c2297227ac45d09ee30aa248c7510b1634944d9447b88f62b12195c1cd20a908460028ae115ce3822056c0ad1f2904b62d1866100c102b6697824904820f6c00283a9240a02b434a834319721acc74883f707fe0ff43b984dd06560844091812d0b4605640a3912f000602cc06986a90a26149429585c1070a43a481e90611f3a440c02d8490887b34046208c811d7633ba195c0770012257a056c0ad025a48142d18159065602cc21e44cb8ba6168221ec3a913960eae90289ac871b09bc436432b815a0ea4902812d1609098e6f9842881631a2418f82850e4902b669780ad075248140ac85a3139609443508bee815b02b41fb8d2f049209041d4858304ee13d2056c3a9139634bc1b680050dc210f4056846124262e6c36486cf0da614e40628ec30926385a056c005087a1c0409383a9139634bc12782510492090405680b10d92098c2ab844908ae00b448988f3123e45744824263887a34bc12887010752272c3508127087a34bc124824f015a02c436286c90752272c12883db0dc20cac1ff8109071a1404131432b8e020eaa058c3a9139634bc1b6800506560ffc0a3839704ee09ec05884cb018a0b8a265c241000a1b846c88717099510f609383a9139634bc12880050ada15542cd85510ae610f437187490d4218da3a4cddf11a6364231bc5d30de60e143448748887b0ea44e58d2f06da09241ed800506560ffc08481470a020e5c13d87770006364431b843d0f0d1dde2e983a90e720e14899473995be1bca2b9c0050b3615442aa856d024e0ea44e58d2f049e094412483db0dc202b439c86c507560ffc084838d0a021a84131c263085619dc66a4263880e0a1420d826287571b8c212839104ee10a4344857307ea1a841d544258f1210921d5c6f307551d2637f91828e7334bc124824f015a0ea44e5836d04a20f6c00284070dc20cac1ff8109028e14041cb827704f602c439c86a104c51ce68e5871b0991098e2e9845d11c23e7c7a4908304c6418a195c32b0f120e52350c0b31335198626182928a0314042df46379282142a2d0c3852259127624e8ac48ae713741fa88ba89eb10a47978bc70555127652e88011cf2310223dc6ff109511767919073029e408a21cc43908ba192c2b9445d997a171c652443999a2192c66743ab8dfe460c1c2ccdd1992171c657437b8086069427385c286eb1edc16f43559566196456043318a12142c33a882525150cae1c98277085108865899136825306f40df873124761ce2046ca47196a1624637406b893a1762032c3210d4d007627a8fea800b00741d4800507b6295c1bd401d8752001400e83db02524b5c3508078800b4814046832b003a01ac11083a9000a11747a687b0800b0f6c00e806b04420ea400291f30b221d24697805500ca11ec0128029087220ec47d4005800a04b45af422180d600746a3835508e901ae1ed819b003a47cc00e8b41074a0194035846f0ef63002035d1511e7e12dc8ba406580ca0074035808d06620eac1ba406b8656019400e83db00c6) (q (ReplayFast.packedGroup 6 0xac27482af055208c4181849b04de09ec13b86930d5217643bd8c04893714dc2c780bd00f216d46064303985a291c5598c9d19c2185c5fb808f09163dea154c1091b9a0e7c0978b3f09d2205401d80050eae33e4137869305520c0a228cce719c2185c7e34303967e00ac15786ff060510260978127021209440cd8b3f08be1efa1b8c1090a6e0e7c68b855d04a203de33280f70eb10c0e54190e683e7119c42b4109874e001401d8815021213da0cec6230d8e175a084c03b102a126c0f9810f025e0424120819d06da12720cec03b021209440ce410983e600ec40a810f000a1d5c084816d093906760ce8cee85531c441a28371197d06766208c0d055233ea084c39f03e604bc01d88150936043c1a780050212067418187a306d90c0e677810f1d62067437f86890ef633e42f890a71f421dd42aa90eb22b20ae43068abd150e37d45514109800a1d5c388812f024e00ec40a849b021e0d3c3cf8b7d0c4615542ca85f104d608bc1c285d3042616440848303248610220f9c3a7073e205468b82510462480c002803b03e6134c0b684510e051136226854089a70e7c68b803b102a126c128824f048208c403084490e9233ba1b8c65b0d2507ce1cf8d1704a208c401d81f30493134c67741f3800a00ec1cf88151a2e09441b886ff0d12126c127824104620184124836d070a174c109872903e64212124c4490ef61682058c24901611efe38888ed0c4602145be4719993a31bc6bb8ccc8e0730b45238ab30c2e49fa269c74909a6349467e8c3d1d7631f230bc70319cd085e59f8e831b99067610b837103e61c6430b819d011e30f46198b630bf630e224dc9191006218c40f88a9093623ba2ebc19b0e221b8444285d68f6315d4637476198de32746f789ba8e9318546d585f719e51ca64c289a3135226c453289c88e3307cc5188a3f15a628e230bca9d15462ab42c3cbdd21451336266896e826704cc5e044cd929a261449b8d2113610f6e637858719990e5641b85f286e32f045d887bf176d04260848a7882672ec45db8b9d131a2e8a084ca07173a0f6c73c405388d234c201dc81506e2133401d80b30de20e7c128881312ee2caa01dc4cd03361c442eb84cd04a20e7c68b8053069e00ec758819b0e221d7405986f1000a185c5ea8893108e04cc157810101f61d246e48395072e2a341378405019e1a4c5088349052a1f1c3b084c30b96274c0844617899a09441cf8d170eba043c1a7803b000a117c2aa8467167e02cc38c85f18e5217aa2cac45f161d162e4eb8fc0899b0dc41cf858b099a2b7c1a783d50eba090446c878301fa34cc127802d046202cc2f88a8f180e06141c6874d0de615b42ca85570892185a3d4ce83103a217c3e8474d848234cc4af87b10e6e13a424a833f09920c843a6479d951a0e4a309c18720b515e60978b77161d154e4a18558899b162c266866d000a1a8c4ae8a110fb614945294345868a1d02267c0e70e811336505839f0be215b40028a8f099a254454885950166133c120824f180e154a267ca0b073e17c42b68005151e13344a885950166133c36485538aae11247688e63118e2fea266ca0b016615e426685f70c2617c4505856d099a15e405984cf0d922d342ab44cf8eae1c2c2f8839f1a2e049c505834f13da136c2b6826b073e2a3c059834f0dc2345c758879d004a2a4430386d90aa6133c13f87c70f52160440845f1816620941188adf0de617c470189b282db1c440b6482f84ee3902412c7570e220d3c1cf803b0166162c002816d15be2174379416d82da1a8a3e7c603154a14523d7c0b3160912d625a83ca8e3324ac412471789861562201c45d11c10fe620183f88b1f1454436839103c2146c45d4515a41e14542df458b86e22b5c059839f000a162c04280871a661ebc30188168b17163c127824104622b5c2c5856d0166301c2ac91d308921ec430b85958de216544bc458f95ae00141cf858b151e15b41a78d170eba04bc093858f0f461c5c06080c50f9e180c0a385dd0fe617ac2ab857917be244a38bc39f15ae15b42c58a8f1a2e1d7409781270b1e001438c87b1125633e438b826f052a0d2417b85ea8b1f14dc6a88759086e163c59f826b08c233e2266c4cd135d1f3e46b85810f9d1e76093812f0dc200b43ce87188b170dc42c547a384d60a34181c30306024c043eb822e8f2f02cc372cadf0de9162e56b86f11366162c3a886e51a1d0e361a783d50eba09043d1838d0f2d1ad650286b488b71c2c388845b0c0e00b436c85530229209637986e514a22e3465e89c5177207ac905472985ee1c9222dc45b1d061ca20f9c1f303d628fa411c52b0bd520762f7833f127e4a8a04acd4b012a0cfa0c2c9670f4606121edc96f07b6281a3eac66d133d1f4619f85cf030e1aa23d1c0cd05561e8a3dfcbbd119229e221cccaf13a232042ba84388a970a242a544398872274215fc08f057d052e41780d2803b007444b814b14d11ec622b8b0e8f0f162c49e44f793a229745628bc503d613da10fc21f02963b62290c13b117505f62908cee821b05f4086477780920ccc03c476180ee130c3924749905a23fc7604725946a083c2f94719825e31aa38bc55525ae17ca35ac6b505291c0e5c2829915651ad653f85108ccb28bc3918719209102be05791bf0e35198671a8aa50b7d02a65df80a90176) (ReplayFast.packedGroup 6 0x15cc147431186da1e5a13ad3250bd908b61ab8ee9079507ce14783830529061648783e6828b05142c0857d130105164a989a4821708941f340a9800a0e840c283df03e617f433388211e9e1bbc2338e8b045a05ac0549243066222d422c86dd14be042c62840a98e12116423386ef0bfa0f7c36e88b51592297c458810b179e02a4628814504ea0e6a116c6ef1b5e082c18841f3874207cc11643038a6e34c426e850086031b4c49a855c845b06141d083a3060219cc19a892f10b2381c3408303045a0c7a180c18507be02cc1ea83fd07ee0ffc64d83e3062e106c1a08de106ee0c0437c437781a60dc47c285cf06ed0f8e1ea83f724860e8c0c280b30de20a543f080430f8e172c37c43d5830a0e8c3f788828603203463183010d3506161d0818503e72b5c2b681f2830b2b5c0c2885c8603154433d91e8830b0e8456b856d03e60e8456b856d0602326c1fb80b3030a17f437783111d162ce420d92430f8e22420c2cad719360612180cad70ada0e840f983f9066a00141fc80b3085a0f8c18083a3026a20e41ea43f99a8a001409a8ad70ada0e8405983a316720a343ba87c70a663fda1f1c7b914021dd401383a316fe1ffc0e9886c87ab14cc7f143ad8e7634d46a88437167d0e861d0831715ae02cc1a1869f11890e86059839f87460bac372439987a60fdc9428427040a1d942ac888116b90e36009812b177d0dde5a283739206093a1b8c20b07be20f21b6c6ef04e611dc333435386ae0f4c1fb87b90eea12d21a7c19b1a610cc61ac8878863f0c24745868106161f5a181c3fd07ee27fa16ec3f7061509461e98a7c849f082c3ad8d048493078445d42418402354a116c46b08b222e2113c335063d085e07582e883bf2c2c0b389e88337203c59f4185833616340c2419b93aa28ac4e7418593aa28ac63f417d9c46163435686f2828b041474d9325019e13b42e0412d96c6135c5bd4127819e13b2090c9a909ae2612084cc2d196a135c67340b18a1613940694095844e0b7201dc1091f21001604a800507aa0d441cf86ef0075001604a83ad000900ee139872d2406006e07d84da800b02541cf80b1000a09cc1a7872d0dde0e4c0ef81471d3614fc280400581620e7c04a803b000a174c1c2834f0dde09cc396839309b623040ef86032602009c0098029003603ec0838405192a034418987c50242154c0ac84790289048609685a6816302c404a86ef069e0e7c139803b09b6008400d84388163001404a86ef069e0e7c13983930e5a077c3f386e11d86136c31986d30026345c32393010242002204ac3a1024e025458b80b0824f02c41ea839f2406043c0cd8815012a00ec0938cdf00161d82093c09501620f543ab8241073e480c40a8351030a093c6998aa50f0603f437684e70b7a00ec37f868903362f541a9812715fa324a093c36d06e502c604a812707c600ec0cd8757046205f4058419d954a139c2e181a50a1905f6336894902460f8c3ab834f073e1f6c0be86c509b5049e0938095102a25720c4cc23181905f613b905a824f049c01d8438824f049c1188095033a00ec058412f9da6024a093c09502fa0d3c1cf8815000a049c4698ddf0f462c3a093c75702fa00ec37f8689000a02540c4812712ae084c2e9838510024212093c7570e2202540ce812f024e00ec37f8689069e0e7c40a86e10ef633e4832826b0ece116c35a90eb071615542488f110af10676128881282fb0e7c01d8d1704620944058ccef0d4202c20b6d2cf0d55051652a8cc118f216244e441338eee0a3a04ac3a70129048613d879d00f1042637e82e2812b025401d83e30336337c3ab8231087902d615b8a80812b04241ea839f0eba0d443d98783049e23646b3839f02121d74699813307aa0d443d9878303021dac12883f911b2043c01d80050c660e3404a8213016a0e9c3a684cd1446169c090833f15fa2eaa05ac109073e04cc3ae83d506a21ecc1288330812b0e7c084875d06a21ecc09983d50f0606041c6840107f22364699876b04a2093c12082310e0e00ec00286e106da05141d380951c7202d433e817c812b1c1c04a81810aaa1ea4223838b09d20e642f7818725ae0a4a0a2c6890cee296c37f8372826704241cf875d04820d443d988d907aa0612084c3a700761b840848705069e04cc0a28217102a001427b4145821204cc364816d028a2f520b6cec109da23fc067813b0b7d0516099810900762054087819d13421272099c19d021200141cf834f00761b849018d1704620904128824f028a09240b6882f02662de41cb822d155104ce1cf92031a2e001401d823104a204240ce8145049220bc0b686c902660e4428d85bf03c21402099c6c9073e345c1288109033a051401d8815049e090490180050f9e03340688303005213b42de87dd02da04cc56286ff0d42347468143038d921d640c184d10a0205b437f863708a1051601d8d17000a14dc6ef85530aba191c261845704261dac0a282a98e6627420a2c51b028a1402116c51b088906761d3803b045a0e942d2819d08ea1134154810f17aa127c8a4854d189a31d42458bd2855308b41cf88150076067422684750b4a0e9468b8231044613d430b90d8833b08b40848705073e0d3c128819b06ee1c44449819c845b0424002839f102a00ec04a83711d62049c0978dcd081208b45118555167e))))) (q (q (q (ReplayFast.packedGroup 6 0x51a376c3a3240a108c372ce410d691b561c7860c8d7b2f4456246b58ef644a224dc1bf037a407c74d905285f748141d185a70b22449a0e3c3a304e642bc377847709c2189c203910710de126c17d8e9b066a2d6c3b19053038e433a01bcf21221a41c462b80368d5f174c39988e11e4241c482a84a31fc118762b691f302b101c623383010c390006952800100e10b2e36982cb180d1ab614b8ab88213339c0848e5085bb19cc1ee833505ba216234dc673049a1b7442c8d2726264732343c7ff06e11a065a48af28cfb0c8443d8c288cf701942f7456b943a15aa0a5c20b0ffe0f7c3f783a702950dde29882a7085a1f843f7863f142e15cc1a9832f06ed0a9e36e82a6885b481408c81350ad62b1452e8c41011e3d54718842d25520a522b5c8990ce2118c4ed414b82961bfc72d8b7489170e9c175867108da0d4c3028a77093e1bfc34482af181a32bc67d8a830916437a2adc5c70ad50a9e37782a704e617f459988bf1d85154e33d81590b4619f436e86ef0d0e0a9c2ad85fd08ee2aa42a9467d86a610d233dc353086a197e37782a7132609cc2fe87091dcd10d637f81e99a022a0c0f48cfa809b013451642eb8bfa2ccc1398c650a520bac197868e85d709cc2fe86ef0dba2ccc45f88b318ca14a4175897b086a18740ad8808806f00dc32f46658f220c0232dc35717fa0f2a328c25d1c3628921c6c25d20960e32327c8c10c6606ca00dc6ef0035109621283908c6f465c63043598dae0d641ad88810ab211ac09846099eaa275c15d8fcc87f30e9c00281190c120fe431b811714b918de4e1897f0c9e29844e44611800a0e9c5a5421184222b02306c10523e2051a302c80f05e50fe61a1827300120fe43c6882a87f30d0c36f86ef07c211340048827008e0fe2301c34309361acc2148bc723961a4c5d7453386860f843548679150614ca2ebcdbb0ab1172e2f18cdc83db2ab44a681ed13c116561c285948b431c44215459599ba29744e88caf0af648420e8c3f503a105c622480050c121a840b8458f972a1b7c1fc828c8b130f7c36f83350682106c2c48c61168a03f45ca8bf28b1b04ac57d855c8b130cd41a0841b1cae227a2c0c25d051915f63698b831d3614020e4c15b0a5614942de82d9028e1ae2058c20d0ca10266230853715c60724135839107fa0ffc2808303034a026405845798fc215cc6df818a8ae70f7c1ff8dec8aa7174c1c2917c80a704ac029414b8fc21fbc31f832f07fe052c1b845518da61b5c76142499d36092428d41c99a6214dc6e28125005a139c0ce85c30392142a2a6c3ed0a1e3e4226dc2730dde004c03a846909b60a4436b8a2489ef0d6c07d84f68a832a043278ab68a7f2d1c3258b3c887310e4016417182e23b4455b4533919a340228dc5370a0105c60b88ed1167913de139872c89eb34d469885a708d2115c26189210059134e028825c8037006c396430b88f20f7417082e9013a3a6460383a10aba06a40d28429250a0c2a266c08701060b9225ac26b047e0a320d5c1ab052233e4022855c893b08146a9449b84e61bbc214886f0cd2416221ecc070879124606680cf0d2511f6701885a88f3021c4864057813a092c03a84690256015a23bc02706b209ac26d446b88fa31aa232d21312621f9222dc46124261f9447587c288b3375c2844451813e1192195cdb70521026603b80988393141c52041c5838a0cac7fd41c5838a072481042fd85fa44ba077cc490a21001e3628006813302641a080ee877703ec241437399ea21cc1dd414b8a6e052a1b8c37106e6487a1cfc4611f22165c7048aaf0be6110c748850a863f165c18f421d80a2280c09841df8d7a386a089c00501520e7c002811303be02cc10e844b8df21844594916c843b02cc3f48aea83bf001408980b30c22077c10e916d023e1bd43738c0e843b2ba486b8aea83bf279c509916d0a8a1be2089c00503be02cc22d845101660ec475e8e6122da184411c810f0892112c69886f50dce28cc46d8ca9191a044c10e41df88d602cc42d84590166398c37a86f908921abc373856d1aa22b1c58581df2329116622c8e6288d702cc308916d0892043c3f8845b8166184422989650de9116637a84530dce2be2228d13d0de905f656b817d11e5111e19a83dd1f7e0a5414688090b920b7c1fb8308881f0d0c3548f910d56217c404417d82fa34bc054839f906a29244de899d081d0cc61d1827310de19a4992417d816605f419a839e82fb05f40598d2f088e0cc475e89e3129e2a7c20743318746165c0558a6d12c62c6419885811f11111e05981450df105f60598d2f02fa0cd41d98adf0a3e1bca0bec44702f911361a183b285bb1e146c0897305b905f65848af702fa258a223cebd22da2a5c08f89e2888b1eac8cc880685fb22444d98ebd05f910f62ac88810e6a155a21cc02316dd09b6302826c881334dc420440185e6342a063c125018d0fe60028b6a86bb130c672426d86ba09b21f1c04b16ad0f561ac86d48743115c3e543799a1a34d21b6c55d00ae2b0a0e8c1d11175052e28c8dbf029503de29b89a1033603dc1a741238052048c1bc40ab9c9220fc75880ab1a621942198c9f5011e2bda18fcd5115dd02a63cb87530151065e0cb836c86231b743828ddf0a6e354445381f881531e5c3778daf0bfa02a4188866704e62ccc3228d95097e) (ReplayFast.packedGroup 6 0x162405681c508c200da064c21d052102561d183910c6603ec2b983a30739015e1a083350746015c1ef810d083608043794057866a0e8c203809507fe104c20d82910de2015c28d8183004e194204ac343066a48141d18391049202540e980f2812b051c2ae80271c360a4201cc01306860cd490283a304ee00e4087809502b2168c897909301661c64058c211046e14fa04ac039002609ac00e8095250a02c40b980c881630e8c05840958072004c13b826b066a00743b38095074615cc064c12b08d61554092802d03161254264409586820cd490283a30ee202541ff80c8812b0d0419a8771240a0d0c04a879707461a84839883903d903260c5813b1bf603240be84610ca903262e98385138e2b1204ac80f06860e8c5c484dd23960fd43c481d12352124c039c0df016629bc0394039802609dc1978335240a0e8c203809502b2168c739912f21263f7c0598119031a03dc35b80c90836080474d838f028e441c829810701ea4a1401c90ce81ef31cc4a64095802609ac00e83a3012a4a141fb83d30cb61b2405881770aba2e546f240b1a50a3c1c3ff4095802609dc1a08343066a007490283a3080e02541ff841308360e24086873300ae34c4208811302e226ea04ac013066a09dc1a08343003a48141d1809507be043410080f7016104360d981b90c6e332c2ae40b1862e02c207bc51b02f213d2058c5d300fa02cc899869f04b5025600982770686007490283a3012a02c4079824909ea14dc1ad810c81e70e8c2e980df016641cc79191331fc6055447040df874601f2058c01d002609dc19a8095240a0e8c0588249082214dc3998113129a26ec504896081631b7c1d184070daa015a04ac32f068648141d18b8923961eb40e887f300fa24540be40138746004c14940518d921542009d2050746004c0ac85a3224d004e009838b070e09ac00e86df00a202c4095812508d602bc04a40378166100c01b40b18746014400986df071609ac407829509a60da447c40ad8ba60e1462b89d0812b1554264405180260e8c0288389240a01fe39989d100b702cc8944057a4661aba028c6df00260e2c1c3826b07ee0ffc00e92050746015c26e851b00b60a541f08051180e1b6442a846b0ada282c03ec6890ba60e14056405b89a60a5202bc013082a1b7c1c5838704d60fdc00e83a300b601f402b8c0700c21b6422b860680fb09ac1d182951b460e3202dc6df23961c6c14a82e30992153c22b809480270e8c14983a30852007490284a504de004c02d81590b46441c8778f1f203e037c17881cb00fe04d4103819f20a6090406983e300fa144c6518f8880ff407c78f80c91fbe1a2c0798dd080e744648999023102e3b942b38b7080b7007402d83dd07462024049405b8746004c3f9826b0ca20a52009c3a3085248142528e9b0f12074c0a381070a02174c00981590b4644b488390ef1e3e414c7ef81cf11c2020406f82f100fa00cc08e8cd70a2e1522009c3a31d3610a40e98147020e1404009878904d648142ac856d052a097419e81e7225202cc04685ca803b0e8c10283ff003a09cc03f805b068201e40098017028e2e0c5b2405b80fe08141d1801d07ee0bec02d827307fe481407b872d0d72167c1d187e110560d6c03980b114be04c423740f7874635ac3778477028e004c12e83b280ff08141d1801d0dde0bec02d827307fe01fc0c580f7170617bc295816881ef0e8c00e805b1ad609cc10283ff00fe104c0a38013115a33e203fc3a30011016e00e8273040a0bec1d1820d083620aa00ec20507ee0ffc17d9205074600746b5805b1d3201fc1a18341050a1dec03c90731f1a005400980450ee6051c7f18839062a408a03fc3a30dca10aa02dc05b07ee0ffc1d182930686062c3bd851321660a44791907300ba36dc06e90d300fe0bfc17a8b8b259606fc0de90231d36415a02dc3a31ad60fdc1fe840707121d9c07b8e9904fe09ec2d0805b066619ea02dc77b1f1a41cc86984a121e2408c84b82ed00b606fc13240f787460e242ef80f7080e0d0c13b877b20e63c8c811845d212e037401a81bf03f903de1fb83a31ad61d9c1c4826b0b4203dc3a0867a81ef1dec14a845d209638fc4a7401d840a0bec1d1820d083620ac10282fb240a007474c8a1f25ae0fdc20d820b074644a4059877b0c161d9c35e86170a8218441fc89d6803b0bec10283ff07fa083406983a3240a082c20d841504d6007407b88230d5103de47d83a5052a13ac125865d0879007610283f707120e2c1c3826b082a106c17d820d04160ffc1fe9205074616942f489890f820cc43188867107e03dc14a85b50d52077c12e81bb225201440598bc9003a25fa198c77b052a44cc2da9023223208c42b38bd91cc22f82102c2fb066217cc17d83a3040a1474377827310de19a40a3451d85f608141988c71240a0e8c28e92d700f2004c0a383910fe609bc13f855901a620241d288231a5223ea28ec2fb040a0cc41d192050d6a0e8c3c28c71101214741c8828b8516051c013801304b914761d1826b04de034c41186a309d723ec1d2829504ba386c4c7433185f64814275851d0dde0cc42f7451d874610a41a1877b074644a2250c51309421a4488c851d226d13ae90285a50dbe0bec1d182050dda1bbc13984eb10dd1bb61d192050dda1ad61a186b48de70e4414886f1915a)) (q (ReplayFast.packedGroup 6 0xe4219814a80730e8c00e80370d360d4c3b38273182a127c1359205007600e41c3838b052a094c60384f300c100ee1a1827715da02ac34486ff1e4a44dc84c911b1f1e435425882b9150100e61d1801d0d360d4c3b38273182a127c902842900720a54026847f0b6a23dc3448a8117fe212a01cc3a30d360d4c3b38273182a127c9028ee31fb23f3c7e982951fc6013425880b51ea900de90283a30b4e164469a8080803b0e8c00e84a5240a000401b80390b0600ec09a81fb00da10cc4d385790fc2082c2b9863f06e2193c127818b068e012c7c29243004e03c41ad84f70642149c291825d072e001c283803f0dfe02cc84b90b3221e05bc88c403fa16a44dc84c9125222243543148431008204fa01dc3a30072160c01b8001003a481404c8077015a0ff41ff80d300b60cd41a182850836104c02b857923e63e140d98e8109820c84291921f146e4674078803b216a3f9489b9099224a444486a8629007e10c409f405b8746016a056c099074600e42c180370002007490284070fde1e14056834304ae0e4474d872b1ae23f8c0588b5b114e1a82056c07507461e141c8849d028e009c2c04099874600e42c180370002481404c83ff015e106c209818b00ae15e430e8f850c9e14ac2938733233a282c4e84057806e0e8c9028057016602b2057c03911b902661d184070fde0e4474d8099015e095c058cfcb1fae3eb40b28fce815f0e8c2c1832a81330e8c3c28391093a0a2a01cc0370002177c1d1826b04e600e409a908b03f606344d385790fc2082c3f7857309a646c413f87ff0c9e0e1c1c5824f068e47c436c8e011a3237744b58d9e80730e8c01c827f00b71f8412b8fdc807300e41d1920500b60262056c2571fc502661c4809908360aa204cc7e100af04647ee403987461e1402b803901660bf2039c7b11939015e2b68ad700730e8c3f79205023224e201bc3a30002007490286df0b2e47cc1ac80370072014400d8881081e04c407d839107fa0ffc6438823225600ee02d86fe80730e8c00e80010b2e47cc01b920504de09cc207803900ea09fc13d8465093a0e641ca844702fa321c3b3882308f500e6000801d04e6165c01d40378c8e2abc364853b08d211dc4ba4001a40a0e8c000803702b2168c01c8e69026a040407d80fd00e60e441ff8056810302442654073874609fc1208057a25e02cc28084ca80730e8c00e9205006e168c0ac8fdf000201d402b8039066a0d0c1429093225e02cc0588cee80af0e8c90281590b4601cc73986ef092e09cc0e3847714be0ffc2be8aa880730e8c00e9205006e168c0ac800100ee00e402b83fd07fe034c04092ab07c21aa414682190a521312040d20502b20e8c2d18081012302cc8974081874605642d189ac80e7174c89688e10102047462d8a3d18cd015e739805108520e443eb8e9b03a61404082878b099500e61d1801d240a00dc2d181591fbe39cc000807504d609ec89780b3023200e41c3838b0712132c4f58aa9015e00b421d84c4807306340ac83a30b46424c8778407220e10a417881e70c6a3e240d085cb0b8a19841c24037803a000403a83a30072125c1398a5f003600da01cc6df003a000403a9205074600dc01c8335068609fc2c1805100ae0e441ff889f00e6049404c818b0dbe227c20d84130686174c2c48b45242606d426086890a0a14b2039c41b07fe0a14098813b0652009c28d87730b2a02cc82b8f8d20e620e40c889e280af0a142528e9b0f1218cc736824901f64c9404880cf008646a423092130ada130402b8385011a1ce202bd0b1212a44d488b816f221900e61d1801d0002481403b80370072160c13183fd07fe034c146807307be015c9558cb9111a1aa402184dd1b6a14ac28d80ad016644cc71f8a70815b14cc677405787460074000920500ee00dc039812500720a3413183ff0c662e0c1fe80d300ea02b425a88f908d6125406384e900ad02b603980390746007400092050dbe0144146803704c60ffc1fe85830b1e36d437180ad0a3607240d2879708f502b654c80de80e700e41d1801d0002481436f803704c60ffc3198b830b0601d4098813b01fe146c3718a990b2900e61d1801d000201dc01b86df00ea09ac137827b180e00e41ff83f7070e0e2c06986d910aa0f7c09283a1005a02bc7418309015a01cc185837501f21682056d20507464aac65c86a9106e0c0c295912901660e145b48c4080e7063490283a3080e1a2429685d306f601cc04ac7970dfd01ce87990d51f1e42641768634807348141d1842900720f7c120819f0d66146c02bc05b00f900e61d184290f1201d41358c07240a203c1fa91cb0ff616fc01c833d00b6037a01cd285074609bc90287670c064a1424983a30d2201ca01bc6df00ea004c13580510bad004e603871700c1000600e9205094a0e8c00086ef04e6002423b833506860a44269825d09b6015a000c01d240a12941d1840700260cd41a18039006e05642d18f1f00ae04d40c6806d07fe106c319906f0002407a036c1fb0849015e0ac85a31e3e160c2038fdf0066015c20d906f0d6e126c036818d088a046202bd0af0722441c74d905302ca128c867906f16b6074c51d4037874600e42c1801306860cd400e86df00a2015c04a83ff0c6603240928d15006e026604c8676806f063420d83ff240a0e8c20385d3243e) (q (ReplayFast.packedGroup 6 0x143473584370886148c30c805515922842085c66b02d903e601e85ef0cd61b74499816d09c500f633581bb0d5603b40b185e9074e00141418343121e0a1414f88f105b600f408580511cd500f633586a3007a14947d9403d82c6094c33583bd035606ec2f48a9b0cd61aac0b18283050a0a7c47882c5121e0d0c00281ab01da1ff401e83e70336246c07c419b8cd61aac1a1893e807b06ac0b181bb0cd61aac1418285053e23c413b8343058a1a8c3fe856d074e1b745268203034625b401e80630a521a143eb83d51d861b8c37b90ad033633ec3169112835719ac35581ab02c506ee0b1866b0bd6143c35581ab80060a0c894419b902e448c0968b8e82c70e9c0b1410b82161d7a0c9c5ff0c45058e0028163228105fe7c3905103263c6a0b1c66b08fe326c0768daf0922030c10780630a9a1e5c4e88c8116963cf465740c38186031434940f98e6e3a12032c16300ca1c14336819b09ca08942dc817f0e2606ac11280890d960f440f180f8835719b40328705033608942dc817f0e26139404487bb01f105fe38786c3239d0196336816302fe01920cdc6e11d6505fe38283c10b721c4c370822480cb19b40b184e5010e05fc03285d10c25019603281630cda05fc56584e5142208ac03287750bb6078c0f08f2682ff1c142df82250d823aca0b1c66d0a1a01943368163149a1d7c33681630e0a1c4c0738e4082c719b428686c10dd6019433681630ebd019633683d7033606ac0bf833900ca0ba4170809b07861a9a032c1ab0cda0f5c382871311e21fac0cd8065059a1432032c3390d860f5c17c866d05ca2ac404d8064835b2f1466e81ef14b906ae0cd83d70cda1c142dc84e5035a1c4c1eb86c306722e9474f91cf1876026c0d541ad8336139404483d706be2e94196905a8337066c92e8e350b7a14f473f80a1087106ae1eb866d05ca0ba473582a518d9066e002822483230efc23683190601063e08c854683073a64036417d809603f40d2813080af11fc142866b1dae1fd4220805682ef1b4c30c855c820f0f940518107179905c6015801704b9032e3fc80ca82df1d1c23e416996a20fca0b2c0bd060e1ef20a5cad90ba5040e0819058825703ec022812a827f2b6c2854139827226e44dd41398c9a0ea2080c135026204042ab4137861a0aaa095c005026d04a66c78d8d0e25048e1d182ea821b3ce41f088d10d12089a083cbed036d03fe50e806281f3061c72040f789c604e448b4081800a1d4c487824d119e03fc1d3808111fa04d448585a5074a03dc07c8ff881ef11240598cfb127603dc32987ec81ff1b743398c8a81f3201c08c8a2b063503de1eb893b15ca2f4c8728b6081df04a439e408187ca020469e80851af603f4126829a810302040158029002e1f62040c005049a020401380a30dba0f94173867e8103028c339850d1642381407b84e51dee11b41f28081237e03bc5e68923036d03de1f286730dba24cc2ea40f584aa0d441ec8177173e26fc09140f3881a102c0f383171af62a1459740f1881a079c1b940e38cca1882070c3a31ad5037e3378b3a819714fc59b40c9843e18242c540bf802a038a007c0e1001d02d62d585d2816300b452f8986815f001400e40ad8dea1b9c5f140aba3161bd204cc3a712f902466898ae481030964122802c80db06e40da80fd1cd1016e0b582ac80af260c264405188c6018a026c6cd1d1d01063aa889d0a1100fe11b8daa8077165c3f240378bd233dc2df401d8746007401b803b19360a9c0208797007d01061d189a7119e0b7201fc3a3007d00ee01d8c9b0746481458280b30b46056415389ac80770e8c233865f125e013201cc22310f900de00e8c9b074600dc00e82eb0f2d00de00e8c9b0746007436e803700a200ec902804100720bac0d58db1017e1bfc89540418b4a0e948f9813502323f7a01dd2050b4e164464d920507460bac4d640398746007401b8583240a0bec34d829305220d0c1a0825305d6052c052848b14ba00e4407849f03361a2437f84f11e4a42d489b8f8f2236449431680ca80731b74028855d0c36227c0d683911d36063a01bc01d074609ac139803704fe09ec01c8075109e1e5c01d80410fc20b74216404184e648141d181590b4601041f089ac8083326c020403b909e1e5c90283a30a62119c5078c0700c220a403e80fd1c9d00e61398e9909121dd41d1848906a648143cb8c9b0d121bfc54190d4806f007490286dd074600dc01c8a7500ae04d40fd803b01662c1410585791b0219fc2b9868680770e8c01f92050c3a168c64d803a80af0e8c53a82730a62013664d8797008348141d18552807300dc00e9205074600e42d283a5026a47cc03187af00770e8c13983aa807309cc3cb8273003a48141d182fb0d3600e4031814a80730e8c00e869b06a61d9c902803704e600e41a1827714fe1a2437f90d521323e3c15c8ac48073007401c866b1c82024a01cc3a305f61a6c1a98767240a09cc24580ab0d1211ea01bc273003a0e8c01b8a75007200ec139879680770e8c01d803f99360dda01dd205074605642d18c9b135900e600e803704e61e5c2338d310a6209cc90283a300720d0c03e403984d60e8c14a825300c100de00e9205074600dc2d283a51fbe00e41d18090807348141d285a504e60e8c08c8063135900de13987970746007401b869b04e6) (ReplayFast.packedGroup 6 0x1e6c91c40a7814a01ac388870b0b6e0f743bf821307ae1e54392810101da005447340a580d60f5c388870b0b6e0f7410980a50b2e1c9407682df06120cda052c3dd0e221c2c2db806b07ae24fc3bf80ab0426175407b81e7014a16642f840a58e221c2c2db811307ae1e5449d80a1014e029459185a91351029e5b98b8f025a25a4566857f022e45ac2aa8fee814b059c905905d014a045c6698af4814302b457285a916c1026e25585990aaa05fc49d406b81ca1c4438585b707ba1dfc49f872f03ae01ac1ee87110e1616dc160821280d71c4438585b707ba083c0ea81d30182084c04d8113106618bc05385c9155e157400b80d504e601ac606409b87ba1c4438585b7042617c4388870b0b6e0f5c49f877f01561e5430285e9117603dc537809b01420b3c39784ef04be297c0ea85550a9e100413586b1045d02ae48d8ced01da22da054c01b15ad020600d841d0e221c2c2db893f01021e540898231047e092c13c8061180e1564738863d08763194312401b8ada147c08180a90462035c05980b1028a155c2af922513221b4c36b853901561bd43738adf11be2c641238d970035040e4ce80d781ae001442d851f0166112a06bc0d711e5039e00281ca81af147c0598e6308920c7c0a240cf84ba0e8c23b40b1933a119c0a2408da0563cc40a7907a80fb43744ad40138ef604e400280cb023a061403e83ed021e04e400280cb023a02cc009808d195602c466c408d99f6192c64e8139011a02c4666408d99f6192c0c2877b0076191c29b810880fb1dec0878139000a032c08e8185022e02cc0fd8cfb0026046c001808d027a0534067864b00fa2ec40738647155e165c36486d70a7211a406b89dc81cf33ec32585e71999033e09c810f000a032c08b811d0236004c059808d029a04f40c281fb1956033c66c80e71a62428c66240e799b233ec65586e919d617dc00280cb0892039a03ec3a300f9039e2f186150ac60d8a067c1850ef6000c3238aaf0b2e082c36486d70a7211a44ee80d7178102363bd818503f6232c001808d019e33343238aaf0b2e080c10586c90d9e1b4c36b853908d227740828bb101af09ac3cd839a819f327409c80b18af6179a046c77b030a07ec67d88cb0272192c65586e901620e8c06b8cd91d2a15ec04680cf198a118427d898b067d035e67e877b030a33ec4658139000600ec3238aaf0b2e080c61586c90d9e1b4c29c853708d228bc4ee8105198a09ac26b82d71dde402c25f84de819f33646558d31011a3312058c77b03f604e400280cb000633ec65586e9019e191c55782030d921b3c29c853b08d2183405840cf9956129466c808d198a34d40298d31082204843c784c30566040c37d8eeb01ae3d7a046c57b0b8e461c8fb85af0ab501f6002820b00021c1403e401382720014065811d030a232c08b810f02ae05240aa80b303f633ec3bd81e703da033c009855f1de6407c14081e080271dec67d80031de201d426184c1002634c413585d3011a40cc316900e819f1dec67d81e7000a07e474d81b30362206438581fd019e153c2308dcf0176039c0a380270ca207ca067c55d1a621b2436986d70a760414992808d019a033c79086910e360e0c6b141fd800601d426184c1002634c4013826b264a051c04680cd019e3ae20fcc1e70fca07e474d81b11032010a0fdc8af148d07e667d8f1f07063c3c2ac862b0c5a14e47a387b51e6d07b60018647155e11a42cb853b180e02cc1358cfb04ea0786779900d097e18b4818403b8ef600ec0c24139827227044da865719f5077e31d861483a304744fd40db891e036c77041018202157a0e7c40b0e3a0c5c118823d05c102b61d380ad12fd02a649480a880af015c4a340f5804203d20e5cc11168d0676015819c8393198c1ed41c7850e152a0e2c3a7181a02b605980ac8103093404080a880e30e8c3c240638cd601c403141bf961a2cc41d38b2c837b08dc50c41bb866a0f7492b406b927e01aa0d5c1ab01661fa45b641ab874e2e020d1c5371bbe1b7c3828e0d1a06068c2cb8c0d0ca6196467d8cef114e17f41df81f9069d068e29b88810346303423283ac8347194c32c8cfb062233ba0c3c0b3019606140c38cfa81af035c6d389f083372534535811d1529061e08e8138830b02cc527416d8f4e34c20b1c0b319f50486090859b1589048642480531bbe166c2cb816b02da08c411b8163069a04842cd84670f1e185c8ab416382c62e120b6c5370b360dac0878d3108ce1c745048b8482c7119c414412199120d9a085c33b22c503fe08b8a3e81f32bfc2cd89d0818b19ac038405780ca265202ac5370b7e34c48708b5c80a31674380403d807a014423f85f301fe36bc2fe8fe7097a015436482770c89015601e805508fe17bc2e785b1078a061a028cc9b00aa19ac02880c501f21b74499870500ae0d5c60f80ff80aa00f433585ef0b9e284207cc0f9074e018a07cc0f900aa0144424866b0f3d03e602a803d010a020c7c981b0818b14dc68f40a58242272202ac055007a17ba02bc0050309015633586a308fe0b5429583070d2636bc13b828300aa030433e405580aa03142ee405585ee30a2028c3a700aa018c02880ff00ae213a02ac0551b5e19ac07c84cf010211c405240f980aa00f42f7866b1b5e14342918a1080ab00f42f78e0f0cd61b7407c870b0216)))) (q (q (ReplayFast.packedGroup 6 0xb82037cd2300de3a4c0418ec480df129403786dd0dbe02cc00d885107e1035605980d4809f1b7c36e84750e1a013a076c6df0dc204d2075c01b1cb1037605489d0809f013c45240cb8166006c6918e271cb2382c49687a503e102ce139801b0dba1b6c3708e591d8a032c05980eb01ba03b411b8ceb063a0e8c5d840ed8036348c49682730dba1b6c762877b094a03ac06e82a10e4e1de413c8e590e1e1b7c38686e101da0ba41be81871d0e36141918135035237aa076c6dd0db602cc4cc40eb81d6006c14a40eb84e609e473b86db0166046a06ece0b04f239ba04dc01b0136350c69c82b51a7d035600d828e81330fec20f40879afa18b46b4407b85de099c65d401b80360264691401b80f6006c386875501aa021c45240d58dba1b7c00d847501a901ee00d81c50db61b7c06e8eab095e01ea06ec6df0036071436d84b90962169475340d58036071436d86df074a169474b84b71d9902661448e6e80df01bc7514087809e1422041c4b71a4501ee2d28ecc80df12c4762401b80de006c0018e7680df006c04380030106129413e82891c5e34ac72581691aa900d638e81aa8037129436d86df0dc2035400d827d05060a24075809901da04d403d8d651ad23584683803501ba053c03781210e420dfc93882611ae903b600d82891a4603546f580d501d61c3c0a7815501da06cc74d8d5a81db0354075814f1b5a1c3c36f86e11d360eea04cc70f0dbe1c343708df11a5604c40aa8db302523a6c04c40eb82923b1200dc0d50db639dc07580ed028e34646ee870f0dbe1c34370810902aa076400d809981f60262076c6db1cee1afc35d827f215a03b4733862d0c8a058a076c6db0dbe13045888e7281d71b6c73b80d5025a05240a280eb04fe42b40a68cfb022603b20a6c0b31ced052636d8146825b035436d8e77025a05140a3c0b313a104b609686bf0d7609fc26a87a0828b3774387870d1a3204240aa86330035035606a8e6e822718b43158e670a5239ea076c0d316aa044a06ac27d0842051407686bb0d86085462980d503aa0e6a0a2c27d028a1afc35d8203028e04b4322849912d9051e36d80a919f609f47628e270c5a18ac7518ec9060e14a43494145884203b435d86c304d215a41cd4019869a0062084c1091b3d04c60a782891a5504b635f86bb01a20592090c6db0dbe1b846d9807b1ab5046e34486ff1cf5044e35d86c3060a0e4a084cd19029e3772083c1f506d50416483846d04a6090c6d0897a82070d341b38b430e3a043c0b082310bf633ec7a786670ce22f3a07fc75310b21ab467d40f7835628fc072920b1961039607f81be81b72e1411b8acc81af491426240d59d2a097a067c44924f1030e1d380c1815233ea05bc0a9074e2e8a058c45f032502b6165824504d902ae3388c1880ab0d2c1e8400d80aa0032053c055247102962c985f508da00f4472819112b6169a050c0a7199202945f480a1111e316a053c0b312b21bd2052c3a719922b5c4d5857f191902860508005164902864d58f3d1919026e04d82b9057638da04dcdf9056e37f204cc48302690246421836f1775020609c8a270b0a07243258cfa80f702cc08c406ba2561a5c8764059821e041a02ac0a9074e2492023c3a30fc100e61d18352802300740088900801300e40048c9b07c2113402386ef019d002601c8343001100e61a186ab0d521c24061801c804f1dd401c4023a63e0ba2010c0230042009a01dc02d159e3ad201bce99042e01e2013c02d17ae04c2012cbc119b2458c52c401b9ae235cc389401780360f5c388870b0b6e0f7410980250a6e00dc00b87950bd222ec07e893f067e05b401484ed00aa18f42cc8597143e0b4c3bf85430d5646bc01382790152190c37f803b22f5009e0048058804b0f74388870b0b6e084c00d8599002e165c01283dd042624fc3bf8a1f0e220b6c07b8027239208c41eb870b0f2a16d45f18b310121016638886ab0b6a1a343bd8220804f47241eb856d05a608c438587110f2a09e4126824b0d5639c434785d90c86189404840258e221c2c2db87950dbe203c29c843f004a36641398f0c804b0f74388870b0b6e084c00d801705b6165c2cc893f0f2a203c60a802501ee0b4c118877f0d261a9c3bd9129010205bc677401b802e1c4438585b707ba084c00d85590a7214ec39280b711f1006e00b801b021e08c40f380a907ae1c2c38887951abe24ec1b58b2324162b3200dc01705a60b6c11887110e1616dc1ee877f127e084c1eb87950a6e268428a8d35143e1c9408787890ed2009c00d8add0dde0d1434989d306d63042013c70b0e221e542db8d351aa20f5c1d683791116268445282d3004e09e43558bf103461a3c05680990c862ffc4e98a1502a640fa013d1ad0e22229404d8c0c802f1c4438585b707ba1dfc49f821307ae1e5405580171bbe22ec2e88c430bd21cbc16f8d350562009c45140178e221c2c2db83d707ba24fc3bf80ab04261e5403580a501ee175408980a70b2e166449d80a100b20b1c03d8017239203b410781d503a617640e3827f072101ee076820f0182084c2cb893f238e01ec030880f2392176203dc027005604c48e4836d04fa05fa02cc2130bd2165c49f877f015601ec15981e705be0c241588015004e00ac8e3813120b247242178af30aba0a7402c879901b60bbc1db81cd01aa) (q (ReplayFast.packedGroup 6 0x33ba029c537240201a42904027800a001c00d8461008a04546988025004e24bc4cf800f000a1c1400e824902fa012c45d876d01b248043f14027800a001c00d8461008a0454382801d111e06b469880270faa1dc40be8afd1175009e447800500f1001e0078045111e118408a85710042001c22887d5004a009c3828d310a6e092422a8125034a375401688bb0a36192413592010922116481c8390804f223c2308045022a15c401080071dee03140028971004a174c1c291dd0992014c01390d12266443430b860f212a0a140b88b9080a70a2481c92290cf229bc24b81e8804300141d1801d0e0a174c1c28e74800f003c447857113a200942308045022a001400387051a6214dc029893313f2043c092819d034e1e7c016851b00de229c06680b900e61bfc02d8a8b0a7e43aa003c571111e00942308045022a174c1c2805700ca027c03d8dd5000e157c2ae80610d921b3c369826b0812190421a40078ae2223c2e98385000a011402b806500f6027c2308115021e04940d7879f005a024c0038cef08ee1d2c036828900422014769407b808a223c24b82f30d121bfc0d7812e80cb01144cf40578146267a012c00f008a45541cf888f00ca0284002870708c2011408a801d02d61814288808b004a015c4b84025835a274403d808109b2202c0124081955a161c54e407b974e2b4c5d64065911e00143838461008a045400e8d5700ca165c0b581ad00f301dc53581bf03962b4450689f280ef223c6ab859708c234c4087856d0a6e01e403b8bc10676009203ccaad14f2238c4f04077911e282426c8bb1078e213a039c10f19ea2e4c0d58b5315e229ca037c00f166e2acc6758ccd176228345238cf5110e2e12022c88f015219c467780a9111e0114087867500de2ad40028b4a80df00141b58b4a80db041c0e540458cea223c1cf80a90ce219b438884611a62157429786c90da61b5c67780450cf2489c37f4045870a02842d98d0102c2233414b91cf1505008605c8689008a18cc0028281092e008445f8a5f0cba3c9c0ad8313080a14940b5813e80d7203c60a40698fba076c2df404f8ca60712024c2730dde08b2019c449089e0c7c0e24031819e24ba00dc39f0b2e116a00ac86b001f012402780150ada1c3c36d86df0dc2003c09a88b5098a006c24c8033162225b40ac401b809e00542b680490dbe003c26286e121161b6c0e08158801f00c4024800f00361b6c36f870d0d4e00546c28b150ada05642f58a3500ee013c36e84c50a4e034c019807a809f00c4024800f097e27bc00d870d0d4a005436d86df0f0e1d4404c828100d639da024c04f001e00c435f86bb00920a04320404f838a00540278e67095a39da027c1c5002a013c73284b31ced00ce00786bf0d7609c200ac0151d7e00cc4c44049801e006c38686a70dba1b6c3bd8ec4806700c42608ea2802b39bc240800f13de00c414080990185003e0188e6f050e0054018803300361c34355800f0dba1b6c73786bf09861aec2608b0100f500ce0078015015200c400d86dd0e1e1b6c36f870d0dc201240348033097e384474e8545160e31bc11b8159152a01dc2f58a35010500ce00780690436012400a80a90062006c36e870f0db61b7c38686e113a204640ac81570aea2c1c63780771c2200cc6f882370406020c0cd40699d9a012600780491cde006c36e86bf0d761b6c38686ab00d219140094069850200c2024c00f002a02a401884bf1d7e3a4c70586dd0db61b7c2a2860f18dd003e0248ebf1d8a1b7c36d85a31cde0124018801500da1b8436f812b026a01a400785ee80db00c47378281002a02a435f86bb0e1e1b6c38681291b1213042618b01010e33ea024c56d002a00c400d870f0db61b7c38686e100de0ba4024813500da01dc0ac83810406026c1e185ea80931c3400d870f00de0ba436d86df00920e02037c6db0152274436e86df00de01e404080911aca183c0394091806215b400a86db0dbe1b8409a83e30256003c2f68158810300c42b680150e1e1b7c38686e102520f8c0958df102a236ca037c56d002a1c3c36d86df0e1a1b84037812907c62c4203cc0310ada005436f86e11af20f8c0958de302a23692037c0311cde0a042b680150152006c36e86bf0d761b6c36f870d0dc212fc3558645010233ec2f983e3010d012600d8d651ade0aec7aa4015802a07140548e6f0062006c36e870f0db61b7c38686e1050e3a640c182e9023203b40c78d651ade0aec140806f025204cc1aa4015815239bc018801b0e1e1b6c36f870d0dc203a414392d700f23a6400a804905d201bc0cd8137013501be386801b0e1e0ba436e86db025235946b78d791eaa183c15d8ab280d300c43a7803103ce01a400d86dd0d7e1aec36d870d09821aac580801302be04e2007ce6f00621aec361800f064900ce7678ecd1d56158410d40318062006c4aa40319a4600c401986db1bd63b140aa8146806700c469180eb01661b7c37080d51c4e37ac6c28da901f61e046d640318212348c03780eb01661b7c3708e270066361409a8031031a06a470581411a9d00ce01986dd0db601ee0098ec4806702cc71381091a4601bc0758627019600c40198d848063006c49686dd0dbe1b8409a8091031a06a415980311a9d00ce019807a822702a45e040318062369c1f94109803602cc14940838786) (ReplayFast.packedGroup 6 0x2a402882370016032c0418ebb015a00cc0ef4051802a01f201dc07700ba05942ab815709f5002e00a800a80730f2c1e4816102a20a5c610401f802a05aa00ec3d9209a47bc0ad8c3b17d50056041800500f600744ec80d3003e0544061853502c24654065801507d203ca00ac3d91afe007c0a8803901520a5c04185f9002a00ea00fc70707b2007c013c675004d007e01c801f01520d5c1e78083052e17e401dcde70195007e00e89d911120f6402b8051007606dc034801f00f201746248e69248a018426485a480d300744ec888907b200ec0da806d041201a2036c3d9079a0f2c15186d712da055c050403b803a276444483d9013a025c01d815700da0554040406d803a2764444809d0076055c04b8736807701e4050814f007501a60ab873680a30f641a8871f04aa03d41e7803b0546053c0b280a102be078c4b683b911410076034870707b2009c028801d019602cc061806d02ca028429187dd082e0f3416881b480db00e4054852f00ee02b42b7924a80d3007405980830196135c8c380c280a3054406e80b3030a030c2bd85e0808f0f648e783cd03c6361a01cc3d900d1007e0a881668023007c002807b003e011c002807100da0e8c0048039012a1a247f28e7d002100e601c800500da0dac67a80a70136048c06d404780a2011a038c01f00e20fdc002807b00da33d40624051800a007c03d801f00fe0cd41a18051065e01b467a813510ea2cca09ac0a91f6a1384053407f8bde001400f83a30836014403f82730dde317c057410180f601f411b81a280ff01b40808f1319ea026a028c01f000a0d0c18b806d012a014403d8cf50d3a028a028c3350071007e028801f075e001403f820b07be14640c1829f015d01fe00f83af000a01b409a8fdc80db01fc036800504ad01b610585ef033a043c10583df036605840ee89d90a320e8c3f0818b0a4602bc362871503fe4a8403641a3810601f415e80c4833b0f7c105834324dd066e1d1800880ff043c0cd801f01ba0e8c03f8005032101fe00f823b04160f7c74c81b31d3601fa0cdc01f0b2e47cc002819101b9064e1d180af00121a2473e419180f6045c049418f825e03120c4c10f030f01dc2ac41858166171c061418180ee01ba0bfc4bb038905ee24281c482f3121c0e24175895207120b8c57f038905be2bb81c482db19640e241698b5613c2050c5bf0141059e2e080a082cb170c050416382ea02820afc4e90141056e27380a082af173c05041558ba202820a9c181014105460bd80a0829f14f4050414d8e0a028207fd20501fd01b6383806c814b0e9c0524009800a0022031c3a700c5052634081c4828f17d40604145981203720a1c00500f5050622781c4827f04245a7413981da08dc544413786ca01ea099ce63010503e62b691fb01f100de46a80df006d04360bc80a081bf0314039c05900f500de03d8083121e02a42fc8073004a0314065836506ce08c4087833901be0a5c6f392e3006e0282039c08301860d5c03980a1021a04c629a919f019504be2d480dc825b3d84050412b83d60372094c2371d5202a2085c1ef021502a60548cee804b02a401240218152008206dc0a901b5040e054810281ff02a407f4125815206b2090c0a903d1046e05481f4823302a4860411581520622086c0a907090426054893a820f02a454141018152211207dc0a9118503de054892681df02a45a940ed81522bd2075c0a9147d03a60548a5881cb02a456840e181522c1a06cc0a91529035e0548ac081ab02a455640d381522f12067c0a91a05032e0548c40818b02a45cb40c3815232ba059c0a919b902b60548c80814f02a453940a381522e4a04fc0a916cd026e0548862813302a4503409381522972048c0a913e502360548a30810f02a4514408381523402005c0a90016291467740818b5a034a03ec0a9158901ee0548b4a80f30b6405040778a6e028201bc161006d01d669880a08093012420640738a6e1f7a037c5bd0141017645d80a080930fa402440378f1e34c2017c0730e120f7c19a82e126260ba404e8b2f13b2017401b810d01c20a3441b87050d9e106401785030fee035a02ec0730e120f7c19a82e126260ba404e8b2f0566101c3a1829f0e7e0174177806f01de109c4748cf1064e029a037c705080e106437d802f0e6230c4455928f0b9a01ba039c70907be070c142827b099a0a1c21584230c7e089c0a187cc80df144c053406d8da227b471d40698e0e21a2032cedb06ae1c1c0568c1e80c3129c26381c480b70e9c0548ba680b31c7467a823100b1003e00787b680af003c43f4053801e1f4a022c00f1499009e0078712804b2d2c1a68b96803b003c443401b9e2e41b40a79016800f02a42308045022a223c00280070036009c2e98385004a0e8c73a801c804b0014003801b111e009c1c285d313a211840d68213004a157c7de856d0bc60392012c005000e006c4478027035a11840228511004a274402581010ada0e1400285e301ed009e00280070036181444789d1004a118402281150e0a34c4124801d017e06b410980270d8e1bbc4fb8b4b00a6256c03b405388c234c429b8ec109ca014c6ab856d00ae03f4416851b0b8a033424882b100fa1bfc510904720f241b449d83b5242206aa02bc461022a001445e88f900ea012c3ea86890dfe41a4843808d0c1e))) (q (ReplayFast.packedGroup 6 0x6402b8001001a003c00b80b3000a009403d80cb06ce043c5578449154e020a00cc0570002003400b80b3000a01ec2cb805b0189005e00980c301ba15ec5da400d801a397c03e80830286003c05480cb028200fa008c0510025003606e800f001a02a406180cb019e05c40a0816d02fd003e008800500f60024007804900a9004e00480d28023001406e800f015201ec03e81911f69003e0a1805706c202a4062802500b220c403e400d802e015c0a1806f001a0d8406f400d8002005c037800d02860d8401b8481002e01bc006801100020f940048bd700ae003c13986ef14964674786889b1212299a007c001028601c4007853908ae477c2ae400f8002003434480950152050c0418071006201dc67a810f0026003c2ae4011801a01bc0a18361002e000401b800d0152020c06180cb0166033c532816d00210036000801700de006401386470152157422480c302f605e408a800901a603740a1807107ca017c72f80cf02da1c7411a823919ea0444006879301e2398c34c83eb0d05009e03891df028500660a1807123be000400b806f031a1b3c09f80cf07ca02a400c816d004e02a403980ca803302a400080770a5e030c0388143000e2abc06584490176020c2b280191cc501ce0a0813280e3005c02b80c480df005c02b80c500fa01e40a1405b831233d200bc009002e0124002807b00ab063c0494051800a00e6049803581ba07ac26c8c090395005e01a80170152008404d8033812601f4065808f0042002406983e90152000401980b324fe0a5c3b78161076a00140628055026d00d600b80090152000406980cb0126008401a803323ea02ca010c07d004202a201ac09b0151008611b8142802f00d400b8020806b00d400b80a90072035c5f380e68073005c01a807d001246240694035802e000400380a902da05d4010800501ce046c0ef402181520b245cc867909a2491c04140178002001c054801702da397c0674017801201240628009000a01ec00b812f0131005e24080210182001403d8001000e005c1f480c3012609cc56a80dd027a045c0f5817102b9005e01c8109090200840608001006a037400b82328073001402d807a806b0024024830f04e610143218e5f0171008600080070229004600080770b76003e2248e628013004401a86ef001206ec1284009874600d437780010072053403b8021030200240a5852b0106003c5d440218112008201cc3a3030a02d473a80af000644ca01ac19b012a03dc0c94031810605a40c280b522e2135c065402f805a054c04e401580ee0202004c0cd23fd0006002807b0002024c00480ad006a047c6bb80b2801300040568035011a047c07a4001807200540628be5007200c419a847913b20024017836100010026018800901fe020a01cc031002200e400486950062007c037805101f6048a028c0ef00a101be004869500db02540904051803e031201cc05701aa037458e871d013d002600483a3006100d60088030801300c400480ce806300d402880e700da00e401a8051023233d401880a280db00d401c805101d2039c06b81450225016e33a81ce80a302b40288039015a016c0a1809321ca031202dc0390126016c0658005006a00c403680a900f606f403e406d800a00e40568035006215ac061807b074a2fd202dc0ad006a00e4036405180720264028805a80db024c03680c521ca050a036c0d3006201f418e808f057e0a5c1ab877d07d23cbc1e8927700f500e6036806f01a602b4065807100fa020c3be83e900e603141ec8357007101ce069807100fa020c18e83b1057a08c4002807b0202036c05440718092031400280ef00f501be002806f00e6020c002806f00da01f414c807b00e2034c094918480e301c4041406f80160312036c0cf006b02b4002803500f5014671e80dc806b01b4002803501ca02dc037805a806b02b4002807b010e00d462a80cb08a6243c0544035800a021c04880a701b200d402840a787b2040a01ac0a7007a00d2053c0a901ba04747da405180a21c7405340d9889208c46ae80d5815208dc03e409180fa177c00f8449012208c411b8d5d015102460128364810f397c0438091089201f400280d500f603f40494091810e00f405484531cbe001406e8257012200f405489fd06d615b44328138812303b4048905b03d6475206ac005037e03ac06a9299213e02a41188d5c810f397c00280d9010e051407041038e0e23c402b40fd823e042a03fc01f00fd03d60ac89fc8103020404e405380a633d2079c16109a20592077c8f501b9036e14c8ab902061f240604053821e014a05dd19f010501be79e80dc80a701bc02940a182c2171402e406f821e01dc0c3855d0ada112427f84f9032a13440758a6300dd014e2f385e500a502760b288ff0141014e03b914a8093014c018c3570062005405480d30126020c1eb809d052e23340248094813b0054069809d0125012606e81eb009100c6018814280cb03a440d8112806300c42a1805300c900c600a8093006202b2032c0ad019e020c00a809301a60d5c03280c115720a5c04ecab107d204ac206409b9b56020a04bc31d00f9020607e884d024e04ea03fccf5014e06ac0778af1014501e670e80a880e317ec060406d83a2037202bc01500ae05aa034c08902c9018605d820302e6395a02bc00500f6) (q (ReplayFast.packedGroup 5 0xc0078001001a01dc0058013021a19946e380030026058c0038001001a01dc005806300f600240088019002e043c03f80dc802f000403a81b9163e005a00cc003000200340088013033e061c03a84670b4d005e00680010f4e176c0c040118002000c03b800b001a004c08686650022003c30f40118002000c00980070022005c0c384dd0be5005e0008013000601dc74d80dd000e0024008800d0016018c0078017041217a40cf81a1030201d460a84ed06ba03441568349019201f200bc013002e06e40008555001a003c00180770016004c08680e2802f00040018077021a003c006800b000e010c0d28075182a11cc0168d83051e08a43a240138006001c008800f0002003403b800b00c601740b2809d02be1c8c01580290162155c15793250e22123406e81b51caa010c6ca8197012a041c00d4011800201dc004804507b2007c096815100c2163401d81570bd2059472b8c1d003a02f4023400f800200340078c15021e08c41b5807a801f00040018077000e003c086809c801f0004006800300ee25ec005c08500d1001e0008003001a11b418c800b060204140068001063211b418080771a5a3a2433880070056056c2fa8041018d002e006800101560034000800300ee34b405f80dd00d6002c007867108da0c6400380091d321dc453f817d009602f4567863902920fa404b806480170534006800100120f9c5ba4003801601f4008801700f6004c0018001001a018c0a2808c802f002c03e80cf0186032c26c81e7010607942e285ef0309004e29a800d007a06140094011801601f4061800d0022061401e9189019d004e05d80ca802304c4041400b801e002c03e400f801a0294000400b801e0044005803501d1004600680010026004411888710182366c04140138002001c006804f028d004618e800d00020b0c04580aa801f003400080c5001e00f407b80c3030a018c29a88770125003e062800d000201ec38e8231032e01b2006c00f0012000406180cb002e00640598125001a00442f2807d00920014062805300f5003600c80b3002e024c004800101860034009802100fa012406281f700ee008c03a8557021e03e4050907c80470004004802100fa012406280170126006405980c3001e032c0fb80770026290c18b866f089200940458e410d52008c1f782e4804b1dbc07984fc80430acc00b800900320494049800f0196004c20680331b15006600b8093001e032c006801300020fb418f81e700320314206802500fa0084047927f076a0662012ce5f002e024c004801100fa012400280c5025e01ea008c017002100660048049004202a4224809a802f) (ReplayFast.packedGroup 2 0x1d3800501ba000c03d800900920314000819119e90006000800d000601340334003800a0024069800d000600f4007803900f9000e0018007001e004400580c30166024c0b7905e8017000403b800b001a30fc50786010bfe05dc800802f00290046007807d0166024c50680ce801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38708 : (runProg 6 (evenMask 217) (s38708,get4 s38708 0) p38708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h63 h64 h76 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38708 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4112,Z7196,(R u1 Z5 1)⟩,⟨Z787,Z4979,Z787,Z787⟩,⟨(R u91 Z1590 91),(R (R Z5701 u63 63) u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2542 121),(R Z6362 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4478 u107 107),Z7483,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),Z5256,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1765,(R (R Z5788 u63 63) u127 127),Z1765,Z1765⟩,⟨(R Z2850 u63 63),Z6576,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4680 u117 117),(R (R Z7724 u40 40) u104 104),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),Z5377,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1956,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1956,Z1956⟩,⟨(R Z3120 u128 128),Z6789,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z644,(R (R (R Z4848 u63 63) u76 76) u127 127),(R Z7851 u116 116),Z644⟩,⟨(R u91 Z1374 91),Z5570,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2252,Z6146,Z2252,Z2252⟩,⟨Z3613,(R (R Z6987 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4260,(R Z7254 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z5015,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1649,(R Z5734 u117 117),Z1649,Z1649⟩,⟨(R Z2610 u116 116),Z6422,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z292,Z4530,Z7553,Z292⟩,⟨Z1049,Z5289,Z1049,Z1049⟩,⟨(R Z1816 u107 107),(R (R Z5807 u107 107) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2908,Z6632,Z2908,Z2908⟩⟩,⟨⟨Z462,(R (R Z4728 u63 63) u127 127),(R Z7756 u28 28),Z462⟩,⟨Z1202,Z5394,Z1202,Z1202⟩,⟨(R u71 Z2016 71),Z6008,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,(R Z6845 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z680,(R (R Z4873 u76 76) u107 107),Z680,Z680⟩,⟨(R u91 Z1424 91),Z5609,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6196 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3962,(R Z7036 u116 116),Z3962,Z3962⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4302,Z7295,(R u1 Z45 1)⟩,⟨(R u84 Z892 84),(R (R Z5041 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),(R (R Z5752 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),Z6468,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4580,Z7631,(R u71 Z324 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5310,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1853,(R Z5833 u117 117),Z1853,Z1853⟩,⟨(R u121 Z2952 121),(R (R Z6676 u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z515,(R (R Z4775 u76 76) u107 107),Z7784,Z515⟩,⟨(R u84 Z1225 84),(R Z5412 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2131 u107 107),Z6056,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3427,(R (R Z6875 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R Z4895 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1481,Z5650,Z1481,Z1481⟩,⟨(R Z2345 u110 110),Z6252,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z4020 u76 76),Z7083,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4412,Z7392,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z938 u20 20) u27 27),Z5197,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1749,(R Z5770 u117 117),Z1749,Z1749⟩,⟨Z2735,Z6532,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),Z4622,(R (R Z7673 u40 40) u104 104),(R u7 Z342 7)⟩,⟨Z1124,Z5358,Z1124,Z1124⟩,⟨Z1897,Z5855,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6726 u40 40) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,(R Z4797 u76 76),(R (R (R Z7825 u40 40) u104 104) u116 116),Z599⟩,⟨Z1288,Z5530,Z1288,Z1288⟩,⟨Z2194,Z6110,Z2194,Z2194⟩,⟨Z3501,Z6911,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1544 126),(R Z5678 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6316,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4072,(R Z7134 u28 28),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4200,(R (R Z7210 u40 40) u104 104),(R u1 Z16 1)⟩,⟨Z799,(R (R Z4990 u63 63) u127 127),Z799,Z799⟩,⟨Z1614,Z5705,Z1614,Z1614⟩,⟨Z2560,Z6380,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4486,(R Z7502 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5267 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1771,(R Z5793 u107 107),Z1771,Z1771⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6584 u40 40) u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4692 u63 63) u127 127),(R (R Z7739 u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R (R Z5381 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5960,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3197 126),Z6810,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z650,(R (R Z4859 u76 76) u107 107),Z650,Z650⟩,⟨(R u91 Z1384 91),(R Z5577 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2256,Z6154,Z2256,Z2256⟩,⟨Z3649,(R Z6997 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4272,(R (R Z7267 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1657 u128 128),(R Z5739 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2619,(R (R Z6432 u40 40) u104 104),Z2619,Z2619⟩⟩,⟨⟨Z296,Z4548,Z7572,Z296⟩,⟨Z1070,(R Z5294 u117 117),Z1070,Z1070⟩,⟨Z1821,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1821,Z1821⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6644,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z483,(R Z4734 u76 76),(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),Z483⟩,⟨(R u84 Z1209 84),Z5398,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2022 71),Z6020,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R (R Z6851 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z689,(R Z4881 u76 76),Z689,Z689⟩,⟨(R u84 Z1431 84),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2294 u76 76),Z6208,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3984 u76 76),Z7049,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4312 u63 63) u127 127),Z7314,(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R (R Z5046 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,(R (R Z5757 u107 107) u117 117),Z1712,Z1712⟩,⟨Z2665,Z6484,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4587 u63 63) u127 127),(R Z7641 u116 116),(R u71 Z328 71)⟩,⟨Z1105,Z5334,Z1105,Z1105⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5837 u63 63) u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2956 121),(R (R Z6686 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z547,(R (R Z4780 u76 76) u117 117),Z7799,Z547⟩,⟨Z1232,(R (R Z5416 u63 63) u127 127),Z1232,Z1232⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6072,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3445,(R Z6881 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4899 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1495,Z5661,Z1495,Z1495⟩,⟨Z2403,Z6268,Z2403,Z2403⟩,⟨(R Z4030 u76 76),(R (R Z7090 u40 40) u104 104),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4430,Z7410,Z141⟩,⟨(R Z943 u27 27),(R Z5204 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1753,Z5774,Z1753,Z1753⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6544 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4633 u117 117),Z7682,(R u71 Z365 71)⟩,⟨Z1128,Z5363,Z1128,Z1128⟩,⟨Z1908,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1908,Z1908⟩,⟨(R u57 Z3032 57),Z6744,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z618,(R Z4824 u76 76),Z7831,Z618⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5550 u63 63) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2208,Z6118,Z2208,Z2208⟩,⟨Z3519,(R Z6922 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z768,(R Z4943 u107 107),Z768,Z768⟩,⟨Z1553,(R (R Z5686 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2487,Z6328,Z2487,Z2487⟩,⟨Z4082,Z7145,Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4220 u107 107),Z7227,(R u65 Z20 65)⟩,⟨(R Z806 u76 76),(R (R Z5001 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5713 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6394 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z268,(R Z4498 u117 117),(R Z7525 u28 28),Z268⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5273 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1790,(R Z5797 u107 107),Z1790,Z1790⟩,⟨(R Z2876 u127 127),Z6608,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z443,Z4702,(R Z7747 u28 28),Z443⟩,⟨(R u71 Z1174 71),(R Z5385 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5976,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z3208 126),(R Z6816 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z654,(R Z4863 u76 76),Z654,Z654⟩,⟨(R u91 Z1388 91),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2260,Z6168,Z2260,Z2260⟩,⟨Z3756,Z7003,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4286,Z7274,(R u1 Z36 1)⟩,⟨Z864,(R Z5027 u107 107),Z864,Z864⟩,⟨(R u1 Z1666 1),Z5744,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,(R Z6444 u116 116),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z306 7),(R Z4556 u107 107),(R Z7594 u28 28),(R u7 Z306 7)⟩,⟨(R Z1075 u117 117),(R Z5299 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1828,Z5821,Z1828,Z1828⟩,⟨(R u57 Z2941 57),Z6652,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4746 u76 76),(R Z7765 u28 28),(R Z487 u76 76)⟩,⟨(R u84 Z1215 84),Z5403,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2086 57),Z6032,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3382,Z6862,Z3382,Z3382⟩⟩,⟨⟨(R Z700 u110 110),(R Z4887 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1447,Z5641,Z1447,Z1447⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6224,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R Z4000 u76 76),(R (R Z7063 u40 40) u104 104),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4384,(R (R (R Z7357 u28 28) u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),(R (R Z5050 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1726,Z5761,Z1726,Z1726⟩,⟨Z2671,(R Z6496 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z332 71),(R Z4600 u107 107),(R Z7649 u28 28),(R u71 Z332 71)⟩,⟨Z1112,Z5350,Z1112,Z1112⟩,⟨Z1871,(R (R Z5846 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R Z6704 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z553,(R Z4787 u76 76),(R (R Z7808 u40 40) u104 104),Z553⟩,⟨(R u121 Z1268 121),(R Z5517 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,(R (R Z6084 u40 40) u104 104),Z2166,Z2166⟩,⟨Z3470,(R Z6891 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1499,Z5665,Z1499,Z1499⟩,⟨Z2431,(R Z6288 u116 116),Z2431,Z2431⟩,⟨(R Z4042 u76 76),Z7112,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4448,(R Z7450 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z950 84),Z5227,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1757,(R (R Z5778 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u126 Z2815 126),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z387,(R (R Z4646 u63 63) u127 127),(R (R Z7695 u28 28) u116 116),Z387⟩,⟨(R u7 Z1137 7),(R Z5369 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1922 u117 117),(R Z5863 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3071,(R (R Z6759 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z625,(R (R (R Z4837 u63 63) u76 76) u127 127),Z7841,Z625⟩,⟨Z1331,(R (R Z5555 u107 107) u117 117),Z1331,Z1331⟩,⟨Z2244,(R Z6130 u28 28),Z2244,Z2244⟩,⟨Z3525,(R Z6936 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z775,Z4949,Z775,Z775⟩,⟨(R Z1577 u63 63),Z5693,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6342 u116 116),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z4094,Z7159,Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4236,(R Z7238 u28 28),(R u65 Z24 65)⟩,⟨Z811,(R Z5008 u117 117),Z811,Z811⟩,⟨Z1638,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1638,Z1638⟩,⟨Z2596,Z6408,Z2596,Z2596⟩⟩,⟨⟨Z288,Z4516,(R Z7530 u28 28),Z288⟩,⟨Z1032,(R Z5280 u107 107),Z1032,Z1032⟩,⟨Z1797,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1797,Z1797⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6616,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z453,(R Z4716 u117 117),(R (R Z7752 u28 28) u116 116),Z453⟩,⟨Z1184,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1184,Z1184⟩,⟨(R u7 Z1993 7),(R Z5990 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3320,(R (R Z6834 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1392 91),Z5593,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2280,Z6184,Z2280,Z2280⟩,⟨Z3825,(R Z7025 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4294,(R Z7281 u116 116),(R u1 Z40 1)⟩,⟨Z884,Z5034,Z884,Z884⟩,⟨(R u65 Z1694 65),(R Z5748 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6452,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),Z4568,(R (R Z7613 u40 40) u104 104),(R u71 Z319 71)⟩,⟨Z1082,(R (R Z5306 u63 63) u127 127),Z1082,Z1082⟩,⟨Z1838,(R Z5828 u117 117),Z1838,Z1838⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6666 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z491,(R (R (R Z4750 u63 63) u76 76) u127 127),Z7776,Z491⟩,⟨(R u84 Z1221 84),(R (R Z5407 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2117 121),Z6046,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,(R (R Z6869 u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z704 u110 110),(R Z4891 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5646 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2336,Z6236,Z2336,Z2336⟩,⟨(R Z4010 u76 76),Z7076,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4400,Z7364,(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z5054,Z909,Z909⟩,⟨Z1741,Z5766,Z1741,Z1741⟩,⟨Z2678,(R (R Z6514 u40 40) u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z336 7),(R Z4614 u107 107),Z7663,(R u7 Z336 7)⟩,⟨Z1118,(R Z5354 u107 107),Z1118,Z1118⟩,⟨Z1888,Z5850,Z1888,Z1888⟩,⟨(R u121 Z2964 121),Z6717,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z561,(R Z4793 u76 76),(R Z7817 u116 116),Z561⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5523 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2185 u110 110),Z6100,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3488,Z6903,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z742 71),Z4931,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1536 126),(R Z5674 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2451 u127 127),Z6304,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z4056,(R Z7130 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4467 u63 63) u127 127),Z7460,(R Z189 u76 76)⟩,⟨(R u84 Z998 84),Z5245,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1761,(R Z5784 u117 117),Z1761,Z1761⟩,⟨Z2825,(R (R Z6564 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z405 1),(R Z4660 u117 117),(R (R Z7707 u40 40) u104 104),(R u1 Z405 1)⟩,⟨(R u7 Z1145 7),(R Z5373 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z5867 u63 63) u127 127),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z6774 u40 40) u104 104),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z632,(R Z4843 u76 76),(R (R (R Z7846 u40 40) u104 104) u116 116),Z632⟩,⟨Z1339,(R Z5562 u117 117),Z1339,Z1339⟩,⟨Z2248,Z6138,Z2248,Z2248⟩,⟨Z3550,(R Z6972 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z780,Z4972,Z780,Z780⟩,⟨Z1581,(R (R Z5697 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u57 Z2512 57),Z6354,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4102,(R Z7168 u116 116),Z4102,Z4102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,Z7198,(R u1 Z6 1)⟩,⟨Z788,Z4983,Z788,Z788⟩,⟨(R u91 Z1591 91),(R Z5702 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2547 121),Z6368,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4480 u107 107),(R Z7486 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1766,(R Z5789 u107 107),Z1766,Z1766⟩,⟨(R Z2851 u63 63),Z6578,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4686,Z7727,(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R Z5378 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,(R (R Z5872 u63 63) u127 127),Z1957,Z1957⟩,⟨(R (R Z3123 u116 116) u128 128),Z6794,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z646,(R Z4854 u76 76),(R Z7852 u116 116),Z646⟩,⟨(R u91 Z1375 91),(R (R Z5571 u63 63) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2253,Z6148,Z2253,Z2253⟩,⟨Z3642,(R Z6990 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4264,(R (R Z7255 u28 28) u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z5016,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1654 u128 128),Z5736,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2611,Z6424,Z2611,Z2611⟩⟩,⟨⟨Z293,Z4536,(R Z7555 u116 116),Z293⟩,⟨Z1051,Z5290,Z1051,Z1051⟩,⟨(R Z1817 u107 107),(R Z5809 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z6634 u40 40) u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z472,(R (R Z4730 u63 63) u127 127),(R (R Z7757 u28 28) u116 116),Z472⟩,⟨(R Z1203 u20 20),Z5395,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z6010 u40 40) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,(R (R Z6846 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z681,(R (R Z4874 u76 76) u107 107),Z681,Z681⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5615,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6200,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3974 u76 76),(R Z7043 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4304,(R Z7297 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),Z5042,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),(R Z5754 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),Z6470,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4584,(R Z7633 u28 28),(R u71 Z325 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5311 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1859,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1859,Z1859⟩,⟨(R u121 Z2953 121),(R (R Z6680 u40 40) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4777 u76 76),Z7791,(R Z519 u27 27)⟩,⟨(R u84 Z1226 84),(R Z5413 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨Z3428,(R (R (R Z6876 u40 40) u104 104) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),(R Z4896 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,(R (R Z5651 u63 63) u127 127),Z1485,Z1485⟩,⟨(R Z2346 u110 110),(R Z6256 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z4024 u76 76),Z7084,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4416,(R Z7395 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z5198,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1750,Z5771,Z1750,Z1750⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6536 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z361 71),Z4624,Z7674,(R u71 Z361 71)⟩,⟨Z1125,(R Z5359 u117 117),Z1125,Z1125⟩,⟨Z1898,(R (R Z5856 u63 63) u127 127),Z1898,Z1898⟩,⟨Z3018,(R Z6738 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z605,(R (R (R Z4798 u63 63) u76 76) u127 127),Z7827,Z605⟩,⟨Z1296,Z5540,Z1296,Z1296⟩,⟨Z2202,Z6112,Z2202,Z2202⟩,⟨Z3503,(R (R Z6912 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4936 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1545 126),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6318,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4074,(R (R Z7135 u28 28) u116 116),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4204,Z7221,(R u1 Z17 1)⟩,⟨Z800,Z4997,Z800,Z800⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5706 u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2564,(R (R Z6382 u40 40) u104 104),Z2564,Z2564⟩⟩,⟨⟨Z247,Z4490,Z7506,Z247⟩,⟨(R u84 Z1017 84),(R Z5268 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1773,(R Z5794 u107 107),Z1773,Z1773⟩,⟨(R (R Z2873 u117 117) u127 127),Z6592,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4695 u117 117),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R Z5382 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5964,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3199 126),Z6811,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z651,(R Z4860 u76 76),Z651,Z651⟩,⟨(R u91 Z1385 91),Z5578,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2257,Z6160,Z2257,Z2257⟩,⟨Z3663,(R Z6998 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4274,Z7271,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R (R Z5020 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1658 u128 128),Z5740,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2620,Z6436,Z2620,Z2620⟩⟩,⟨⟨Z297,(R (R Z4550 u63 63) u127 127),(R Z7590 u28 28),Z297⟩,⟨(R Z1072 u117 117),Z5295,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1822,(R Z5814 u107 107),Z1822,Z1822⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6646 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z484,(R Z4740 u76 76),(R (R (R Z7762 u28 28) u40 40) u104 104),Z484⟩,⟨Z1210,(R Z5399 u117 117),Z1210,Z1210⟩,⟨(R u71 Z2023 71),(R Z6022 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R (R Z6858 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z690,(R (R (R Z4882 u63 63) u76 76) u127 127),Z690,Z690⟩,⟨Z1433,(R (R Z5631 u63 63) u127 127),Z1433,Z1433⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨(R Z3986 u76 76),Z7056,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4372,Z7337,(R u65 Z66 65)⟩,⟨(R u84 Z902 84),(R Z5047 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1718,(R Z5758 u107 107),Z1718,Z1718⟩,⟨Z2667,(R Z6486 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4588 u63 63) u127 127),(R Z7646 u28 28),(R u71 Z329 71)⟩,⟨Z1107,(R Z5336 u117 117),Z1107,Z1107⟩,⟨(R Z1868 u116 116),(R Z5839 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2957 121),(R (R Z6688 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z548,(R Z4781 u76 76),(R Z7801 u116 116),Z548⟩,⟨Z1235,(R (R Z5417 u63 63) u127 127),Z1235,Z1235⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6076,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3446,(R Z6883 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1496,(R (R Z5662 u63 63) u127 127),Z1496,Z1496⟩,⟨(R Z2425 u63 63),Z6272,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨(R Z4032 u76 76),(R Z7097 u28 28),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4432,Z7428,(R Z162 u20 20)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5206,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1754,(R Z5775 u117 117),Z1754,Z1754⟩,⟨(R u126 Z2809 126),(R Z6546 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4636 u117 117),(R Z7687 u116 116),(R u71 Z366 71)⟩,⟨Z1129,(R Z5364 u107 107),Z1129,Z1129⟩,⟨Z1919,Z5860,Z1919,Z1919⟩,⟨(R u121 Z3046 121),(R Z6754 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,(R (R (R Z4825 u63 63) u76 76) u127 127),(R (R Z7833 u40 40) u104 104),Z620⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5551 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2212 u171 171),Z6120,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3521,Z6926,Z3521,Z3521⟩⟩,⟨⟨Z770,Z4946,Z770,Z770⟩,⟨Z1555,(R Z5689 u117 117),Z1555,Z1555⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z6330 u40 40) u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z4084,(R (R Z7147 u40 40) u104 104),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4224,(R Z7228 u28 28),(R u65 Z21 65)⟩,⟨(R Z807 u76 76),Z5002,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1634,Z5715,Z1634,Z1634⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6396 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z270,Z4506,(R Z7527 u28 28),Z270⟩,⟨(R (R u84 Z1021 84) u116 116),Z5274,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1791,(R (R Z5798 u107 107) u117 117),Z1791,Z1791⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6610 u40 40) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z446,(R (R Z4708 u63 63) u127 127),(R (R (R Z7749 u28 28) u40 40) u104 104),Z446⟩,⟨(R u71 Z1175 71),(R (R Z5386 u107 107) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6818,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z657,(R (R Z4864 u76 76) u117 117),Z657,Z657⟩,⟨(R u91 Z1389 91),Z5584,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2261,Z6172,Z2261,Z2261⟩,⟨Z3821,(R (R Z7017 u40 40) u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4288,Z7275,(R u1 Z37 1)⟩,⟨Z869,(R (R (R Z5028 u63 63) u107 107) u127 127),Z869,Z869⟩,⟨(R u1 Z1672 1),Z5745,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,Z6446,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z316 7),Z4560,(R (R Z7595 u28 28) u116 116),(R u7 Z316 7)⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨Z1832,(R (R Z5822 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u57 Z2945 57),(R (R Z6654 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4747 u76 76) u117 117),(R (R Z7766 u28 28) u116 116),(R Z488 u76 76)⟩,⟨Z1217,(R Z5404 u117 117),Z1217,Z1217⟩,⟨(R u57 Z2089 57),Z6036,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,Z6863,Z3384,Z3384⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4888 u63 63) u76 76) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1459,(R (R Z5642 u63 63) u127 127),Z1459,Z1459⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6226 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨(R Z4002 u76 76),Z7067,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4388 u107 107),(R Z7358 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R Z5051 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1729,Z5763,Z1729,Z1729⟩,⟨Z2672,Z6500,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z333 71),(R Z4602 u107 107),(R (R Z7650 u28 28) u116 116),(R u71 Z333 71)⟩,⟨Z1113,(R (R Z5351 u63 63) u127 127),Z1113,Z1113⟩,⟨Z1873,(R Z5847 u117 117),Z1873,Z1873⟩,⟨(R u121 Z2961 121),Z6708,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z555,(R Z4789 u76 76),(R (R Z7809 u40 40) u104 104),Z555⟩,⟨(R u121 Z1270 121),Z5519,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z6092,Z2171,Z2171⟩,⟨Z3471,Z6895,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),Z4921,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1530 126),Z5670,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6292,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨(R Z4044 u76 76),(R Z7118 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4452,(R (R Z7451 u28 28) u116 116),(R u84 Z179 84)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5233,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1758,Z5780,Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R Z6554 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4648 u63 63) u127 127),(R Z7696 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5370,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1923 u117 117),(R Z5864 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6760,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z628,(R Z4839 u76 76),(R (R Z7843 u40 40) u104 104),Z628⟩,⟨Z1336,(R Z5557 u107 107),Z1336,Z1336⟩,⟨Z2245,(R Z6132 u28 28),Z2245,Z2245⟩,⟨Z3545,Z6940,Z3545,Z3545⟩⟩,⟨⟨Z777,Z4950,Z777,Z777⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5694 u117 117),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6344 u116 116),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z4096,(R Z7161 u116 116),Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4240 u117 117),(R Z7251 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,Z5730,Z1640,Z1640⟩,⟨Z2605,(R Z6412 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z289,Z4524,Z7533,Z289⟩,⟨Z1044,(R (R Z5281 u107 107) u117 117),Z1044,Z1044⟩,⟨(R Z1813 u107 107),(R (R Z5803 u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6620,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z454,(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7753 u28 28),Z454⟩,⟨Z1196,Z5390,Z1196,Z1196⟩,⟨(R u7 Z1995 7),(R Z5992 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,(R Z6842 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4869 u76 76) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1393 91),(R (R Z5597 u63 63) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2282,Z6188,Z2282,Z2282⟩,⟨Z3854,(R (R Z7028 u40 40) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4296,(R (R (R Z7285 u40 40) u104 104) u116 116),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R (R Z5035 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,(R Z6456 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),Z4570,Z7615,(R u71 Z320 71)⟩,⟨Z1088,(R Z5307 u117 117),Z1088,Z1088⟩,⟨(R (R Z1839 u40 40) u164 164),Z5829,(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨(R u121 Z2949 121),(R Z6668 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4768 u76 76),(R (R Z7777 u40 40) u104 104),(R Z492 u76 76)⟩,⟨Z1222,Z5409,Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6048,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z6871,Z3413,Z3413⟩⟩,⟨⟨Z705,(R Z4892 u76 76),Z705,Z705⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5647 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2339,Z6240,Z2339,Z2339⟩,⟨(R Z4012 u76 76),Z7078,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4404,(R (R Z7378 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R (R Z5055 u63 63) u127 127),Z910,Z910⟩,⟨Z1743,(R (R Z5767 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2680,(R (R Z6516 u40 40) u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4617 u63 63) u107 107) u127 127),Z7667,(R u7 Z337 7)⟩,⟨Z1119,Z5355,Z1119,Z1119⟩,⟨Z1893,(R (R Z5851 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6719,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z564,(R Z4794 u76 76),(R (R Z7818 u40 40) u104 104),Z564⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5525,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2186,Z6102,Z2186,Z2186⟩,⟨Z3491,Z6905,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z745 71),Z4932,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1539 126),(R Z5675 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6308,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z4058,(R Z7131 u28 28),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4470,Z7467,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5246 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1762,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1762,Z1762⟩,⟨Z2826,(R Z6566 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),Z4664,(R (R Z7713 u40 40) u104 104),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),Z5374,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z5868 u63 63) u127 127),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3107,(R Z6783 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z635,(R Z4844 u76 76),(R (R (R Z7848 u40 40) u104 104) u116 116),Z635⟩,⟨Z1340,Z5564,Z1340,Z1340⟩,⟨Z2249,Z6140,Z2249,Z2249⟩,⟨Z3609,Z6975,Z3609,Z3609⟩⟩,⟨⟨Z782,Z4973,Z782,Z782⟩,⟨Z1582,(R Z5698 u117 117),Z1582,Z1582⟩,⟨(R u57 Z2518 57),Z6356,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4104,(R Z7178 u28 28),Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4120 u63 63) u127 127),Z7203,(R u1 Z7 1)⟩,⟨Z794,Z4986,Z794,Z794⟩,⟨(R Z1603 u127 127),(R Z5703 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2548 121),Z6372,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4482,Z7487,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5264 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1767,(R Z5791 u107 107),Z1767,Z1767⟩,⟨Z2857,Z6580,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),Z4688,(R Z7735 u28 28),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),Z5379,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1960,Z5956,Z1960,Z1960⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6795,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z647,(R Z4857 u76 76),Z647,Z647⟩,⟨(R u91 Z1377 91),Z5575,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2254,(R (R Z6150 u40 40) u104 104),Z2254,Z2254⟩,⟨Z3645,(R Z6995 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4266,(R Z7256 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z5017 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u128 128),(R (R Z5737 u63 63) u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2612 u116 116),Z6428,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z294,(R Z4540 u117 117),(R (R Z7558 u40 40) u104 104),Z294⟩,⟨Z1054,(R (R Z5291 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1818,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1818,Z1818⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6636 u40 40) u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4731 u63 63) u127 127),(R Z7758 u28 28),Z473⟩,⟨(R Z1205 u20 20),(R (R Z5396 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z6012 u40 40) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,(R Z6847 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z683,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z683,Z683⟩,⟨(R u91 Z1427 91),(R (R Z5616 u63 63) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6202,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R Z3976 u76 76),Z7047,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4308,Z7301,(R u65 Z63 65)⟩,⟨Z897,(R Z5043 u117 117),Z897,Z897⟩,⟨(R u65 Z1704 65),(R Z5755 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),Z6472,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4585 u63 63) u127 127),Z7636,(R u71 Z326 71)⟩,⟨Z1103,(R (R Z5312 u63 63) u127 127),Z1103,Z1103⟩,⟨(R (R Z1865 u104 104) u116 116),Z5835,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2954 121),(R (R (R Z6682 u40 40) u104 104) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4778 u76 76),(R Z7796 u116 116),(R u91 Z531 91)⟩,⟨(R u84 Z1227 84),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2151,Z6060,Z2151,Z2151⟩,⟨Z3441,(R Z6879 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,(R (R Z5652 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2401,Z6260,Z2401,Z2401⟩,⟨(R Z4026 u76 76),Z7087,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4424,(R Z7397 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z941 u20 20) u27 27),Z5201,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1751,Z5772,Z1751,Z1751⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6538 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z362 71),Z4628,(R Z7676 u116 116),(R u71 Z362 71)⟩,⟨Z1126,Z5361,Z1126,Z1126⟩,⟨Z1899,(R Z5857 u117 117),Z1899,Z1899⟩,⟨(R u57 Z3020 57),Z6742,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z606,(R Z4821 u76 76),(R Z7828 u116 116),Z606⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5544,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2206,Z6114,Z2206,Z2206⟩,⟨Z3505,Z6917,Z3505,Z3505⟩⟩,⟨⟨Z754,Z4940,Z754,Z754⟩,⟨(R u126 Z1546 126),Z5680,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6320,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4076,(R Z7136 u28 28),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4208,Z7223,(R u1 Z18 1)⟩,⟨Z804,(R Z4998 u117 117),Z804,Z804⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5707 u63 63) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2570,(R (R Z6384 u40 40) u104 104),Z2570,Z2570⟩⟩,⟨⟨Z265,Z4492,(R Z7510 u116 116),Z265⟩,⟨(R (R u84 Z1018 84) u116 116),Z5269,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1787,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1787,Z1787⟩,⟨(R Z2874 u117 117),Z6600,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z436,(R Z4696 u117 117),(R Z7745 u28 28),Z436⟩,⟨(R u71 Z1171 71),(R Z5383 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5968,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3204 126),(R (R Z6813 u40 40) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,(R Z4861 u76 76),Z652,Z652⟩,⟨(R u91 Z1386 91),(R (R Z5580 u63 63) u127 127),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2258,(R Z6162 u116 116),Z2258,Z2258⟩,⟨Z3668,(R (R Z6999 u28 28) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4276,Z7272,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z5023 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z5741,Z1659,Z1659⟩,⟨Z2623,Z6440,Z2623,Z2623⟩⟩,⟨⟨Z298,(R (R Z4552 u63 63) u127 127),(R (R (R Z7592 u28 28) u40 40) u104 104),Z298⟩,⟨(R Z1073 u117 117),Z5296,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1826,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1826,Z1826⟩,⟨(R u57 Z2939 57),(R Z6648 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z485,(R (R Z4742 u76 76) u107 107),(R Z7763 u28 28),Z485⟩,⟨Z1212,Z5401,Z1212,Z1212⟩,⟨(R Z2024 u104 104),(R Z6024 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3375,Z6859,Z3375,Z3375⟩⟩,⟨⟨Z692,(R Z4883 u76 76),Z692,Z692⟩,⟨(R u84 Z1435 84),Z5636,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,(R (R Z6214 u40 40) u104 104),Z2310,Z2310⟩,⟨(R Z3988 u76 76),(R Z7058 u28 28),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4376,Z7347,(R u65 Z67 65)⟩,⟨(R u84 Z903 84),Z5048,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1723,(R Z5759 u107 107),Z1723,Z1723⟩,⟨Z2668,(R Z6488 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),(R Z4590 u107 107),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u71 Z330 71)⟩,⟨Z1108,Z5338,Z1108,Z1108⟩,⟨(R (R Z1869 u104 104) u116 116),Z5841,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2958 121),(R Z6694 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z550,(R Z4782 u76 76),(R (R Z7803 u40 40) u104 104),Z550⟩,⟨(R u57 Z1242 57),Z5511,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6080,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3447,Z6885,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R Z4901 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1497,(R Z5663 u107 107),Z1497,Z1497⟩,⟨(R Z2427 u63 63),(R (R Z6276 u40 40) u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R (R Z4036 u76 76) u117 117),Z7107,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨Z163,Z4437,Z7433,Z163⟩,⟨(R u84 Z947 84),(R (R Z5207 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,Z5776,Z1755,Z1755⟩,⟨(R u126 Z2812 126),(R Z6548 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4640,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5366,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1920 u117 117),(R (R Z5861 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6757,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z621,(R (R Z4834 u76 76) u117 117),(R (R Z7834 u40 40) u104 104),Z621⟩,⟨Z1322,(R Z5552 u107 107),Z1322,Z1322⟩,⟨Z2242,Z6124,Z2242,Z2242⟩,⟨Z3522,Z6932,Z3522,Z3522⟩⟩,⟨⟨Z771,Z4947,Z771,Z771⟩,⟨Z1556,Z5691,Z1556,Z1556⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6332 u40 40) u104 104),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z4088 u107 107),(R (R Z7153 u40 40) u104 104),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4228,Z7232,(R u65 Z22 65)⟩,⟨(R Z809 u76 76),Z5006,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1635,(R (R Z5716 u63 63) u127 127),Z1635,Z1635⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6400,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z271,(R (R Z4510 u63 63) u127 127),(R Z7528 u28 28),Z271⟩,⟨(R (R u84 Z1022 84) u116 116),Z5275,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1792,(R Z5799 u107 107),Z1792,Z1792⟩,⟨Z2878,(R (R Z6612 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z450,(R Z4709 u117 117),(R Z7750 u28 28),Z450⟩,⟨Z1177,(R Z5387 u107 107),Z1177,Z1177⟩,⟨(R u7 Z1990 7),Z5984,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,Z6823,Z3318,Z3318⟩⟩,⟨⟨Z663,(R Z4865 u76 76),Z663,Z663⟩,⟨(R u91 Z1390 91),(R (R Z5585 u63 63) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2262,Z6176,Z2262,Z2262⟩,⟨Z3823,(R (R Z7022 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4290,(R (R Z7278 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z873,Z5031,Z873,Z873⟩,⟨(R u65 Z1689 65),(R (R Z5746 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2631,Z6448,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z317 7),Z4562,(R Z7596 u28 28),(R u7 Z317 7)⟩,⟨Z1077,(R (R Z5302 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1833,Z5826,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R (R Z6656 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4748 u76 76),(R Z7767 u28 28),(R Z489 u76 76)⟩,⟨(R u84 Z1219 84),Z5405,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2095 57),Z6040,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3385,(R (R Z6864 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z702 u110 110),(R Z4889 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1461,(R Z5643 u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6228 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R Z4004 u76 76),Z7070,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4392,(R Z7359 u28 28),(R u65 Z71 65)⟩,⟨Z907,(R Z5052 u117 117),Z907,Z907⟩,⟨Z1739,(R Z5764 u117 117),Z1739,Z1739⟩,⟨Z2674,Z6508,Z2674,Z2674⟩⟩,⟨⟨Z334,(R Z4610 u107 107),(R Z7651 u28 28),Z334⟩,⟨Z1114,Z5352,Z1114,Z1114⟩,⟨Z1876,(R Z5848 u117 117),Z1876,Z1876⟩,⟨(R u121 Z2962 121),(R Z6710 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,(R (R Z4790 u76 76) u107 107),(R (R (R Z7810 u40 40) u104 104) u116 116),Z557⟩,⟨(R u121 Z1271 121),(R (R Z5520 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,(R Z6094 u116 116),Z2177,Z2177⟩,⟨Z3472,(R (R Z6896 u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),Z4926,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1533 126),(R (R Z5671 u63 63) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2449 u107 107),Z6296,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R (R (R Z4046 u63 63) u76 76) u127 127),Z7122,(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4456 u117 117),Z7455,(R u84 Z183 84)⟩,⟨(R u91 Z958 91),Z5236,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1759,Z5781,Z1759,Z1759⟩,⟨(R u126 Z2818 126),(R Z6560 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4652,Z7698,(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),Z5371,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1924,Z1924⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6762 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z629,(R (R Z4840 u76 76) u107 107),(R (R (R Z7844 u40 40) u104 104) u116 116),Z629⟩,⟨Z1337,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1337,Z1337⟩,⟨Z2246,Z6134,Z2246,Z2246⟩,⟨Z3546,Z6953,Z3546,Z3546⟩⟩,⟨⟨Z778,(R (R Z4951 u63 63) u127 127),Z778,Z778⟩,⟨(R (R Z1579 u27 27) u63 63),Z5695,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2507,Z6348,Z2507,Z2507⟩,⟨Z4098,(R (R Z7163 u40 40) u104 104),Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4244,(R (R (R Z7252 u28 28) u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z5011 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1644,(R (R Z5731 u63 63) u127 127),Z1644,Z1644⟩,⟨(R Z2607 u116 116),Z6416,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z290,Z4526,(R (R Z7547 u40 40) u104 104),Z290⟩,⟨Z1046,(R Z5283 u107 107),Z1046,Z1046⟩,⟨Z1814,(R Z5805 u107 107),Z1814,Z1814⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6622 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z456,(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R (R Z7754 u28 28) u40 40) u104 104),Z456⟩,⟨Z1197,Z5391,Z1197,Z1197⟩,⟨(R u7 Z1996 7),Z6004,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3322,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4870 u76 76) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1421 91),Z5606,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2285,Z6192,Z2285,Z2285⟩,⟨Z3866,Z7031,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4298 u117 117),Z7287,(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R Z5038 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),Z5750,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6460,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),(R Z4574 u117 117),(R (R Z7618 u40 40) u104 104),(R u71 Z321 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5308 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1846,(R (R Z5831 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u121 Z2950 121),Z6672,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z493,(R Z4773 u76 76),(R (R Z7782 u40 40) u104 104),Z493⟩,⟨Z1223,Z5410,Z1223,Z1223⟩,⟨(R u121 Z2126 121),Z6052,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,Z6873,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5648 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2342 u110 110),Z6244,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7079,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4405 u117 117),(R (R Z7383 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R (R Z5056 u63 63) u127 127),Z915,Z915⟩,⟨Z1744,Z5768,Z1744,Z1744⟩,⟨Z2683,Z6524,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R (R Z7668 u40 40) u104 104),(R u7 Z339 7)⟩,⟨Z1121,Z5356,Z1121,Z1121⟩,⟨Z1894,(R (R Z5852 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6720,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R Z4795 u76 76) u117 117),(R (R Z7823 u40 40) u104 104),(R (R Z569 u28 28) u140 140)⟩,⟨(R u121 Z1279 121),Z5526,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2187 u110 110),Z6104,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3498,Z6906,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z746 71),(R Z4933 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1541 126),(R (R Z5676 u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6310 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z4060,(R (R (R Z7132 u28 28) u40 40) u104 104),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4474,(R (R Z7469 u40 40) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z5251,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1763,Z5786,Z1763,Z1763⟩,⟨Z2828,(R Z6568 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),Z4666,(R (R Z7718 u40 40) u104 104),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),Z5375,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5869 u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6787,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z638,(R Z4846 u76 76),(R Z7849 u116 116),Z638⟩,⟨(R u91 Z1372 91),(R (R Z5565 u63 63) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2250,Z6142,Z2250,Z2250⟩,⟨Z3610,Z6976,Z3610,Z3610⟩⟩,⟨⟨Z783,(R Z4975 u117 117),Z783,Z783⟩,⟨(R u91 Z1584 91),Z5699,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2535 121),Z6358,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4106 u117 117),Z7182,(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4192,Z7204,(R u1 Z15 1)⟩,⟨Z798,Z4989,Z798,Z798⟩,⟨Z1606,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨(R Z2556 u117 117),Z6376,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4484,(R Z7488 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1010 84),Z5266,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1770,(R (R Z5792 u107 107) u117 117),Z1770,Z1770⟩,⟨Z2858,(R (R Z6582 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4690 u63 63) u127 127),(R Z7737 u28 28),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),Z5380,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,Z5958,Z1969,Z1969⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6806,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z649,(R (R (R Z4858 u63 63) u76 76) u127 127),Z649,Z649⟩,⟨(R u91 Z1378 91),(R (R Z5576 u63 63) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2255,(R (R Z6152 u40 40) u104 104),Z2255,Z2255⟩,⟨Z3647,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4268,Z7259,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z5018,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1656 u128 128),Z5738,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2613,(R (R Z6430 u40 40) u104 104),Z2613,Z2613⟩⟩,⟨⟨Z295,Z4544,(R Z7566 u116 116),Z295⟩,⟨Z1060,Z5292,Z1060,Z1060⟩,⟨Z1820,(R (R Z5812 u107 107) u117 117),Z1820,Z1820⟩,⟨(R (R Z2928 u104 104) u128 128),Z6638,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z476,(R (R Z4732 u63 63) u127 127),(R (R (R Z7759 u28 28) u40 40) u104 104),Z476⟩,⟨(R Z1207 u20 20),Z5397,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2021 71),Z6016,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3357,Z6850,Z3357,Z3357⟩⟩,⟨⟨Z684,(R Z4878 u76 76),Z684,Z684⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5623 u107 107),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6204,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z3982 u76 76),(R (R Z7048 u40 40) u104 104),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4310 u63 63) u127 127),Z7306,(R u65 Z64 65)⟩,⟨Z899,Z5045,Z899,Z899⟩,⟨Z1706,(R Z5756 u107 107),Z1706,Z1706⟩,⟨(R Z2664 u116 116),(R (R Z6476 u40 40) u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4586 u63 63) u127 127),Z7637,(R u71 Z327 71)⟩,⟨Z1104,(R Z5331 u107 107),Z1104,Z1104⟩,⟨(R Z1866 u104 104),(R (R Z5836 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2955 121),(R (R (R Z6684 u40 40) u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4779 u76 76),(R (R Z7798 u40 40) u104 104),(R (R Z541 u76 76) u107 107)⟩,⟨Z1228,Z5415,Z1228,Z1228⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6068,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3443,Z6880,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4898 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1490,Z5657,Z1490,Z1490⟩,⟨Z2402,Z6264,Z2402,Z2402⟩,⟨(R Z4028 u76 76),Z7089,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4428,Z7405,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z942 u20 20) u27 27),Z5202,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1752,(R (R Z5773 u63 63) u127 127),Z1752,Z1752⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6542 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z363 71),Z4632,(R (R Z7681 u40 40) u104 104),(R u71 Z363 71)⟩,⟨Z1127,(R (R Z5362 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1902,(R Z5858 u117 117),Z1902,Z1902⟩,⟨(R u57 Z3021 57),(R (R Z6743 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,(R (R Z4822 u76 76) u117 117),(R Z7830 u116 116),Z609⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5549,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2207,Z6116,Z2207,Z2207⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩,⟨⟨Z758,Z4941,Z758,Z758⟩,⟨Z1547,Z5684,Z1547,Z1547⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6324,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4080,Z7139,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4216,Z7224,(R u65 Z19 65)⟩,⟨(R Z805 u76 76),Z5000,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5708 u107 107),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2576,Z6392,Z2576,Z2576⟩⟩,⟨⟨Z267,Z4496,(R Z7520 u116 116),Z267⟩,⟨(R (R u84 Z1019 84) u116 116),Z5270,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1788,(R Z5796 u107 107),Z1788,Z1788⟩,⟨(R (R Z2875 u117 117) u127 127),Z6602,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z440,Z4698,(R (R Z7746 u28 28) u116 116),Z440⟩,⟨(R u71 Z1172 71),(R Z5384 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1975 u110 110),Z5972,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3206 126),Z6814,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z653,(R Z4862 u76 76),Z653,Z653⟩,⟨(R u91 Z1387 91),(R Z5582 u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2259,(R Z6164 u116 116),Z2259,Z2259⟩,⟨Z3754,(R Z7000 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,Z4284,(R (R Z7273 u40 40) u104 104),Z35⟩,⟨Z859,(R (R Z5025 u107 107) u117 117),Z859,Z859⟩,⟨(R u1 Z1663 1),(R (R Z5742 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2625,(R Z6442 u116 116),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z305 7),(R Z4554 u107 107),(R Z7593 u28 28),(R u7 Z305 7)⟩,⟨(R Z1074 u117 117),(R (R Z5297 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1827,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1827,Z1827⟩,⟨(R u57 Z2940 57),Z6650,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z486,(R Z4745 u76 76),(R (R Z7764 u28 28) u116 116),Z486⟩,⟨(R u84 Z1213 84),(R (R Z5402 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨Z3378,(R Z6861 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z695,(R Z4884 u76 76),Z695,Z695⟩,⟨(R u84 Z1438 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2313,(R (R Z6216 u40 40) u104 104),Z2313,Z2313⟩,⟨(R Z3996 u76 76),Z7062,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4380,(R Z7356 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),Z5049,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1724,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1724,Z1724⟩,⟨Z2669,Z6492,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),(R Z4596 u107 107),(R Z7648 u28 28),(R u71 Z331 71)⟩,⟨Z1110,Z5341,Z1110,Z1110⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5842 u63 63) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2959 121),(R Z6702 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z551,(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z7806 u116 116),Z551⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5513,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2164,(R (R Z6082 u40 40) u104 104),Z2164,Z2164⟩,⟨Z3469,Z6889,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1498,Z5664,Z1498,Z1498⟩,⟨Z2429,Z6284,Z2429,Z2429⟩,⟨(R Z4040 u76 76),(R Z7108 u28 28),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4440,(R Z7449 u28 28),(R Z164 u20 20)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5222,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1756,Z5777,Z1756,Z1756⟩,⟨(R u126 Z2813 126),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4644,(R Z7693 u28 28),(R Z386 u104 104)⟩,⟨(R u7 Z1135 7),Z5367,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1921 u117 117),(R (R Z5862 u63 63) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6758,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z623,(R Z4836 u76 76),Z7837,Z623⟩,⟨Z1328,(R Z5554 u107 107),Z1328,Z1328⟩,⟨Z2243,Z6126,Z2243,Z2243⟩,⟨Z3524,Z6934,Z3524,Z3524⟩⟩,⟨⟨Z774,(R Z4948 u117 117),Z774,Z774⟩,⟨(R Z1574 u27 27),(R (R Z5692 u63 63) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6340,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z4092,(R (R Z7158 u40 40) u104 104),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,Z7237,(R u65 Z23 65)⟩,⟨(R Z810 u76 76),Z5007,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1637,(R Z5720 u107 107),Z1637,Z1637⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6404,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z287,Z4514,(R (R Z7529 u28 28) u116 116),Z287⟩,⟨Z1023,(R (R Z5276 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1794,(R Z5800 u107 107),Z1794,Z1794⟩,⟨Z2885,Z6614,Z2885,Z2885⟩⟩,⟨⟨Z452,(R Z4712 u117 117),(R Z7751 u28 28),Z452⟩,⟨Z1182,(R Z5388 u107 107),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,Z6828,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4866 u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1391 91),(R (R Z5586 u63 63) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2279,Z6180,Z2279,Z2279⟩,⟨Z3824,Z7023,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4292,Z7279,(R u1 Z39 1)⟩,⟨Z882,(R Z5032 u117 117),Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z5747 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6450,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),Z4566,(R (R Z7607 u40 40) u104 104),(R u71 Z318 71)⟩,⟨Z1079,Z5305,Z1079,Z1079⟩,⟨Z1834,(R (R Z5827 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u57 Z2947 57),Z6664,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4749 u76 76),(R (R Z7768 u28 28) u116 116),(R Z490 u76 76)⟩,⟨(R u84 Z1220 84),Z5406,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),Z6044,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,Z6865,Z3386,Z3386⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4890 u76 76) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1464,Z5645,Z1464,Z1464⟩,⟨Z2332,Z6232,Z2332,Z2332⟩,⟨(R Z4008 u76 76),(R Z7072 u28 28),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨Z87,Z4396,(R (R Z7360 u28 28) u116 116),Z87⟩,⟨Z908,(R (R (R Z5053 u63 63) u117 117) u127 127),Z908,Z908⟩,⟨Z1740,Z5765,Z1740,Z1740⟩,⟨Z2677,Z6512,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),(R Z4612 u107 107),Z7654,(R u7 Z335 7)⟩,⟨Z1116,Z5353,Z1116,Z1116⟩,⟨Z1879,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z6712 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z559,(R Z4792 u76 76),(R Z7813 u116 116),Z559⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5522,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2183 u110 110),(R Z6096 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3473,Z6900,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z740 71),Z4927,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1535 126),(R Z5673 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6300,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7128 u28 28),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4460,(R Z7459 u116 116),(R u84 Z186 84)⟩,⟨(R u84 Z997 84),Z5242,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1760,(R (R Z5782 u63 63) u127 127),Z1760,Z1760⟩,⟨(R Z2821 u117 117),(R (R Z6562 u28 28) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4658 u117 117),Z7699,(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R (R Z5372 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z5866,Z1931,Z1931⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6773,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z631,(R Z4842 u76 76),(R (R Z7845 u40 40) u104 104),Z631⟩,⟨Z1338,Z5561,Z1338,Z1338⟩,⟨Z2247,Z6136,Z2247,Z2247⟩,⟨Z3547,(R Z6957 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z779,Z4971,Z779,Z779⟩,⟨(R u91 Z1580 91),Z5696,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2509 57),Z6352,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4100,(R (R (R Z7165 u40 40) u104 104) u116 116),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4248,(R Z7253 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z5012 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1646,Z5732,Z1646,Z1646⟩,⟨(R Z2608 u116 116),Z6420,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z291,Z4528,(R (R Z7552 u40 40) u104 104),Z291⟩,⟨Z1047,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1047,Z1047⟩,⟨(R Z1815 u107 107),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6628,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z459,Z4724,(R Z7755 u28 28),Z459⟩,⟨Z1198,(R Z5393 u117 117),Z1198,Z1198⟩,⟨(R u7 Z1997 7),Z6006,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,(R Z6844 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z679,(R (R Z4871 u76 76) u107 107),Z679,Z679⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z5607 u63 63) u127 127),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R Z2289 u107 107),(R Z6194 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3868,(R Z7034 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4300 u117 117),(R Z7292 u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z5040,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1700 65),(R (R Z5751 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),Z6464,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4576 u117 117),(R Z7630 u116 116),(R u71 Z322 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1848,(R Z5832 u117 117),Z1848,Z1848⟩,⟨(R u121 Z2951 121),(R (R Z6674 u40 40) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4774 u76 76),Z7783,(R Z514 u27 27)⟩,⟨Z1224,(R (R Z5411 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z6054,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,(R (R Z6874 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4894 u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1479,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1479,Z1479⟩,⟨(R Z2344 u110 110),Z6248,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7081,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4408 u117 117),(R Z7386 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z5195,Z917,Z917⟩,⟨Z1746,Z5769,Z1746,Z1746⟩,⟨Z2731,(R Z6528 u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4620 u63 63) u107 107) u127 127),Z7672,(R u7 Z340 7)⟩,⟨Z1123,Z5357,Z1123,Z1123⟩,⟨Z1895,Z5854,Z1895,Z1895⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6725,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z4796 u76 76),(R (R Z7824 u40 40) u104 104),(R (R Z572 u28 28) u140 140)⟩,⟨(R u121 Z1280 121),Z5527,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2188 u110 110),Z6108,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3500,(R Z6907 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z748 71),Z4934,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1542 126),(R Z5677 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,(R Z6312 u28 28),Z2454,Z2454⟩,⟨Z4068,(R Z7133 u28 28),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4476,(R (R Z7474 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z5253,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1764,(R (R Z5787 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2848,Z6572,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4672 u63 63) u127 127),(R (R Z7723 u40 40) u104 104),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),Z5376,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6788 u40 40) u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z641,(R Z4847 u76 76),Z7850,Z641⟩,⟨(R u91 Z1373 91),Z5566,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2251,Z6144,Z2251,Z2251⟩,⟨Z3611,(R Z6980 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z784,(R (R Z4978 u63 63) u127 127),Z784,Z784⟩,⟨(R u91 Z1585 91),Z5700,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2541 121),Z6360,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4108 u117 117),(R Z7192 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38708 ok38708)
