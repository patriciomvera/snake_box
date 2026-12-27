import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s26120 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11543756811) (lf 286725) (lf 286725)) (node (lf 783720904639398026) (lf 1026906483659014172) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119860928987282) (lf 112157300260940) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056411) (lf 13960151120) (lf 2056411) (lf 2056411))) (node (node (lf 6346382602072256233604) (lf 1117004865827602443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12685107373) (lf 1117018063457157220) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179297) (lf 8456585302) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 8781695096670051434518) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 1026906483658555416) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687883331) (lf 1035951066443415604) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 2056408) (lf 135805726941351) (lf 135805726941351)) (lf 3318163)) (node (node (lf 14966841503) (lf 112158642372632) (lf 14966841503) (lf 14966841503)) (node (lf 130305886871749) (lf 123158187999316) (lf 130305886871749) (lf 130305886871749)) (node (lf 958547) (lf 107762072190996) (lf 958547) (lf 958547)) (lf 85771235328024))) (node (node (node (lf 1335435) (lf 126452897726516) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 11543429172) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007624) (lf 1026932873683042380) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826975096895) (lf 14497136710) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1433759) (lf 119852807929867) (lf 1433759) (lf 1433759)) (node (lf 864796144299262110) (lf 12885606452) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 909834889216999492) (lf 3522869) (lf 3522869))) (node (node (lf 8043618171440365453450) (lf 109955995041816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12101532530700077023300) (lf 105565599219770) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047274569) (lf 1130494776270176282) (lf 7047274569) (lf 7047274569)) (lf 3424615)) (node (node (lf 1008911880453079196) (lf 119855223881752) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6376005711) (lf 119859653197914) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 114359276273686) (lf 2023651) (lf 2023651)) (lf 9060401176))) (node (node (node (lf 11074183301) (lf 1116994971498381370) (lf 11074183301) (lf 11074183301)) (node (lf 12416606375) (lf 123158188621920) (lf 12416606375) (lf 12416606375)) (node (lf 9224371956933029609626) (lf 1026943867054456916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 130856782774366) (lf 3260675) (lf 3260675))) (node (node (lf 10134659219) (lf 1035951068658057312) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 109959619084340) (lf 14161584323) (lf 14161584323)) (node (lf 107598678058756990325784612) (lf 2056309) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342663) (lf 8781695121958818873412) (lf 3342663) (lf 3342663))) (node (node (lf 88521223348365) (lf 981886979388424216) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476249747652) (lf 1008908577555513402) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080077512) (lf 1130517868430622782) (lf 136355080077512) (lf 136355080077512)) (lf 3391859)) (node (node (lf 15235113123) (lf 1116987276057837596) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 8486421118188385828936) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 12349341728) (lf 2023543) (lf 2023543)) (lf 85771235524636))) (node (node (node (lf 1155211) (lf 136352327852152) (lf 1155211) (lf 1155211)) (node (lf 16644571321) (lf 126455380754516) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424395685918) (lf 1035947767908483158) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211543) (lf 7305631310497920057364) (lf 3211543) (lf 3211543))) (node (node (lf 85771907383428) (lf 1117019160754192486) (lf 85771907383428) (lf 85771907383428)) (node (lf 112713432342723) (lf 136347495596084) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273252903) (lf 16845684774) (lf 57731273252903) (lf 57731273252903)) (lf 3375445)) (node (node (lf 6375612447) (lf 136352327729176) (lf 6375612447) (lf 6375612447)) (node (lf 981896882577490058) (lf 918844288031883336) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735143) (lf 90169349013516) (lf 8523735143) (lf 8523735143)) (lf 3441021)) (node (node (lf 15503581351) (lf 9150422815860589019164) (lf 15503581351) (lf 15503581351)) (node (lf 123709085524113) (lf 8265123239698251857992) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775456473) (lf 130852890460196) (lf 136905775456473) (lf 136905775456473)) (lf 85770362912779)))) (node (node (node (node (lf 548899) (lf 12886040628) (lf 548899) (lf 548899)) (node (lf 130303739125925) (lf 85770363371548) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531287650685190164) (lf 1008918473160179788) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2056429) (lf 15973417070) (lf 2056429) (lf 2056429))) (node (node (lf 1216014782356865030) (lf 5772050443) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 12684992669) (lf 136350985551978) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961569) (lf 1008926170412744794) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309863) (lf 882806692369694746) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 85770362912792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127007083520195) (lf 1035953265466703924) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394278) (lf 16846225512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440993)) (node (node (lf 53328528777241) (lf 7114227736) (lf 53328528777241) (lf 53328528777241)) (node (lf 130306155323533) (lf 136352327729236) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 14496727060) (lf 974899) (lf 974899)) (lf 9328558104))) (node (node (node (lf 1597603) (lf 136348770959412) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 126455380754484) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 123151745466452) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 114362765934666) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805715085) (lf 125353654517846) (lf 10805715085) (lf 10805715085)) (node (lf 106115557171361) (lf 126456722931764) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024067) (lf 1035951068054077536) (lf 6913024067) (lf 6913024067)) (node (lf 3473723) (lf 936859785516154954) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236557) (lf 119852807651352) (lf 18143888236557) (lf 18143888236557)) (node (lf 114912455614661) (lf 105565599383610) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032805) (lf 936833392740794394) (lf 8121032805) (lf 8121032805)) (lf 3441003)) (node (node (lf 2617548835) (lf 123153758814232) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 1035951072483262560) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 87971265249306) (lf 2056403) (lf 2056403)) (lf 126452897726488))) (node (node (node (lf 1105927) (lf 12885590023) (lf 1105927) (lf 1105927)) (node (lf 12416508055) (lf 136352328155256) (lf 12416508055) (lf 12416508055)) (node (lf 14832853197) (lf 123153758814292) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 7305604284502109274124) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 1117015860944044043) (lf 10403111059) (lf 10403111059)) (node (lf 15235342531) (lf 1008918473160097844) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 16442884116) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490121) (lf 1044953874094161990) (lf 3490121) (lf 3490121))) (node (node (lf 121506840682637) (lf 102261695397912) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663051) (lf 981886979388653626) (lf 1663051) (lf 1663051)) (node (lf 13355992209000575549514) (lf 936859781019861066) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3375481)) (node (node (lf 6778429477) (lf 918820090991247388) (lf 6778429477) (lf 6778429477)) (node (lf 5436465225) (lf 1026930672914825288) (lf 5436465225) (lf 5436465225)) (node (lf 8523800679) (lf 14496825376) (lf 8523800679) (lf 8523800679)) (lf 918820090991050763))) (node (node (node (lf 1155085) (lf 109960223162440) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957909018) (lf 126455380754518) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008928926708908190) (lf 1035951066443415638) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408153) (lf 7674584206371291693076) (lf 3408153) (lf 3408153))) (node (node (lf 10470203524) (lf 136347495776267) (lf 10470203524) (lf 10470203524)) (node (lf 112713432342661) (lf 125351037157428) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798918) (lf 2056376) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133)) (node (node (lf 4228112407) (lf 1026930672914726936) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921869) (lf 109964048547912) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040902830) (lf 108861046964236) (lf 16040902830) (lf 16040902830)) (lf 3359103)) (node (node (lf 860197) (lf 1026926278626541596) (lf 860197) (lf 860197)) (node (lf 1008921229322190992) (lf 9150593976835685220424) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185273) (lf 14496874534) (lf 141303956185273) (lf 141303956185273)) (lf 11543830614)))) (node (node (node (node (lf 1204357) (lf 5637570571) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 9150593952646429409308) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426780905495) (lf 8265123241897275113548) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105565) (lf 111063828348996) (lf 2105565) (lf 2105565))) (node (node (lf 1433745) (lf 126450682986507) (lf 1433745) (lf 1433745)) (node (lf 1432213954964701214) (lf 102260219002932) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 141302345441441) (lf 1026940570264436826) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195179) (lf 8781415882289246978086) (lf 3195179) (lf 3195179))) (node (node (lf 102814874558611) (lf 109962706092056) (lf 102814874558611) (lf 102814874558611)) (node (lf 1035937878814244998) (lf 126450951569460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 1103472078591655956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)) (node (node (lf 123705863954589) (lf 123151745466392) (lf 123705863954589) (lf 123705863954589)) (node (lf 8117504253868195217548) (lf 125357211287638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 84672461881366) (lf 811091) (lf 811091)) (lf 12886007832))) (node (node (node (lf 2483134469) (lf 102263641767994) (lf 2483134469) (lf 2483134469)) (node (lf 1466515) (lf 105565599924282) (lf 1466515) (lf 1466515)) (node (lf 12765696389844702937114) (lf 136347495612500) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17248821441) (lf 14497218640) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 9060728918) (lf 1204243) (lf 1204243)) (node (lf 1153027620231151776) (lf 918844280247222324) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15369789603) (lf 9150621013826612281444) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 1071978769453793374) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635340) (lf 7113965592) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 128107132035271) (lf 900822185693216826) (lf 128107132035271) (lf 128107132035271)) (node (lf 860233) (lf 1130517866685792292) (lf 860233) (lf 860233)) (lf 3285391)) (node (node (lf 11208532131) (lf 1117019159478976536) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 126456722964582) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 107762474844186) (lf 1728691) (lf 1728691)) (lf 136347495104523))) (node (node (node (lf 1237127) (lf 12885606411) (lf 1237127) (lf 1237127)) (node (lf 12819161239) (lf 981894681473007688) (lf 12819161239) (lf 12819161239)) (node (lf 14832738461) (lf 126450951569492) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 7305658327697637818380) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 125353654567012) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 1117004865827602484) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 16442900502) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260747) (lf 1044953874765250640) (lf 3260747) (lf 3260747))) (node (node (lf 8117414157133615939732) (lf 112163071557656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291179273090748661770) (lf 8412697184591615311930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176132714901618730) (lf 1071971068376105040) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3473785)) (node (node (lf 125355869642914) (lf 1026906483658752028) (lf 125355869642914) (lf 125355869642914)) (node (lf 6510223433) (lf 109959619182664) (lf 6510223433) (lf 6510223433)) (node (lf 2040055) (lf 93469494558756) (lf 2040055) (lf 2040055)) (lf 85770967367708))) (node (node (node (lf 1207006482449645572) (lf 1008916276754251848) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015911211163) (lf 1026940573351444570) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610177917086) (lf 1035953265466703958) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277083) (lf 999900282278887444) (lf 3277083) (lf 3277083))) (node (node (lf 10256524826167014998022) (lf 136347898544139) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 918844288368394372) (lf 8456421428) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608643239) (lf 16443293766) (lf 128108608643239) (lf 128108608643239)) (lf 3490135)) (node (node (lf 10805829783) (lf 109959619084312) (lf 10805829783) (lf 10805829783)) (node (lf 1495239061920104460) (lf 1008918479602712652) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407076245678) (lf 127552744914956) (lf 131407076245678) (lf 131407076245678)) (lf 3473791)) (node (node (lf 1342104577679573002) (lf 900805693018800156) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 5839167571) (lf 1035937872572366920) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360888) (lf 107763548586026) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 126455381024870)))) (node (node (node (node (lf 1204359) (lf 119852807651339) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 1116978477951549468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136354476007624) (lf 9150593979034708475980) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941725) (lf 127556503011396) (lf 1941725) (lf 1941725))) (node (node (lf 1695883) (lf 136348770959444) (lf 1695883) (lf 1695883)) (node (lf 12953575599) (lf 102263037575220) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005191840) (lf 1117012562409242714) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391797) (lf 8781559997477323096102) (lf 3391797) (lf 3391797))) (node (node (lf 120409073868947) (lf 136350985551896) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535120453701) (lf 8456585268) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032807) (lf 1130491477466808342) (lf 8121032807) (lf 8121032807)) (lf 3506533)) (node (node (lf 123708011454621) (lf 8456421400) (lf 123708011454621) (lf 123708011454621)) (node (lf 8707854109071898083468) (lf 12885934166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 12349259798) (lf 2023669) (lf 2023669)) (lf 112155286503435))) (node (node (node (lf 4630814725) (lf 1008908580172857402) (lf 4630814725) (lf 4630814725)) (node (lf 1387172460461703188) (lf 109964049088584) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 1035947767908483156) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 14899937374) (lf 3195139) (lf 3195139))) (node (node (lf 3422740499) (lf 1117012563684425818) (lf 3422740499) (lf 3422740499)) (node (lf 5033730115) (lf 1026930672914726964) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1117018060370149476) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 972891881875308612) (lf 3227973) (lf 3227973))) (node (node (lf 103914654638235) (lf 900822184887795736) (lf 103914654638235) (lf 103914654638235)) (node (lf 128107668906181) (lf 900822188511789114) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 1130534359494672422) (lf 136904835899593) (lf 136904835899593)) (lf 3457393)) (node (node (lf 11476983971) (lf 136347898544152) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 12885934186) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 127553684439066) (lf 958549) (lf 958549)) (lf 94568469200907))) (node (node (node (lf 106507) (lf 125357211607140) (lf 106507) (lf 106507)) (node (lf 1107986675349635222) (lf 1008918478260535372) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825498701911) (lf 8456585300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687))) (node (node (lf 46731190542357) (lf 125353386295396) (lf 46731190542357) (lf 46731190542357)) (node (lf 55531042054213) (lf 123151745450036) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041038983332) (lf 16845635616) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 1071978771601277022) (lf 3391821) (lf 3391821))) (node (node (lf 1302559) (lf 123158187999256) (lf 1302559) (lf 1302559)) (node (lf 120410282221763) (lf 9150620990736868098106) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307430383788) (lf 81373255860236) (lf 130307430383788) (lf 130307430383788)) (lf 3219847)) (node (node (lf 1368103) (lf 85770363109404) (lf 1368103) (lf 1368103)) (node (lf 123709085573321) (lf 1035937872303800392) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583272) (lf 108862657576996) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1116978478555529244))) (node (node (node (lf 95118293049477) (lf 1117002667811340360) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227824150619963546) (lf 1026943871886327904) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556818464) (lf 126450951569494) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440925) (lf 882806692101259286) (lf 3440925) (lf 3440925))) (node (node (lf 18143619768341) (lf 105563585478680) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026932878649892996) (lf 119853881704500) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288167) (lf 16443375696) (lf 135805324288167) (lf 135805324288167)) (lf 3473755)) (node (node (lf 12819095707) (lf 1008918473160097816) (lf 12819095707) (lf 12819095707)) (node (lf 121510062301387) (lf 1117004870659801164) (lf 121510062301387) (lf 121510062301387)) (node (lf 860241) (lf 90169885884436) (lf 860241) (lf 860241)) (lf 112159246352395)) (node (node (lf 102816082665643) (lf 8486421093999130017820) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107586627) (lf 1117002667207360584) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 12752191550) (lf 1040507) (lf 1040507)) (lf 136350985551879))))) (node (node (node (node (node (lf 548869) (lf 102263641554996) (lf 548869) (lf 548869)) (node (lf 837765199746654346) (lf 1035913683047972892) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1531287650685304900) (lf 1117004865827668044) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056379) (lf 1769656) (lf 2056379) (lf 2056379))) (node (node (lf 7526974222789667537028) (lf 1117004867103031372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685107357) (lf 125355869323364) (lf 12685107357) (lf 12685107357)) (node (lf 123710025113761) (lf 136347898544214) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 7305631313796454940698) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 1035913683047514136) (lf 50031738740763) (lf 50031738740763)) (node (lf 98530627489893313900199942) (lf 123152416636980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 14899126366) (lf 131407143297191) (lf 131407143297191)) (lf 3342687)) (node (node (lf 1318945) (lf 119852807913496) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 125357211287636) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 108861583835156) (lf 1007735) (lf 1007735)) (lf 11543830552))) (node (node (node (lf 1597579) (lf 7113965579) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 119858310889524) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007624) (lf 1117004865827848268) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826438225983) (lf 122059079008326) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695903) (lf 123154362794070) (lf 1695903) (lf 1695903)) (node (lf 106115691421857) (lf 119859653066804) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 1026943868799320160) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 936856486981271620) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539877081226) (lf 112155286732824) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1477237857281687620) (lf 981890284366020666) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8121032805) (lf 1130496975293464602) (lf 8121032805) (lf 8121032805)) (lf 3457383)) (node (node (lf 8265006124671624773776) (lf 1026943867054456856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449747535) (lf 1117012567241195610) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 14496743446) (lf 2023635) (lf 2023635)) (lf 119852807421963))) (node (node (node (lf 13221666949) (lf 102263642112058) (lf 13221666949) (lf 13221666949)) (node (lf 12416606359) (lf 125357211877476) (lf 12416606359) (lf 12416606359)) (node (lf 9224362949183415074970) (lf 1035951066443415636) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 130857453863016) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 123154362876000) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 112155823800372) (lf 15235326147) (lf 15235326147)) (node (lf 13134604253569890156580) (lf 16442818572) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408201) (lf 8781560015069509140550) (lf 3408201) (lf 3408201))) (node (node (lf 103914654638229) (lf 1008908577555300376) (lf 103914654638229) (lf 103914654638229)) (node (lf 1044953874296258756) (lf 102261695610938) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61030076801099) (lf 1130525565012131902) (lf 61030076801099) (lf 61030076801099)) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 837755296490618908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040845519) (lf 9150503904843137646664) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 107762877497376) (lf 8523817079) (lf 8523817079)) (lf 837755301658050588))) (node (node (node (lf 1269899) (lf 136352327884920) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 136350985551956) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 1117012562409111638) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 7453205263087864905748) (lf 3227927) (lf 3227927))) (node (node (lf 10470203538) (lf 126452293746699) (lf 10470203538) (lf 10470203538)) (node (lf 125907571876035) (lf 8456405044) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 16443064362) (lf 56631493189671) (lf 56631493189671)) (lf 3391829)) (node (node (lf 2080595991) (lf 12885934104) (lf 2080595991) (lf 2080595991)) (node (lf 981897982089117834) (lf 109964048367688) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523735119) (lf 91268860657676) (lf 8523735119) (lf 8523735119)) (lf 3473789)) (node (node (lf 1035923583015338118) (lf 105563585937436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322191048) (lf 981894677043822664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775456441) (lf 12349390886) (lf 136905775456441) (lf 136905775456441)) (lf 11543830580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960223064116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 1035913683047989276) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641470535) (lf 1035940071327055948) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056413) (lf 108864402407486) (lf 2056413) (lf 2056413))) (node (node (lf 1187979) (lf 119852807913483) (lf 1187979) (lf 1187979)) (node (lf 1564735) (lf 11543756906) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 1008926171754922074) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 882806692772347936) (lf 3326247) (lf 3326247))) (node (node (lf 87421711769747) (lf 11543150616) (lf 87421711769747) (lf 87421711769747)) (node (lf 127007486189767) (lf 125351439925300) (lf 127007486189767) (lf 127007486189767)) (node (lf 8781695141208057757862) (lf 16443621486) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490145)) (node (node (lf 1297054836638056472) (lf 136347495596056) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 121509793800333) (lf 12885934164) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007715) (lf 122055723565076) (lf 1007715) (lf 1007715)) (lf 102258473893895))) (node (node (node (lf 7158066364012550996100) (lf 9060728884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959857203) (lf 11543593012) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 125351037157460) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544365527102) (lf 14497169482) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14026940557) (lf 7114244107) (lf 14026940557) (lf 14026940557)) (node (lf 141300197695649) (lf 12885770292) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024035) (lf 1117015860944126048) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 999913478834339920) (lf 3522875) (lf 3522875))) (node (node (lf 15944730714125) (lf 123151745187864) (lf 15944730714125) (lf 15944730714125)) (node (lf 119310502125765) (lf 1116998273187381306) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258185) (lf 1130534358689366042) (lf 7047258185) (lf 7047258185)) (lf 3457387)) (node (node (lf 2886000675) (lf 1117018059967332376) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 123158188245088) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 90170288537626) (lf 2056371) (lf 2056371)) (lf 7113736203))) (node (node (node (lf 188423) (lf 12886040660) (lf 188423) (lf 188423)) (node (lf 16577405095) (lf 12886311038) (lf 16577405095) (lf 16577405095)) (node (lf 14832853149) (lf 125351439925332) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 7305631306099873546252) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 1117015862219309152) (lf 12013723795) (lf 12013723795)) (node (lf 14161633475) (lf 1026932871938015284) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 9933119508) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162443) (lf 1071975471858434118) (lf 3162443) (lf 3162443))) (node (node (lf 103914386137229) (lf 1116994970222805016) (lf 103914386137229) (lf 103914386137229)) (node (lf 58829174317131) (lf 1008908577555529786) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355992209000575549482) (lf 1130525565817438282) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3408249)) (node (node (lf 125905692565667) (lf 85767544537116) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750395977) (lf 1035937872303784008) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800663) (lf 122056528871456) (lf 8523800663) (lf 8523800663)) (lf 85770967351324))) (node (node (node (lf 42333143932933) (lf 109956934729735) (lf 42333143932933) (lf 42333143932933)) (node (lf 11585104749883086422042) (lf 11543593046) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123160269373598) (lf 123152416637014) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490073) (lf 8560027921910960783380) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 136348770959466) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 126450683002932) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214782563847118798886) (lf 16845881406) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539285)) (node (node (lf 6375596055) (lf 1035937872303685656) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 109964048711752) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 111060070252556) (lf 131407076245678) (lf 131407076245678)) (lf 3383707)) (node (node (lf 162734700544036) (lf 1035933477881298972) (lf 162734700544036) (lf 162734700544036)) (node (lf 1008921229322158224) (lf 1008916276150272072) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956054201) (lf 122056931524646) (lf 141303956054201) (lf 141303956054201)) (lf 11543429131)))) (node (node (node (node (lf 1335429) (lf 9328820276) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674276) (lf 9150620974244193681436) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12618104422856248672326) (lf 8412697194487219961932) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105533) (lf 114362363281476) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 7114227723) (lf 1695889) (lf 1695889)) (node (lf 12953575611) (lf 981886979388424244) (lf 12953575611) (lf 12953575611)) (node (lf 141302345375905) (lf 1035947768177016922) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244331) (lf 7453376409769309945894) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 11543412760) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035941177416278150) (lf 1117019159478976564) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1908841) (lf 101165002874900) (lf 1908841) (lf 1908841)) (lf 3391845)) (node (node (lf 123708011454623) (lf 125351037157400) (lf 123708011454623) (lf 123708011454623)) (node (lf 8707800064226900869260) (lf 126456722931798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 87970996813846) (lf 811059) (lf 811059)) (lf 12886040600))) (node (node (node (lf 4630618117) (lf 102260219002891) (lf 4630618117) (lf 4630618117)) (node (lf 12550824099) (lf 900822191598796858) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388194831515674) (lf 8456421460) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141303889002688) (lf 122059750096976) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1543675923) (lf 1008926169741606923) (lf 1543675923) (lf 1543675923)) (node (lf 1153027620096901280) (lf 109956800512052) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15504007363) (lf 1035953267077333092) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 1071984267011932264) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 136347495333912) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107668906183) (lf 900822185827434554) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835916005) (lf 1130534359360454692) (lf 136904835916005) (lf 136904835916005)) (lf 3375473)) (node (node (lf 11476967587) (lf 126452293746712) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 1117019164310962278) (lf 14027448519) (lf 14027448519)) (node (lf 9224480056518695862450) (lf 108861986488346) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136348770959384))) (node (node (node (lf 1368199) (lf 12886040662) (lf 1368199) (lf 1368199)) (node (lf 855785096216887446) (lf 1035937877001551944) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1826911) (lf 1117019159478976596) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 882806691430170636) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 1117018060974129252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55531042021443) (lf 112158642372660) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229092) (lf 10067337238) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293515) (lf 1071975472529522768) (lf 3293515) (lf 3293515))) (node (node (lf 8117414157133615939724) (lf 12885590040) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233317385855918090) (lf 8486484160886587736122) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 1071978764957499486) (lf 15906676941) (lf 15906676941)) (lf 3506553)) (node (node (lf 1026915284114751620) (lf 1035913683047710748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396644407632502292552) (lf 981894675970048072) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023655) (lf 12349374500) (lf 2023655) (lf 2023655)) (lf 981870486713761803))) (node (node (node (lf 95118293082253) (lf 1035937874786959432) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816351084699) (lf 119858311020634) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 125351439925334) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 1044936278552674324) (lf 3293467) (lf 3293467))) (node (node (lf 84023517438318590189256710) (lf 136348771008632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8412634141899923931268) (lf 1008926169741606964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 16845946950) (lf 131407277777095) (lf 131407277777095)) (lf 3359067)) (node (node (lf 12819112095) (lf 112155823800344) (lf 12819112095) (lf 12819112095)) (node (lf 1495237412451287052) (lf 1026932878112227404) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449944145) (lf 82473304375316) (lf 7449944145) (lf 7449944145)) (lf 3506559)) (node (node (lf 1342130965958639626) (lf 900805693153017884) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 6107603027) (lf 1035937873914544200) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812229816) (lf 108863060230186) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 126455381057638)))) (node (node (node (node (lf 1335431) (lf 123154362794036) (lf 1335431) (lf 1335431)) (node (lf 1062952877763625100) (lf 12886310964) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15034163400) (lf 1008918475173527628) (lf 15034163400) (lf 15034163400)) (node (lf 1941693) (lf 130855037943876) (lf 1941693) (lf 1941693))) (node (node (lf 1302663) (lf 9060728916) (lf 1302663) (lf 1302663)) (node (lf 12953575583) (lf 109964048269364) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005126304) (lf 119855224012890) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424565) (lf 999917875672891430) (lf 3424565) (lf 3424565))) (node (node (lf 6862900449933387776138) (lf 11543756824) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 57729259987013) (lf 136347898544180) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274569) (lf 1130494776001740822) (lf 7047274569) (lf 7047274569)) (lf 3539301)) (node (node (lf 123708011454609) (lf 1008926169741606936) (lf 123708011454609) (lf 123708011454609)) (node (lf 1695823) (lf 1008926176184107098) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 107762206408726) (lf 2007267) (lf 2007267)) (lf 9060384792))) (node (node (node (lf 10000375941) (lf 102261695397899) (lf 10000375941) (lf 10000375941)) (node (lf 11363716796102272647188) (lf 12886310996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 119853881704532) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 15571026024) (lf 3219847) (lf 3219847))) (node (node (lf 5570224147) (lf 119855828156506) (lf 5570224147) (lf 5570224147)) (node (lf 5033746499) (lf 1035937872303685684) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1117019159479009382) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 999917877686157380) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682651) (lf 918836583665713176) (lf 121506840682651) (lf 121506840682651)) (node (lf 128107668971721) (lf 9150503897146556252218) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093924) (lf 1130514568553513002) (lf 136355080093924) (lf 136355080093924)) (lf 3482023)) (node (node (lf 12013854883) (lf 94568469397532) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 136352327778424) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 130852219371546) (lf 958517) (lf 958517)) (lf 94568470110236))) (node (node (node (lf 221195) (lf 126456723202150) (lf 221195) (lf 221195)) (node (lf 1107989974287171734) (lf 1117004869317623884) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451415) (lf 136347898544212) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 5903651739295679725588) (lf 3293455) (lf 3293455))) (node (node (lf 46732801155093) (lf 125352782102539) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042086981) (lf 125351037141044) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 16443015204) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 1071984269159415912) (lf 3440973) (lf 3440973))) (node (node (lf 2214846491) (lf 125357211287576) (lf 2214846491) (lf 2214846491)) (node (lf 8043708269824413548682) (lf 1116994970223198266) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 82472767504396) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 6912532515) (lf 7379535384781250838556) (lf 6912532515) (lf 6912532515)) (node (lf 123709085556937) (lf 109958277021768) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161204) (lf 114360215797796) (lf 206716307161204) (lf 206716307161204)) (lf 1116978477548142603))) (node (node (node (lf 112710479093893) (lf 112159246434380) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224218816401005428890) (lf 123156845903968) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520556703776) (lf 1117019159478976598) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490077) (lf 999900282413105174) (lf 3490077) (lf 3490077))) (node (node (lf 153933305790484) (lf 900805692213133336) (lf 153933305790484) (lf 153933305790484)) (node (lf 1630279) (lf 1117012562409111604) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 16846028880) (lf 128108608413863) (lf 128108608413863)) (lf 3490139)) (node (node (lf 14966579355) (lf 1026932871938015256) (lf 14966579355) (lf 14966579355)) (node (lf 130306155323595) (lf 112163071967308) (lf 130306155323595) (lf 130306155323595)) (node (lf 202317522337872) (lf 91269397528596) (lf 202317522337872) (lf 202317522337872)) (lf 9060401163)) (node (node (lf 102815948431523) (lf 9150503880653881835548) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107586579) (lf 1008918473160163404) (lf 6107586579) (lf 6107586579)) (node (lf 1007723) (lf 13154844740) (lf 1007723) (lf 1007723)) (lf 136350985674872))))) (node (node (node (node (node (lf 548871) (lf 102258474123275) (lf 548871) (lf 548871)) (node (lf 837765199679471754) (lf 85769021194268) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531287650685304852) (lf 112158642438220) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 25502367860) (lf 14899675230) (lf 25502367860) (lf 25502367860))) (node (node (lf 7527046280383705464964) (lf 112158642372619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953559213) (lf 126455380787302) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490593) (lf 8412724223781565628506) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211559) (lf 7453205266386399789082) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 85769020735512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217785703672605851654) (lf 1117015860944044084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 16846143582) (lf 135805189808295) (lf 135805189808295)) (lf 3375457)) (node (node (lf 53328528793629) (lf 125351037141016) (lf 53328528793629) (lf 53328528793629)) (node (lf 130306155323589) (lf 126456722931796) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 111060607123476) (lf 974947) (lf 974947)) (lf 11542921227))) (node (node (node (lf 1335443) (lf 136348502523956) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 123156845822004) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 112158642618444) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 127556637229126) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695919) (lf 123151745466379) (lf 1695919) (lf 1695919)) (node (lf 106115691389089) (lf 123158187999284) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 1035951066711900256) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 999906881764573252) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 5637570584) (lf 1286173) (lf 1286173)) (node (lf 1477237857751474246) (lf 1008911882130292794) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 7047258185) (lf 1130512368456482842) (lf 7047258185) (lf 7047258185)) (lf 3359083)) (node (node (lf 1008911880453079184) (lf 1035951066443415576) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302214727) (lf 119859653361754) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 122055857782806) (lf 2023603) (lf 2023603)) (lf 123154362794008))) (node (node (node (lf 13221798021) (lf 102263037575179) (lf 13221798021) (lf 13221798021)) (node (lf 12819308711) (lf 126456723505254) (lf 12819308711) (lf 12819308711)) (node (lf 9224371956382669815962) (lf 123152416637012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 123152416636939) (lf 12013707411) (lf 12013707411)) (node (lf 13624729795) (lf 112155958018100) (lf 13624729795) (lf 13624729795)) (node (lf 13134604255219358924836) (lf 16845471756) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3424585) (lf 972891882009526342) (lf 3424585) (lf 3424585))) (node (node (lf 121506840682645) (lf 1026922976333217816) (lf 121506840682645) (lf 121506840682645)) (node (lf 1044953874766045382) (lf 1116994970223018042) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61030076604459) (lf 936857581996605510) (lf 61030076604459) (lf 61030076604459)) (lf 3506547)) (node (node (lf 1351717) (lf 105563585675292) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 109956934828104) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 108862389141536) (lf 8121147495) (lf 8121147495)) (lf 837755296490422283))) (node (node (node (lf 1400971) (lf 12886007934) (lf 1400971) (lf 1400971)) (node (lf 34638576115755) (lf 11543756884) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025195679) (lf 119855223881814) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 972865490374623252) (lf 3277079) (lf 3277079))) (node (node (lf 10000416900) (lf 136347495776263) (lf 10000416900) (lf 10000416900)) (node (lf 125907840311491) (lf 119852807929908) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 16845717546) (lf 61029808136231) (lf 61029808136231)) (lf 3424597)) (node (node (lf 4228112411) (lf 918844280247222296) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 109964048384072) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 12349177868) (lf 69826438324327) (lf 69826438324327)) (lf 3506557)) (node (node (lf 319525) (lf 105563585953820) (lf 319525) (lf 319525)) (node (lf 8265082710607389065360) (lf 981894678385999944) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136905775325369) (lf 108862791794726) (lf 136905775325369) (lf 136905775325369)) (lf 11543150603)))) (node (node (node (node (lf 1106053) (lf 112155286732811) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 9150566931048665137180) (lf 103915460010125) (lf 103915460010125)) (node (lf 47834326425623) (lf 1117004865827684428) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056381) (lf 14497071166) (lf 2056381) (lf 2056381))) (node (node (lf 1187975) (lf 123154362794068) (lf 1187975) (lf 1187975)) (node (lf 174826577149982) (lf 136350985601144) (lf 174826577149982) (lf 174826577149982)) (node (lf 141302345441489) (lf 1026940568922259546) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408169) (lf 1071957877122252832) (lf 3408169) (lf 3408169))) (node (node (lf 102815008792731) (lf 102266124582936) (lf 102815008792731) (lf 102815008792731)) (node (lf 927851487757353094) (lf 1117018059967332404) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076843046387410583718) (lf 16846274670) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795)) (node (node (lf 10625756950164884652056) (lf 8456405016) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 130305886822541) (lf 119859653066838) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007699) (lf 127553281785876) (lf 1007699) (lf 1007699)) (lf 102263641554968))) (node (node (node (lf 1089541) (lf 8456142859) (lf 1089541) (lf 1089541)) (node (lf 1532083) (lf 136350985551924) (lf 1532083) (lf 1532083)) (node (lf 12765696389844703002698) (lf 126450683002964) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249018081) (lf 122059347443786) (lf 17249018081) (lf 17249018081))) (node (node (lf 14027071633) (lf 136348502523990) (lf 14027071633) (lf 14027071633)) (node (lf 1153027620231151800) (lf 136352327729204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504023779) (lf 123153758896224) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 1071971072872398928) (lf 3277119) (lf 3277119))) (node (node (lf 18143888187405) (lf 125351036878872) (lf 18143888187405) (lf 18143888187405)) (node (lf 128106595147973) (lf 105565599547450) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 1130507970812559392) (lf 8121032777) (lf 8121032777)) (lf 3506539)) (node (node (lf 3422871587) (lf 125352782102552) (lf 3422871587) (lf 3422871587)) (node (lf 7449731143) (lf 1035953271506518116) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 93468823470106) (lf 1859795) (lf 1859795)) (lf 136347495104519))) (node (node (node (lf 319495) (lf 12885606407) (lf 319495) (lf 319495)) (node (lf 16577405079) (lf 109962706190408) (lf 16577405079) (lf 16577405079)) (node (lf 15101305037) (lf 1117018059967332436) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 7453205258689818394636) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 123154363039840) (lf 14161207443) (lf 14161207443)) (node (lf 15235375299) (lf 1035940071326974004) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132901) (lf 16845537300) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195211) (lf 8781695123058330501190) (lf 3195211) (lf 3195211))) (node (node (lf 6936696433977169445004) (lf 102263037575192) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979623499) (lf 1035930175722405946) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355992209000575352874) (lf 1130534361910591562) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3424633)) (node (node (lf 125905692565637) (lf 85767678754844) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436448841) (lf 109958277005384) (lf 5436448841) (lf 5436448841)) (node (lf 7986798679) (lf 127554087092256) (lf 7986798679) (lf 7986798679)) (lf 85767544340491))) (node (node (node (lf 1206980094170578948) (lf 109960223178824) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 105016045559963) (lf 136350985551958) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708908190) (lf 1117015860944044118) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522841) (lf 882806691967041556) (lf 3522841) (lf 3522841))) (node (node (lf 47830433718291) (lf 8456585227) (lf 47830433718291) (lf 47830433718291)) (node (lf 125907840311429) (lf 7114244148) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777123) (lf 16443277380) (lf 131407277777123) (lf 131407277777123)) (lf 3359063)) (node (node (lf 6375858207) (lf 109958276907032) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 112163071623244) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040706222) (lf 114358605185036) (lf 16040706222) (lf 16040706222)) (lf 3408255)) (node (node (lf 1400875) (lf 1116998271174115356) (lf 1400875) (lf 1400875)) (node (lf 1008921229187940496) (lf 9150611991234194735176) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136904835801273) (lf 127554489745446) (lf 136904835801273) (lf 136904835801273)) (lf 123156846141536)))) (node (node (node (node (lf 1597573) (lf 9060401204) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 1116978477548781596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248672278) (lf 8486484170782192386124) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007277) (lf 14497120324) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 136348502523988) (lf 1302667) (lf 1302667)) (node (lf 106115691405487) (lf 1008908577555300404) (lf 106115691405487) (lf 106115691405487)) (node (lf 9445746397716005191888) (lf 9150621008329054142554) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309867) (lf 7674737338654227218470) (lf 3309867) (lf 3309867))) (node (node (lf 120409073885339) (lf 119858310889496) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035941177349128326) (lf 126452293746740) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274597) (lf 138001058529300) (lf 7047274597) (lf 7047274597)) (lf 3424613)) (node (node (lf 106113677893777) (lf 126450683002904) (lf 106113677893777) (lf 106113677893777)) (node (lf 8707854109071898132620) (lf 12885770326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 90170020102166) (lf 679987) (lf 679987)) (lf 109960223064088))) (node (node (node (lf 2483200005) (lf 102263641784378) (lf 2483200005) (lf 2483200005)) (node (lf 12550824083) (lf 102266124976186) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825607806998102042) (lf 1008926169741606996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 127557308317776) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 119853881704459) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 109956934729780) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1117018059967381604) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 8560172060188781084734) (lf 3178821) (lf 3178821))) (node (node (lf 88521223397525) (lf 8456142872) (lf 88521223397525) (lf 88521223397525)) (node (lf 119311039013061) (lf 8486403096093294919738) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608659657) (lf 1130512369261789222) (lf 128108608659657) (lf 128108608659657)) (lf 3408241)) (node (node (lf 12013838499) (lf 136347495776280) (lf 12013838499) (lf 12013838499)) (node (lf 14966989007) (lf 126456723128422) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 114359544709146) (lf 991349) (lf 991349)) (lf 9060728856))) (node (node (node (lf 1630343) (lf 123158188318816) (lf 1630343) (lf 1630343)) (node (lf 1107989974287270054) (lf 109962706370632) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332690034775) (lf 126452293746772) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 909828289194442764) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 1117018059967332363) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 5772050484) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 16845553686) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342667) (lf 8560289163674697580624) (lf 3342667) (lf 3342667))) (node (node (lf 8117414155484147122316) (lf 12885606424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233317385788735498) (lf 9150566947541339553850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 1130534363252768862) (lf 15906676909) (lf 15906676909)) (lf 3539321)) (node (node (lf 125355399856260) (lf 85769020932124) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912858317001) (lf 1008916274136924232) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 104464611000356) (lf 2039929) (lf 2039929)) (lf 1035913685531148316))) (node (node (node (lf 112710479126669) (lf 109960223342664) (lf 112710479126669) (lf 112710479126669)) (node (lf 9224227824150620029098) (lf 1117012565899018330) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332689952801) (lf 1117018059967332438) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 999917874464931860) (lf 3375389) (lf 3375389))) (node (node (lf 10256777031044682629126) (lf 94568469200920) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1026930679425286276) (lf 1026940568519524404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 16443326538) (lf 131407277777063) (lf 131407277777063)) (lf 3391835)) (node (node (lf 14966595743) (lf 112155958018072) (lf 14966595743) (lf 14966595743)) (node (lf 1495239061920055308) (lf 1035940077366984780) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 909417) (lf 84672327663636) (lf 909417) (lf 909417)) (lf 9059893259)) (node (node (lf 1342130966965346314) (lf 8486403079600620503068) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 6107619411) (lf 1117002666804592712) (lf 6107619411) (lf 6107619411)) (node (lf 9445854496202495295672) (lf 14496907306) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 11543830634)))) (node (node (node (node (lf 1597575) (lf 123154631229492) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 109962706092084) (lf 11745452199) (lf 11745452199)) (node (lf 16644833497) (lf 8486529206778466173004) (lf 16644833497) (lf 16644833497)) (node (lf 1810621) (lf 111063962566726) (lf 1810621) (lf 1810621))) (node (node (lf 1433735) (lf 8456405003) (lf 1433735) (lf 1433735)) (node (lf 12819325103) (lf 112163071557684) (lf 12819325103) (lf 12819325103)) (node (lf 9445746397715736690848) (lf 1117012562812010586) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3473717) (lf 1071975469710950438) (lf 3473717) (lf 3473717))) (node (node (lf 8043492070650799079562) (lf 102258474123288) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57729796874311) (lf 900825491073204282) (lf 57729796874311) (lf 57729796874311)) (node (lf 860263) (lf 936831193717538838) (lf 860263) (lf 860263)) (lf 3359079)) (node (node (lf 864779649745649808) (lf 1026940568519524376) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436465227) (lf 1026940574693621850) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 108861718052886) (lf 2007219) (lf 2007219)) (lf 5637341195))) (node (node (node (lf 11074117765) (lf 1116994971229945914) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461588500) (lf 12886310998) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956933029675210) (lf 1117012562409111636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 15973679214) (lf 3227907) (lf 3227907))) (node (node (lf 3422773267) (lf 119855223881739) (lf 3422773267) (lf 3422773267)) (node (lf 13356277955) (lf 109958276907060) (lf 13356277955) (lf 13356277955)) (node (lf 13134604255219359170628) (lf 1117019159881777254) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3227975) (lf 1044953873959944260) (lf 3227975) (lf 3227975))) (node (node (lf 86322065875085) (lf 102260219002904) (lf 86322065875085) (lf 86322065875085)) (node (lf 8560262142083443769540) (lf 918836587021303866) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 122058139721822) (lf 128108541542600) (lf 128108541542600)) (lf 3506545)) (node (node (lf 15235080355) (lf 105564660269084) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 918844280784126024) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 90170691190816) (lf 2040053) (lf 2040053)) (lf 85770967089180))) (node (node (node (lf 352267) (lf 126456723234918) (lf 352267) (lf 352267)) (node (lf 1107989973884518550) (lf 11543429204) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364451359) (lf 1008926169741606998) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326223) (lf 7305604288900155785236) (lf 3326223) (lf 3326223))) (node (node (lf 46732801187861) (lf 126450951569419) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042021381) (lf 126450682986548) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616135) (lf 16845668388) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 8781695136252470034526) (lf 3457357) (lf 3457357))) (node (node (lf 2214846487) (lf 126456722931736) (lf 2214846487) (lf 2214846487)) (node (lf 927853687049044106) (lf 102263037968442) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960551) (lf 84671790792716) (lf 7449960551) (lf 7449960551)) (lf 3391869)) (node (node (lf 1324114368157466630) (lf 837755298235498524) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912724066449) (lf 1117002666804428872) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307144808) (lf 14496858148) (lf 206716307144808) (lf 206716307144808)) (lf 1116978478823964700))) (node (node (node (lf 112711552835717) (lf 112155958018059) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224227823600260169882) (lf 1117015864433901664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025179345) (lf 126452293746774) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522845) (lf 1071957876451164182) (lf 3522845) (lf 3522845))) (node (node (lf 153933775577108) (lf 981870486713761816) (lf 153933775577108) (lf 153933775577108)) (node (lf 47834058006599) (lf 119855223881780) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 2007256) (lf 131407143526567) (lf 131407143526567)) (lf 3539291)) (node (node (lf 12819095703) (lf 1035940071326973976) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082829) (lf 12885606484) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 12349243412) (lf 974965) (lf 974965)) (lf 85770966892568)) (node (node (lf 102816082649251) (lf 981870486714220572) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698569923) (lf 1026932871938080844) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 13289062470) (lf 1007707) (lf 1007707)) (lf 136350985551883))))) (node (node (node (node (node (lf 548883) (lf 12885327883) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 1116978477548601372) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 981896874993303628) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105595) (lf 15570763880) (lf 2105595) (lf 2105595))) (node (node (lf 253963) (lf 9060401236) (lf 253963) (lf 253963)) (node (lf 12953559197) (lf 126455380951142) (lf 12953559197) (lf 12953559197)) (node (lf 123709890961617) (lf 8486511200076538052698) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227943) (lf 7305658335394219212826) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 1116978477548142616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 123153758814260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 16443572328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408225)) (node (node (lf 53328528793625) (lf 126450682986520) (lf 53328528793625) (lf 53328528793625)) (node (lf 114912724033677) (lf 12885770324) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 114359142055956) (lf 974931) (lf 974931)) (lf 9060122648))) (node (node (node (lf 1597587) (lf 136347495333899) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 125355869110324) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905995) (lf 1117004866230616140) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544902529086) (lf 130855172161606) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7600842271574581133446) (lf 125353386082390) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 141300197744801) (lf 125357211287604) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181492323) (lf 9150621011627589025888) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 1071965575314260038) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236565) (lf 5771788312) (lf 18143888236565) (lf 18143888236565)) (node (lf 1477237857751474244) (lf 1035933479894564922) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 860261) (lf 1130514567479771162) (lf 860261) (lf 860261)) (lf 3391851)) (node (node (lf 1008911880453062800) (lf 1117015860944044056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6375989323) (lf 1026943873228505184) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 127553416003606) (lf 2056419) (lf 2056419)) (lf 125353386082328))) (node (node (node (lf 882795696851353733) (lf 109964048785480) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12819308695) (lf 12886311018) (lf 12819308695) (lf 12819308695)) (node (lf 15101305051) (lf 1117015860944044116) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 7453151215494289850380) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 1117015861950873696) (lf 14161191059) (lf 14161191059)) (node (lf 14161600707) (lf 981896874993221684) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425541) (lf 9933070356) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457353) (lf 999917877820375110) (lf 3457353) (lf 3457353))) (node (node (lf 103914654638221) (lf 1035930175722176536) (lf 103914654638221) (lf 103914654638221)) (node (lf 1044953874766045380) (lf 102263037788218) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 58830516477995) (lf 1130534361642156102) (lf 58830516477995) (lf 58830516477995)) (lf 3252619)) (node (node (lf 6778298403) (lf 900805692213329948) (lf 6778298403) (lf 6778298403)) (node (lf 1712209) (lf 1008916274136907848) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 114359947362336) (lf 8121147479) (lf 8121147479)) (lf 900805696709787676))) (node (node (node (lf 1663115) (lf 12885934091) (lf 1663115) (lf 1663115)) (node (lf 34638576050203) (lf 125355869110358) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373646) (lf 1026943867054456918) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326231) (lf 8191075026037589147668) (lf 3326231) (lf 3326231))) (node (node (lf 85771907383428) (lf 136348502524010) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840344261) (lf 123151745466420) (lf 125907840344261) (lf 125907840344261)) (node (lf 65427854647335) (lf 2007224) (lf 65427854647335) (lf 65427854647335)) (lf 3473749)) (node (node (lf 6375596059) (lf 109956800512024) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921925) (lf 1035937878343729224) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902862) (lf 107761535320076) (lf 16040902862) (lf 16040902862)) (lf 3539325)) (node (node (lf 860199) (lf 981890282352754716) (lf 860199) (lf 860199)) (node (lf 941365585509941392) (lf 8486511190180933402696) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956185305) (lf 114360350015526) (lf 141303956185305) (lf 141303956185305)) (lf 12886311051)))) (node (node (node (node (lf 1138821) (lf 9060384820) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 8412724189696705167388) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 112158642454604) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105581) (lf 108864805060676) (lf 2105581) (lf 2105581))) (node (node (lf 1302673) (lf 126452897726548) (lf 1302673) (lf 1302673)) (node (lf 174830805049374) (lf 900822184887795764) (lf 174830805049374) (lf 174830805049374)) (node (lf 123709622460577) (lf 9150612001129799385178) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162411) (lf 7305676356389798494246) (lf 3162411) (lf 3162411))) (node (node (lf 120407194837147) (lf 12886310936) (lf 120407194837147) (lf 120407194837147)) (node (lf 8486430125394151096454) (lf 125352782102580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 720657312494387220) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297)) (node (node (lf 106113677910173) (lf 119852807929880) (lf 106113677910173) (lf 106113677910173)) (node (lf 8707854109071898132676) (lf 123158187999318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007667) (lf 130851816718356) (lf 1007667) (lf 1007667)) (lf 102258473893899))) (node (node (node (lf 1409392645) (lf 105565599653946) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 11543756852) (lf 1466531) (lf 1466531)) (node (lf 12765696389844703002650) (lf 7114244180) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249018049) (lf 127556905664586) (lf 17249018049) (lf 17249018049))) (node (node (lf 114359947894924) (lf 136348770959446) (lf 114359947894924) (lf 114359947894924)) (node (lf 9445602264933595545760) (lf 12885934132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789635) (lf 1117015861346893920) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 127557845844072) (lf 3309887) (lf 3309887))) (node (node (lf 1279039888305635348) (lf 126450682724376) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 119311039013063) (lf 7527172404258653405242) (lf 119311039013063) (lf 119311039013063)) (node (lf 991337) (lf 936836691275677728) (lf 991337) (lf 991337)) (lf 3539307)) (node (node (lf 6644097059) (lf 126450951569432) (lf 6644097059) (lf 6644097059)) (node (lf 7449862223) (lf 125357211500644) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 12349292570) (lf 1859763) (lf 1859763)) (lf 136348502523928))) (node (node (node (lf 581639) (lf 12886007894) (lf 581639) (lf 581639)) (node (lf 12819259559) (lf 109962706206792) (lf 12819259559) (lf 12819259559)) (node (lf 15101304989) (lf 125352782102612) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7231862344203410636812) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 125351439925259) (lf 12013756563) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 112157300195380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 10067288086) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244363) (lf 8560289160376162697290) (lf 3244363) (lf 3244363))) (node (node (lf 8117288054694580748428) (lf 109964048269336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99739700883462732043010058) (lf 8265123232001670463546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355992207350703931434) (lf 999913474338046032) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3449251)) (node (node (lf 94569074278532) (lf 981870486713958428) (lf 94569074278532) (lf 94569074278532)) (node (lf 6510223437) (lf 1117002666804412488) (lf 6510223437) (lf 6510223437)) (node (lf 16712130791) (lf 91270471270436) (lf 16712130791) (lf 16712130791)) (lf 85771235786780))) (node (node (node (lf 9887797112474035109892) (lf 109956934729739) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105015911276715) (lf 1008926174841929818) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269275294) (lf 123153758814294) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 891813891221798932) (lf 3195163) (lf 3195163))) (node (node (lf 47830836387863) (lf 136348502573176) (lf 47830836387863) (lf 47830836387863)) (node (lf 1026932878649893058) (lf 136347495612468) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608643271) (lf 16845930564) (lf 128108608643271) (lf 128108608643271)) (lf 3424599)) (node (node (lf 10805829787) (lf 1117002666804314136) (lf 10805829787) (lf 10805829787)) (node (lf 1495239061920104516) (lf 112163071639628) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407076245678) (lf 14496661516) (lf 131407076245678) (lf 131407076245678)) (lf 3441023)) (node (node (lf 58827831861283) (lf 7527172387765978988572) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 1026930674659786824) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360920) (lf 130853024677926) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 125355869397092)))) (node (node (node (node (lf 1138823) (lf 5771788299) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 85770363551772) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 136904298930377) (lf 9150566957436944203852) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007229) (lf 122058944790596) (lf 2007229) (lf 2007229))) (node (node (lf 1433739) (lf 136347495596043) (lf 1433739) (lf 1433739)) (node (lf 106115691405471) (lf 1116994970222805044) (lf 106115691405471) (lf 106115691405471)) (node (lf 8302034753247350751392) (lf 1035947769519194202) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375413) (lf 8781541983078813581350) (lf 3375413) (lf 3375413))) (node (node (lf 120409073901723) (lf 125355869110296) (lf 120409073901723) (lf 120409073901723)) (node (lf 1646665) (lf 136347495776308) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 1130488178931875862) (lf 7047274597) (lf 7047274597)) (lf 3457381)) (node (node (lf 123705863938193) (lf 136347495612440) (lf 123705863938193) (lf 123705863938193)) (node (lf 8707854107422429315212) (lf 136352327729238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 91269531746326) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 112159246352408))) (node (node (node (lf 4630683653) (lf 981886979388424203) (lf 4630683653) (lf 4630683653)) (node (lf 1387172460461703204) (lf 1116994973712973882) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 1026940568519524436) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 130855843250256) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 1117012562409111563) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 981894675969933364) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 125352782151780) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 972886384317087812) (lf 3195205) (lf 3195205))) (node (node (lf 88521223397517) (lf 105565598990360) (lf 88521223397517) (lf 88521223397517)) (node (lf 128107132035269) (lf 900822187169611834) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 1130517866820010022) (lf 136904835915977) (lf 136904835915977)) (lf 3441009)) (node (node (lf 15235063971) (lf 8456585240) (lf 15235063971) (lf 15235063971)) (node (lf 16040730831) (lf 136352327729258) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 14496776218) (lf 958565) (lf 958565)) (lf 94568470077468))) (node (node (node (lf 1138699) (lf 125357211574372) (lf 1138699) (lf 1138699)) (node (lf 1107989974287270038) (lf 109962706534472) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825498701915) (lf 136347495776340) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 936849886958714892) (lf 3244303) (lf 3244303))) (node (node (lf 29139004497941) (lf 1117018061242564708) (lf 29139004497941) (lf 29139004497941)) (node (lf 55530505183301) (lf 119852807913524) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 16845586458) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375437) (lf 8781650092559614853200) (lf 3375437) (lf 3375437))) (node (node (lf 8117414157133615890572) (lf 119859653066776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410416455883) (lf 981886981804605498) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 1130534363923857512) (lf 15906480301) (lf 15906480301)) (lf 3187075)) (node (node (lf 125355869642884) (lf 1116978477548339228) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709085573325) (lf 1026930672914841672) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 107763145932836) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 85769020735499))) (node (node (node (lf 112711552868493) (lf 109958276907019) (lf 112711552868493) (lf 112711552868493)) (node (lf 9224227824150620029082) (lf 119858311184474) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556818512) (lf 125352782102614) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391773) (lf 1071975468502990868) (lf 3391773) (lf 3391773))) (node (node (lf 86871553228934) (lf 837755296490422296) (lf 86871553228934) (lf 86871553228934)) (node (lf 1026932878448541828) (lf 1035947767908483124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 16845979722) (lf 135805324288199) (lf 135805324288199)) (lf 3440987)) (node (node (lf 10671579287) (lf 981896874993221656) (lf 10671579287) (lf 10671579287)) (node (lf 114912724082885) (lf 112163071803468) (lf 114912724082885) (lf 114912724082885)) (node (lf 909393) (lf 87970862596116) (lf 909393) (lf 909393)) (lf 11543830539)) (node (node (lf 10994736881380117200906) (lf 918820091528314908) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5839151123) (lf 109959619362888) (lf 5839151123) (lf 5839151123)) (node (lf 2056315) (lf 122057199960106) (lf 2056315) (lf 2056315)) (lf 11543592971)))) (node (node (node (node (lf 1204363) (lf 125351036878859) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 11543412788) (lf 12819226795) (lf 12819226795)) (node (lf 16644776136) (lf 9150611993433217990732) (lf 16644776136) (lf 16644776136)) (node (lf 9445858999802391134396) (lf 114362497499206) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1695879) (lf 119855827861590) (lf 1695879) (lf 1695879)) (node (lf 12819325087) (lf 12885590068) (lf 12819325087) (lf 12819325087)) (node (lf 9445746396616225063072) (lf 1026943867457142880) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3506485) (lf 8781541985277836836906) (lf 3506485) (lf 3506485))) (node (node (lf 8043618172539944263818) (lf 12885327896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 57729796874309) (lf 105565599203386) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032807) (lf 1130491477735243802) (lf 8121032807) (lf 8121032807)) (lf 3408231)) (node (node (lf 1008894837821505680) (lf 1117012562409111576) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465223) (lf 1035947773948379226) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 111060741341206) (lf 2056439) (lf 2056439)) (lf 9328820248))) (node (node (node (lf 13221601413) (lf 1116994970222805003) (lf 13221601413) (lf 13221601413)) (node (lf 12819308723) (lf 119859653738586) (lf 12819308723) (lf 12819308723)) (node (lf 9224371956933029675162) (lf 119855223881812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 127558247841886) (lf 3252619) (lf 3252619))) (node (node (lf 5570256915) (lf 1026943869403299936) (lf 5570256915) (lf 5570256915)) (node (lf 13624713411) (lf 1117002666804314164) (lf 13624713411) (lf 13624713411)) (node (lf 13134604255219359170596) (lf 136347898544234) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3260743) (lf 8560289157077627813956) (lf 3260743) (lf 3260743))) (node (node (lf 103914386186381) (lf 102260353220632) (lf 103914386186381) (lf 103914386186381)) (node (lf 972891882211819716) (lf 102260353433658) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136355080093896) (lf 130854232694894) (lf 136355080093896) (lf 136355080093896)) (lf 3359091)) (node (node (lf 12013887651) (lf 94568469659676) (lf 12013887651) (lf 12013887651)) (node (lf 14966972615) (lf 918844280918343752) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 91270202834976) (lf 2007269) (lf 2007269)) (lf 85765396856843))) (node (node (node (lf 614411) (lf 12885770251) (lf 614411) (lf 614411)) (node (lf 16711688377) (lf 123156845822036) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1026940568519524438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 828750302298767380) (lf 3162391) (lf 3162391))) (node (node (lf 85771907383428) (lf 1117019160485757030) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681079912863791333380) (lf 7114227764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 16443031590) (lf 61029942616103) (lf 61029942616103)) (lf 3178833)) (node (node (lf 4228128799) (lf 12885770264) (lf 4228128799) (lf 4228128799)) (node (lf 981897982156300426) (lf 1116994970625966138) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523735147) (lf 87970325725196) (lf 8523735147) (lf 8523735147)) (lf 3416479)) (node (node (lf 15503515811) (lf 837755299711893532) (lf 15503515811) (lf 15503515811)) (node (lf 123709085556881) (lf 109959619199048) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 127554355527716) (lf 141303956300009) (lf 141303956300009)) (lf 85770967695388))) (node (node (node (lf 112711552966797) (lf 112157300195339) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953559227) (lf 123156846067808) (lf 12953559227) (lf 12953559227)) (node (lf 141302345490649) (lf 136347495776342) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211553) (lf 1071975468637208598) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 1008892084880637976) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 1026943867054456884) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 1769595) (lf 127008828350631) (lf 127008828350631)) (lf 3277151)) (node (node (lf 14966579351) (lf 1117004865827602456) (lf 14966579351) (lf 14966579351)) (node (lf 121509793849541) (lf 119859653066836) (lf 121509793849541) (lf 121509793849541)) (node (lf 958563) (lf 104463537258516) (lf 958563) (lf 958563)) (lf 85763786211339)) (node (node (lf 6862972516324592599178) (lf 1008892084881096732) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 1035940071327039564) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 13557497930) (lf 1007675) (lf 1007675)) (lf 136350985707640))))))
set_option maxRecDepth 524288 in
private def p26120 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222592c26708ea2c920f8c0890caa1d643488267035607c2148c26705213f360bf825c8e831d7c3a085969f97116c5904fc9857a0bc27e3c04101bd3f1605180a10ad93f0e32c80888ae3140c2b84d47875e351a368c00b01121b4431c46958e021a527e0c05101ee05f412a4fbf81823ef6028817f01ed2a4606c80d715211ae63a386b89f7706cc10b4fb980a205c407b46c18d621b027dbc0c101c919ce35787010ce53ed601e82070366073a502c06514093ece12282b0816301040584fb187ea11542174faf88aa328a7d6c05d03e13e862da8fa09f573d6406181569f531834304821a940b180c50246a58ebe1a927d3cfa31f411d763af875d0c090c3602a83b3057a0c327d2c04101c928160dc821d04092416482893115be03644ea4905920a035c06d8a04920b262406e89048bb317647d1c6050e961d7c3ae46498c921ba21f6c3ed08f13e862e185d89f3f1db437ac75f0de90cc619883e68e9b1d3c3a6465b8cb602227cec6f10e1a1dca371c75f0dc53e662dd822b04713dae2d5859f04b918a62e584590c513c3e11582369a3f05bc7ba412382ee048a68cc0630c02180c061813d0241345e1138a85876e15b23b4c76b0ed23d42043c08719d111ae2358cd694e70f0c2b64a35881e1a4e05b8f96810f021c7cc445d844e15b2058c1b1039d021e04382271ede183430580b100223db41238cdd19b2335401e804102a63314666812d01f223d2058c24701623db404382271ede336466a8cd708ba03e40728ccc88bb183430586010c062454486810111ea03940a840b1804a3462043c63b010e05640268f6b0c02180c5428a73146a2a2c0f38cdd020611746728d0919ae06ac7ac81f3004a004401380b101861a4c0e98f0f199a1d1c2678cf70c7a33bc15c803700152a1631d8159150a091c68b8f59004a004468cc1cf19b9345e68f8d1702b63462542c63b1a1a3dac1238f6f012e0294672854502b2180466a8cf702c60d8c66b80271eb11a3e3ab868e8c77343431d83a9075a3e6a31dcd0d1f3201347bb8f9d19ca017404486550c761a447cf81ab00ba18042d3859f03e6151467b8f9b1e4a13942888a849f3f06ac02e863f03e6151467b86891ef93e763018065043e080c31f820719b91a1e3a3868699bb079466e4f9b8c0233dc7928cf29f333ddc6704d378aee34da7cbc04b01123e0407a46a38ed61a8a7cac0ad091e069268fc15d02c6347a7c9c7590c9d3bee2cb86051df61cfa7c8c64b0c513e3e2da864b1ea13e3677387108d0b1a147c5c7590d213e260cc82b2950b2a142af8a869f0f022403786530eae1932344c3b10d11191636080890c8a197232bc65701111af63a386bc9a6b01340278d348d13018430086889f0b0aec20783068247018c0914f83816e3dfe7bf80888cc71d1c3314f818cc61d1c32b4f7f8cb219940784f7d8aee33ea7bdc03d039d197e3ab865e9ef307cc7b386909eef09146744f75826e3dc231fc60d0c12180c10b821b00ca087c31f4f73843618fe0d982048c6f0e7c02781670112194c32b86370c7e1b7c35e83d308aa0c0a368c7590ca919c633887310da13dc63018601023f018c08f4f6f8c0605cc15282a09edb05e47ac4f6b8c06075e03281d68d130df41af46438c861a227b4c76d0e4f1d7c39341238c06180409141d7843e080a0e8c1d10026075a091c0c902453d9e31d8f658caa02226a3c60107560e9c6a38f251a991ce602982230362078a323c6470e713d8e2e186271dd33ba42eb4f6180aa0af41884f5f802a00a40e74f5d8b923d6e313864b8ed2192c3adc75b0c093d6630186011eaf018c09141bd81460a820ddc1bb037a16ca324c6490ea53d560c484789ea704040974f518b863d0279ccf390d451a663af86989e9f16e41f884049e9b173417f84129e9706041508f49814a11ba7a3c5d10b7a18bc12f85f29e8b11dc7a1c6e30ebe1c1a7a0c5f90c513c4e11c869b8c0a3c4c34d45db8b6a176a79fc2ff1d951d0e3a185969e7b19e4372c74f0dc919ae324866a9e771b84379c76b0de53ce63b587488ddb1dac3764f378c0609dc13c823304013cd633c8f338e9e1a6a798c025004e12da797c45100ea065c0a94f2d850e187a384c21d04010fb63a6874f0e110f8e1f1809307d93cae2dc83f108053ca6008802705e106d60da81b31e413c9e13b8f2100ca06cc10f82009e4b019c1dc82c506c53c8e718831d1c4109ee301828104f53c86301827a9e3f0a1430f4f1d8126028c0cf4f1b80aa0c3235fc6bf0ccb1cc433244f789de13dc2d94f198132027c0154f178b6e131478ac6050e2a3c4e3a78760836f06d40db85b29e2301541dc830c9e1f019c68283bb06c53c362f684229e170f0c0534f09889a0e520d3c44d073106860d3808f034117d620b85f48927120c1da83ea8917124c245861e9e0f0ed41f5808f08d911ae67b84291a09119e23580a308cd3c160ba8483076a11b2781c4510512187a780c4510c3d3bfe2fe834d085a3bf630286f31df71dac3ad4ef98bfa0d342a64ef78b6a176425f8ef58e961c4e3af87129de7113430f4ef18bfa0d342194eef818e03440a84eed87b20f840534eeb8b6a170c2fc850d0a22144c2ad85d90c4e3ba63a48ee78ed61da2772c5b50b8e176a771c0d102393b862fe845507ea10b22ebc5b50bad3b7e1e683d11831) (q (ReplayFast.packedGroup 6 0x3c6a5d2c5ed083d2d3e00d81ce842b0adc1824211842a186c10846df844e0a821e9c6df07a52cb601e80a9041a051c040476b899e0bd2161c2c3058216ca3b3c03d041e0e3404247658c9618923b1c7610ebf1c2c23b425b818203da129c2530b4a096a31bc05b0c6d194e02c86528eb317e47c84757874e3e123a7c5f91f1d1d0e3018f2681e30574078473b8082073a398c5f91ec517d62de85f48aa317ec2a8454d8bf615322a7c5fb0a9d152e2fd854a8a9317ec2a444358bfa10d2218c5fd086110b62fe842c898316dc26044c38b6e130a082c05b020901c602c807083e701740f9410780b6041a182c04f060901b602c806c86a3017c1a84303809e0c0a183c04f060d077602681dc81eb012c07a40f3809603ca1a7c05f069d0d4e02f835280df0164037472b879e0dba11dc5bb047508e62dd8238847b16ec11e44098b721022203c5b9080d10162dc8404846f16ec11b41f780ba07da1aac05f06a918962fc8624886717f4219442f8bfa10ba135c5ff04d509a62ff82688bbb16d42ee44038b72100a313c5f90c4d18ae2fc862a83eb01740fa44c58b6e131225ec5b7097912fe2db84be8e431d3c3a147158e9e1c82377c74f0ddd1b163a786c48e1b1d3c38a46d98ebe1b6233bc75f0ced1b2e3ab8fce8c6b1d5c31a46b38eae1b2a355c6b30d551a8635986a08cfb1acc33e466d8d6619b2385c70d0e151bee38686fa8de31c3437846e98e1a1ba2364c70d0d9119ee386867a8e4b1cec39547238e761c8a36ec73b0db91b1e39d86c68e2f1cec38b46418ed6190238ec76b0e491c0e3b5871c8d631ac438146ff8e621bfa31cc7590c711ade3ac86b68c0b1d9c30247618eca18123a2c7630c091cfe3b086048b2f1d142cb46418e7e165a005c641001518e631c800a8c6b18d40054b298b763c3a539c5fd1f6118a62fc86288e1301943844493815a124a1adc06706b50216030808489a716fc269435d80ce0d721b0c06706c1078e02981e2840b019410241ff80ca07fa100c065040109de30182768bdf16f42f7443f8c0210fa220c6010881110e3008442887b180421e430f80aa0c3a041c06101050206030808081ef014407b44d18b7e134226cc5bf09b113562df84d489af16fc26b45f18b7a17c22f9c5bd0be509f6301827c84f3180c13c42758c0609d2523c0631dc50476031811c8237018c08d412180c60482222c60108890c4602a8310862701541894701858a3c4236ac5530c3d074e1c383e6829f0aac30f855303a505360a7861d02991abe2ab82128d5b1ab409481271c8d1ab6726812b1cc51a0e2ab838e8cdf123c0d04659828200ec074465582ea12040cf431580aa0c52327c4810c7b05d423745f79e3a11ba132c0ad07cd062e38086ae817b1ac436a4089817a062c67b8ceb00be05bc7b88135024a3dd4091860119aa3314666804b02d200bc036864f0eb2195431e808919f60e9c7828d04831733ac67b866f140a181c30682b1017a017c0918cd519b2012c0b48265199a02cc07c818b02f634141d38f7e8317048c66a804b00be18047b8812503161a0c398865901120e6c1d3854788e23412132cce51982183430085f70c12180c68c80c3042e3d645238a3f02f6292c518854704ca3412078c0b301f203c2348c02705ed19be69680bc8ae3072477b41f18096013468d40bd99ae33ac2b8826703e202f450286910cde33a2348c6011a1a2e945a7466f840633cc11286010c0609245398cd508d61ab46824571817a281467241f199d6181c30682b1017a281430185711a76099c5968b2903e23f5c2af8d4c8ae302f4303860d056228143378fd70d210a3e1d383a91aa9080e1e08570817b335c67580bd04063374147442b88563bea66ecd0d0c022e967828f7c969f33942358b4f1a090a3e67b80bd19c2343402683a902ca016c6828623051d080e10185ab0b3e3f345d2420399ee02f466e8ba51ece180410184711a720ed469b42038c0234cc23880650c0602941da8203040e15dc0f28d309a67180423880650c060294101820703ca34ca5d2c6070c1a0ac405e86011a1a11ac5d28d049ecf18047e98d4b80ca183430486031ee6080a5d2c62317493376303860d056202f4348c6031a1a33942a28267165102f605e86030442019410281b319ba338205ecfc5017a33da0f8c6010c062c8c5968fcb1a9502f60f8869119ca1804782816500b63384682804d074e3d9c05e469183e20edc30084710c0e1834158866f8c02180c672846b04ce2c8a31ec39d011107c60b2805b19c233ec672804d073a07c2310c3b5014d109e005863d0ca109963108265084d02f6348866f085218042fb860319c233ac66081ab04ce02f40fb40878c7e021a6a1c3bd1fa9109e2138efa9a5b048c7b540bf82ca056c69680be969f180430182670c462d5a366c0890d9a19525a4c6010c062d5c5a784591691042602180e0817f05940b38d42817b2d5c08485470c4202fc05e8efa8d9b1d64366435f80ce0d7a6a0c0891f0203ca696c6011a823c146964fd98c020d8e03383628ae308942b8469382ca016c3494fd787863f56112856c9fa702942384fd19fa20d8a329c0890ca61d5c32680709fa3007405347478c0601941108205005218041de83628d5b103c5a4465d8cba022231ec7470c790a3e04486590e621ab41474fcf8ca6) (ReplayFast.packedGroup 6 0x413a893c44b022a0542892d11105e9448e2708d7aa243187c22882f0a23f14ac3d491110f4d447613f82b0a1df1f2c87747ef83921fba3c6c8311006036c3c6511b8896187a88cc0db2206445e84b8f98a22b1ea43ca82ff0f41444e0f28dd2a2230154029910f895a1432886c0551bf9442e006801b03a9442623b86ed0e09441e7559105813e02341f5510381b63d3a880c22d21ff0a0413b50fd82ee03da87dc3c1061d43e6051809303490d6e1c182bf06b543de21b8f569e030a0c78050f5859a16ca879c04305ed43c63a287250a91414639286f8940309fc8284901a1e243cc48080db140143ce06b80dd130943c649689d101b22b6a877c77d0f3603743c347cba1da1ef406d87caa1db036406b880ea1d7180c13f861ea1d317142eb4f1f8c623c7a873c4a5097943962c385892135438e227849aa0c305cc83050dd88ae43742c8858721c315247b48624a1bf34341138568a1bb115c82a90d8a1b7186c30c815302a200ec04250c5895a4312817c4d309a2011481750358abe129481a8548a1b3115c21650d78aba129c2a450d58512155c03f8216a1a70b8c175802a8d230044348469b8b761a6a868c51d11c1433e2e790cd8c5e17c2865c75d0b1a1012864c6e10dda1052863c0d91e9d431629a84d0a1870f342bd50c180ce018c2258440a17f0f4484850bda0c611e2005c00b01e142ee1ed849ea1733b9c31345978b2e42de3748402a16b018400f800f00c642ce0728154a1631ba42cb50af88a20e52856c74b0d323e62855c23921531a843aa85da9fff03547ff50a780c2019410b82110aaa4222852c7170d39427e143806100c6427a81bd0370c091a6e34d8b28a14716d47f250a1894a12fa84fc44f0332054a7ffc5b50ec21cfc3748ffe90270d342a447cf8a4e12fa3e0c34d08591e7e1f984048f031e043e0878901ba1e7a3e0c0d901ae204a3c0c7810f82036c3e7509d869a153a84dc405213308e484bc6a10dd54256030801f001e018c072814ca1270fd477850918e8a423e323857aa11b1d1438b84bca1171c942a55089801e00840ea50879fe6152a842c5ff0eb9420e1f58394a10308ac789507f88ae10ba324c64908094016802873ea0fb40b4201507b8b6a175c3a587130eba162c25f5079843a06e40f14f5d8bf215947ae41bf837e07042d9507780ba196a83ac1b103c541ce8188289010541c6237808f07d141be2e48626a0db05cc053506b889a0e0430f506982ea029a833c48f08353d961e083128c7302dc0b1804b1eca195c7cb86390d0e0c040ee47698ed21d22832c3f3085d3f6e25284c29f3f011469b41f79f3e10ba081c429069d00262a28350800b0ea42a2836900de193434786b306a20d4c00280091fb6040c0fb50638e161d82830c065043e029a82fc0cf1ead35060258d40a0bb12cc82dc5d30b6541662a59057851607b413a50558df61dcc37c87250abe1524829c5850c494146149822d04e9413e228807f02ad413629785271619412e1b38476a0931b84823cee70c493f861458fe0a08b128c25f50438e061c4281ec3f12079410622c862908f240fe3858772a07b18a420286e50edd03a6317861e81c703a400880e2a077157c31348e38ba217ba46ec7252031224647185f900be017446e90190e4a224481cc5b90e8940de33e8132a06b12f4819c70d0e510be62dd874485df0bbc00a82f8a06302ac042502f857e0bc2816c6e90ec140ae36e8372a053115c23c50278bf21d72812c6e30e2612f42c88402886b116c21a502387e21b8c201454d8eb61c742a650218e8a1c942a7501f8b5a134c268804505820bc280ec6a71e663e6280dc753080940662af854ca02f06641575015851609da807c44b201d404e371845920231c1c23b500f822a10fa806c4b10055402e2b98624a013115c21847538dd21d4c2ed500780b6017c7ee83f30dee40163728404a007170c2ed5001843e0a827ffc74d080a161c2ed4ffd896212bc0154ffb8502187a7fcc1970322029a7fbc3c70306126a7fac0dd02653fce39287449fe318142c185da84d71d6c11586a304d53fbe115826a9fdb017c02c8fe29fd7017c02e8fde9fd317ec2db87449fcf1d343944fe59f46176a7f1c3cf06e13f860c182ae9fbf12942a74fdd87e610ca7edc05f07521b2a7eac0610152029a7e9c011039d3f3e30d861d071d3f3622484429f970af41958f1a9f6300fc04146bf86be0d8c15f81a68cbf01040ea462182ea02b431040f58096103c3ab86bf01e901b6017804b00da03c432f864c80db04b40364f938b7e07527c8c36b0066194a7c7c44f02ad3e16223844d023a00440414f8182ee032408d4f758aae0e5a7b9c437148d127604980910ad9125e24e8611092d19fe036867f03193dc6061816f026a046a7b5c03306da01c27b3c11b023e034421e4f63814a0f9a793c03b01c93c76248861e9e2305cc0d24f0f884a11a2785c3b508dd09360b9819c8487090c12682c985920b1c2d94efb85860bc2771c3b3061d398e34d823a9c9b01440be80a69c8f120c0d24d4d854234ee1418d3a820b099c0b281049a7708b47904d33830234ca69cc04505e119fe7c9867e9a6f0b0c17a4d33844e3c2a698c3bf062534b61df8f1a9a3700940724d19831a1a0466ec66301e1199601481d480171994005420d841e083430f4cc1857a))) (q (q (ReplayFast.packedGroup 6 0x10448968d828713123430f809f011a0e241f34411800e114c0c183e506b6456474187e9062e01448968d811ae60c6c2078d8d01c210428acc019001a121c22780df1b4d3a0e00388a707ca0d6c3f4887b0c3e12348a6840f1d0545360288d9b06323682854c31d22b13a0e1ad83e510f6001c45387e90c3e18c44274da7a29a361a453c453013e026c028801d0032180466a8fd91eb2103c235889e90f7006400680e51991104630786190822126a070c019001a16f42f6862d1b1a3864684888701c20b6416a844f114e1b5443d4d85862e014466a8cd11b360c6418d8da11b4e121c24685ed22ed1fa60288d850fd235cc6d391650bda3a0a6c2c31b225a36023f4c40f1b0a1fa430e86170c1a186c006801b0bda073c78f82609b0b103c30d83171b0a1fa66c690a90fd145e6029912d1af545de208861e9e3b458c78e4d858bda442a208c09f011a10426acc48f22091d5e25684d08c8b1b1c3d787510bb9143e20787a086b70c5c00e800d05e2006400680e506b51036028816102d6364a1adc00706b610348bb850f02d60eac02980491b0e35ec6ac8d8d06ee13846c286450ead143e003835b07ca143c2069177081e0b4428985ed064e1b1c3a885dd115945de0288d7288c30c5c786440d800e0d6c1d5850f07ca0c5c028831d1ae63634207840d08c211cc78644619ab2133c2308d789ab3016402f8d5907063612230c0531af606a40288d7302d6012432b865d0d0e1ac423081dd013e027426d85610ade363a206c35b0a1e0c746c683e50bda10328bac5ed22db0c5c20f435ba25a0d6a8b4c6a1047944d62208429113d143e8968d7c87cb143c00c800d07ca113c0738d8887cb3624287831722d2027c046913507c945a628780071b1245ac8b4916d013602340a2819ea2d30064006844f01bd143e029801b22ea36248b591691c6237a418c8e150a1e44ea8bace030172001c2298317013e023402a80511c42368c20783e722ea155c3f4517599fa34048b7884ea27f44fc6f45173813e027400e8fd922e33dbc044516f8c62187c1548498a2db01446e48e311b4611d4451c40f114545ae02a8e20a2d30154791cf231c7542a600c800d2151459e85284c49aeb027c0468d74a2cb006400680e68ed31da47d05163803200340a180dea2c30074006844d05e1457e6d9915d8502046a854c28901cd37c636383269b97007400685bf05e935d61c283e699970e7c0248ccb1be20174365864d0a82027c046801d001a154c2aa808506ba359c708836900e1332e04e801b040215542a04cc79c520dac6b64643822a139e1168276800f44b400344e3a1523e6221cc01d001a0bd42a982f088230f9c2a98540881b0c5c2a04007800e0d6e02a8d82835f0c5c05dc01d001a0bc205cc3172209001e6c58317000e1e442108d88800f014c6bd80511ae635f404f804922ba35dc0ae8d8908fa361c8a68dcb073e0c7418c85ed000e0bfc2068411017202ec02c805f00b635646c28d7508720d6a05dc15d0cb6190c0ee40b99b1235f42f68ccb00a635ec66381a9035e02e46bc87110e92133c26085d711a502e60d781ad0c81001e66580531af601446b98cc700921dec45686571f2e1af400380b901760c1c27384e30bae19043a4515d890236228adc5d30a21456618d8e12a27b12b426951358032003422880e69bdb07946f6510b8a8214fc25684d69d070a1c130450f899e197a285c50f0b42142a725c09b011a06923b5c01d001a1daa724c4cf221504ae7248e830256392a724c12d024e3922889c5c30c4944362ab807f073142b63a58eab8d3208da6d4d0ad0bb9357e7558d5f025636a2755c12d024e35726a0c09b011a0694899477980b2017c3bc8d65070637fa3d4c77b1a811e4675591350f2217b43d4910d062e014c00e800d0632378c6fd82f5099e444a3d4d159226a1e442f085ed0a26014c02882590452456c29c85370f0e1e9c89e87a8a2b71e548acd1350f2217b48a5809b011a006400681a501ca44ca8abc0551bfa0c747034dcb80aa363418e8d828f23014c02887911b4e079c6cb47918136452c04681a5013e1e442378dca8f231e440298019001a03e407291559b1a079c6bd515380aa01446d3831d1b39454602a8dcd063a37128a7c0550a420bfc7124791a2961e42893c283224d453602a8d83063236028a5d135219a17b404f809b08de3812866c5d104be43328a4c31d1c7d451e0ea91458aaa187a8a1c0db081144d689a8e38a2830f4442a513d839244e68229137a14a08da755ceab227a44e47189137227f079c71d513d9d56003400d81d5227244ee0f28ddca273014c6f45137813e023429c83eaa26b027c04d846e9d57027c04d846f1d5544ce6e08d7d00a244c607c8d98a25b006400680e4a20f097c0d24eab9d5644147194ed7813602340d28287033d3aae04d809f08de3aac896809b013e11bc0288da51dae097c8835129910e036c40a51078136027c237808d003200340d28dcb01f203946c54eab8bda0cec7554ed7813e027404d91292262136c883833b0ade11bc3da85611dad441e894809b013e11bc2f69106a26344a42f6809f013602343d4853707d611bc7555047a08e1c12897c56d0a1d44a6894912d813a026c029805104a6174412c90cd045a0a82895c5610c491d7e3af8772a253097c3c8504f8512) (ReplayFast.packedGroup 6 0xe060ae839f0cb10d6e831847a84db121c13642fd839e135a136c48d0c3d07fe7d6869520ed02ee01881ff01760bf43d040bb83fe001c05d8dc90eea057432c40bb83fe00c40038317070238c418c839f1c2a02ec0b4826d1c1902ee05980491efe016402f8d6f1c560e0c05d426d862e00c41c08e31063238541c4916102c636dc136835a871301bc01883811c62001c05981ff073e450402482a51c1a05a43ba8f7e870307fc0188317013e02341f584830a1e38e20ffc031000e0c5c04d808d01f237240ff8e15063238c41c081a5090638e4207912887030e2488241ff800e03e46e48cfd1a0201bc18b809b011a007400681ff033e069476b82ab22420c5c21c41ff862e001c03780f91b9233f4680916103fe0aac154847483ff0c5c8b08031000e01bc07c8dc9070238c404d808d033a07fc1adc439006238c41cf8cfd1a02001c059861f090a38e40b5840f06b507fe1cf80531bd2027400d814702720a241418d6f1b6e07fc02c802f1bea06ac31c438199fa340404d808d079235d4715910522c2120c2458e3922de103c0ce8139226a36da037ce0300a2366400380d508c244cc0188317013602341c0806f081e381424081a5229610821c0c00701aa11848998031062e37ec18c8d591c0101be1f28461000e339c06a913319d200c418b809b011a3564700839f00de35040ce916109221204702816b01760d943bc8475024a01240a38f871ac901be0298461000e378c18b80d52266356470086451ba606a41f2801d001a0e0403782f08703118400380d5226606643e880d7102901be230800706ca1de405980d5226600c404d808d0092067c092845108fe0e341c08d651bfe01bc15d84268c8b0c5c3b5915688ff014c230800719ce03548998ce900a23b5c23f861e87cb014c230800719ce03548998ce9062e026c0468051005e00dc01a8d651bf6374c1f28b2d0ece187c24881a508ff0a9c12944618062001c0288d9901661184700839f08fe05ac20780510f52366223fc47f00621184700831d1c06014c0288e0509020f443c888c704a60a2c3b488cc88ff11847008031073e001c0288d99009237043ba8cdd00a236640ae80490cad118618b809f011a0fac0288d9900621e84701840f08fa38120e9c09f011a074a1f2c01d001a0e2c17843c9803a00341bb82f08103026c046800d033a067c040808309120e3478f4389833243ba0c6c09b011a392c0ce8489092204fe0a3861e81e7026c0468019001a04fc8ae808081c300345a7403180aa001c18b80511bfa367405980e11c420f246e280f902ba03cc331868100620f9470f848708e601540288d9d02ba03e46788cf3031a118409683891ad10f96239805500a236740ae80b301f203cc33186810cce1ac46788cf30136023400c800d031a1184092812d024e35a46d98083010204747c28557084a187c23f8e230742117a1e4c0551c4201446ce80b3062e19141e491051c3d0f26725805500a236741528e0b02d20f941e48f970d2601646d981371ad1191602a8e21091e01446ce84811c4605ac3cb80b307ca066413043e580aa01446ce809b011a19540cf8e23091e05ac70f83a106b71dec7cb40e180aa0384710426d8136006409c826d0235038602a835b1c3e00c400380511b3a37f46788cf3062e0074006864501f203bc6e284890922120471187970f36187c07085570aaa0bcc2a083e481c30e8443d805300aa379404e80490036195c34387e901c121ee04e80550036017407047e983560c5c0ee84db0a7e453a3cbc0551c3e120471183a1092212246788cf3062e026c0468049003a00342f683e508720bc430f83650552067409281471ad201640178f868c8b01541ad8e1f006201446ce86450902388c0b583a10f2d1e6e15482608f2f1dd402a800700a2367432cc0b300923dfa322c05506b600c42398dfd000e3714230805519e233cc18b841f0c8a17b4316844d07ca11d621c861e88c301540288d9d02ba012468c8055025a35a404d808d00aa00640068125024e457c040435b806201540288d9d000e0d6c6e280f908c245ac02a8e251bfa11d43d785e50a36447a322c79b062e015400e800d0f2e0bc416a8e0e88eb01542968e2488c30154018835b1b8a3884289800700aa01446ce80f9078e37f42f6864506490d6e02a848f1c4100c602a80071bfa01540288d9d062e026c0468e2108421e448828e1f0062441c6e2403181f211d43d24007862e027c046800707d60d6c02a8031082337f46fd83191c0100c61ad803107cb01540a58e0f1c3e0c7c712414ba152386418c8e3480630f94230800786b60f94003805500a201248bc814b082200c47078dc51b3a360c247816b1c3e19641d08d6900660c1e1b6865281c308046f94031a2b221ec18b8051114e0c1c6c08d9b1b8605ac207848f1e3a458c8548e130cb2038470c8d67199600c46eb84cd0a810c1e183848f225a35da183c2b706320eac04f809d0092369c8a68dc702d6103c32c8d6d1ae61b0418384db09ca15bc71b441182960d6c1f280551bfa37ec6e08319091e38020a5d17906b60f94003831700aa05842088ce919ce35f46fe8dfb07560c6415b8e01090e1fa47418d650712052c8b24e83809235ce02c865c8fd301546fe80511b32103c1d5809f013a1b0418384db09ca15bc704441180aa)) (q (ReplayFast.packedGroup 6 0x134a6cbc20500520d8a690cad71a422b7a6cac51921d1364e17390c49b0b05dc064811c8d03176c3a586990dc61a026c0c595080935d684b84049ae702b41f54d71a15a177262accbf193217e462a4d219a422b8a6b7c523005d35b63a585dc99bb14cc2568cdc98d7116c6354d69894614548464d6381ba08f23abc5330ead358681684069abb0f441ad4c559dfa3152390c0ff05161c8411490fe9ab31c9c695c7350af5349e2f68dc09a4b0f442bd4d238b9244aa690c5f515b1346625283888acf159c0f284ea99cf0a7c12b4cdd8b9e141a669c5611761333e2b08c5099973ccc11e490981ba036c4844c5587e643625f8c40308260c6423b4ba587e63f7479d8402969f037406d88f8965b32ac22b8c988ae314a42b847058de61c12502c01503a923fe00d809d040903a62de80e8914f02840d248938aba31522a8c4a70aca1542447c1b309ad221606e8f4e90f7144428485371e3521de04e802a90d30f6c20b84949047157c398480d8b8e406a405c0450731200617483988fd31c943b886268faf0bb40e684d68f9f16d42dc8ae08f97158483747ab82de029a3d4c2ed07311e6e06d80dd11fd1e5e27080b88ef717ec81047798bf23e9a3bbc00710151dd62fc876b8b86428a3b3c74b0bad1d4e0c4895a8e8f037436d47099fce406236dc4090d63425c11e4693800e21a210ec33b0d2506e60dc821d04091a4e197850a8d0f159479f46718bf619c2340c4050cff165411c426b8bfe09aa338c4a52041199e2dc80dd206d198e2fc86598b863f9232bc5c71fc919162fc85fb163118e628a913882d70ed483840f582d603d22fac55f21b910d61fa843488eb112c23a45e588a244322b4c0c921f9159e28a90448a9b02ac83940f1809603c21f2c62d0be9048602d860100be349c7928d2500ba348c5028d210e8e34ac2d3859f07c9047e30086030242009c08f80a306c605e40444547813601546798601013e229c2a340f382f603ca287c17b1ee510362068085091b004c00a8483840202941ae447f8b2210ca23ac1150881118608a8439887e16c4790442780b601747f7440d8122024c100802906b90f96272851111210dc61df8fca82630dfc21c840d00b6017c23083e50b76186430780591fda0dc446283c7084e127c4768183033217e43eb86050cfa04c2230c40d10bd10e636e840d0b761d142fc88ec884f10341f28893087221dc20b88e90f56109c455443980be01641e682d506e21b6c3728f2b1155109e2e387532205108e3fb8555119d10860cc90e2881b017c02e840d1fd64064400855511b510362fd85bb1fe50f962dd805f00ba0f942a9887f0bf63fcc80c888487cb0f942dd88cf0bf63fcc02f805d2032236a1f2c40d0aae0f9443f440d8fee0f967f584a50e520f263868388871b08b412a438983921f3a1c0c18305650dfe1bf880d0aae1f921bfc3890702207c02f805906e21b5c38e837e87130e0440f85770b6e017c02e88230bf615321c0c5550fc90dfe7f588228557009400881d484db16bc28641dd8b6209620e9c1ab03b906be16d8fda835317342e385cb197906360a78bf30aba2fda0a7c5610abe2fc20a5c5d3095a141a096c0dd2079041e298852f17d903ce06890f681c316cc16180bb896a00aa05cc5c31dd21892037c4f321f500d60dc87088063159c0528568800f001c01a80511b45001e01a8051199e334c003806f006202e46d0831d22a60f442f688c7005f3e8c2ee4007817611f42478051006a33540378031000e0c5c6688d931b4a10340a5826d01c200bc6ad40e187560144046800d03a641cc0798d9b06ca0df46c882b71b3e02d40938429069e19c4083402f80a200d466a80bb19a200c4037814b04da123c23e8da5081a364c2398007005e04b407082890f9619fa070c03500a2014c6cb80e103ca36520a5c3170c3635d46c240bb806a01446d091530062453405d8e491b2902ee028803500a607946cb4035806a02ec003806f0062053c07c916d062e17b40a583c71ab206a418d8dc2829f02ec0188317029e0634210414f806a02ec0378031029e1ebc2f6814b0f4211f42078e17063638fa0a7c0bb062e175420f4035817601bc8ba803481030fcc2014035806a0c5c05d806f0062001c0a78081003a003417a81af2222179420f41af80a606a40d784e11bce35646df41af911e036c41041a99c6a35646e6418d8a1e1e420a7c00701f2020605d806f00620c5c00e800d01021794892911481030c5c20f80ba806b001c01a80f90eea00c407c8380806b0c5c05d806f06fe00d40408f0d22a1020604d808d003a0034725819f1dae0aac17891731b96014c006801b08a2187c1c685571ac6053c0f28d60806b0dfc018831d062e372c05d806f000e45841c49173092206bc01a8d7101020e340cc818c806b372c2f68e49006a132c2a04035a2e60e7c04d808d00a6187c154819d031a0a2409c8d631ac2357401a81a90eee18e21c4c317174a45421bfc0310176001c1bf806e85570aac725437f805e0c5c5d283171b9610e400e809f00d20e247ec800d05e20dfc1e4836500b20e7c04d808d00924544248848120d64524154816b033a04947c343c9862e108c2f685eb22a23b5c30f4389862e10e400e800d05e20f1c04d808d07123c242288423033e17b48a84389803a003417884390729) (ReplayFast.packedGroup 6 0x2b0c56b8d2195be0d3469051f782a205540548084a3eb0fbc83e51f3a0fe3f74613834d197d223e1f98ef08403223c10091f1802600a417851ef8bfa17ec64451eda32a1d0c269505b8b7e12b482d518b8bf6462a8f5c7550d4208dc2c785891fc941fe1f9907ea3d3163c11b51bd896212bc8de51e7850646542a984d109a60b940da91bc9a4b2b646928ab2987717f42fd8c3aa3cb134426c84b1039d1ea6228855300f61ea28f1c4510aa6005403d82ed1f0d47862af8e36a2ff45fc62c51958b5e12c48b94fcd81ca471a0fec28303fa0454830917d08a2154c2378099013e0d5c1df83c321063f3417282e705da168c2d685b107fe00ac79080350382144429f517d812a4652841c3b506ae0e3a830c55320c211d243cc06100ce022c04c908290eb21d43bb80070bf621b48be8878a3bf0fc483e51dd800e1e5200bc063002e470a070d1db237a006420080e0a3b7009420091a6a39346e413a40e18b7e469c0708f1900a6015404e856d0a2107f62a991db03fa0b9c17682e5050608b48568a011b9604340888035233a174c8e4853f038147268e491bca3b718cc8b74dcb80c600848b942fd811a372a0fec55305fa07f28ecc0f704a507f68b7863308a2154c7c3806100f607f45004dcb813e372c1f5838e83fb223c04e81fd23790bf60148015095e0bf240ec81d103646f28ebc3cf07a22ac28eacb1908ae2be28e9c4a70aba152a8e8c5fd0bf62be28e7c45515dd47361dd846ea397472c57e845515e1472e22c845715c9464e1a69192a393027410051c7850646c413b91c582e60542017c5b5005d470e13b827900ca46e28e0c06300ca09e28dfc08b012a069484a51bd850646e401591bb822245ca8dcc233046a00aa8dbc06300c205528dac4b1038546ce0d281529e2716ec78951b182a2055405481a49fe317f42fd8c988eab1d547f851af8b1e16248384f879f0e0e5a8d6c39701560faa8d5c75b0de63bc28d4c34d0a9d469e2df8603046612c42d945f5869a17d27c1c04b1f05469622c85cb2347157c312467f8cfe10ba8d0c4a70aca4164837513583da44d28cfc0ff04ed4676149822d22d9466e2af834d1df2463c2a481ed0516164413c80ff1de14456268911509b14666773914ca32f143428483c187823c6a8cac0a103023cda6c9c5531b2545be2df85531e01436614591868a9f17ec3ad86f30e8a1c9422b900921b203fc2c885870a9e1d640f6916ea3270fd422d905508593e9e1fa8fa6a30f17441168283230d46462a98756a31f157c2a485850c4d463634e87170711462e2fc85fd193541ee06a818302a135c66b8907aa31317f48a544e78516139a241c51309a9118622584610906154c830518784ee09d40868111006a45b28bfcc3b22fe3142070c603005608cc0705185a2f204ca87eca01052643f27aac4591ea9460e0c490bca3030afc1b0517f88ae348a8bec5c720e145ee0c4812ea2f316ec33c867d1e6618142c782389ee7115c7b951778ba612d42d9517588b6115c63651739e4209dc10f82008bb316d42ec516f851609e26b8c5891ae14056116829d04e93d467a880ff20293da62b290dd1ed241ba530c5bd0c0608b42e885b28d0f29945268a610d0e2972447c88f040145b607b825ca2d73b846185165845a09f28b1c7610df63b84619516187ea30c28afd0dd1ed2453285bd0e7216e1c628aec61d089e0474790515987e6455e1f88c62a2a716e43ae4f159e2a439a8a8c0db0809223e258888ea2731a8489c514f85b641f2780c6031e0145362b285c90c49452e1f9907ca2930b6c812514188b6319a89cc589046d44d607f8278a257036449a512983da3f7a84cd09908113f6e06e90971fb544960f68a00a24308b450082930ba2097c01a8254a23f1164312500d89b2134c176900ca1670f1c1ad5081a14a08f25f8c70b0de21ba42e583f108b22fc2830c283089242041ab811508c210fc2d685b10e8609dc26b821f07060bb410081532166006c83051158b5e1d0a888c22d221b174c12c510b883617ba882c0a1033941f62dc907ca1f716e487d876091f7036c47d50b380ea42ca87ec035071943ee3749102a1ef426488150f5a0ae189a878c5c30bf241c2230c44b05061182874c2cb21e943968b48604a1c71d1439290dd894e15942a44483890612342068283022a42ca856c27f045a0a4c13b4483804a009c24150a981ba1a0284bc7190e361a84374909704751a068728680a12f1654203508187fe046421f50458392411283bc3b106b941ce34f86a10dd218142c68406a0e316ec7f2505d8c0608b482e506b88b242f2831c2c507720d7281bc29f04e940862fd84a51e2a12fa80dc5fb094a43c27fdc0dd200d3fce3018ffa9fdb0ec41f54fa788b610b27d1c5cb08b61d627cbc5f906b53e1e1b183b107311d4e3a989e89f0b009c1b14f7388b2317a79fc28501d13c76394870d21cd3c362da85b71619211e003884690eb001c43a4f09a2161362774c025004e081405283629b2f02840518d969daf087c741c1790541392e07f8fee9c93009c00a80e49c6f0f44298857a9c170b9c2f243dd87ba029a6e5c01d1b9537ce2de862d0c3d37962e38c769baf04340a94dcb813e0d8a6e3c5ff1b4f16ec84045818dd21c6223fc47f0afe16042a79051086511fe3ad877b0de611fa0e0c1c10366)))) (q (q (ReplayFast.packedGroup 6 0x1342543c2830aa608b48f680ff1b96478c8c585bb18661d6c38e8c5d19162a1c8de4c8b89a2298416891f498bb3d7461c4c33850608b46e584570ec21e4437d91bd085e0fbc5304c1b94e6303c4478c328e8708041f681fd01c21d0a3f6c40520f642f2070c1fd0b9e12b414185bf0c0608b453080e10d02044460d87ed0c1e17c48c38401048a0b242864c1b895a29842e7901f0c1e442a604c03514a3091413a40e1850608b46e584ad0aa6478c26882e501c11d0e8c585bb05061d0c340875d0ec203fc3b686fb22fe294461291fd1935294683f8ba08e870a0c116855323da03fc8c5875d0ec21db437d917f174241fc5454687a39a110a100c1fd0d0e08042fd85330a72144c1f685bb0eba1cd460485fb0b761d7439a855f0af60f3c1e88b608d0f08040fe8a5120c20a0c08a919522de179c2a98533006214e41168a610e860fbc26b8d3105a217ec83e868697c717245ec4a878f22116444f4a5183fa0804299853907da0a0c62e85fb0b7628ec3ae87610e6a1bec5288a5717c62a1a528d07f23c22942604cb6b176a2f8e2ae8e36840330245f18283022a46540fe8539045a2984100917307fe132c00980e523a92f8e0fe85390a660fb42dd918b0eba1db48bf8be301fe0a0c8ca8c1b03f930260fe82830aa62e1c6048115191217e45dc4c89a32a08b4530874307de135c635c2d120f930261f681fd0a662e1c29c82831812317607f919518370a0c116917314c200940148400981316ec5f1d18b0eba1d8439a86fb151641fc6498be30ac238da53dc2eb09a929be06d90f694b316c42c2c3ff22e6004c7e643ed83fa44845d583ed0b7607f414185f914f61d743ad876d0e3a266c23084530abe1894315858505163bfa4cdc2830d0308b42e891730052476a273c5f903fa0a0c299875d0ec21d6c3b686fb0e3a139c2308453229a2ea2273ca59233629ba21cc55d1951103622885530506445417382ed10f2479a1f6c1fd224204548f780ff0b760fb43b086fb081a10e4273868118ba43ec4cd47ed8eae0b8c200468187e63bc4217845b1811139e60d888f191510e661a8bfb1de20fd4614440d8b7647bc3b086fb188a322465683f318d50fb652f8bab0aa604548f18a7b23de16ec3b086fb0e7e1b943ae873501fe018c2af83ed07e63f741a4840d0fda46f426882d12311103622885530a2615ec1e3838f05a2101c06d895887db045453741fd83fa161c1f687cf08722b445828b17079e17ec206443989ce0a0c2c3811507da1f3c225846108a6191434084390c8a42f23aac09308dd1a063228adf22262b8a273c3ed160617ec3e78c9687db161c08a90ad07d910e60c18fff02a10fb62dd83ed0d02139a206c75d0e0e0454225828306b611dc0c1845302a610e420684408d0307f42c3868108c11d3e2fc85fb197d1a065318283022a114c225822d04ee45cc145801323ee035434083cf08ee1c1c37190ca8d03308c61385fb0abe1d743b6862a89cf0fb42dd8cab0bf61d743b68587195604541418461195e114c2af84e70c5512361dd835c84033c8413b821f0401120e16a8f2a87db0a0c2c38115232a112c0fe846108a6120c246828b07da1d3c532448d850604548be827900ca3d2479b44839756045422582830bf21d3c145827904ee16c41148443091a3c4c06a91f687db16ec8d786810eaa035435091f702aa054401f818307da120a230c115089611842204fe58bf61d7277fc27903da152a2c3c5870f9e3bfc57d91d10cae2b9277fc5871fca2b840fe8ad1160a1f3c1f98b17239e3bfa7f2c5870f9e3f94825822d22c5444e2af875b1dce444a8b1c28303fa161c3e7916323a21d8437486fb24013bf607f8efd23f5458e56191a915c5412e3318b189fcb474464bc65715cd31565818ac923a230063b0875b0df63b9c38e919a8d6b036c3cf458783fa161c53a86b50b763fc43b086e907e6101406a918905a21d6c38e8ee70df60a0c6008c5523e603fc11691d498ab30648cd8cae980346247f887610e1632ac65f8c2318aa115c82546b59fe216ec3b086fb188e315c601834d22d5161e35a8c010b76462c64b85871fc941667ae8b9e992f16ec8c5873f0e9a3ccc83e82d121e241642c485c5192e12b42415059a31641c2600d0f1187d1ad60fe9059180118d631a86b505bd41668b19058890717742418236a40f071426a51ff895a13528b1d16323fb08b41f985fd0b761d848c486e90df60b4420280d523aa03fc83f8a731de232028b1c22d07e617f42dd876123121ba437d82d1080a03548ea80ff22c5475614191fea2c741fc5398c0ea0b308b42fe85bb0ec21bec8b183f3050641641a68ef101fe3c840f6877b0b0a164c1419173002616ec39f874d0bae3c4c28980d523fa47b282cd0f118353d767ae8565094e41628b1d0f1195931ae635842e980330048ea85fd0b760a0c903834d22c616ec141854ea40f08b42fe85bb18b2170c22b87610eb21bec145827701fe29cc6174c01a3aa16ec60285fd0eb63b9c60085c308ae468a8eac5fd0b762fec3b0875b0df63b9c38e8c49188a0a0c8cd501187e60b541e5920501020d3437191d52021481616a83cb08060dbc901c6dd0dcd120e0e28482a4030a0c1f991fb2312101407f82d101aa47fe8ca874322e6135c00991fd8c3247da8fdd07f1fba2b4c1a68b18a3f3) (q (ReplayFast.packedGroup 6 0x30bc21285bd17e203fc535442f9e7610ba535c0e1089e32348c3828b171e29aa646c3f30bfa18b42db875b23121bcc16c842f191a2fda617c5fd185e150c62c4a5d9936174452e83f31ade10942de80e105062fc407f810d1942372c2af81f716c9372e1f98d6f14ad3286316844f082e0f6c4348ca10bde11c409b85130776418485b4d6f85b2149485b4cb58c5a105c29b85ee94bb0a0c65a85c114ca157c52e862988b607dc31280ff0eda18a47904cb5884a16f41418bf101fe29942af8a5d03ef172c22d83f503ee189264dd12119353286316841721750a5e141811504ee0a5414b84749937461c14e829f08ea28fa646c45310d111d61418dcb01c204548b98f2f0036029c1ab846308e9318e16c8bc298ab315c8a78c22901b318c62a8c168fdb0a0c070844f0c0615646f947439fe230f463190fb133d198e1f991608cb30f7c1eb80a68a87116c3f6442ba0a23bc2070c54301c210ac64f85fb0e8641fc650442b81c21d0c2a1842b196a32dc2e18c4b050631cc1f88459045a19643318c8c8cb308b4215854301c2312c63983f1196e1d0c65a8283022a112c13b828b208241ec406442b885617ec2a180e10cb241c48788de48cb316d432c8b0e991f16d432b4543845a150a53fc5fb235502ee25980ba8fdb0fd43b08fa30df60a2c8cf842e8a87150c3f6842b21e229fa3f6c543144919c67ce84148cc7176c3a587490dea3b9c7a8842e8c5307b43938f148a8710ac2db86630a85153e22990bc8a8710ac2da8a650a86462c2a78c9b16321cfc37286b5136d153e294902b1de9150e845842b0b6a150c8c58d6e8a872a2c2158b8b0506045479081ed089616d42fd873f0ce21b941a4844308ea0fbc22987ec885708b476c874301c21d3c65c8ca1189a16e465a82830eba1db43148c8f0a9e40442a1842b18e918a6141811504ee0a2c3148c749db31d0c76c8a7ca11704548564ed98e8616dc3a782831db22a345448a75094a153c2158a6c9db31d0c2db874f0506045476c827705162a343ae876d0c5229b276cc5b11db141fe2da865718cd418616883909e3b3c7478a4ef59dea177282cc1ab03fd3d762db8d6e9deb3bd485047439eba03843a18a789f8742e439946ffa162101a22fcfc30dfe117a3a1d1210e852e3e2e583f508b607dc7a047439eba1d0c8c3828b171d414e07c841497570a0c01291ba971f16dc5d58b9b1f462e3a7e8c0671fa11d0e89087428873157c21c4f5da2423d72825c0ff02a1411e2af85270c4a3e367c690a0a0570724517502185b23012215c75b0de61d743b685cb0c5229cc215828b01fe08a413b5013879e0d6a808c4570b721d74808876d20a5360606d873f1e261b946c0501188ae1d743ad876d0de61c74315907f0a960a2c89a4fcd81b643927aecf5d01fe1d0c7e68a4a9fff172c2af904708f13f3651e8a3f14e61bec3b990d90c513d763a182830b7a08b42e88bf09e6f16dc3ae47e98abe1fa478ac4a50a953c1e2528eff8abe152a77ec55d16291d0e3a18ed988960454141900f088645f48e64e378bf641f2692c5fb1e29348689b90a08e1f19b43874d1b8e8a12948454cad81b625521eec0131a350f561ea83dc99133f7462ed0510a910dbe1a6836e81030d3416d8081174a1b9c07f872522523c8262ac2db23bd30ce22a847897e3180c8b98f21004a00a420081be956f16dc810480f802600946194461879a0dba206d02b0df10bf60a88f2702a5080606d86da83fb036c84c40e987e24322070c20105fa045407081fd101e2b7c23080e915c6114c206855f0a2614cc29c8d2515ba4664399420185fa0454070828303fa08042a986451911080617e80e9840211840fe844b0c060a0c074862f022a45f42378099014a024c1dd8f3721b6110c15285a30be217cc29c841a93370f44718481d815a069405183e88b0f03e423c42fd85fa038451142fd85fa03844cd8ab723c6161c2a982e70a72134425884af10392ade4cd80e105062b6458385b918a9266e17e80e113360b9c8f185530b0e0a0c29c911509a2018c8de91cb0f21266e2c380e123f216e48c58efd13350bf617e85868bcf1bcc07f888e89cf1c9c77391a085fb448417e853301c2139c8b785e7154a28bc5518457145600c42af8a1d1db23c1c1e88ed289cf0bf40708283156e2c0c56c8b070b72139a55bca2317e22a7217ec0e1143e2adc2a9845110f20bf416880e12312288a55bcab701c231745644c8b8de610ba62ecab701c22b0c55b80e1158e16e48c580e10eb61d8437986e9045a480255bc0e105062ada600d0131e552ade8c58ab7160e2c0c56c8af30b72300255bd18b156e2fc6690901118ba2af255bcafd15ae2adc2dc876117e22b9262ec34d0b720fcc2a79205158130ce07291f698371bdc3728080950f0f445de4a5988b2348a070c1fd224203823a1c11508960a0c52c4585a3ee0fb601f815481c30384100c115050607f42259195045a161453040e1840203841f6468185aa41f21f6c74307da16ec0fe8a870d0129de86984d08d03462c3ad871d0ec21bec3ae876d050608b434080ff1836416453b4c1b9836153c22b907f069a45345ff4a87a3c6154c3a1820107da07f454382e723c92a1e141822d1b960bf416891e30aa6462c5438c33187e22ec8de8c8a9867462453242fda3c611442a982fd237a) (ReplayFast.packedGroup 6 0x97c899819f08961f4435386e5117d1f46029805104a6096414585b1045a10fc42180ff0b81138e2718048880b101470144e38f5e22343c84405813e026c23780491146230446188a320061d2c37185c3225a027c04d846f011a014440a8e39113e221c3d090c901b6067c2718405024a0fbc3e848c3914644b404f809b08de014446188ad0f42432404d808d220d230e02488c188b238e2451d12d105622c404d808d00a21ed486481a504be2304477489b8136014c00c822b233a20e241ac41d21911f463e8900f10690fde05983f708291f7e141827689cb027c04d846f09ca228c2ea841d1c71195e2da90848b8308ac13444e589ca012445185c10cae22c43ef88390456223441090aa8fbf195c44f845309ca168c80787d10092026c0468019001a223406f819f01ae06246bb46578092116445185b50fbe210c2ff86568fbf228c0248ee50e961b8c22c889f08a613942d1900f0fbe230c7a7889a9187037444d48c19dca1d2c37188bfa206226a410c0db110d1e5e1f8841289cb012440a809f01360154237882b08b2388c02488151056116445185d509ca012440a882b08b2014c04f809b08de107474d44e589ca174c41044e589ca1e5a451c0491146209440a88bb8f2211644154871809221c404f809b08de225400c800d0f5e039420e80db1ce9228e02485d111de21c404f809b08de2254456805500a6228c74d8ec711761db437191030f5d22ee2e0862509ca174c46f48a38ba2107244fc0491176116422b889e911b1ed422c87a090e323bc22c88ac90ab151c04d801921d6187c143811a903716bc2d082588c8317fc11586408c9319242eb45db9e2a07140f682128093027c04e856d10aa001c4388049118e176c460851d0f22233400388710bb623042b0805500a2206c45f85391d02228c766481b919a001c43885db118217242b087a50f960a2c029805104be094a3d2c4a30eda1dbc38987150acd176e02a80530a6e142a024cef7118223342e285db0e923b9c3a887230e961c9c34c852f1a461f2c0b6804910361e947cc80db1119012602488c30ac2171486b84a70a960e9c82c84ea9def015402988cd22b6170c003887100a601542858535117e14bc2508ef71186157c0f28deea33f140c7f84869889a21a2650c07f1941108631884208faf155c3eb4c638896318a8b5c55522d52d5e2fc8b56a26b17e489a4f0d8b763c327e0c6031f813dfe2db90bc8727012c7bf4391872618641c8519b9e523bd28ccc0dd1f3146560fc82789ea73d4c79acf351f31444e03180612225461e0308067072d42c670a90b11c75326e03180610116025464d4d4d80ea0e5200bc28300c6019404a80971a9a005a43bc09710ed140628085b29f1f0a1c0cc8f8ea2ff0fcc203517d83020a828b7c5d30a1945ae25881cb09a5459e06381548383070410251638122229a8b0c16f1ead455e0ab8153229b030c7d24c55805604448e141a98352315289bc4590ec544c66e091311af944d62ff85fb16b92d5e2fe85ff16ad44a60b990410349448603180651e4144563098156a227022c04a91b2a1b3019c86c4c638226318a7d5c61f1f56054a87bc46f088143c602284d0a1b705e47ab4fd3804a3f4a86cc2bf00551de62da8778a1970d8425782bf09ad43266c48da301f2372210fc21f04093f0601480250c023d5c7b680a30f9f3f6404446739f820962148c5bb0f9d041611181e2816b02d40828673052142ee1df830ea1730d641c750b18636388284cc44b07fe044c84c848d088542662258c9d087e0d740898f18a0ff198c8ab8c3ca0f7168c8cb50718ba640442d94de39bc6374a830c25920a303342d950418122023c1505011845e404279ccf390bb94046118802a9bd7079c6f54ff1844a078a65accb523610f2e1e5847a9fa305f41504de383ca378a45dc8cd117611544584f4d87ea116c7a64fa3968e2ca45714f5d80fe42ba135c5bb04d53d46494845b124d3cbe22a89989deb010c0724d6f8ba235ba76cc44f1be5372e06280c70b6535be11882549a5705cc1504cb582ea0542650c4511ee93276225843c993706940a648399072116441a4c8d8bda3a8a645c07302a5318e1ff843e98ab171463e4c2f83ce378a1bdc37b0c3d2fc616c8d249773459c11b4bab894a152252ec3bd1fa10206040882381c21fb6318819905060a4c1584081845a1fb4040918b1eb91fb61418081022a09dc14587ec901f174c284480d8b8e17623f6c5230b6e1fb43bc8bb88fdb148c4118a4a8fd317e42fd8c588a870b6c6314081845a0202217c00f01ca46da14bc7131a55020614b87ed0e9e0a0c2178475101a198c3a785b70a86020462a4543984e150c6064475850604548b980e1089e203a217c74f0b6e0a0c6188c5b085e150c61e442f98ae316c61885cb0506045413b8f21051607b43f4429794ba11d414b874f0b6e0a0c2178c7f197e150c64c442f88ea0a5c070863103321d3c5d585b7089e0a0c2178bf10cc630bc6188d6f17ba0f6c210845305fa03fc645875a985f1d3c2db82830a852fc614b8a748c53172c3388624885f03843188c8318b632741f88d6f17f20f6c2108453137242b458d80ff085e440a23acbb7151a0a0c23a8ba30abe29b42e5862894d7173c65a44758506045413b829d053e11d252ed121193629742e882830b6e))) (q (q (ReplayFast.packedGroup 6 0x1ece01f85bf057e281a3c9c9031406036c4e946cf985e381a356c90922562762236c46d05e6029a2b5c8c70ad607a4463456b83ce373a234c5cb17c510be18f8ec4834b40bc177419f802600a417a409780863eda04ac0dd1e25000629780950116007c00080971196069445c841d10c611a40cf844b050e10ba234c7b311320184031856b029a11a40c487dc8ad7007c00780e488d30184031814d1cca03643ee41a5812e11a43ee9095012e11a43ee8095011600040d282870ad62104414822b0b7617f403080650d5a22ec10891b7038a035473146ad812e1ffa2b5c7dd05061372234c0970f6600044658189012a022c092819f08d204943d9801f001e018c41480df01ae396a234c7b31196062404a808b024a067c2b584250132007c00784291052037c06b84691ccd15ae092806700c2007c00780631d0a037c356434f869a317421642f381320254033806321ed09b630886132225025e28990cd012e202442987931096446441740b79e9e16e48164097860a1f9a000c0010132008c04b8f1b14d60c5204bc7ff11d6218c142909f0fba019450088410c62026404b8061001e0084479856d0abe343405b82191f26187c22684471132220c45c85b922b2040453f41a38b6e406a095c5571e0504a62d285af0a0d02de2aa8eaa80030bcc010809703c602dc04c8061003e003c03185130ad643442e8812b0c5a07d42f780e503460004247814d025209b20d1c53110e504ae28990cd0132025c2b5802103c602540458061003e003c032834f09be22ec22881a301ce04ac3f944df8aa6137a1a7c021012e078c04c808b07d22174000c001069e37ba26fc87905ce461a26ec22d2241000603286cf00ce2234030806309be13740008e868d9f1b3c26f84dd1d1d1b3e74f84e11d210d3e2708e26860b0194031822d04f504a603080631abe448c09442f3816e144c74b814a8257018403182f309c204ac6c142f380c2018c6bd812b9abe1eea094c12b025109b63ea85210f8d04b62d2826c81eb111c22140b7816e144c07a88e1219a217207ac5130a2e235c8668858816f03d474c82f309b637640338e97025a02dc716840f0a4e22a205bc063060a151472080b71b750c1603280631bee36b2096c52711a103d66d5828b00ce018c289830501ea110422290c10c22168c2d6850d048a17c447988af119622643ee812d105103d607a830580ce018c28984470886168c2d68e970a0d0bce6d58099012a019c031851305e63a6423784470886168c2d6889f0a0d0bce1798dab0132025c28985d304a244ba179c4db1bb2019c011800f00c6144c6c88da51b3e10a41d582bb05e60d3c36786bd060a0c5c18d82f51b350bce6d280671b3e018c6c8842900c2356c011800f06ca0da41b58da11b3637441798e9b117137460338d9f00c2356c04c808b0046003c1b2836b1b360bcc53583e89b5736ac75540f58132025423740b7816e03d26d5c06300ca459428990cd1ba220bc007802103aa01940318859101207246d54dd1801e00840ea81e91ba936ae6d582671ba13b0e0328063050209e26fbc0b701ea37da755c52711ad3a6e0338063088202640458023001e111c22483e905ee0d0274cc099012a11c274bc099012e15b26ecc00f004207540f48dd89d2b154c8064e938aa61342740c399072a0b441a490349cc30a0473081fb2391398601581192385397613985b29ca317ec8514e4595c20b6c5684ded9d56164c2604665808a199417a4a79839229e26efc1c91aed36762c982369aef131438d86a123d23c5a6b8c1990931281e1c182f693af281c06d89d69ab3174c12e4d419f1a40ea4aac52312a9346e12a825902fa418407b4c8d991a3ae2658c1fb04f525560e48d7091bf17f439f48cd8aaa134a463cded1bbd000674a8e9700023942461c04b009e3672460c6190c36054a45fc0290042006c00982832391197e0d8865e8ce3172c3388f40823b111c227811c9177186430e821691471f3c15f8088913f0f0c22e46278b7216ec492457f86fa00ec8184221844208122bec5fb0afa1c942a4918f0afe192a2bec7710e8a15f4313431387660c4a44dc495015a1262446c88d1d26137474c488d89c2137c76141299c8a39840948e5c910f14bc293851d1961092e0f1824b037521c614381529087109408e4839823e335a186c32906190e9615d83a5060920862aa84d0902b18b424f47d1895a14cc26947a1a36205c40a8479187720b1418a472b92aa06244f246b3857e1232353c3af074611da347c5d10be10b362d6843f08860b34246464da076176e14582ac89cb129438b87250bb612fa271cd590a910d4e02290d886a31c1c3b6900b08ed07d631684170bdd04fe2db8d1a80e31cac9018f2a800b05bc08d4003829204fa000c54507520da4002800300020d440f986950da500161b4854507520014038864d0d1e1acc0fa810106a50c0e1d282bb06050a8e15382a30c3d101637186c284d3072431c4049880a01242ea841c809344b402487a1009220544108049115a1e4444f88151162027c04d846f09ca1e44134825f109d09a604d808d00a6014400c91331a82094c12c819f1136467414585b1089620e421f80ff203a09a2024c04909c622ec41244e3a25a138c2728871013e026c23780490f22227c22c886500921e4422c809b011a) (ReplayFast.packedGroup 6 0x12ae25484aa89c301241308847013e027402a805300a229ac20b885b0ade17242b0884f1d9639fc74e840f09c23b6c29c8abd10ad322e0ca8c8a87db010c1f64d698b6e35a27c0cf81019205dc8ce4eab85ce3a4a6b0ceab0472163c2ca8d60a0a303448fb4f799ef215ea819c4b10362134a5d5d033175529e653c8a2495e7184c0a847ab80c61eaa573d1cb15ce2bca825cf770f9d041e29381069d930bd41788553227910be18d842e9d7b3af476483191da13e0e02d8f828afb157c2be46b7850209d2330c6610d6e0b7a81ac6010b6640be1ff902ea063113c67a502f87fa00aa80dc5771d653f1e24f8175092904267e3810909ad405e01e81d496bf17e42ff8b5e83e706ac0f9500f8aea15dc71a500d8b760374872500b811e028c1f54ae7960e116c5735005a282328a7f3c45708aa2f7a7bcc3670a913b4e6ca8fe723a53a162ba8ed29ccf05340ab844b21b516967428e668a1316942d78508880b01fc2ab8f8686433cac20283209e8307242938bb89ba3172c7a04d258a4e3742548c5b71a49282629a913c923b12b446b47ff80c20842356c6ad0ffe282406b8ae28cff157c8484223893205c47eb41dd931a088c0ee467995223de448e4675825e19e433a8f330de619fa79ac10101ae3cd40974fd79136067424c4fcd815206724ebcfcd13ae036406b8ae09f9b262c48380dd12653f0e2dc85bb153d3ede2d78dd89a4308ac0e48d209f1b08ac6904da781ba369a53bc5af046229da470c2d911c13de67bc89dd01b623da7bcc0dd01ae24f27aec20504213c5e1e883cd1821398e2e48e629e07172c88f4e4782ea391a74fc0251d3d3a6e2d68e9a810312e40404b038b362c0a6b8c6311ae13bde0b88f94802f008c00b41a98baa06a2434c62d10d1165e2dc859688ff17f423f4c5585063152772c23120c13b1e142821a9d8b16ec8f54eab8b7241ca43dc5cf10f53a7e0089098816b059405a4e9b87fa41ea74cc44722b9005e00780169c5b112485c41a98b8606a26cfc44921052f96117917697c32f4c5f2845917c1357e2da85bb15f52c6602581690cb507762d181dc960716842d785a71b3d2bb62b08a591aa6192a498c0e10c6b155c78042fb95da2c642e582fb1606116449844ab894612ac31a4be3897214ea58bc56121212c462da875c961715847164af980e602ba56fc537219d2aae2f68e348bef05d42fb49318c8a2b7c49883f105f6357c5814a2b895a443c7eb850693ab077c0e142fb9556275458b862d05f6097c7a3848105660a145154acf84be0aca484c25f12112af62b087a51a4527563ba8b1891c7035482542fb85f618b458c8775162d0bee58c88e305f61de458b48e385f63a6239bc28900fe1b168ab821a85f70bec555455b8b722f8a17dc8e3082e2af45768adf13aa0bec29887350dc6120c56787370d8a0c9c19282d105b20bfc585919116210bee4718417157a14c45768adf13aa2c6417d86c30dc6120c567844d1456155c57c8f3e85f715ec2ad856116220c9c19282d905f6337458548e39556238c7a38b1691c7238c58c86450b861762324c0d90c913a662978b169ae3113c6b848e38a2614bc4718b1693ab275456f4e978aae3fca076c0ef01da1b424eac931078e19142dc8e97092a113c4ea80d9205a3d3c5764e9792623a5c5678aed0b7219141f88e9917c6275274cc3c7089a126c0cc8aaa95f31804682845b15f13a5e58c8645079a2af420b876b162d3a462df91449d1f14cc8664e8791360f9c24a4e858abe158465d4e67997a157465f4e658892154c1ac82e5072d398e253856509d5396e25a8204852f157c14b90e69c5b3f0c2bd42a982860aa40d04e2780ba3de26fbcef509a937be0e490810711376612b8259044621ca215c34d085615226eac5b9200937460e48d9d8b761d1430287170d42367425f4dcf8b763f326c0c5bb1b0136fe2fc90fa9b7b035c06d89e2977308ac5dc4009875200226ddce1306d238426d6c0431c920bd26d5c2c91e3536960489104930f2ac416d8ab28f271e4c4c380d901ba24ba4c3c98701ae2b721d3c63121d5040e1d381029b43010401e81549b3f0b2418844c18392130411e4d9b9b7a07946df4d91879e15ea6afc5b90e7e401485e86ef20a5339e1168ce69ab70b6c25e4a7b895a14d453d4cf585120542260d0a5098131761e6908e985f160c0174be381b24012503ca0713fa035c56b4a0781b2036c4e74a0387620df41af49bf80ce0eec83449bb8c1e186c156498d8b4616c412b49098c620a1c80b49039c7238f43118e0c9013202471048f58ba223ce2b4825691d70d3482a843091c3037488b840891af155426b48d185a20d2465048cb87e20b6c20148c7830211ba45dc5571eb922e62d785a104a91b2e1d0816d0d9522be113906c9153038c898489987064602446c2870561220e308911480130ae40044879807e4362439c1bb03c5218e2e98506842b0e7c18c821490bb033c06884fe8a0b0d8c1ae8449087d13fe27f85050b65140627e850090b343fc01a827c90a713ec0f140cb81964142425c15f0d95210680e85c0905f0a2403981569013385418c8e308fff1ab44c647f38fe61ffc4df80db13751ffe06b80d9143d1fce48988f501ba242a1a7c3f5069d1f7606d8aca8f6733b43d98cf48fab02cc1c947c7808a0bda3ddc03b01cd)) (q (ReplayFast.packedGroup 6 0x19262c685fb0fd2285c32489b6968744d4017464d8eda19324efc52f0bfe160c2c685fb13be2d0c32489489cc315e47424e598332113c7c780c310e1315662a8a849caf186430485b31b96414272ac1ed04f539463078613042537de21083351ae1070e0fd81c291b33dcc46c4dbb8356151471347c187e61f026cdc5f91b3536a616d8b7a9b3717ec50b4373a4060dca610c2d5184136561448e909adb0b947494d6ba0f2084a6b3c0cd04ad00f601e804102ad192e3258f029a67113c3188f2c99a31f8c21e4cc9845a4682663c5551e3d28ae7d28df686e347fc515833506e132a60638ef486e344f430c860f23fe127c1b8849a945744f430c860f23fe127c24c8329145529de0148ca882fb16842d785a70b5a16fc6ec80c101ee02840be8a76996f168412e4ca9804e00547af8555157132760488fb098ab024405283e886e30dc45154bed83c215b25e4c08701112ae600085130ed21ebc2684a778962078c45c49658b5e16844b249bf88aa32a24b2c25904ae40cc08248ff9e62372a47dc34d21c523be06e8dd4869f12941a748e7888e187a46cd00519091d56047875491a7408c3b648b1853a0a7c053400587fa0ffc1ae800508812166237817b08850e36116838d11e62162457c213202e085a456c3b31b55225622d83f504aa096414580eb0ce122362b4825c90f3077c8b7435188b23d3c371835090eb11642da875d06a121b62fc8f5a90c317e42fd8cb690ab0a6c053484f8aee3b52423c55f1b2120f65f0845708b62f52418c289105701fc2288152904b18c40cc888c901f085c0db9016900716dc84647fb8e221c7478a47f581223d8a1b5c093014606721b4c36b0fea0da41b38e528feb3a841b68e54801b0034663836706da35aa1b5ce571d520dac751405580aa055208ec28902391e862b487a08fe305e48e247ab8b3a23ea2adc3f10ab5001e00387aa8fdf001c81a47e3800e40ba3ecc00714ed1f2e00389be8177001c05d47c3800e21e21a9c00706a51ef600388ae8f6f001c73047b5800e41c23d7c0071ff911b6003846c8f4f001c8e44795800e31523c6c00721b1196600386588f0f001c80843d5800e0f523c1c00723711df600391c28eef001c74a4769800e434a3b1c0071fa91d260038ff88c43001c3104655800e34ca053c007014d171e0038eec8057001c01545c18d62440a2cec0dd01b224822b8c2db12c9151e1a681a28a873a5c04044e1879e1d8a1f2cbc9017a2f5c4b490fb15710d560c190b2854b155c79f4219817a349208ec55700fe086207cd1491ad9032e14282b2817b17e42fd8bf6813f0f0c237409d979e150c5f6409b9ab61604465408d817a0d52041c1fb08a201fc04182c105963dd2041c00705063154015827122cd01568b0815680a705bc09a819c80a300940fd91608093077c407401d819603da006cdbb1acd001e00683e504be001c0068f4707c9001e003800d09c219543ca401b8c620a1c7c4400d801a21d200cc1e519bd0036024874900a200743c1874900a2007400c800d104a036c44a400d803243bc06a8053003600340e7856b0a260f943188287033222340a887e305160a4c07f878d1e72170200cc01b001a073c00c87b701ca1f8c02983e50332366c1438631011a00347c78d7902a2020c04287ef0aa62152028c3e50136006408e844f215a1f643de87c321de14bc6d4401d87ca1ddc318854700aa014c028877d003a3c7c2ce85990b3616fc896825d05160a946cd856b0a76020c3d78eeb0f69020e0288cd101f2332200ec01d0aae027c1ae855507ca18c43be8285013a026c02a8053003215ac289853b0ba6020c0cc888d05160a4c2b685110b5a128417e8f57193a114c2b8882511a623bc45688e70392172c6a045718ed222c441588d90b8e15c2041c55500a615ac29d85d30aae0f9404d808d003200340418211233a23fa3bec3e5050a151c006801b1f26451a3bbc3e50c62151c029800d00361e1c3d382850eee187c2aa87ca8eef1e9c3a4844f0efa1ddc42747a780a6003400d81cf1bc51e1e02980510b3a166412c47498e921fc43fd87f50f4e1ebc4aa87868feb1d243f887fb21da00341f28019024a037c2a3808d0fea200c041855719923c7a401c3e50032049404d805300a2200c08d822d05263564430480387ca027400d90ad1eb91fd61f28285024a023400686190fe91fee006812507ca0a142a3808d0b7e155478f87f5889a020c10d47f1801a0f9400c87490a8e026c00d81c51f2607542aa8f1f023a42b43f8883d106242a440147f18bfe1a6c412852f005d1a6e2ff869a8eef006c0068f9307ca151c028801901be07548988e030aaa122478f4749824a0064006801b039e037c3a490ef1af11d2600687e300a6006c0e7856b0fde1fec29a87f10fea17147284693882e3d1a32ac693000e21b41f2808d00aa014400c800d01ca1ddc02487491c06036c0cc8655108d190e141864290cb17440fa454d82a215340a648618a7615aa42dc28900fe155c10d48578512155476c48479cb239bc2078e708e93014489891dc89c3105c02443e5908e1384029800d00361d2443083e50a721f2e0ea8de287cb0f94024474990ae216c270805300a236543a48ee704a60a2c3e5886490af215c27080530d9d215e006801b0a6a0754270884f80a6378a270c4e110c9) (ReplayFast.packedGroup 6 0x3e147ab47d99c923bd47c340c181820bf234ac02914090836106915683e71a540f9477980fa0bd2359c2db080d19e64aa85c78a5e3a7a2e0c5f90e7d16164bd898505aa25a22b8ce6f0ae1160e06d85c088d712d44ea40878c023c1404480871a3e11aa294c5cb10e914462fd88fa81070194041416382c63e0a24bc1250cf111d611787d881f314bc07c443785b63f6a07cc0f912aa1de401788611bca428a201d19917f903e63ba802f161e14a456980f915c50f162af8f7886e31584566432d8ac2430a178c2db05ae2f42166c227056108fe0318067088103d61438eb6806b0a247b1402f81ea00bc01a852f0baa09840e1c5351c0d00be2978035005e17743a586e3206a100a0dec78d19a103d61788035037a0a242ea80f50c663d8c28841bd81ea10dc1784157845a223413b40f58a5e2d0c178844f006a14bc2df85d5002e08fc2aa8ff301ea235c130817d02ae124470140f585e208b401a80170a5e06f411f80f50aaa432c2df844f1fe60a0c01881c3004a410c14f829d0b8e0b342488485078a0cb471d42cd85e200d400b852f037a08fc14181c3004a410c088829f0baa113c67a825b0aaa09844b283391c05070e2aa822d05d61da43d78d6b038508fe1168475047d06f601a852f0baa107c0de40f58512113c08a82cd04f6235c0fd80f507da1f8a0abc28319ea055c08880790f5d075e76d849e837b14fc1308eae835317e42fd8c80805f00bc2c185d70e96176424b8eed0fd1021605281bc806b00d41788287035212b4817853514f628242e988cd0c320dc4070808503ae275485a82e30b7e1e1c72b8768810b186430482e30ba612b414385bf216a1ed43c38ca91cae161404287691fda077c12e43718ba614d40cc837083531acc4ef81a905e20a1c01a84dd140242b408681fb20f2044482188d70b4246720d4c1a905e214bc4128e668d670a4c4ef465d8b5a169c7db42f18a5e0bc2324d0790cb90bc661782f083530a4c29781a9226a1762288c52f047d0bc601787790c9108fe8c5802e8213372c08440f581ea1acc21f40358b7e41442568035050e08fc2aa82130436235c03c85d323e20bc416082bd20ba06e41108510847f00d42ea9051193a3c2411f843781c2277a11fc6190c120a1c00d8199104a08fc149829b20b63bbc17e8f57086e107c6b84c9da0a200d42e9852f0b7e3274733c0e1168532767948287089e006c0cc882505fa08fc1498ef51eda399c01f8efa806b414425685bf006a155414282130436235c01f91f105e23274160905c93bf14bc5a14035a0a200d44ef49d5845e275201ac5d3045a0a4c50090ad006a3e046ac4047808e00aa4b2c96509a5414629785d50a7e107c71d433786720cda821c2eb05c61e52471c88f11c61e7a81ac58d005d3a7e74f82faa05f14d48ff4c2595820f3456944978b6a1d743bc85fb1849100e201877917150f1624b83c50e9132767638c9d0409294683c8a50a04718c44734ff788a63fda7f6c01d0ad23ef4051835d08813f3e1ea83989f8f149c85047ff80ca1ffa4efc52f13bd1a1634281f29ee7267c1a6897e8ff71fec8504da19b4247da79ec5271899101622884049dd714947b94c1f9e7a431a04ecc1f0139197632e82769dbb128c2754ebd878e3f3a610ceeb071d2fbe6108bee98bb31743734e7f837239fa427c84f1db93ae64da855f137115c64b3857112d10cde19b849e833b3f1c0ce849e872f3fb41cb408580aa02140478f56999f128c2749043097d193e87c864e9127224c2af8cce9d6f180488d40918122024c2b74893912631623b2c5f90ec910be75e842f1d720c7475b4edf8abe316a60fcedf183e3132600c3d11801307e16a82d9183d3b7e16b82d918052f0e76f8bc2a02332f4653845918f5401631685f291cf18044734ffd8bfa17fc5aa4faf8bfa17fc5a84e2f9956116463f4c919f5e3242585c5c916151a1e343843e99af11546074beb8c161804304808911462faa091c15b02ba335c0918cd49af710a471743ab87560e8470f4d799af207946bd4ff9804e0bd2733c8831cce0ac20bec4ad02f92fa670a8e31063e38ea5e1cbc3079e2fa232ec56904a50236046865c9fcf44ec6f44beb87320d7a5f0c2c91e3236aa41ec83d17c23f9c5f54bab97564282715cdf51c7a15147154edb876a1262768ccfb19de0c646794e619cc23b6c2bb8ed09fab103c7534fcd8a66433a04fcfc5013d2fc62db8bf09f6302b41f44f8988b23a72387c70f01f93dce2dc87450e2e0b6425e859120f90c861e682d5064137266e68d279a4e37227b1c60108963a427adcfc71f993ce6089802a86a7216c86a85e5117606cc0328045057e0d4c3ca8c631dd1382e1ed8e0a9e63019403082169e5b16442034eed85aa02f272ac2291ca93bae3c8833e9dab06245204ec3899e1792754c9011cbd2d3e5a78dbd12a53a8e2f2878d11753a7e2fd802e8f57072450d459d8b3a1eac4e34ba79b4a1d8a3a9c753174d19062dd86408a8711442a14c8b850a322a74ec5c915791dde2578776809312d40244e47815a391a6b6c0271d3d12be2578d6c81db012c0764e958bf6421a47ac25f11e91e9629387a4957b149c55e413f8bf604fa28fc51f0ef11ede76187b68f4f47043d34e85802a01f40218f8693bf277c0174e7f8442142a737c2d905ae25ca50bc07b008d))))) (q (q (q (ReplayFast.packedGroup 6 0x3994751848b0c060152028c09900fe0a242aa85bf00a20f5c245863f0f9d014603f8555215e02643d4845100c2031c1dc83bd06ae029470585e50b7e0a24045805110b6133c26490d51a963ba436a88570106124413087b51e4606347d5405180fe155485780990f52114403080c706ae0a2435c8f190fb204740288154818f0a242aa85bf0d7e3adc2428c630d72086a04cc08b21f2031c228807f051216fc04c8633126204ac01a8fd923c6009c02ac0e500a9026604590f9018e07042578098818f22ec05682a28133114426f80c7011643e404c8362838314e46b98ec310b5031e35c885a8133022c87c863d18c5022e03f84510512022c04c885b039a072c2678ca10bca0ec40e08195031e029c86a81f907d60554063802701c9031e144845100fe022c42d81cd039602642678ca10bca0ec40e0818f21aa065405381f907d605540cc802b080a031c34343eb8fd2399479c41c190b60a24827914d1055044e3018d971eb10266045807f0aaa044c763408b80ce022c04c909f0545044e25782891eda044c82780c31055044e86a818f032a01fc2578f6d1cb207348b584510aaa070405282a306c61f8c0898f9c854722ec65082e707d507062df8d4b03820a8c3ca458d8b1a163c84d457d869a15f2381c7031765293e2dc8d609427155c1ea88011d4527ce1ea88ba90170624405423b8476425c34f84c313631ba4796486f8b761cfa381cb130e062d641158c53136229bc63d4703997617ec63d89b10e06284c2ad8c528ebf16ec2fd8e950b263c4a381c293104a26c463d8ca7197a404458985bb197617ec85680ff234a460c3b68a130dea422c5398c948d773ac47ea8e7c841b16fc26b86090b6500f6155803d041a399c0ea420d841a074233ac4590ebe3c0a324c981079e26a2069c5ad0b5e034a2f8c5b71c59176621284668acb1924516451f8312115c33a446995020724516430383f207ec8f186591d450bd630291390bb109a62e785f083b71a64371826881732ad4527830305ea02e45ec8bdf0ac22d940ed8bd708d2215c86f890888d32d94181862f03b62f5c17a803517a602e45ec8bdf0ac216fc5ea883d08ce11a45df85f517b511a6317812b00623552181cbdf01722f6428f8bdc85eb2f144f98bdf149e0c0c5ee8b65017a097c17a8da716650c0e05c851f17b109a611c859522a1055e1168a5102ad076e0ed8b33045602e41348bd883b7098c05c8bdf08d22f642518bdb0aca072428b84bf0ff62eac667871106061c0c35d84eb1f16076c7d6486b8b764212398c5d30b7e180c1168efa81732f6c59c8b65156a16ec437886b17be157c5f18bd71d1e2f747d0873101721d2c3a8816d0c8e15ec1d0865b031642141464be3839234643fd871b03da1a845008b2916652ce65b285130a5e2f7412f90ce8d7b2b045948b388d7307340e5802a8ca3174413042df8bf21ab4689427d8f0609f2125c2250496090428042b78632194435c86bd056e085416f84db17c51eae3d58a429b8727ac0c48ba897d314cc466406180c2019c1ca48d99bfe38142148dae86f70dec46c8c768d033afc75a86231d8119865f48ee3216115ce6e1831b1b8912f62528ef108561bdc37c870d0dba12f42b9836e88270fc434040f187e2172422c8f0311a618a43b6876f0ee61b8c377870b1e9e104c23c803701e20c04330458788b20fc478186290eda1dcc371870b0b0e3d3a189c70106263d841c74c918c6216fc77948a78b7643922b7c0311d190dee46c8c9086f30de41bd4091a1f20244453856ea04343a483b4ff980223fe2802d0f91ae53bce2a98ef29fdb17448024fe1809e37f27edc97113660bfc4cc4fb79ba612ec6fd4fab9d663ab62bc8eac9f3b112c3434c2f8b4630ba7c3c6ad0ac21e4a713c04d1c4d17c629985f09f0b2a141a04f8383f611aa713c1ab1c4d1b1614486c49f030a242ab807f08a23eaa3b1c76304353de68f884b09edb45ac01581cd0eed3d8e29c90cc8963155425881cb09ad3d1622b8f450f3d3d0e2fc880c9e13180422482a490173c2481441dd83ba202a784cf430f3d359e6b385b29ddf3d5481f8a589a63174431685f08f2334c43c88311058e10f2776cf9d1a450cb628d832c8797060c1e54d71894e3a521acc3591ae13af61688ebc9db7115c7374eaf88b239ba74fc5b90b762aca581cb031ec21342737c477207e348a479c22d11e609da733cfc105f9396e22885531f551b5622886d49c5f0b9417687869c5b16e42dd8ada9bcb1e341ca4d7187fa38b42248f0b087930ce50a80dd18ad1c1653987051865192653180dd13810bd6142822d05ea280414985d30c91347e0e48a1c91a3072450f44e3852e23442714d1b9e9e3d0c7aa4cd1a0fa16444014c9d88b2172c2fc906b1fc21d62511c1c914451ce6339873920ea095c05080f6872f0e5c1f1481b89e2206a485c1c91215096e12d87a091eb08b414988f5215932062ff85fb129130be2d685b11a352d0e16c8ac2962f172c22d8764956f17e489b48d391a63c0a502c5f9162d277e2e6856113ab11643b2497b984e0b6c62d42f185e240824b4ce2f197d25962af82fa91f7396c0dc916e917f07ec45f42f585260e3212ac21f03720952011c00f00460bd48c3488d956e0bea405c2a1131901ee228807b10152006228807b100121d60888f208fd3) (q (ReplayFast.packedGroup 6 0x3e640af869d0d2e1a7c39286f30d4619ec77884311fde04cc2c883f907f607bc0358549075e1b421cec50f1cb90e1e54a81c112860d645a543639bde162c692435994de163c87d4331923228b406d8a6286071ac420342e5826e2e9a167cb4f13890ad62af8674840b0814167893306b21a4c48f4205924224941028923056a24b416d83cd0a4a40943618326856b0c0c15a82e5066208144918921079a189c502893486070b9449a853910ca0c0a15ac2e50a62248449a851d060629ac4974205926a249c2e5820512660ad42eb86270e9a1702102c93506060d8c4908205125a24942fc8eea840b24d41818363124211344938205125e158417f838707461e441ce85ed00623b2a1d1c927126a24a47a88eed1e990e7649089270f2224bc17f89350ac200c47534387924e0d8c4908205125e0bfc28d89350ac2154c58180311d990d8e2268935124e172c53583db10d2105c497845306c624b42a982e718410d8e55e893486b30c0c49a4331840a24ba181c9270c4e24ac813876d234a0bea180c9650ce908164908927040a248c313892509061b94322873e840b12b42998921124e3a4c49282d1040a24ac6008934840b249c3c48055125224d422d8a6b1242249c2e58925040a248c24186e105f63b9c8d14205895a14cc3c48e9305a20154102404d8a660132176c44d1d2d0b9649982cf85f617ec297880d124d0ae61408cc8856b14b428c8523124224bc6c9892c801f008400790a7039d0a8e06e8a4e852b3d3c8a182d501710a3e7b989b484e743c42694261901a02e2113c5b90ec908868158a82843f242c48b420d83f2284a04cc55f08a2155c04c42078bf2172c1f886fe827b11647ff40e981d2440a08cc5cb08b20fc42fc85b920d602dc55b87610eca1d640af86f107461f5420a41178876291a06fc5bf198d01f613f81f9052a09e200ac5bf0892154c1d390ad14020a4c08c811703f200543db82e506b100562a9801505da01f43eb8f6d1f9e12b429f40c38076030c09e80de840b4624494411d8a5e1772037c451051201fc037811c83ff0c0425484e883e711346f941c195b22e040d5c1c1188216ec0d590cd1d1e3d8c2898c43178e31240f98bfb079a28120f9ca5f035631240e08c411d1e310c2b088f516823c240288c3513fe04040fb8c2883e317e469241c19a4a17e462441ab988a17ec623876b1891064e0e48d250b1e18e20b8c52f1491059e6ce888c82cb390c0f48de082b709c410f415990b2119a081c42506c5031e1d98330817f19a407e4099894a01fc74083c709c501562998054811716fc36a40838f96188445d407780623aca037c15503da392a032d18d046d01562a985d10b7a18043ab8d93095a0bb471785b30fde40cc74d404d8b9e17ba025c59d12ce27c406b8ab28067370c4ae40098b4e155400484af09a20b9c019838719f615e468440338c02169c2cf8d0917920d24792837706c63e6c67d83bd063a141c0c68d0c8013182c300860300a20d942aa80090372012c0e584cf040e087c1108f7507320d2479283c71f3634d46778839198a34341d68033017e194a025c00900a2047c090860d0b56169c2cf85a90aaa083417382e51072086c30181b919c20134032860106ca226403b8387011233dc67d839d0aee3434037865519e6341415d810302ce1b32004c60d0d5e18342aa8217099e180402883650012012c3448f05011233bc41c8ce519ee341468b8f770572040c6868ce10da615140f9404b801201dc02885550c16133c8c3838f1efa022c3008f251a6a0d2441c8ce519f63e6c6708d0d073e06ac1de87bd19d6099c0b281fe8013020c0288555001201dc02580550c02182c267838f1e4a0d247be808b1a6a20e46728ceb19f63e6c6708267073e4162045cd431a19015630584cf071e01547be8d0c8107048c66c40558c02089c52e404b8d12022441c8ce519b233dc68b815b1a1a3ddc2a283a91c4e3382004c5550c16133c8c38051023e048430083650142023c051815900aa009c3e78363030239341c78d1719de339466a8d0519ee3434004804b1a8e1b3202ac5550c16133c8c381cb00a2183435c805501060264045829b056102660ac80a3011e02842d385a90d120b3c0448cf719ca214c0c08e4d1a2e0a3c68681f11b763382045c4cf0106028c04780a10c16461c08f81210c060e3c1a482c5011602640638e4d107233946758d0519f62c9466c40c78132056408f81211f3620e46828cd5075628d204cc60108cd022e050860b0c060d94239849b02fe45f47cd8ceb11863b4467d8cd9073e212c1e94083856a047c090860106ca05cc0ba817101120b145018083034211cc6758d0511863b4467d83ab0d960f4a041c17502e602241a481931f3620e46728ceb1a0a3b4467d82670c6e2d2202ac60d0aaa085a028c5bf051201fc028882b00aa18d40958e5b1f82028410290d480ab435402a860700a2413c144882b0186018c03f85bf10b61ae41728e65194243a41398d9720bd01563038051209e0a2441580c300c616fc2d185a10fae01543bb88d70bbe0b9c17287b50a7d015686a8051209e0a2441580c300c601fc35c82e51cca328402a8d971ead0156028904f051220ac06180630d7212bc2ef807f1cca4354045810d060618ca028c07f08a20a242aa85bf013201440148027002a) (ReplayFast.packedGroup 6 0x1d5c448452980be016c7ee86fd0d561be436e86f70dca401c31785bd00b21ad406e84270f1e1dfc4988fe30f31146e28d88a08a474074213451b8f462064445911911ea20da28cc05b00be3f747708888886709ac46488b3114a0fd402d805f0866057c37e86ab084e23d41c3426b8a3223d431785bd04d621142fc8833100a016c02c8667026203d43e2426b8c5e16f4135851b02bd09ae02d805d04d5146e416837f102e03d402787be8a33017c02e88f1104e23a428c883f084e2374354451989d6422c3ed44eb904e23c42fc889700b6016433344e39cd215e4735429985322152255c80f042512867dd821a88ef00ac3c18cb082ff05fc4fd447382be08140c489c488733c4c1158a36880b22fc070440381c600043c08e7287ef3ecc15943658362405a173c69b0015083e0718fa51fa60aac004812a8007083c001423b83920b6c11d42e59bc215dc6ed42bb8392299a113cfd31f4908061558fa483ff176c43640f188b215841fd8e6f079e3e2407841859b4638e42078e2082ff25fc5688c171e6a2cea0b5c48901bd058e2ff901282b307447f3413d921e3b544de41019be21b9a04fc2d90401023616d8d76809f11642fc810109c204041b283cf0cea158c23985cb08b2027c09e846702d610940ac8189030a013c237817b02fe34a40b18d1c809f0eec1df8d491a8a017c02782bb01190566239813d02020d940b583cf024a17dc697413d88b2340a04fc55f0eca04f40b5809f1aa104f66a98c551a9d04062fc81010b6e11642e587650abe349417d4101820217e409e8c4b07e223bc17d413d88b2172c2af85f10ec904060ff84b90aa604f418b82e71b260b9429c80311d5616b408082270ac229643b9870b1eaa03c44c4856108921164239915f02b2277a113c4490a723aac25085ad1b2600c4173855308b2172c2fc8473044e3c0c3b687730e163d544d790e10eba05661a48d531b3e0562113cd930805040609e82e503fe364c22c85cb07ee089c08081f70807157c7b18cd2844f324c61c855f044d0fde239846703fe04f46c9803108b217e457642e583fe04f46c9831709720fdc381856101e2364c1fb870314b21dcc3858f55131504f60ff83f708b204f41e883fb056a11dc383869905ca154c17d9199165207143e88c5085cb1a6417d919918ad04f61fb84590b9604f43b68625234a2da45fa8e8f031904f64358491031204f417d41ff83fe10e420182e5080a11642fc84ab03123dfc23c8c1c895725f423cc537219910162fc8b731e6e1c1c7aa8950880717e42018ab11a4a0f92201c4590bf20f4423b87070d323cdc2018aca83ff10e4092840503fe2d841e882b516ed07fe0ff85cf0a6611cc317910a880b10e42fc8479080a454c3838f550f3111e67b18b6c88730fdc4408c03080b17e48a987071eaa04621fbc5f90a523d0a172c3170ac23e2452c87730e1603c47aa897283ff07fc1728bc114b21db434c8ab123322ef2172c1ff08b20f441fd84770e0e1a64566919917fd07fe4fc83fb13dd06b621c8ca4806f0b9409b836a80170814005894503e22532005c519070e002c49d83cf040a16ec4a68ab7127d002e28d800b09be14cc49e88f70aa644f40e284ad080a3a4a005c9470a320e1c4a68523129a15842e48519070e17e4271878f0f16348c3b6876f0ee21dcc37186ef0e2a191c3858d910a5a24f449f85b91e9e11e41f88f2b03fe0fdc01b862909561d0427581ad001514b61e88e6e8a47116449f451989be146434989368a33137c31685bd0a32148c29685530a8a03d449b4545927a25342fc88f7092e02dc49f452d929224f424884e317e22512291c52311ee08144a0894d0bf224f41f988ee8a4714644a4849109c624f45f889450a3701444864519892224ec313894d0bf2138c4a4855f079a4242271c93d127e320427183870a320b448ef45198a26137c28c88650921146649f8527128a320449e84df0a36104c4a391911275138e4a484e31299137e4a4894d09be252a274c02f038a3b12271c2050b76157c1d7893e89bf137c2da8fe489bf170c2978766896b12d422685bd0c5a3a5c248852509a6072449b8f8d12bd134e2ab8f3f0983097c67444b59216124429284b5098a0b6448944b58e1a246c257c5f910dd12a60e4823d098226c434f449192da2444248894f0c5e0a1410284a904be23d4747893912e225ac2e4886b0c9912a6102849107ca34640e4871b0d422ca447a893889370724102449192de098629780bd04c110c638981c91bd910562278d94880b0b443a3820487f70f4475743f98ae637321f5c3c302b10f4e307821a85cb05bc17241ff8b9a07fa089c60102250f1606c880a847f168411f43bd94ee1a521dcc4b510f10ece2568be88763186c72b43518b960d421d7c5f90c9508fe2cd865c837b08fc0de43ab81ae45ea1d3c53323fd0bd62da82f48013181c00443a38b761cfc5278f3305a2481c11e4367894e204a0afc2fb144a2a94142815f15fe12942938b070abe0d9c38b87250c8e13948738557078a2b221b3c15f1fd22bfa0afcaa502be3a3c58285b50bf6325a0afca250bf62a941428b010aba057c582862f04be2c1c01885c91a7e1d74326415f9602147455285c51da644940af41ef85c643120afc3870bae195c3a54133834642441b3880280d70d340808f531082))) (q (q (ReplayFast.packedGroup 6 0x17c5c28b1f06e61a6c0e283b280bf01ac28e805f17060dfc5c48a3b1f862e2c2e485f909b600c408c8d57076210ac5be43b1953e215c0718b4f1b19046654f8fc30a722d8c08c8d0d10ae038c5a78d8e87430a0c6f9419b83360a321bfc775171501ae2ae8b8680bf2e2c25c84db00d6017c1bf406b8b9215843d2906e80bf158428a806b0af6017c39a406b874205b42e485610a2a2124035818b051a10cc34e83b11dba1c7c02fc71300be2a7a1d8c1e5076110ce2e485610a2a128c38b87230acd10ae4ea81c087632ca454f41898382278c54f8fc31b7a062407181a11a1e35721c9cf130b2a37521b4c4a708550c2e0e58f82860b13a42e3429b889a002406f41c3845a0c143db80290fdd066e0c5806a832b41045f54119a17e0702084c5bf0211005600a811881db0054076417f802a2c620b8c01508bd052e00a839280d7005432d400580d612b429a83b1104205c4268860f04d2186430481c30a5e00046c9843303be07840a5830b20c63dec52489bb049e094414d905b014e02c40bf8195000905fe898806e800b060c0cd863d1f6200141b4817e8297078429a8f85029510ce29a86ce82e312b429a83b109a2174c41090fd0386183c13481708763070c70183350af23802035d02f00d60cac701406b802a070c000902f1412182417185bf095a29ec3da87870c3614d446684330a5e364c2e983b90ed21fbc06883b122e628b43fc8a5b151227042b28a7500d628da23fc5d322de2fb4283446190ee078a11dc2db039208ec2c985950986160435941138b760f3c0894437975e36a45c54435930e0b5c5a144138bf2104a219c2690c1e1f42218ce210bda3892213c52b064e10c4361408d83920232211cc65187e2bf41ac89a083b7036c0ed40658b16163c0e48064881b14bc79e435181b60d421d7c5751d590dfe5c18b8b1d3a2e121b9ca9f051e2e0a14acb7f1ec62b5c61b8c3b1a490a3e2ff8d2484ff28542af8a18840f0f3c15a406f93723ae403789a7040a16ec1d7899682271a6c0f4909080df246400a8207133e09fc4bf8151120e01bc4da8961040a1eb44c589d7051e26ac2aa806b09be044c79986e5047245fc11482d1052642b450084d7123a41e46c28cb6851f262c0a8827f12fe241c4da8205039210da103c9b9088e180410289b512c218c42dd85c10e1a24641428e911a3226aa0a8c9610c62054410380351231081e0a8827f12fe01bc4da8961133e0a3c4c58207052a1c0c48e8918852b0664227828721ae1ca439686e50df6238a103c99f131609fc14789610332113c143897f136a0b441038df708a6306c3e0420785a21244794846105fa179c36b415182a203544d589610332113c13f897f136a262c16d829500d221c407f8207133e45fc79d888e840f25840cc844f052a01a443889ab04fe25fc4c582db02a203544da84a5040a16ec08a89b9001608ac1038996852b054413f8e4921e626ac4bf898b05b603540378205052a35b479381c91c9d0a564bf899f051e0dcc8bf4151936a26ac252827f12fe05444c582db001626e44c58205045626d42fd899707e2172c2cb415192c20a1c227819902a203fc7c7806904fe25fc4da9127133e0a3c4c582db081a223a13fc06f04fe216c48c427f889a01bc4b08631040a275c1bf84df0c0609fc64889ab12323a5c071829486ff275c6e38204852b0724688406f92c2109c1bf80d500de275c0d7c07f1f1d01be0e28205035e1c6c350806f06fe275c0d787110de625fc1bf80d5084e25844da844f033233d489380ff052906be21189ab136a07144bf81af1315109e0e8842388463ccc089442392320dfc2df81c512c208142aa8b2909be180c69989d686ff07141028ccb02250a564cf9093132d044e10285bb0b8226e2037cb290015017e28b904480bb02542ca88ee80b7035403740598dd2232a02bc24118110056089811d06fe1d2c00a87271fd6044c4aa82fa802b1d2c02e80150e96017417d40158e9610cc2df86f511da109c13f84230fee005446290230529005637a86d90226175402b805b00be01647f1900910fe005445a44278d4a109c41d405d8dea1a9433b805b00be016402e882d084e2114149889d1fea3f743f08643117910ce467805d11b50dfe089885f0bf6323c428405d8226017c02e870920050a5602d805f116a10d44554113852a044c43342958bf2044c02f805d10be406439282f9100d09ae05381f9202904c606d81c082431bec2db8760823f0134521411384d610cc08f828700be017423f86030c0204846728cf71dd2044a08fc26b086613ac08f813106fe08143df87e51e7e03642239007103104c608f8f47082e18c414a82850a4604c428d429580b601643dc87850a321faa08fc11f024104c62de813111ce0a543bf8ffb0f450a5602d805901b6401c14a87d30dd619f47fa4523889a0a9228dc05b00b21f243cc887d0a33307c7fa44eb886620443ce87cd01ae148c2a2447f82623b62219c43309d61f6a219c8e9104e10cc23f88d51fd61cbc3558427052620fa23fc7fd04d618c402d805f00ba00d423f88b688672094135c26b086614643d8843304d6146445b8827112e036c80345198a3614a440885190dfa1aac213854591ea20ca296c41b1e8d14a6098805b00be01747ee8ba50df20b44392852905f63fac416881f0aa2) (ReplayFast.packedGroup 6 0x40f438386a7051a062c0bf41ab8846069447a825f15be0a5410c85870356057a10cc2192232158457b42198ac22d4a10bc1a5173a317c4ce8c3715ea446447a8b50842b17b468441d383e2108a0decb9d17422c8c2af822d086506960d28775084506963a18afa831f0a0c0c78dd681eb0f3402540b985b2012a027c4230eea013a02ec53910c9013e05c804f13ce013c55184230bf2017205cc04f17450176027805d00bd020600c82ec809f013c6af8081023a1d342e08422809f03d4071804f11ea433412f8f47083614e45ab8467031a02e47388d2506f50636692899c809f03d447a89cf1526057c572804f084503d62118693009623d412f80f5040a002c4c1898f11fa2384209899d12ee0a6c48a40f581c6281c6be40b981ae036c4fe408195f602045aa822b1ffa283404a8c3c8103108c53a829319322bec506822d0d6e07b42af875f01ba30f202cc099010100b60e0879b02bd006601680f5017201642df86170b7a185400c81d1042e33e466f8ce303ce341c2a0831709b6074c34586c10aee342c279818c805b01640d28fb503663e4c022802d01ea02e42de8cf919be330c67681e70aee3dac1b68d071a160adc2798cf0834b02e400c418d99e20e9410a87b28033006466d40f58b7e16f407a40b98b7e16f405c80f58a76221c68340b9817201646838cf909ea15dc68540b980b215e467c405999fa02e42df85bd020e0cbc02c80f5044a2a1207ac32f0172144c2df859b0b3216f4283888680b302e428985bf0b3616642de8058817302e42df85bd0a82341a05ecedf18ad02e6683833b19f90166286888680ab036468d404b84c2015402c85bd01ea069405e81bd092202e40c6804b1f321a7c37482191796431c4fa421981ea098474783e5043202f20dec26101ea23d40de804b092202e405e818d166a276c59890c70dd6092c8b441bd80aa098407a80590b7a069207ac49101720ab40de80f5017a0ae412585828573015402c826113e2053c59842ad817a03d4248824b16521a7c37480b922062d8a0dec0bd01ea092c0de823d01ae12420decf33037a12bc05e424b80b209840e281c90fa20f920a7c44f029d06f60c68bf3017202f40de83e5039202e4248858317a106f61308491017a01643e88757038a0b445e880db07e20c0a05ecab31536098402a80b9092201642de80bd0ab6271c0d2c4c11a65015602a841b107a119c71c4055834a098402a825f14710696130805504be2a6c13080550c0206940de85bd00b20a2475b85e90856098402c85bd0eae12b402882731f92407c66e824b22dd06f60d2826100b202f402581bd1a4a0f943e881c5114d06f6130805504be2a6a0d2c26100aa097c07ac18d16cd015613080f500b20ab43ab87d10a6612b413480450c220bcc02a91f11f923ca480f81a519ba0fac0de42ad831a2fcc5f38abb17960ab406d801501710ab60c68abb017a0e4a07ac0f507ca02f46928a9a81eb03d41f28261017a23d46928ac102be130c54740f587ca016413085bd0432271c54d862f01e9063674f82ad09be172415c818d050a09843178fe504be19320c6c2ad05720a14130862f09be172426d82fb0b7606341d042b996d20ab426f8a9b0b763f943b680bd0eb61c7415c871f0a3a398c0f2869b1639137e5fb84a7055a136c02c8261017a2b042dd818d1d2a18140f686a116d60a1447a8213038a1af2261c04f01710e8612f81fe855b287451c8491149a098405c911911ea28ca0a7c603074101660a780591535053e10c83e500b2186c30786090c323a4451c4133894a04ca04dc71705f101660a7855507ca09842ab90cd0a2623d405c8491055a129404d8d191a421c645988059165d026e558809b15650ab617d8b3722322f320a7ca5704c2097c30d860f055a09a40a780311a7e07fc2e48a52855b295c13090cd0a26097c30d860f07ca347c05c82ad0516172c6a08a5488bf475c0af426184c2117a25fc55f0865117e55f8bcf01722fe46df806e88671ca43b790f51e0d10ae10c83e487b703741b143b7877618f2030c1c9097d008e226802307b601821d8c3b704c90e0610289c901b22b0a0d5c1ab22320e1a1bfcd751f310dce6c78d7f0c46362a17ac02f1725062634281d282330e04809402f805e2bac63e85f9132a30b406d8f12805f2bac017822b11ea2d32017caeb005e31c40e48703005e31c408e874b0e2614bc08c402f8e062bac5348285031231a42df8555204631842fe852f053600bc0e282f483132bac3818c2d031231c4534811d0a5e42a43a88a0b0c8e01446058c79108e31f20c4c70315d604743a587130a5e072408cd0a118f101ae02f837f1711017e02f8b8500d62a7c08c8d93170606245a78362831328ec02f8b8500d604646c98b830a4e2e2c04c8b8682332db402f8b8500d629ac0e083cf1f862df455b8b8a80d716f451d8b630a6201ac4a9811906e607040c483d1076218d41f18aab13350ec62f485eb1c750dce5c585f906e62a7a08ccb8b0bf22a7c58f811906e70dcc6928b8286e72d8c2988a3b00be2e142998d09076104665b189530a6228ec02f8b8503820dcc0c483d10a6601441f18e3480d72e2c54f8b630a6228ec02f8b850ba601ac14081190c5a09a44798b7d17060a2c2e581c91a822e1a08ccb8b16c607041e88b87056a2df2035ca9f1476)) (q (ReplayFast.packedGroup 6 0xc868ca80a6860b04744b28b1a84e309c476b42dd98c600ba14cc603045a062a0d4cd91108e3bf20cac0930c06065208ec775035216d408e874b0eba17ec54541a985ba1dd414c8051023a1d2c37185b5060a1d746cd8645110a06a2182cfe518b10b76182829885ab198402542d38abe0d3477885910a910b368cc82fa853304743a5867910c22c420e3c557072a1de41c74151a1121ffa091c5a906f5041e21e802e81f305cc3b140ed85aa012a01ec03d089e041c06f409d997e2e3c63f405d968a371c570403d904a048c04e805d213e00f407c82cd01d900f60cc8631089e0a1c01e40ed82460a64231802f07360274349844f033220941908631066e144c44f845300ba0a2c0a8820d20fe0c9c4bd80ed18ae300c61880bd069d03b616d82d305ba308c60685cb0ce203b40e39046864f386c05e9025216e1db465f8dd118fd0c864128123013a427c166809d02460664412805d089e0a1c14c8463077e0d0434887ed21b60bf214cc19915f2209484f8298859b0ed41f0829882470274412909f08420f841ec8298820f20940cc8631050e3364091863b059a227c5428420813b18c40cc828707ee006c2278287013a3d1c3188199007a17b42b5409d80ba0a1c22781990c6200f407c82ef020e150404e8e188473071407c820d03923912106cc7500de2c341ac8c4c83fb449c01741fb8b761d6a03dc4a1043601ec1558ea2837f1554140822d039607ec6b591b4825b114403f818f0c0604041408275080a083204dc12d013632e2096c5fb18b616e40288a19163603743b086e91e9e320a04dcb1b0bf6026c0e4812c8203155c22681be811313c427c818a806b105c025803505aa303c4c09119011100d620b804b006a26044cc8531079a120c19086e71fb61b741ba8069020203543568f8f12c5040625486db135a07141d9891a806b00d406d85950456101c37386c7082e012c2988327079a022659e88f516f500d60808417009618b45718c050a620f34193842714ca1b0c62786990aaa08dc11c81c50d5a0ecc1448ed9006a224c86590df0111040620b81fd00962b4c5788c250a62040424143fb9d4a3a842148e8887d71a546f143ada192243a1d4c3a9075a38721f2cdb10852384219fc809067e012a1d1c28922ad0d8e17780451ff211342ab8de48697081420b84b5120105c67ad849e82db12d448b4065954205b45c88065154205b46928b9082db2e641f2817116de01ac55085bb172a17ec42690390e4a191c0b682f5095a14cc65683a282e32a840b889e5172a17ec1b1417180a228f20b6cfe50eda157c28890dd0a3a41bc691834b1b2205b40b8436380d603741b1405b96523e640e2805a87cb2e643ba8b9686c70d8c5c88a4f1b8e0b4459082f9201a3c4c8a98725038a28f4114876d123a0a0417a8b9523422e620e1c5fb0725006600c81c28797006447f420f8032083a1d3c0190955000e00c8002873b00641ce403d803200f21d2c01911590de600c8378874300647c043898032359a1bdc019185d0db600c9020865b00647cf4317803221ca181c01920450bce00c90e885e3006427b42ed80322f8200ec01900390b6600c85428593006449842c380323a5a15cc0191bb10ade00c86348487006412142b3803236aa157c01910b90ab600c84fe852b0064280428d80321ed2095c0190255098600c8d3684970064772422580323bea10cc0191b95085e00c8be483ab006478041d380323fca0dfc0191e3d06ee00c81ba837b00640df41b780320b220d7c019058506ae00c81b6834b0064245418d8032187a0c5c0190b6505fe24b89dd01b6270a096cfc7197d04663b687071e063d5413f40ef848204b2045c449005d017e178804a80bb006422781990c620a142ab81af025601fc41890231d0a3f040ea821a809f1044025402f809e0694017805d09820a1c317805f0116097c00d80ef00960464608842307f6301a08cc1190b760694077805d219a144c017804b079a28142114119809e0694017805d09820a1c317805f011603bc866851304be012c56383cd08462c2c196828b0e7a2424157870b0796057a077c04f034a017426090cd04be18bc47a828700be022c2998c1515ee2d4c2dd85ff0232006c643405f809e069402e84c111ea017c57a8faf0b7603bc0c18199190a404c6098a7108a20a92077c04f034a017412f80e98c5e0a1c159405f809e069402e825f0c5e0a1c02f809f0566069402e825f005e012c027819907c63c5c700409f88a2134a02fc1d11446069402e825f1ba5017604f805d173e0694017804b12ae017c55184230ac2036c2908b8d05fe10c47b283111c92363a04fc02f0096255c02e8b9f1546069402f8b8d01b60bfc6be8e49062237f202ec019034a017c02e8b9d005e012c29884ad0a662a8c2e8895701b634246c68dcb1f4a3bd41d3405d805e2a8c02581a512ae072404f805e805f06940178f63034a108c5c6805f00ba2e6c074858712ad03a6211855f174101760d2805d005f069401784171e8e2e3410b81a5082e3d1c5518a6b173e128c21185cb009e072428b85611d3a0e246678a3f0e221c3420582890c8206f2017c217084617e4017818d040900be01781d315cd00be21181a501d22e3412f8adf1d3a00ba074c423034a06ac5cd8aa300be172c2c3910301d2036c88c86e301de) (ReplayFast.packedGroup 6 0xbe41a681330bfa07ec3798ee10599026e08a80ff0106019c106801905f2098c23383228107026c00c407d88a201fc0c782c90aae0a0c418815500fa322c153808306a609dc1ea8397046a3bd2038c45100fe063c08a883100fa322c04180a706ae0e02033c0670032014414181570abe01c4193415782661554139834d0b7617ec46f875b1e661c742a48ef90b2607b411b81c50425019e03880170506180c08a830500ce3a443198389073612140a9807304d501c60388115215901c601e85d9007a01440388157039606fc21641cb80a200f40ab8555218a10c42458019085642b407f836900de0f6420382f90b0e0fda0abc5a102ae20842e9853e82af112415a801880e301440388f7900a200f403883e302ae122c2aa8603215a08b482d8111203e072c0e684cf05da106419f41cb850601442aa891d0e6201e410d407182ae122c01e80510032155450490c503de14d40e581cd05a20d84165834d08463b3c1b78070885b0a0c14984dd2085108e55c81112159055e26d82830526055a1b7c423079e0a12165c3d9080e0be41fb855f11a50ad6168807107b20be415a83f680e310ac1a6836f0dae1bcc2168423050a098c03882cc80cf0c1408a828307020b7401780670b5a0b2c2aa84770d720fb426b4381822a0c141ff4331856e180c03f828908a2155c08a8155106212140d2802f1952179216bc02f091a0ff214bc0cb007a038c21880311b1d09ce17c840704e60fda0b5c1a30b0902760c380dd0139032e19880cb0d2610ca065c33108c6032c3f9833108663d1c356810102d62404482842505ae0a5c07a83811e8223d40bf42d7817210d40d182d701ae27da0bfc17f0015032e19884330c62097c06587f288c70cc42328462842b10cc4808f4719d2127c10a44658d260cc4219446388663d1c674842504290cc6225803d0661112e14381990c622b3a223c55f05f1111671f8d7b1b71110e679831d19f5110610681c9026611a221fc283022a3c8221dc423050a1154166432387e612f2025c32300950c96192804a86330c64025431d863a012a18fc31f00950c6e18d804a87a30f4402542ff85fe012a212c53100951086212847088031094200435f884a0d7a1b0c42506c110162128f56805f10fc01743ff888200ba1fec443005d0ece222802e86af0d5c017410f821e00ba1cec43b005d0e6e231802e871311940174115822a00ba1b3c3fd005d0c2e1ff802e860b112c0174303888e00ba16fc601005d06fe18581be85a70a0c1cd428d851a0c5a0abc15711e50a4607182de84e716e458b42678c060e720d4c2310711068e25c85708267061c18281a9041a006478685f90346101482681328347061c18281a9041a00642fc8f0d0e8a41342ab81a3069217e4548867f1d7a13920d4c1870842155425a840504ce06a42568019060a12bc18583ab052200bc3f181cd04e629ec2088513009631742414291a32610420d4c48b04ce0a0425a84050aaa061c2b08019076a06a40af8303005e0a4416983aa8353122c28e818703521cd4399822d09cd0b4e25385c90bf20d9c1a683f30e5232243908f6884cf099c30082d3088e037c1da42d3896a10140c3829102be0f3c55b841084cf0eac14884b5080a00bc1d981870bf240e43b087250df6061c00c83050afa0b4c1338ef8896b12ac14d83b4895f12b42e9829889570eac0c3815f003217e48a9876d234a1042254ceff20ae40ea251c5f90ab5128617c91a50031127e292804a885f2aa45d68b271a422ec216bc2d700950fe61fc804a867b0cf4217804a892f057c1c38a790d350e6e11a887484730be40c3823b04c5047610687fb04723c7200cc0190735017608e805c817b047405e420d823a083204dc11d013509fe08e827e80df04740374439823a10e2198c11d0661124608e8564891704743814469823a11a2233c11d12f5112608e8bc2887b04745af4433823a275a218c11d0b4910ae08e8662884f04743a74423823a45d2210c11d1051104e08e8c6c88230474577440b823a2caa203c11d1805101608e8ad087ef047460643e1823a2de21ecc11d18310f3608e8a10876b047455643b3823a2a5a1d5c11d15c10e6e08e8bb6871f0474531437b823a29f21bac11d14910cde08e8a8c864f04745dd42f9823a309a166c11d19050a1608e8cae84c7047462d419b823a2d120c3c11d163504be08e89ec823304744f0409d823a286202dc11d14d9006608e8c57023a02745ad8019142a32fc2dc85c11e660b3200cc2fb023a006419b803d195632fc596809d16b61d3c2dd85c10c0a3ccc355805b09c2308a04ec11d05f600640178cbf215a0a4c07f806f013a285408c8cab0c6204bc0c1911c825f047417d90ad01fe01bc04e8a1501ae45e4097411981ae147a04ec11d00de42b407f8263066e00f4655811d003200bc65f88e518fe027438281f7030e158c0cd401985f6047419383752116047419b82850aaa0c0c1ba8601023212b417d8a01215a0a4c2e98019073a042461981cd14f625a420c8e748233047419b82850aaa0c0c655811918460f3c3a787030b4a14742bd864705f20bea08cc11d066e0bec0288a150aaa047419b8285060632ac1ba90ad01fe01bc08e8125197e0eac33b811918fd0dd608e8c5716b601bc17d834f81b6371a19bc11d15110c9e3a78d250419)))) (q (q (q (ReplayFast.packedGroup 6 0x3454689855b14420a9404583c515e1072e00b8adf0d26057c4e689d31f1227620d2c25f002d03ee00b804b1396097c00b8ad5040a1a4c0af8adf15ba3bbc571404b840a127c00b84b91e8e106c2268167009602e407d8ae282cf005c07181a5054903ee2fc88d102cd012e00b8f470836032c17d90e70e221c64773866b0d921ba42048ad515c6172c2af80fb0096103c312404380863b220e3c4251c6906fe1e88e6e826304c40af41a7884a36320d2c2151999020e04189a509c225f20cdc22108ae29e20c7d1ad07c504663808f1b027a009c08c41878636387a0bac175063e0c7470741759c320c6471241579a1233bc18f8cfa827f110c684413d888a04f409f8099813236d209fc31f07c904f6719831f1c2d01a60348dfc826704cc6e3838682670a0c11685b90bf21d143ad8f130e4a3b9c2c985890952327a097cc9f01ba070a090c281050604f205fc0db03b602fa05ec51d017a048417a8aa90a3a01ac1a88bb4824310942938005154e0194293806b06a22eba05ec15f0a3a149c21281c101b602f400281c3193d02f60e080db0386329205bc2191de9020e4d289b308b20bd202cc0591e5e26a202cc45b00b101be00b85cf036e10041784061826a068202ec3d11db5016e00b814f03aa0f8a02cc457132100f60508f488033172c8248f4e802f005c20881870bf20eac0908019019602da00cc4ab002f00f400c80170106017200cc12100b2109c2dd902d003100f600b84331b8d006600b838f09223d3c02d40178242018400c803d002e10f4097869b0882014403780bc825f018400c8017033601be06d806e817b070405e8113080d018600c801700bb017421e8392803301840978019087a0cdc2dd812101961d743b6837b234a016a097c43d087103fe05c80fe824301ac097840b02420dd2097c3b5069e01ba096c0d1080104761b3802a820300a420040ff893e334206fc197105d035e1778701061a0af40e340c98bfa0d6c24b409d9a721f44177407185ea116c4df40699c0e0c7470040639bf60c646fe405991ea037c85688f500b20a040388063108605dc08c80e300de0a4c15886311069018e47a8059023a174c1408071086604cc00c8a0103da42b407f8293045a180c06480d104ba12bc0448295041a018c080809c80c7009c00c85d9087601a410d855700c60d841a685271d9d01a603780691c8209fc06b9184823b23d4218803100b210cc0718297083a39da06fc1c5002e04cc2198427114d01c6090860300e20c0c06f80190196040450081ed013b083411c855f041a129478a811d0e5204b42064071845a04cc04e8019002e157c038812f041a157c0909125027d04be2fc85bb0aaa44f448e8a090a26424416883d1079a0a8c0e0407180320a04097820d0aaa16ec10981ed00e104be24584a70b920f2425f409d8266005c2dd84270e7e1b9404e412d8e1a1b947a783f70a4e356a04ec263059a02747a741218266005c0978019084e01ac2dd875d0eda1d6c38e822d050202542c9858909520c9a08cc16f108504360128233036a06cc81b8842813705d478740999c5210a47194071891601c400c4083823203740cd407d86c21234039c305005d01c62188d7080cf12640eb842080c3005c1ba80599046005e03380170516018408a80ff00b200f45c7832680cf016401e806480c70fdc17c844703ed005e11686b703da07e4033820d00b200f4030811500c6006408680ff002e16dc53f84a50b6e1dec09f8349088e196445d406387e601aa030c06100b2113c3018067041a0a0c031855700fe20c40d28155034e42bc06a82d11dea0d2416981ed00323f7c394870d0dca439c8bf840c80c7016401e806300d60164033803d041a0b6c1f0406380b200f4037806700c20834116827b03da006425280630e521b94038917f00d501c609980db00d5018e2a5909d088d018602c844f0c06019c106828300c604cc039815500e20e0416e802f06923bd42d185b106da09ec00c906303da129419f8fdf083e1ca41a0870d0a260182038c059007a005c141844f00e6054c03e819700e101f6227828304f209dc0fc85b10e920e6c017407380b200f400b844f050601e4039807d0736020c1c4832081070164227803d002e01e403e839b00e622c203ec2dd005e0d9c23b4071873622c2031c33100b30a0c02c80630aae0b243198f3100e1018e02c8115215a01641828115050618cc0e9806304f209dc10585b102a60ff41db802e80c70164182811501060a0c301828b00c6082c137815302e601f41c090f908dd01f600c83491ed2122c2e982f321f20d72031c1151a75016602c828300c6155c16486331e6201f2031c08300b2019c10680190abe018c2a383d880c70064033820d094a16dc2fa83f70bea17e41fa85cb09421db439387411caa3bfa02cc08300ce083429380590132006202cc08301fe01641ec843b11d6006202cc067041a016404185f90241016602c80ff0106026c00c4059845a044407f80630106019c106828302ae0b243198019052604b424f805882af08b422b840720ca1be437d87250ee600642238f0720ae18aa04dc34d20123e9c209408382ae0c140c78633084e180c141818d0136020c17c81bf07fa00bc1dd88c70c7a09e41058152837f019c10683ef229e098a0c7c09b2159055e04182850032) (ReplayFast.packedGroup 6 0x5b400b409d813a005a1eccdc9002d0f36004842e832b00240ca43cb801229021a5c34b002d0eb600483ac82e300240b84035806a005a1e4c68f002d053e0a780168067002401943c5801210da042c00901090936004824c84e3002413843bd801219ba1ddc00922c501360268016876f00242394037801200da0f9c1f3002d0ed6004865087570024894439b801220721cbc00920090e3e0048a3c8123002404841dd801207721c4cd31002d09a6134801684b7002412d438180121f9a1bdc00919350dd600487a0833b00240ce437180122d3a1b7c0090ea50dae004836a80a700240294369801234aa1b0c857002d0d5e0048fd6844700241114353801236921a8c0091ded09b6004826c869b1f4400b43498012391a19bc0090e550cc640a801683eb07d400b43278012444a192c00920810c8e0048e828643002487c431b9ade005a18cc00919690c5676c8016862700248e3430d801246fa180c00923610bfe530801685f321ec00b42f380124002176c757002d0b8e6f9801685b7002466942d380123e52166c0090dbd0b2e0048f4a8577105c00b42b58bde005a158c5e9002d0a9e3168016854b177c00b42a38b9e005a150c00916f50a6e0048ba8852f00244f5429380122dc2145c00916e90a1e0048b72850b00244f4427f801226f213dc0090541068600481a084f300244a842778012256a139c00911f109be004895884d700244af42638012258a12fc009155108e60048aa6846f0024557423580122572119c009175908862998016843714dc00b42158a72005a109c5ed002d08362f9801683ff002450d41ef8012290a0f4c0091489079e0048bae821317ac00b40b1801228c2020c009164d00ee00b800f1c02197c6ed8cfb03d238d42f1853703f60f2c00b853720f2084401d83dd1c921182007c0170a72010408481b10162155467d8e35077a003a084c1ef1c69010600b85391c6a079c6f3400f801e43140208340814b06ec2304041862a02940f1400f802e06c432f80b10aaa132417180410b9e042410c8289001e1da2020c0170362010423085d1043107ee00487aa83f331dc22b8c6683ef116c22a85271945047e00b8009023d07c6004864e80cb002403241ef83d2376a0f6c70f08f50186004806083b7002478841d78ba2005a017c02f07fa0eec46341d5802e002411880250ba2078c12c8fd11add074e144830505f9072e77a8dad002e17842638218837f3fb400b41a58012243a0cdc0171a4e0fe20ccc0091495059e80989808233002454e40fb848206da065ccc10e023c6c1638119020d01ae004806a8097005c0d38d7d0bda3622004c01704be005c7a3804b0196106c7b180088097012c07440098096002448081f10d5903a60718d7c813323641ff404b802e23d402540198262158400c40558b92172c17a404b802e0a1c00485bb0c5e066c07d81bf02ce012c64e8b3e8097005c02a8183033203ec0cd81bf02ce17e48668287001216ec31790130132012c64e869b034a03a204cc01703962ff47b18098839717e46928008837f066c07d800b0bf201540c180090b76404c0df8017050e00242dd862f193a25d20dfc017219a01540c18287001216ec317804b1f2e327434d83d1034b14e415d40fb833601540c180090b7603ec00585ff20262604025891a81f7002407d8b4701b6070c5ae40fb833601540c185ff001216ec07d834f0011066e02a8199001207041c3822b033626a45378c6e8337005c2ff8055033200240cd81a50ac226947e68d251345069600b805503320a1c00485bb0c5e07fc2e58990833700240e085bb01b63e6479985c082cf17e46c0800881f7404c532804b180903a600485bb069e03a40e04099813201540cc81830012380405f81c1079e2a1a074c3d11f2d026600b8f4701320cec8664099802e01540cc852c8037111400d831d0131006e00d8e22813f04b408a405d83a2374c0cd8e0480ab03a400b401b9c3a10a46d94009834a005c004805d1586015400d82050d26057c569858715be0dc202ec01700ba0bec02a801b0d26057c1038f63161d017600b82fb00aa006c349815f00ba081c571405d85f6015416d83f11c6d015600b8ad500122b1400d805505b63d8c5744055802e006c349815f00122b141e78f47219a005c19c833b1919006e00b825f002e006c0718f470836032c6be401b802e3d1c20d81a50035002600b8f4700120154225841a80ab005c02a8009040a1a4c0af804b05f6287c02e8a290aba161c517405d88f2005a02ac0091442012e04f80168013005c02580091ec6005c102869302be2ba456d89d100aa2c3a004c0170012012c02e8e8f144d0176004804b00ba2ba4587816702be0f44180405d9d1e005a004c01701f6072c0df800905360a940af808b03a62bc402e82f483a70f440e98301162906fe07d804b15d22c2458781bf02be059e226816683a70f4422a85cd05fe44243cb41cb802e03ec0258f4715b60a6c20d40fb809603ec56a8adb15ba154c17f8ae3037e057c065844d01c6072a0dfc459037d03ee5108425040a03ec4e984a3162903ee00b8f470836113406580e3040a012c17f80fb218e27442a981cb8626360a07dc01705fe1734065862f0dce1b8437586c70dda19b419287971fee03f2025c01700960814071869302be03ec0d281cb01b2)) (q (ReplayFast.packedGroup 6 0xbe2b4802d00ce00bc02d807105ba074c0f4405b9c0602942b4802d00ce01541e4833b1c0200bc17a80eb000212e469e857700e6016a02ac6110c26030402a4067805e00b470181f101220d447dc8e0105ba01c4044402f806200047048561005d01563088af2805f12e4033806500d60d6411b402d81c60684148802d1cbe01ac1c983b6805b038c01781a10d5a3e1c2b7802d00d603c419b4019814a380c00082d106720f2430886130032025c1ba82911ad200be0d087930155006670180a506720f24309861105a2000400c8ca90582263401787f10602027c0ee402f83420a444548d69046900660528e0319d20ce41e48001005e00641dd803d1c0e0154114822f046208b477a9131040a002c03b85ff0a2a1e4c78940778c26184417e840511061f0c083405583ae0ae200cce03014a0ce41e486130c22183c6748335000212e40eb807700aa42d400c82bf01162004041408b879233a40eb82f7007e220c18b802080ab0b4400081a1052222a404585b700a9022e70180a503ae0ce42018ce905d20b84041c7870571006603b802f1c06029419c83c90c26184485a830100320c84898808313e60692041ce03014a0cd470082d1000216dc32485f900a9006670180a506720f243088613216a183c674833503ae000425c846f014e041c6a68691080a006411682ff037606bc25b407799d2075c77a80c5057100be0528e03067200ba02acd69010500be0508ce903ae0c5c367401983ae19cc116808f064a4762000ce0308360004032801900aa00bc03585870abe0b6a017c0cf08b2005444987648033006401789b3042a26dc2ae851d00ed00be00c821500ca00bc58a82fb0aba02f403b402f86b201aa000c06502be00044d48359038100060af80650032075c701841b038208541e4860f0c2200c40458077000211d407384d909a2071401783af065e1a6c1c3838d053e094478586ba805f16b40eb8259117222542b4802e81cf057c2dd82d11e561b942e040198032264c6158ae901b6070c639401981ce08cc22981e7003229643b686e30472040407889848203440c03540e79c0a079c22c815f0382268c098812f0266283a00cc1c10032268a039ce7b0ad218a41f783f500e5039609e83fe80c714f4263806281a30dbc75440cf806216e44498d3e815f0b9c10240ab8066397a03dc2890aae01fc03d40a98aae1cda052c41b1c05022e2b081ac811315dc75840758aae0e62033c9ad0326081202dcb151a4a32ca010c25904a608b41b4401381a2033c0c540098202065429e8101014a024c0148195061e022404780250042004c3d78009067e02ac03a805b09ae18641fb83e3011623040338114811700240098021004a1ebc02d84d70c3206540528101012600a4187833f00ea0fdc1f1889b0c3612c404480e7015200a400987a70efa075c133405b832a02940808009012600a4187833f00ea12c40098021004a1ebc04484cd00b6039c04580a90052004c01080a50f0606cc012808f1d32226c13e850f05fd02a605481be81170654049800900520c3c19f8101099a029403a805b07c6022c0c781d7015d022e30e810d011502be04980290206009400980a5032a0404004830f067e01d4266805b01ce12c40d980890042469c106839d04fa02a612383ac80eb12c40098021004a1ebc049808f0c1e184430982a7054a135c0c781b5234e038408b400980ea065408084cf001241e407240758202133c7f340098202132c8f880a50c06022401280af00ea1eec1c5833102360ac40c680090151046e7008d7d07a200b2080c19500520b548f88025020200843bb81b1227d04060ca8029033e0b52052c195014a00a416a8325011e009407b819f0052008400981d70f0e0ad412e860f206502960098021004a065429e87af014a00a43c381d701260c3c044808f064a1f3c0c5840108de040419f91f100ea022c08d83ff070602ba080c195035641e408080e581560844044808f004a004c07280f7075906ae009802900421e1c0eb8025064a023c8b64101802600a4010878703ae0094192808f036245b2052c013005200843c381d70126065401283250f9e040405281bd035646d429e4101804a0404009802501ca0654044808f0606071c8f8853d01ee12c41d641c787be0cc203ac075015d06560ef8013005200843c3808f004a065407b8d58832b077c01480930042009400980bb05f2024c22e40a98a260f62044c02901263c6c05680a9032a0cfc0cf8013004200943d782d10052075c3c3818b07de33fc83e806a80770904044400f801e071c20d803a830f061c709404d84820ab201dcd871c02003c1da820f00760ad40268dad067e13ec10081e4841f003c6c3820f07fa0f9419f43fd9b0e380400783b50076083c15a8cfb016d083e0e3800f0835061e0c38e34808739248cd820f0085071e700800f07fa084c0e343fd801e361c1fe8e0119f60ed4203833f054e038c724844f21761252203c2a7056a02de6d684c7016d0ff6153804d1b5a0a9c026820105460ad419f84fb03cb07946f343f98b620aca1fbc5530a790f96724831087c301ac143c0b901da0a1a01dce01021238c2007c03b1b0e379c007820103cb07946ed42cf8f3e01aa01dc03b1b0d048610d919f052a32a41a040098012048205ec009017905b600482ce802f) (ReplayFast.packedGroup 6 0x9e680812b002701ac0138d888007000401e844f0512086c11084db03ae0bbc001805b0052180c116814f0076085c178825d00320db4009815b04160552014c03d04360884177805b00060a240eb804f00aa00a42d784ef04ba0064042826480b7086c27983b100310156000822103be00ec30488ae8053456c8318028809f064414481d705e606e412e85ab062a08247f3402989b6004e6fa8e2b031237a2001c001051200f4227800302aa015408a85ad03ae16a400985b1043608841778191056204b4027806f00521a541d883490422056c48181851c2a017c63b4055800216b40eb85a9051200f4227800302aa16c410d82210562144c07984951d0e0ec41d2808522b607640dc8211038a07ac346869912060bbc7d180051c29000e000803d051216a418a85b104420ac40c8844f024a054410d8003006e01e41058f2108d60154185811c80ab0bbc02783b104ca0d240428e0d120637d46c480b51b6d013e24a8019077e108201ec21b04420e5c03d803984360e5c0c18e3108be02fc035402f8be2237c37282ce804b0f3c08c40218642026a00fcc6b05d90076000824101c61fcc6bc401980020cfc1098175030d004610a8eaa8003004401c80d500020e2470182bb19d2007c29e8021005e206c00c801d09ea382401283d70aee3802017c5691f7200bc06a90311b8236bc093816c8033007c01c80d500020e242898e0305760064050808f00aa016c01e832306d240c4898890102fe08141a5849b03462ee201ec021003e00e406a80011c060aec129803d0cca0d940279067090e0f9c89883a3069500f600083891c060aec00f853d04a613d4010803901aa38246cc80251bf2216c01e405b81aa069489881910fe501560eb8ce680330084000801f007203541538019004a02040f782d90fe5009670182bb05de013c6fd9067226205aa00cc0211c06000415d8389003e14f4674803901aa075c0ee818b004a078427a824f00aa380c15d83890a7a0784844866506ca013c8338659226205ac00c40559c1237e46cc80550ffe0e0202ac03901aa0004053803d089e1d2406f9131034900f601c80b302d21ab42b1814b00d6009e06c816c804b456c16682528043380c00082bb0712007c29e8ce909f613bc279801d07d60be200ec1d702460a6405180850039007e00082a704d233a401c801f082a3e1c010401f80020a9c13480390062382444981a501b625940cc40118072035400083891c060aec1538011004e33a400f82690622009411f8063007a15a47008f8708fa419c243814d01320df42a64025804a075c1258105035100f600082a70072007c13480218062382200fc2ab1bc6380c15d8ff905560e2429e801119d2009c00f80d503ae078427884fb051a013c6e980cd20ce37ec898802102d500e601e8d7d04020004701803d05760e2429e803909f6378a01cce03000200f401c8d7d01c60a9c15d8ce90256113c7248dad1fc2013c23e906720ee1fd46fd8e05033602645428161018638246ff83a91f22359201ec03900020a9c674841501d100e600083891c060aec153803903de09a46748d7d03960f74724817d0e760c4426b8de3009e154c3fa81e2807312e4017c1d1007900b60b580b901da1f72002c0b917dd000600080a5000a086c01680bd1c0d00b6102802f05223494016402f814a00e401780010436016c10d8e0303ae0cbc094825706a215a402a4039807200bc6748001150a3f140f0805c8073000470080390c260a241e4821b07a20f2a01cc02f00ce0c6c12980390002380c7dc841b00ab086c02a83c880cf00e40008ce9005e075c27a81df0a0613f41e48069068206a430883ed1dea0bf47dc878d0632263446c83b280730004017803902de05ec0bb810f0216094c27a850300d20d0477a913100b2381201cc00119d200bc0eb803909da13d400ec01d04a500e60178ce9000201740ef803880bb075c12988b9003900e61e48611000233a4017803903ae078428184fd00d20d040d4800501ee10144c6805d0f1a041c3aa83c308d90176022803f07a600f60fd8dd28073075c479402f99d20004052821b07921844309802f0072096c01e822d2222077c02e82950a0604841a083130582027a02ec001014a086c017805b9c020ebc80d403d84f60b340f08509221900e600080a504360f243098611000a075c0b9818102f21fc414f82fd07ba08c415582dd04aa394402e402f8002029410d83c90c261844002802f010a0c941d582cb07d200e40bc87f102a620c42bf805d07fd00e6701827b059a078410e402f9c06029419a800104360f2413686130c22183c0028ce903ae08b414e829f07aa0b4c12d8f0b221a00bc2d684b320ee038408386c5074e0d9413883fb0002086c0028e071c0a374c0fb84bb03f100be0008e03065e086c5428862805b038c0d080d08043126c10f885b1201006673c8e6d1ca601b4745400183ae000425c802d0042006415587391f4a08b48988205051e002a00cc0211b8200b46cc80a5000200640168021005e08140e48dd2805f057470181d7005e0cec7008333118633a411f91311bf6374c6fe821900720e7c79383071ac900be7db8e068043075c1dd802d00420c840d0823f03c641e40128029045e412c12b818b0756100421f402d805a019c01785d9007a3ef47df81fd03a9))) (q (q (ReplayFast.packedGroup 6 0x41098d00801b00040028221056204ac42d82df010e1a547ec40078002001410d8397089a02b424982210562084c1ab822301c609340b78003040a01ac00b9101001644d4115809504e500160008013002217c40038005091e04241de800d059244d41aa40138002001c002848f02120ef400682c90776004420d832f11f6435424b400d800e0014247839a800b00140d08013060a17f4006801108a2060c2f88025092e01ac85e845707e60f1483e4013800200141dd800d0642068400881830026186c15482830272051c1bd801f002a009c124802910c616b425980d301760064168802b00360e542f885050a9e125a00dc07d05ae008400d402b803e2004035914b05ad00a600283bb064215b2013c2a3225d00560068011004e00040148005000e068400982a906f600340a3828300220744190818303be3f2c00a804680530004009860d054603ec01440138002001c00283bb06420424009818d0b4e3dbc8b887cf058a11fa009c001054618240098029048206dc0d7801986820062014c4b3000e0014151850d0612106a009c013001a0044013c1d10ad50096006800501c20682009c00d000a068407081df000a0684193800d0022060c009802b002b17c400f8497217a114c16e84570331004e000800d002618240038005034200440c185f100d6009402680150835009624b801f06b607441f7907d05a2285c0fd80251b9e02ba00ac34105d21562009c001048209140038005001a0684008818300c21f7c0098ef50836000406a8609068201341f78015003f17e40cc40159baa01aa009c0d50be244d424b90bd08a600bc16e400d8002001c08480050342004c3018289045a00340a28061031a44047908245041215aa006c001000e00140d08013045a007c144830d02120adc19083bb0022005430c8305027600848808245116203e41af849d0d2a1f1c0069154802b000400380050342004c116801f05120c3408482b70c060c841dd82a3031a0c4c2b68111022a0124010835f004e06dc0158401009a15ac8aa8045001b00a402c8131001a0052014cdeb109d009e000822d0a16091413a8209201e059200fc141006e0524189401588ae335a009c001000e001419081a102120eac00985e5114604aa009c06b000a00442f88183002a007c2fc80270052004c1c340298be2404a013c5f92026057a00fc5f1004e007c0af81631531009e00589a90bfe059a00fc0db0476079a00ac2a10bf204641c980db12f200544ba40058022001c15181f50902122400f8701004e035c34180e502de00dc0148f7100d600d401d8001054607d438081070b5a0d9c8cb83c1048a07d4002802c806b00d40068ad2805b07d42128680800b00b41b980048077055c20282ab055e15aa014c001000e0a8c0fa84810912007c3808011004e035c072868302ae08b40db82b301260dac0298111022a100402685fd22aa01ac1f9802d20f9009e0008007054607d40088109004e010c0e8806b03f600e42714027800e0a8c0fa801f0e021224240801102ae03940b780370722009c7b381390ab20c52013c1f5045a0acc1b58559029d007e00082a3000e07d40088109003200a400f8043004e01ac01cc1ff01b60692014c001054607d400381090032010c008813f01de0cb40138261007e0bbc1dc84890fe60b0c73f8210804f361c6c6831d1b05007e0cf82ef025601fc1b18fa880270d3c1374011800e007c19084ad004e0044195847e8023007c256802700220e6c1908013218a135441086190c3607147af8fd301c244d4057835d1456368409b800d00d6373c08c4027800e106c00fc001002612b400381090546060c22781f5091e009c00f828300ae12bc8b782c7232d007e00081090546113c0fa8027003e01ac03281a501b603f433486e32205009e2568d950aaa2084028813f057a027200fd13500d616e43b086e900ca0fc4795801f01da154c08c4013895a001c15181a1077a0dac0fa84810912032c23f4007800e0a8c15a82a70c2618443078f3103420eec013802910b6014403f8013040205540b783d480530a8c15a82a706420eec1cd856d1cc1009e00082a3056a0a9c19081a1000e181c30783970026009c1a682ed039a33040778224804f0a8c15a82a7072e001c0d0801305de0cf4190860707f2000415182b5054e0e5c00381a100260bbc19e8607009a44fa009c05100f5001e009800105460ad415381a104da0c841dd86110c0e183c0c1863d005203bc1dc83450686009c1e3839b015a0ddc0d785f105d2076c003879501920ffa014c02905460ad4153832103420eec0c18347015a076c00382a3056a183c86285f1054e0d1c1e380390b621f7c24b913506b500e600081d105460ad4303804d0ad500a6194913f04063982013c2eb039e0d32009c1d7056a0a9c19083971c6238ec18e831f1c42330470a40038006004c00ec7f31b11004e00e8221000607440eb85b10026009c12e84f503f60b92013c001000608840e8802680270004001822103a2004c013c2451fcd004e009821b072e0f5c00181d704ba07841c08748803b000468080030442074401d8fe6802708846808003002600e40cb81d1003a0d240638185071d007610d822105de006427d8fe6802708840e8821b03ae0dac132801d05de0acc00c400380020ac401380030025) (ReplayFast.packedGroup 5 0x144c035800d0172377c009400d800e144c035800b0026086c046828a801309dc0058233000e001410d800d07c20022006c00b0466086c002800100d6004c06d8d010096038c100812b03f63772005c06b0016006c009827701b60042005c007000a00740058051002e34041b0800d07c638c2005c007000a007c00d84db03ce1584071806b00260a1406e800a803f007c009806b01ba005c071804a803f001c002816d01c6362200ec19900d6158401c8007000a136c00e81c51b1238f47f383dd1fe1007600380051b12089c6ee40018002001a00dc1930025006629e8006802f08540034013802e08e411b801304be17e40358007043603fa00bc0070442005a009c007000a136c11b85610025005e11b825f0ac2001c0028013806238f2005c0311ced001e00c80070026002c14086030aaa098c102826b002e09bc032855f0bf201ac1f888d30cea23bc10382d1078e09cc2f28278802f0b8c0f98065002e0c0a005c26300d6081400581d7003607d4032842507e234241b0837106fd006e00d827900a20dc46e3401b84de17e4089855f04d5006600381a4802f464c13c4013800e081413182770bf2126c2938d9c800f004c00380db00d5004e035801302be019400b82368027075c0fa84251a12075c0fa82a7000e01ac06c816d03fe04ac1b082ef0031001e003801303ae08dc03581f502be019400bc9650b0d001e009801b00d608dc212801d000e038c0d34007854e005c0038018803b057c1e8800f03da3d141f18397076e0c14054401b802607fa00cc06b1a1238640958286802f10940d38d09002b0d84071401380d600462c68392801b0f4407a8292800f36b46c6400185620002002c2130001000e0008007000a084c10d8221000600261778e14800f001410d822107c2000e0008005042634040008003000a084c071801d00020014109821b0006004422682b1000e0674004817106a6003411080750cca3d72008c0030341003600080050562084c0d080e301020072001c001000a086c110800d1ff20ac40958213054602dc0d28fb90005003600080050426086c003833f056204ac22887010722050400080050426001c19f800d0486000c0d2400d8002001c002821b0562084c6968f1b092a0c82003c0050442086c00382ef07c200041098e14800f0004002821b0022124c15882a3072e11341eb8007001a00540a18135016e0de400983fe802b0004002821b072e0f5c003800d0322124c10980150026069416e80f700050056000800504360e5c1eb8007001a0884109838500461d240f081588027000410d82b10426066408f806b071e02e422d8eba8023)) (q (ReplayFast.packedGroup 3 0xc0038221001608d400180070442002c03581e90026036c0008003000e001468080150095000600180070442002c14d8003000e0884009800b07a201ac11a80db001e07b41cb900b07c600cc0f480010741000e00080070a260024006806b0016000c05c821b00220b641e64011800e002403580030172086c005801307b60a5a001c001002600240e480070a260034035800b1e82131438d86a10006086c02082d91ac60a5a001c0130012003400385130392131438d86a10032000c00881c9047a035482783708023000400480070a26004c0e484c50e361a847a0800d00d608f406e80b105b209fa006c009000e) (ReplayFast.packedGroup 0 0x3002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26120 : (runProg 6 (evenMask 217) (s26120,get4 s26120 0) p26120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h24 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s26120 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4251 u22 22) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1072 u117 117),(R Z5015 u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5713 u106 106) u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z294,Z4547,Z294,Z294⟩,⟨(R u126 Z1535 126),(R Z5301 u22 22),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2487,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2487,Z2487⟩,⟨Z3471,Z7292,Z3471,Z3471⟩⟩,⟨⟨Z609,(R Z4745 u76 76),Z609,Z609⟩,⟨Z1779,(R Z5398 u90 90),Z1779,Z1779⟩,⟨Z2657,(R (R (R Z6016 u4 4) u44 44) u68 68),Z2657,Z2657⟩,Z3756⟩,⟨⟨(R u71 Z751 71),(R (R Z4858 u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1956,(R (R Z5610 u32 32) u106 106),Z1956,Z1956⟩,⟨(R u57 Z2936 57),(R (R Z6740 u4 4) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4294 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5742 u127 127),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3230,(R (R (R Z6865 u4 4) u44 44) u68 68),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z330 71),(R Z4591 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1603 u127 127),(R (R (R Z5343 u32 32) u90 90) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3570,(R Z7742 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z650,(R (R Z4787 u76 76) u90 90),Z650,Z650⟩,⟨(R Z1839 u44 44),(R (R Z5512 u32 32) u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u20 Z2676 20),Z6244,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3787⟩,⟨⟨(R Z807 u76 76),(R (R Z4882 u76 76) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1986 7),(R (R Z5628 u32 32) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R (R Z6759 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4416,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1369 91),(R (R Z5240 u22 22) u32 32),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2345,(R Z5768 u106 106),Z2345,Z2345⟩,⟨Z3323,(R (R Z6882 u4 4) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z415 65),Z4654,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),(R (R Z5362 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2584,(R (R Z5874 u4 4) u68 68),Z2584,Z2584⟩,⟨Z3651,Z7817,Z3651,Z3651⟩⟩,⟨⟨Z689,(R Z4818 u76 76),Z689,Z689⟩,⟨(R Z1867 u68 68),(R Z5544 u106 106),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6584,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3835⟩,⟨⟨(R u65 Z856 65),(R Z4935 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),Z5658,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R (R (R Z6783 u4 4) u28 28) u68 68),Z3018,Z3018⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4462 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5272 u22 22) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2426,(R Z5791 u107 107),Z2426,Z2426⟩,⟨Z3424,Z7075,Z3424,Z3424⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4704,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1739,(R (R Z5380 u90 90) u106 106),Z1739,Z1739⟩,⟨Z2623,(R (R Z5980 u4 4) u68 68),Z2623,Z2623⟩,Z3707⟩,⟨⟨(R u7 Z714 7),(R (R Z4836 u32 32) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1922 u117 117),(R Z5587 u32 32),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2830 56),(R (R Z6717 u4 4) u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3876⟩,⟨⟨(R u91 Z961 91),Z4977,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2074,Z5680,Z2074,Z2074⟩,⟨Z3105,(R (R Z6805 u4 4) u68 68),Z3105,Z3105⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4264 u32 32) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,(R (R Z5020 u106 106) u127 127),Z1109,Z1109⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5718 u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3197 126),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R Z4555 u106 106) u107 107),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u126 Z1546 126),(R (R Z5308 u22 22) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2493,(R Z5819 u117 117),Z2493,Z2493⟩,⟨Z3505,(R Z7354 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z625,(R (R Z4750 u76 76) u127 127),Z625,Z625⟩,⟨Z1794,(R Z5403 u90 90),Z1794,Z1794⟩,⟨Z2661,(R (R Z6024 u4 4) u68 68),Z2661,Z2661⟩,Z3760⟩,⟨⟨Z771,(R (R (R Z4864 u76 76) u106 106) u117 117),Z771,Z771⟩,⟨Z1966,(R (R Z5615 u32 32) u106 106),Z1966,Z1966⟩,⟨(R u57 Z2941 57),(R (R (R Z6744 u4 4) u44 44) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4308 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,(R (R Z5203 u22 22) u90 90),Z1235,Z1235⟩,⟨Z2310,(R (R Z5754 u106 106) u107 107),Z2310,Z2310⟩,⟨(R Z3234 u64 64),(R (R Z6869 u4 4) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4600 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1644,(R (R Z5347 u32 32) u90 90),Z1644,Z1644⟩,⟨(R u57 Z2521 57),(R Z5846 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3594,(R Z7754 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z654,(R (R Z4791 u76 76) u90 90),Z654,Z654⟩,⟨Z1845,(R (R Z5517 u32 32) u117 117),Z1845,Z1845⟩,⟨(R u20 Z2681 20),Z6273,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R (R Z4888 u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),(R Z5633 u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R (R Z6764 u4 4) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4429 u32 32) u106 106),Z88,Z88⟩,⟨(R u91 Z1375 91),(R (R Z5245 u22 22) u32 32),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2382 126),(R (R Z5773 u106 106) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,Z6925,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),Z4667,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1701 65),(R Z5366 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,(R (R Z5958 u4 4) u68 68),Z2596,Z2596⟩,⟨Z3658,(R Z7828 u44 44),Z3658,Z3658⟩⟩,⟨⟨Z693,(R (R Z4822 u76 76) u117 117),Z693,Z693⟩,⟨Z1871,(R Z5551 u107 107),Z1871,Z1871⟩,⟨(R Z2740 u54 54),Z6653,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3858⟩,⟨⟨(R u20 Z879 20),(R Z4941 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u56 Z2036 56),(R Z5666 u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3029 57),(R (R (R Z6789 u4 4) u44 44) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4079⟩⟩,⟨⟨⟨Z247,(R Z4474 u106 106),Z247,Z247⟩,⟨(R Z1470 u30 30),(R (R Z5280 u22 22) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2449 u107 107),(R Z5797 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3433,Z7090,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4715 u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1751,(R (R Z5384 u90 90) u107 107),Z1751,Z1751⟩,⟨Z2634,(R (R (R Z5992 u4 4) u28 28) u68 68),Z2634,Z2634⟩,Z3713⟩,⟨⟨(R u7 Z722 7),(R Z4843 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1928,(R (R Z5594 u32 32) u117 117),Z1928,Z1928⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6724 u4 4) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3880⟩,⟨⟨(R u24 (R u20 Z983 20) 24),(R Z4985 u32 32),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R Z2080 u120 120),Z5691,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3115,(R (R (R Z6814 u4 4) u44 44) u68 68),Z3115,Z3115⟩,(R (R Z4218 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4275 u90 90) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1123 u88 88),Z5040,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2209,Z5725,Z2209,Z2209⟩,⟨(R u126 Z3202 126),(R (R Z6857 u4 4) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4571 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1579 u23 23) u27 27),(R (R Z5330 u90 90) u106 106),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨Z2499,(R Z5827 u127 127),Z2499,Z2499⟩,⟨Z3519,Z7577,Z3519,Z3519⟩⟩,⟨⟨Z631,(R (R Z4772 u22 22) u76 76),Z631,Z631⟩,⟨(R Z1815 u107 107),(R (R Z5408 u90 90) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2665,Z6114,Z2665,Z2665⟩,Z3775⟩,⟨⟨Z788,(R (R Z4869 u76 76) u107 107),Z788,Z788⟩,⟨Z1972,(R (R Z5619 u32 32) u107 107),Z1972,Z1972⟩,⟨(R u57 Z2945 57),(R (R Z6748 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3998 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4382 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5222 u22 22) u32 32),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2319 u46 46),(R (R Z5759 u106 106) u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3306 126),(R (R (R Z6874 u4 4) u44 44) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,(R (R Z4618 u107 107) u127 127),Z387,Z387⟩,⟨(R Z1656 u88 88),(R Z5352 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u121 Z2542 121),Z5855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7767 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1850,(R Z5522 u106 106),Z1850,Z1850⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6384,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3823⟩,⟨⟨(R u65 Z840 65),(R Z4896 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),(R (R Z5643 u32 32) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R (R Z6771 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4435 u32 32) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z1384 91),(R Z5250 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2394 126),(R (R Z5779 u106 106) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z6964,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R Z4680 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,(R Z5371 u90 90),Z1712,Z1712⟩,⟨Z2607,(R (R Z5962 u4 4) u68 68),Z2607,Z2607⟩,⟨Z3666,(R Z7844 u44 44),Z3666,Z3666⟩⟩,⟨⟨Z701,(R (R Z4827 u32 32) u76 76),Z701,Z701⟩,⟨Z1894,Z5560,Z1894,Z1894⟩,⟨Z2745,Z6685,Z2745,Z2745⟩,Z3862⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4946 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u56 Z2047 56),(R (R Z5671 u106 106) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6794 u4 4) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),Z4486,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1487,(R Z5286 u22 22),Z1487,Z1487⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5802 u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3446,(R Z7134 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z514 u27 27),(R Z4731 u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1760 u106 106),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2643,(R (R Z6002 u4 4) u68 68),Z2643,Z2643⟩,Z3722⟩,⟨⟨(R u71 Z736 71),(R (R Z4848 u76 76) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5601 u32 32),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6729 u4 4) u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3884⟩,⟨⟨(R (R Z1044 u22 22) u23 23),(R Z4992 u106 106),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u57 Z2086 57),(R Z5698 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3119,(R (R Z6821 u4 4) u68 68),Z3119,Z3119⟩,(R Z4234 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4283 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,(R Z5056 u127 127),Z1127,Z1127⟩,⟨(R (R Z2289 u106 106) u107 107),Z5736,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3207 126),(R (R Z6861 u4 4) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4584 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1584 91),(R (R Z5339 u90 90) u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2503,(R Z5833 u117 117),Z2503,Z2503⟩,⟨Z3564,Z7622,Z3564,Z3564⟩⟩,⟨⟨Z644,(R (R Z4782 u22 22) u76 76),Z644,Z644⟩,⟨Z1819,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1819,Z1819⟩,⟨(R u56 Z2671 56),Z6176,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3782⟩,⟨⟨Z800,(R (R (R Z4875 u76 76) u107 107) u127 127),Z800,Z800⟩,⟨Z1976,(R (R (R Z5624 u32 32) u107 107) u127 127),Z1976,Z1976⟩,⟨(R u121 Z2949 121),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4394,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5235 u22 22) u32 32),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,(R Z5763 u106 106),Z2336,Z2336⟩,⟨Z3319,(R (R (R Z6878 u4 4) u44 44) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z401 1),Z4644,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u1 Z1666 1),(R Z5357 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z5862 u127 127),Z2560,Z2560⟩,⟨Z3635,(R Z7808 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z681,(R Z4814 u76 76),Z681,Z681⟩,⟨Z1858,(R Z5531 u127 127),Z1858,Z1858⟩,⟨Z2706,Z6448,Z2706,Z2706⟩,Z3829⟩,⟨⟨(R u65 Z849 65),(R (R Z4903 u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),(R (R (R Z5649 u32 32) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6777 u4 4) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4448 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1391 91),(R Z5261 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2407,(R (R (R Z5785 u106 106) u117 117) u127 127),Z2407,Z2407⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z453,(R Z4690 u127 127),Z453,Z453⟩,⟨Z1726,(R (R Z5375 u90 90) u106 106),Z1726,Z1726⟩,⟨Z2612,(R (R Z5972 u4 4) u68 68),Z2612,Z2612⟩,⟨Z3672,(R Z7850 u44 44),Z3672,Z3672⟩⟩,⟨⟨Z705,(R (R Z4831 u32 32) u76 76),Z705,Z705⟩,⟨Z1902,Z5579,Z1902,Z1902⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6713 u4 4) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3868⟩,⟨⟨Z917,(R (R Z4951 u90 90) u127 127),Z917,Z917⟩,⟨Z2061,(R Z5675 u107 107),Z2061,Z2061⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6799 u4 4) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4114⟩⟩,⟨⟨⟨Z290,Z4506,Z290,Z290⟩,⟨Z1497,(R Z5292 u22 22),Z1497,Z1497⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5807 u107 107) u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3454,(R Z7249 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z547,(R (R Z4738 u32 32) u76 76),Z547,Z547⟩,⟨(R Z1764 u106 106),(R (R Z5393 u90 90) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2648,(R (R Z6010 u4 4) u68 68),Z2648,Z2648⟩,Z3738⟩,⟨⟨(R u71 Z745 71),(R Z4852 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1952,(R Z5606 u32 32),Z1952,Z1952⟩,⟨(R u56 (R u24 Z2897 24) 56),(R (R Z6734 u4 4) u68 68),(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩,Z3931⟩,⟨⟨Z1051,Z5007,Z1051,Z1051⟩,⟨(R u57 Z2100 57),(R Z5707 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4245 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4258 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1073 u117 117),(R Z5016 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5715 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z295,Z4548,Z295,Z295⟩,⟨(R u126 Z1536 126),(R (R Z5302 u22 22) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2489,(R (R Z5816 u107 107) u127 127),Z2489,Z2489⟩,⟨Z3472,Z7300,Z3472,Z3472⟩⟩,⟨⟨Z615,(R Z4746 u76 76),Z615,Z615⟩,⟨Z1787,(R (R Z5399 u90 90) u117 117),Z1787,Z1787⟩,⟨Z2658,(R (R Z6017 u4 4) u68 68),Z2658,Z2658⟩,Z3757⟩,⟨⟨Z758,(R (R Z4860 u76 76) u106 106),Z758,Z758⟩,⟨Z1957,(R (R Z5611 u32 32) u106 106),Z1957,Z1957⟩,⟨(R u57 Z2938 57),(R (R Z6741 u4 4) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4299 u90 90) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R (R Z5200 u22 22) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5748 u117 117),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3231,(R (R Z6866 u4 4) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z331 71),(R Z4594 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1635,(R (R Z5344 u32 32) u90 90),Z1635,Z1635⟩,⟨(R u57 Z2509 57),(R Z5842 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7743 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z651,(R (R Z4788 u76 76) u90 90),Z651,Z651⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5513 u32 32),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u56 Z2677 56),Z6248,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3789⟩,⟨⟨Z808,(R Z4883 u76 76),Z808,Z808⟩,⟨(R u7 Z1987 7),(R Z5630 u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R (R (R Z6760 u4 4) u44 44) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4418 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1370 91),(R (R Z5241 u22 22) u32 32),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2346,(R Z5769 u106 106),Z2346,Z2346⟩,⟨Z3326,(R (R Z6883 u4 4) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),(R Z4658 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),(R (R Z5363 u90 90) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2585 u54 54),(R (R Z5954 u4 4) u68 68),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3653,Z7822,Z3653,Z3653⟩⟩,⟨⟨Z690,(R Z4819 u76 76),Z690,Z690⟩,⟨(R Z1868 u68 68),(R (R Z5547 u106 106) u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2731,Z6592,Z2731,Z2731⟩,Z3837⟩,⟨⟨Z859,(R Z4938 u90 90),Z859,Z859⟩,⟨(R u71 Z2023 71),Z5661,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R (R Z6785 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4066⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4464 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1447,(R (R Z5275 u22 22) u106 106),Z1447,Z1447⟩,⟨Z2429,(R Z5794 u107 107),Z2429,Z2429⟩,⟨Z3425,Z7076,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4707 u127 127),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1741,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1741,Z1741⟩,⟨Z2629,(R (R Z5982 u4 4) u68 68),Z2629,Z2629⟩,Z3708⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4837 u32 32) u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1923 u117 117),(R (R Z5588 u32 32) u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2833 56),(R (R Z6718 u4 4) u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3877⟩,⟨⟨(R Z966 u84 84),(R (R Z4981 u32 32) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2077 u120 120),(R Z5683 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3106,(R (R (R Z6808 u4 4) u28 28) u68 68),Z3106,Z3106⟩,(R (R Z4190 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4266 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,(R Z5024 u107 107),Z1112,Z1112⟩,⟨Z2200,(R Z5720 u107 107),Z2200,Z2200⟩,⟨(R u126 Z3198 126),(R (R Z6849 u4 4) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4559 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1553,(R (R (R Z5309 u22 22) u117 117) u127 127),Z1553,Z1553⟩,⟨Z2495,(R Z5822 u127 127),Z2495,Z2495⟩,⟨Z3506,(R Z7445 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z626,(R (R (R Z4768 u22 22) u76 76) u90 90),Z626,Z626⟩,⟨Z1797,(R (R Z5404 u90 90) u117 117),Z1797,Z1797⟩,⟨Z2662,(R (R Z6026 u4 4) u68 68),Z2662,Z2662⟩,Z3762⟩,⟨⟨(R (R Z779 u8 8) u32 32),(R (R Z4866 u76 76) u106 106),(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨Z1968,(R (R (R Z5616 u32 32) u106 106) u127 127),Z1968,Z1968⟩,⟨(R u57 Z2942 57),(R (R Z6745 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3993 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4310 u90 90) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5204 u22 22) u90 90) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R (R Z5755 u106 106) u107 107),Z2313,Z2313⟩,⟨(R Z3235 u64 64),(R (R (R Z6870 u4 4) u44 44) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4607 u107 107) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1651,(R (R (R Z5348 u32 32) u90 90) u117 117),Z1651,Z1651⟩,⟨(R u57 Z2522 57),(R Z5848 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,(R Z7760 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z657,(R (R Z4792 u76 76) u90 90),Z657,Z657⟩,⟨Z1846,(R Z5519 u32 32),Z1846,Z1846⟩,⟨(R u20 Z2682 20),Z6292,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3806⟩,⟨⟨(R u1 Z823 1),(R Z4892 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R (R Z5637 u32 32) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),(R (R Z6765 u4 4) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4432 u32 32) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z1376 91),(R (R (R Z5246 u22 22) u32 32) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2384 126),(R (R Z5775 u106 106) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3341,Z6939,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),Z4668,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),(R Z5367 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,(R (R Z5959 u4 4) u68 68),Z2598,Z2598⟩,⟨Z3661,(R Z7829 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z695,(R Z4824 u76 76),Z695,Z695⟩,⟨Z1874,(R Z5552 u107 107),Z1874,Z1874⟩,⟨(R Z2741 u54 54),Z6664,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3859⟩,⟨⟨Z897,(R (R Z4942 u90 90) u106 106),Z897,Z897⟩,⟨Z2041,(R Z5667 u106 106),Z2041,Z2041⟩,⟨(R u57 Z3030 57),(R (R Z6790 u4 4) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨Z265,(R Z4477 u107 107),Z265,Z265⟩,⟨(R Z1472 u30 30),(R (R (R Z5281 u22 22) u107 107) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5798 u107 107) u117 117),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3437,Z7093,Z3437,Z3437⟩⟩,⟨⟨Z493,(R Z4716 u117 117),Z493,Z493⟩,⟨Z1754,(R (R Z5385 u90 90) u107 107),Z1754,Z1754⟩,⟨Z2635,(R (R Z5996 u4 4) u68 68),Z2635,Z2635⟩,Z3715⟩,⟨⟨(R u7 Z723 7),(R Z4844 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,(R (R Z5597 u32 32) u127 127),Z1931,Z1931⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6725 u4 4) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3881⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z4986 u32 32),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R Z2081 u120 120),(R Z5692 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3116,(R (R Z6815 u4 4) u68 68),Z3116,Z3116⟩,(R (R Z4219 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4276 u90 90) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1124 u88 88),Z5049,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2210 u44 44),Z5726,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3203 126),(R (R Z6858 u4 4) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4575 u106 106) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1580 91),(R Z5332 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2500,(R Z5828 u117 117),Z2500,Z2500⟩,⟨Z3521,Z7612,Z3521,Z3521⟩⟩,⟨⟨Z632,(R (R (R Z4774 u22 22) u76 76) u106 106),Z632,Z632⟩,⟨(R Z1816 u107 107),(R Z5410 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2666,(R Z6131 u28 28),Z2666,Z2666⟩,Z3776⟩,⟨⟨Z794,(R (R Z4870 u76 76) u107 107),Z794,Z794⟩,⟨Z1973,(R (R Z5620 u32 32) u107 107),Z1973,Z1973⟩,⟨(R u57 Z2946 57),(R (R Z6749 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4000 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4383 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1279 121),(R Z5223 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2320 u46 46),(R (R (R Z5760 u106 106) u107 107) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6875 u4 4) u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4623,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1658 u88 88),(R (R Z5353 u90 90) u106 106),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u121 Z2547 121),(R Z5856 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R Z7768 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4797 u76 76) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1852,(R Z5523 u107 107),Z1852,Z1852⟩,⟨Z2694,Z6400,Z2694,Z2694⟩,Z3826⟩,⟨⟨(R u65 Z843 65),(R (R Z4897 u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),(R Z5645 u32 32),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2964 121),(R (R Z6772 u4 4) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4436 u32 32) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z1388 91),(R Z5253 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R Z5781 u106 106),Z2401,Z2401⟩,⟨Z3382,(R Z6993 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z436,Z4686,Z436,Z436⟩,⟨Z1720,(R (R Z5372 u90 90) u127 127),Z1720,Z1720⟩,⟨Z2608,(R (R Z5963 u4 4) u68 68),Z2608,Z2608⟩,⟨Z3668,(R Z7845 u44 44),Z3668,Z3668⟩⟩,⟨⟨Z702,(R (R (R Z4828 u32 32) u76 76) u106 106),Z702,Z702⟩,⟨Z1895,Z5561,Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z6705,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3863⟩,⟨⟨(R Z913 u84 84),(R Z4947 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2052 u8 8),(R Z5672 u107 107),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,Z4091⟩⟩,⟨⟨⟨Z287,Z4496,Z287,Z287⟩,⟨Z1490,(R (R Z5288 u22 22) u117 117),Z1490,Z1490⟩,⟨Z2454,(R (R Z5803 u107 107) u117 117),Z2454,Z2454⟩,⟨Z3447,(R Z7135 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z515,(R Z4732 u127 127),Z515,Z515⟩,⟨Z1761,(R Z5390 u90 90),Z1761,Z1761⟩,⟨Z2645,(R (R Z6004 u4 4) u68 68),Z2645,Z2645⟩,Z3733⟩,⟨⟨(R u71 Z739 71),(R (R Z4849 u76 76) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5602 u32 32),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 Z2884 56),(R (R Z6731 u4 4) u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3885⟩,⟨⟨(R (R Z1046 u22 22) u23 23),(R Z4993 u107 107),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u57 Z2089 57),(R Z5701 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3120,(R (R Z6822 u4 4) u68 68),Z3120,Z3120⟩,(R Z4236 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4286 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1128 u88 88),(R (R (R Z5195 u22 22) u32 32) u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5737 u127 127),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3208 126),(R (R Z6862 u4 4) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4586 u106 106) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1585 91),(R (R Z5340 u32 32) u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2504,(R (R Z5834 u117 117) u127 127),Z2504,Z2504⟩,⟨Z3566,(R Z7627 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z646,(R (R (R Z4783 u22 22) u76 76) u127 127),Z646,Z646⟩,⟨Z1821,(R (R Z5417 u90 90) u127 127),Z1821,Z1821⟩,⟨(R u56 Z2672 56),Z6184,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3783⟩,⟨⟨Z804,(R Z4876 u76 76),Z804,Z804⟩,⟨Z1977,(R Z5625 u32 32),Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R (R Z6756 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4407 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5237 u22 22) u32 32) u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,(R (R Z5764 u106 106) u117 117),Z2339,Z2339⟩,⟨Z3320,(R (R (R Z6879 u4 4) u44 44) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z402 1),(R Z4646 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1672 1),(R Z5358 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,(R Z5864 u117 117),Z2576,Z2576⟩,⟨Z3644,(R Z7812 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z682,(R Z4815 u76 76),Z682,Z682⟩,⟨Z1861,Z5540,Z1861,Z1861⟩,⟨(R (R Z2714 u84 84) u120 120),Z6472,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3830⟩,⟨⟨(R u65 Z851 65),(R (R Z4921 u22 22) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),(R (R Z5652 u32 32) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6778 u4 4) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4056 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4450 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1392 91),(R Z5266 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2413,(R (R Z5788 u106 106) u127 127),Z2413,Z2413⟩,⟨Z3388,Z7053,Z3388,Z3388⟩⟩,⟨⟨Z456,(R Z4691 u127 127),Z456,Z456⟩,⟨Z1729,(R (R Z5376 u90 90) u106 106),Z1729,Z1729⟩,⟨Z2613,(R (R Z5974 u4 4) u68 68),Z2613,Z2613⟩,⟨Z3674,(R Z7851 u44 44),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4832 u32 32) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1919,(R Z5582 u117 117),Z1919,Z1919⟩,⟨Z2825,(R (R Z6714 u4 4) u68 68),Z2825,Z2825⟩,Z3873⟩,⟨⟨(R u20 Z921 20),Z4967,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2067,(R (R Z5676 u107 107) u117 117),Z2067,Z2067⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6801 u4 4) u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4115⟩⟩,⟨⟨⟨Z291,(R Z4518 u107 107),Z291,Z291⟩,⟨Z1498,(R (R Z5294 u22 22) u117 117),Z1498,Z1498⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5809 u107 107),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3456,(R Z7254 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4739 u76 76),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1765,(R Z5395 u90 90),Z1765,Z1765⟩,⟨Z2649,(R (R Z6012 u4 4) u68 68),Z2649,Z2649⟩,Z3739⟩,⟨⟨(R u71 Z746 71),(R Z4853 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1953,(R (R Z5607 u32 32) u127 127),Z1953,Z1953⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z6735 u4 4) u68 68),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,(R Z3939 u107 107)⟩,⟨⟨Z1054,Z5010,Z1054,Z1054⟩,⟨(R u57 Z2102 57),(R Z5710 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4246 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4259 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1075 u117 117),(R (R Z5017 u106 106) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5716 u106 106) u127 127),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R (R Z6845 u4 4) u28 28) u68 68),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z296,(R Z4551 u127 127),Z296,Z296⟩,⟨(R u126 Z1541 126),(R (R Z5303 u22 22) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2490,Z5817,Z2490,Z2490⟩,⟨Z3500,Z7301,Z3500,Z3500⟩⟩,⟨⟨Z620,(R (R Z4747 u76 76) u117 117),Z620,Z620⟩,⟨Z1788,(R Z5401 u90 90),Z1788,Z1788⟩,⟨Z2659,(R (R Z6020 u4 4) u68 68),Z2659,Z2659⟩,Z3758⟩,⟨⟨Z762,(R (R Z4862 u76 76) u106 106),Z762,Z762⟩,⟨Z1962,(R (R Z5612 u32 32) u106 106),Z1962,Z1962⟩,⟨(R u57 Z2939 57),(R (R Z6742 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3983 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4306 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R (R Z5201 u22 22) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R (R Z5749 u117 117) u127 127),Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R (R Z6867 u4 4) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4595 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1638,(R (R Z5345 u32 32) u90 90),Z1638,Z1638⟩,⟨(R u57 Z2512 57),(R Z5843 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7745 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z652,(R (R (R Z4789 u76 76) u90 90) u106 106),Z652,Z652⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5514 u32 32),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u56 Z2678 56),Z6268,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3801⟩,⟨⟨(R Z809 u76 76),(R Z4884 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1990 7),(R (R Z5631 u32 32) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R (R Z6761 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4419 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1372 91),(R (R Z5242 u22 22) u32 32),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2347,(R (R Z5770 u106 106) u117 117),Z2347,Z2347⟩,⟨Z3328,Z6894,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z421 65),(R Z4659 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1698 65),(R (R Z5364 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u54 54),(R (R Z5956 u4 4) u68 68),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3654,(R Z7823 u44 44),Z3654,Z3654⟩⟩,⟨⟨Z691,(R Z4820 u76 76),Z691,Z691⟩,⟨(R Z1869 u68 68),(R Z5549 u106 106),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2735,Z6633,Z2735,Z2735⟩,Z3840⟩,⟨⟨Z864,(R (R Z4939 u32 32) u90 90),Z864,Z864⟩,⟨Z2024,(R (R Z5663 u106 106) u107 107),Z2024,Z2024⟩,⟨(R u57 Z3020 57),(R (R Z6786 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4466 u32 32) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1458,(R (R (R Z5276 u22 22) u106 106) u127 127),Z1458,Z1458⟩,⟨Z2431,(R (R Z5795 u107 107) u127 127),Z2431,Z2431⟩,⟨Z3427,(R Z7078 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4713 u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1744,(R (R Z5382 u90 90) u107 107),Z1744,Z1744⟩,⟨Z2632,(R (R Z5984 u4 4) u68 68),Z2632,Z2632⟩,Z3710⟩,⟨⟨(R u7 Z719 7),(R Z4838 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,(R (R Z5589 u32 32) u107 107),Z1924,Z1924⟩,⟨Z2836,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2836,Z2836⟩,Z3878⟩,⟨⟨(R u24 (R u20 Z971 20) 24),(R (R Z4982 u32 32) u107 107),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z2078,(R Z5686 u127 127),Z2078,Z2078⟩,⟨Z3107,(R (R Z6811 u4 4) u68 68),Z3107,Z3107⟩,(R (R Z4191 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4271 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,Z5034,Z1119,Z1119⟩,⟨Z2204,(R Z5723 u107 107),Z2204,Z2204⟩,⟨(R u126 Z3199 126),(R (R (R Z6852 u4 4) u44 44) u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4562 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R Z5312 u22 22) u127 127),(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R (R Z1574 u23 23) u27 27) u32 32)⟩,⟨Z2497,(R Z5824 u117 117),Z2497,Z2497⟩,⟨Z3509,(R Z7452 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z628,(R (R Z4770 u22 22) u76 76),Z628,Z628⟩,⟨(R Z1813 u107 107),(R Z5406 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2663,(R (R Z6028 u4 4) u68 68),Z2663,Z2663⟩,Z3763⟩,⟨⟨(R Z780 u8 8),(R (R (R Z4867 u76 76) u106 106) u127 127),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1969,(R (R Z5617 u32 32) u107 107),Z1969,Z1969⟩,⟨(R u57 Z2943 57),(R (R Z6746 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4311 u90 90) u127 127),Z35,Z35⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5206 u22 22) u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2316 u46 46),(R (R Z5756 u106 106) u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3302 126),(R (R Z6871 u4 4) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4614 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1654 u88 88),(R (R Z5350 u32 32) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2535 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R Z7762 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z663,(R (R Z4793 u76 76) u90 90),Z663,Z663⟩,⟨Z1847,(R (R Z5520 u32 32) u127 127),Z1847,Z1847⟩,⟨(R u56 Z2683 56),Z6316,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3808⟩,⟨⟨(R u1 Z825 1),(R (R Z4893 u76 76) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1996 7),(R Z5638 u32 32),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R (R Z6767 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4433 u32 32) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1377 91),(R (R Z5248 u22 22) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2388 126),(R Z5777 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z6940,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R Z4670 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1704 65),(R Z5368 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2599,(R (R Z5960 u4 4) u68 68),Z2599,Z2599⟩,⟨Z3663,Z7832,Z3663,Z3663⟩⟩,⟨⟨Z699,(R (R Z4825 u76 76) u127 127),Z699,Z699⟩,⟨Z1879,(R Z5554 u107 107),Z1879,Z1879⟩,⟨(R Z2743 u54 54),Z6672,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3860⟩,⟨⟨Z909,(R (R Z4943 u90 90) u107 107),Z909,Z909⟩,⟨(R u56 Z2042 56),(R (R Z5668 u106 106) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3032 57),(R (R Z6791 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R Z4478 u107 107),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1476,(R (R Z5283 u22 22) u107 107),Z1476,Z1476⟩,⟨(R Z2451 u127 127),(R Z5800 u107 107),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3439,(R Z7129 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z497,(R (R Z4719 u117 117) u127 127),Z497,Z497⟩,⟨Z1757,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1757,Z1757⟩,⟨Z2640,(R (R Z5998 u4 4) u68 68),Z2640,Z2640⟩,Z3716⟩,⟨⟨(R u7 Z725 7),(R (R Z4845 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,(R (R Z5598 u32 32) u106 106),Z1937,Z1937⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6726 u4 4) u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3882⟩,⟨⟨Z1023,(R Z4989 u32 32),Z1023,Z1023⟩,⟨(R Z2082 u120 120),Z5696,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3117,(R (R Z6816 u4 4) u68 68),Z3117,Z3117⟩,(R Z4226 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4278 u90 90) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1125 u88 88),(R Z5052 u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2212 u44 44),Z5727,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3204 126),(R (R (R Z6859 u4 4) u44 44) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4582 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1581,(R Z5333 u90 90),Z1581,Z1581⟩,⟨Z2501,Z5830,Z2501,Z2501⟩,⟨Z3524,Z7613,Z3524,Z3524⟩⟩,⟨⟨Z635,(R (R Z4776 u22 22) u76 76),Z635,Z635⟩,⟨(R Z1817 u107 107),(R (R Z5411 u90 90) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2667 56),(R Z6132 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3778⟩,⟨⟨Z798,(R (R Z4871 u76 76) u107 107),Z798,Z798⟩,⟨Z1974,(R (R (R Z5621 u32 32) u107 107) u117 117),Z1974,Z1974⟩,⟨(R u57 Z2947 57),(R (R Z6750 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4386 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1280 121),(R (R Z5231 u22 22) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2321,(R Z5761 u106 106),Z2321,Z2321⟩,⟨Z3317,(R (R Z6876 u4 4) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4635 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,(R (R Z5354 u90 90) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z5858 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z7774,Z3632,Z3632⟩⟩,⟨⟨Z679,(R (R (R Z4798 u76 76) u90 90) u127 127),Z679,Z679⟩,⟨Z1855,Z5527,Z1855,Z1855⟩,⟨Z2695,Z6424,Z2695,Z2695⟩,Z3827⟩,⟨⟨(R u65 Z845 65),(R (R Z4899 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2012 71),(R (R Z5646 u32 32) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6774 u4 4) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4442 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1389 91),(R (R Z5254 u22 22) u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2402,(R (R Z5782 u106 106) u127 127),Z2402,Z2402⟩,⟨Z3384,(R Z6995 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z440,Z4687,Z440,Z440⟩,⟨Z1723,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1723,Z1723⟩,⟨Z2610,(R (R Z5964 u4 4) u68 68),Z2610,Z2610⟩,⟨Z3670,Z7846,Z3670,Z3670⟩⟩,⟨⟨Z703,(R (R (R Z4829 u32 32) u76 76) u107 107),Z703,Z703⟩,⟨Z1897,Z5564,Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6708,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3864⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4948 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2057,(R Z5673 u107 107),Z2057,Z2057⟩,⟨Z3071,(R (R Z6797 u4 4) u68 68),Z3071,Z3071⟩,Z4104⟩⟩,⟨⟨⟨Z288,(R Z4498 u117 117),Z288,Z288⟩,⟨Z1495,(R Z5290 u22 22),Z1495,Z1495⟩,⟨Z2463,(R Z5805 u107 107),Z2463,Z2463⟩,⟨Z3451,(R Z7167 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4734 u22 22) u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1762 u106 106),(R Z5391 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2646,(R (R Z6006 u4 4) u68 68),Z2646,Z2646⟩,Z3735⟩,⟨⟨(R u71 Z740 71),(R (R Z4850 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5603 u32 32),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u56 (R u24 Z2885 24) 56),(R (R Z6732 u4 4) u68 68),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,(R Z3895 u76 76)⟩,⟨⟨(R (R Z1047 u22 22) u23 23),Z4997,(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨(R u57 Z2095 57),(R Z5703 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3123,(R (R (R Z6825 u4 4) u44 44) u68 68),Z3123,Z3123⟩,(R (R Z4238 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4288 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R (R Z5196 u22 22) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5738,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3209 126),(R (R Z6863 u4 4) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4587 u106 106) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1590 91),(R (R Z5341 u32 32) u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2505,(R Z5837 u127 127),Z2505,Z2505⟩,⟨Z3568,(R Z7629 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z647,(R (R Z4785 u76 76) u90 90),Z647,Z647⟩,⟨Z1824,(R Z5509 u32 32),Z1824,Z1824⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6213,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3784⟩,⟨⟨(R Z805 u76 76),(R Z4877 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1981 7),(R Z5626 u32 32),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R (R Z6757 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4011 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4414,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5238 u22 22) u32 32) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2342,(R Z5766 u106 106),Z2342,Z2342⟩,⟨Z3321,(R (R (R Z6880 u4 4) u44 44) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z404 1),(R Z4647 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u65 Z1689 65),(R (R Z5359 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2581 u54 54),(R Z5868 u127 127),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3645,(R Z7813 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z683,(R (R Z4816 u76 76) u106 106),Z683,Z683⟩,⟨Z1865,(R Z5541 u127 127),Z1865,Z1865⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6559 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3831⟩,⟨⟨(R u65 Z853 65),(R (R Z4924 u22 22) u32 32),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),(R Z5653 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6779 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4452 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1393 91),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2417,(R Z5789 u107 107),Z2417,Z2417⟩,⟨Z3390,Z7061,Z3390,Z3390⟩⟩,⟨⟨Z459,(R Z4695 u117 117),Z459,Z459⟩,⟨Z1732,(R (R Z5377 u90 90) u106 106),Z1732,Z1732⟩,⟨Z2619,(R (R Z5976 u4 4) u68 68),Z2619,Z2619⟩,⟨Z3675,Z7852,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4833 u32 32) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1920 u117 117),(R (R Z5583 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2826 56),(R (R Z6715 u4 4) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3874⟩,⟨⟨(R (R Z943 u23 23) u27 27),(R Z4969 u106 106),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z2069,(R Z5678 u107 107),Z2069,Z2069⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z6802 u4 4) u44 44) u68 68),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,Z4116⟩⟩,⟨⟨⟨Z292,(R Z4519 u107 107),Z292,Z292⟩,⟨Z1499,(R Z5296 u22 22),Z1499,Z1499⟩,⟨Z2485,(R (R Z5810 u107 107) u127 127),Z2485,Z2485⟩,⟨Z3458,(R Z7256 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4743 u76 76),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1770,(R (R Z5396 u90 90) u127 127),Z1770,Z1770⟩,⟨Z2652,(R (R (R Z6014 u4 4) u44 44) u68 68),Z2652,Z2652⟩,Z3741⟩,⟨⟨(R u71 Z748 71),(R Z4854 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1954,(R (R (R Z5608 u32 32) u106 106) u107 107),Z1954,Z1954⟩,⟨(R u57 Z2933 57),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z3974 u76 76)⟩,⟨⟨Z1060,(R Z5013 u106 106),Z1060,Z1060⟩,⟨(R u121 Z2126 121),(R Z5711 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4247 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4263 u32 32) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z5019 u106 106),Z1108,Z1108⟩,⟨(R Z2161 u46 46),(R Z5717 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3195 126),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4554 u106 106) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u126 Z1542 126),(R (R Z5306 u22 22) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2491,Z5818,Z2491,Z2491⟩,⟨Z3501,Z7325,Z3501,Z3501⟩⟩,⟨⟨Z621,(R Z4749 u76 76),Z621,Z621⟩,⟨Z1791,(R (R Z5402 u90 90) u127 127),Z1791,Z1791⟩,⟨Z2660,(R (R Z6022 u4 4) u68 68),Z2660,Z2660⟩,Z3759⟩,⟨⟨Z765,(R (R Z4863 u76 76) u106 106),Z765,Z765⟩,⟨Z1963,(R (R (R Z5613 u32 32) u106 106) u117 117),Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R (R Z6743 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4307 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R (R Z5202 u22 22) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2306,(R Z5752 u127 127),Z2306,Z2306⟩,⟨(R Z3233 u64 64),(R (R Z6868 u4 4) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4598 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1642,(R (R Z5346 u32 32) u90 90),Z1642,Z1642⟩,⟨(R u57 Z2518 57),Z5845,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R Z7753 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z653,(R (R (R Z4790 u76 76) u90 90) u107 107),Z653,Z653⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5516 u32 32),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6272,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3803⟩,⟨⟨(R Z810 u76 76),(R Z4887 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1992 7),(R Z5632 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R (R Z6762 u4 4) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4422 u32 32),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u91 Z1373 91),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2377 126),(R Z5772 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,Z6895,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),Z4666,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1700 65),(R Z5365 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2589,(R (R Z5957 u4 4) u68 68),Z2589,Z2589⟩,⟨Z3656,(R Z7827 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z692,(R Z4821 u76 76),Z692,Z692⟩,⟨(R Z1870 u68 68),(R (R Z5550 u106 106) u127 127),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2738,Z6652,Z2738,Z2738⟩,Z3854⟩,⟨⟨(R u20 Z868 20),(R Z4940 u90 90),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z2030,(R Z5665 u106 106),Z2030,Z2030⟩,⟨(R u57 Z3021 57),(R (R Z6788 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4076⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4467 u32 32) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1461,(R (R Z5279 u22 22) u107 107),Z1461,Z1461⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5796 u107 107),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3430,Z7079,Z3430,Z3430⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4714 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1750,(R (R Z5383 u90 90) u107 107),Z1750,Z1750⟩,⟨Z2633,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2633,Z2633⟩,Z3712⟩,⟨⟨(R u7 Z720 7),(R (R Z4839 u76 76) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1925,(R Z5593 u32 32),Z1925,Z1925⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6723 u4 4) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3879⟩,⟨⟨(R u24 (R u20 Z977 20) 24),(R Z4983 u32 32),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R Z2079 u120 120),Z5688,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3114,(R (R Z6813 u4 4) u68 68),Z3114,Z3114⟩,(R (R Z4204 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4274 u90 90) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,Z5036,Z1121,Z1121⟩,⟨Z2207,(R (R Z5724 u107 107) u127 127),Z2207,Z2207⟩,⟨(R u126 Z3201 126),(R (R Z6856 u4 4) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4570 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1578 u23 23) u27 27) u32 32),(R Z5328 u90 90),(R (R (R Z1578 u23 23) u27 27) u32 32),(R (R (R Z1578 u23 23) u27 27) u32 32)⟩,⟨Z2498,Z5826,Z2498,Z2498⟩,⟨Z3517,Z7571,Z3517,Z3517⟩⟩,⟨⟨Z629,(R (R (R Z4771 u22 22) u32 32) u76 76),Z629,Z629⟩,⟨Z1814,(R (R Z5407 u90 90) u127 127),Z1814,Z1814⟩,⟨Z2664,Z6111,Z2664,Z2664⟩,Z3764⟩,⟨⟨Z787,(R (R Z4868 u76 76) u107 107),Z787,Z787⟩,⟨Z1971,(R (R Z5618 u32 32) u107 107),Z1971,Z1971⟩,⟨(R u57 Z2944 57),(R (R Z6747 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4372 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5207 u22 22) u90 90) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2318 u46 46),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3303 126),(R (R Z6872 u4 4) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z4616 u107 107),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1655,(R (R (R Z5351 u32 32) u90 90) u127 127),Z1655,Z1655⟩,⟨(R u121 Z2541 121),(R Z5852 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R (R Z7764 u28 28) u44 44),Z3611,Z3611⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4794 u76 76) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1849,Z5521,Z1849,Z1849⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6329,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3809⟩,⟨⟨(R u1 Z827 1),(R (R Z4894 u76 76) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1997 7),(R (R Z5642 u32 32) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4434 u32 32) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z1378 91),(R (R Z5249 u22 22) u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2390 126),(R (R Z5778 u106 106) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z6951,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R Z4679 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1706,(R (R Z5369 u90 90) u117 117),Z1706,Z1706⟩,⟨Z2602,(R (R Z5961 u4 4) u68 68),Z2602,Z2602⟩,⟨Z3665,Z7840,Z3665,Z3665⟩⟩,⟨⟨Z700,(R (R Z4826 u32 32) u76 76),Z700,Z700⟩,⟨Z1893,Z5559,Z1893,Z1893⟩,⟨(R Z2744 u54 54),Z6677,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3861⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4944 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u56 Z2044 56),(R Z5670 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3046 121),(R (R Z6793 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4479 u107 107),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1484,(R Z5285 u22 22),Z1484,Z1484⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5801 u107 107) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3443,(R Z7130 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z500,(R Z4730 u127 127),Z500,Z500⟩,⟨(R Z1759 u106 106),(R (R Z5388 u90 90) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2642,(R (R Z6000 u4 4) u68 68),Z2642,Z2642⟩,Z3719⟩,⟨⟨(R u71 Z733 71),(R Z4847 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5599 u32 32) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R (R Z6727 u4 4) u44 44) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3883⟩,⟨⟨Z1041,Z4991,Z1041,Z1041⟩,⟨Z2083,(R Z5697 u127 127),Z2083,Z2083⟩,⟨Z3118,(R (R Z6817 u4 4) u68 68),Z3118,Z3118⟩,(R Z4230 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4279 u90 90) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1126 u88 88),(R (R Z5053 u117 117) u127 127),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2285,Z5730,Z2285,Z2285⟩,⟨(R u126 Z3206 126),(R (R Z6860 u4 4) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4583 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1582,(R Z5338 u90 90),Z1582,Z1582⟩,⟨Z2502,(R Z5831 u127 127),Z2502,Z2502⟩,⟨Z3563,Z7617,Z3563,Z3563⟩⟩,⟨⟨Z641,(R (R Z4778 u22 22) u76 76),Z641,Z641⟩,⟨Z1818,(R (R Z5413 u90 90) u117 117),Z1818,Z1818⟩,⟨(R u20 Z2670 20),Z6172,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3780⟩,⟨⟨Z799,(R (R Z4874 u76 76) u107 107),Z799,Z799⟩,⟨Z1975,(R (R Z5623 u32 32) u107 107),Z1975,Z1975⟩,⟨(R u57 Z2948 57),(R (R Z6751 u4 4) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4391,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5233 u22 22),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,(R Z5762 u106 106),Z2334,Z2334⟩,⟨Z3318,(R (R Z6877 u4 4) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),Z4643,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),(R Z5355 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),(R (R Z5859 u117 117) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,(R Z7799 u44 44),Z3633,Z3633⟩⟩,⟨⟨Z680,(R (R Z4813 u32 32) u76 76),Z680,Z680⟩,⟨Z1856,(R Z5528 u117 117),Z1856,Z1856⟩,⟨Z2700,Z6432,Z2700,Z2700⟩,Z3828⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2013 71),(R (R Z5648 u32 32) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z6775 u4 4) u44 44) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4054 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z4446 u32 32),Z194,Z194⟩,⟨(R u91 Z1390 91),(R (R Z5257 u22 22) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,(R (R Z5784 u106 106) u117 117),Z2404,Z2404⟩,⟨Z3385,(R Z6996 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z452,Z4688,Z452,Z452⟩,⟨Z1724,(R (R Z5374 u90 90) u106 106),Z1724,Z1724⟩,⟨Z2611,(R (R Z5968 u4 4) u68 68),Z2611,Z2611⟩,⟨Z3671,Z7847,Z3671,Z3671⟩⟩,⟨⟨Z704,(R (R Z4830 u32 32) u76 76),Z704,Z704⟩,⟨Z1899,(R Z5565 u127 127),Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z6712,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3866⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4950 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2058,(R Z5674 u107 107),Z2058,Z2058⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6798 u4 4) u68 68),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨Z289,(R Z4499 u117 117),Z289,Z289⟩,⟨Z1496,(R (R Z5291 u22 22) u127 127),Z1496,Z1496⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5806 u107 107) u127 127),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3452,(R Z7169 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4737 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1763 u106 106),(R Z5392 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,(R (R Z6008 u4 4) u68 68),Z2647,Z2647⟩,Z3737⟩,⟨⟨(R u71 Z742 71),(R Z4851 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1951,(R (R Z5604 u32 32) u117 117),Z1951,Z1951⟩,⟨(R u56 (R u24 Z2888 24) 56),(R (R Z6733 u4 4) u68 68),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,(R Z3907 u22 22)⟩,⟨⟨(R Z1049 u23 23),(R Z5002 u106 106),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 Z2099 57),(R (R Z5704 u117 117) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3124,(R (R Z6826 u4 4) u68 68),Z3124,Z3124⟩,(R (R Z4239 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4291 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5741,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3210 126),(R (R Z6864 u4 4) u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4590 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1591 91),(R (R (R Z5342 u32 32) u90 90) u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2506,(R Z5839 u117 117),Z2506,Z2506⟩,⟨Z3569,Z7672,Z3569,Z3569⟩⟩,⟨⟨Z649,(R (R (R Z4786 u32 32) u76 76) u90 90),Z649,Z649⟩,⟨Z1830,(R (R Z5511 u32 32) u106 106),Z1830,Z1830⟩,⟨(R u20 Z2675 20),Z6236,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3786⟩,⟨⟨(R Z806 u76 76),(R Z4881 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1984 7),(R Z5627 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2954 121),(R (R Z6758 u4 4) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4415,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1368 91),(R (R Z5239 u22 22) u32 32),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2344,(R (R Z5767 u106 106) u127 127),Z2344,Z2344⟩,⟨Z3322,(R (R Z6881 u4 4) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z405 1),Z4650,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1692 65),(R Z5361 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2582 u54 54),(R (R Z5871 u117 117) u127 127),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3647,Z7815,Z3647,Z3647⟩⟩,⟨⟨Z686,(R (R Z4817 u76 76) u107 107),Z686,Z686⟩,⟨(R Z1866 u68 68),(R (R Z5542 u106 106) u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6565 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3833⟩,⟨⟨(R u65 Z854 65),(R (R Z4927 u22 22) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2021 71),(R Z5654 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6780 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4455 u32 32) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1427 91),(R (R Z5270 u22 22) u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2423,(R Z5790 u107 107),Z2423,Z2423⟩,⟨Z3422,(R Z7072 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4702,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1735,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1735,Z1735⟩,⟨Z2620,(R (R Z5978 u4 4) u68 68),Z2620,Z2620⟩,Z3689⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1921 u117 117),(R Z5586 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2827 56),(R (R Z6716 u4 4) u68 68),(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3875⟩,⟨⟨(R u91 Z958 91),(R Z4975 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2071,(R (R Z5679 u107 107) u127 127),Z2071,Z2071⟩,⟨Z3102,(R (R Z6804 u4 4) u68 68),Z3102,Z3102⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨Z293,(R Z4539 u117 117),Z293,Z293⟩,⟨(R u126 Z1530 126),(R (R Z5297 u22 22) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2486,(R (R Z5812 u107 107) u117 117),Z2486,Z2486⟩,⟨Z3470,(R Z7289 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z4744 u76 76),Z599,Z599⟩,⟨Z1773,(R Z5397 u90 90),Z1773,Z1773⟩,⟨Z2655,(R (R (R Z6015 u4 4) u44 44) u68 68),Z2655,Z2655⟩,Z3754⟩,⟨⟨(R u71 Z749 71),(R Z4857 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1955,(R (R Z5609 u32 32) u106 106),Z1955,Z1955⟩,⟨(R u57 Z2935 57),(R (R Z6739 u4 4) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z3975 u76 76)⟩,⟨⟨Z1070,(R Z5014 u106 106),Z1070,Z1070⟩,⟨(R u121 Z2128 121),(R Z5712 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4248 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26120 ok26120)
