import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s29375 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618528822) (lf 90117) (lf 90117)) (node (lf 10625756967207516225552) (lf 9150566945342316298294) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 7305766418486741418004) (lf 14161633475) (lf 14161633475)) (node (lf 141303956185273) (lf 127556637098054) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1138699) (lf 136348502523990) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 136347495612492) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 738675007189975066) (lf 7449862223) (lf 7449862223)) (lf 3473693)) (node (node (lf 14026940553) (lf 981870486714236956) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 7010510420318724866056) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060489179290) (lf 792723700276658212) (lf 122060489179290) (lf 122060489179290)) (lf 3457353)) (node (node (lf 120407194837147) (lf 8264961094718503436332) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221098) (lf 828747003226963980) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 135805726941351) (lf 891809489148756016) (lf 135805726941351) (lf 135805726941351)) (lf 3539327))) (node (node (node (lf 1138823) (lf 981886979388424199) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624773776) (lf 9150485882748046737466) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821732469624815622) (lf 693636811892932630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17248821441)) (node (node (lf 95118293082253) (lf 774704900767809564) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532859376786292772) (lf 5534653800828964536328) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123159329751184) (lf 114361558581274) (lf 123159329751184) (lf 123159329751184)) (lf 3162411)) (node (node (lf 14161207443) (lf 1035922479140667432) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 114361558433800) (lf 12550824099) (lf 12550824099)) (node (lf 6376087639) (lf 936845490656772134) (lf 6376087639) (lf 6376087639)) (lf 3391835)) (node (node (lf 51129505521685) (lf 900814489246040108) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362592311) (lf 936839991353720844) (lf 4362592311) (lf 4362592311)) (node (lf 1654954) (lf 1071961177267748926) (lf 1654954) (lf 1654954)) (lf 1008892084880637963))) (node (node (node (lf 2483134469) (lf 1008911876090232843) (lf 2483134469) (lf 2483134469)) (node (lf 3020234789) (lf 8265042170506912530496) (lf 3020234789) (lf 3020234789)) (node (lf 1477220814650114056) (lf 8781442895090918227990) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3293449)) (node (node (lf 647199) (lf 9150359765465805717532) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 936831194992132104) (lf 1433647) (lf 1433647)) (node (lf 14094467220) (lf 936838893184253984) (lf 14094467220) (lf 14094467220)) (lf 3473717)) (node (node (lf 47832447049751) (lf 1116994970222805032) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 999913475613114376) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555800609) (lf 114360350081062) (lf 53332555800609) (lf 53332555800609)) (lf 3457383)) (node (node (lf 846764701413228684) (lf 8486511174787770613804) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864796144299262110) (lf 7453340366678639755276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 202317522370608) (lf 15570763864) (lf 202317522370608) (lf 202317522370608)) (lf 9328754728))) (node (node (node (lf 73735) (lf 119852807847947) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 109956934762568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256455500754599946) (lf 936859783234404374) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3227925)) (node (node (lf 1695919) (lf 864776895462899740) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 6493974564656153624584) (lf 12819226795) (lf 12819226795)) (node (lf 1549304248956297302) (lf 114359947427872) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3408193)) (node (node (lf 12416376969) (lf 126450682921000) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 936830095748923404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1900708) (lf 909828291610361904) (lf 1900708) (lf 1900708)) (lf 3506553)) (node (node (lf 12819112095) (lf 900819986804178998) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695665) (lf 8781650055176219508748) (lf 141300197695665) (lf 141300197695665)) (node (lf 974951) (lf 127556100227134) (lf 974951) (lf 974951)) (lf 900814488306286599)))) (node (node (node (node (lf 155659) (lf 981884783653765174) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 7379562422871689527354) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953832472922519257092) (lf 936859783100186644) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136905708339384) (lf 999910174259609674) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 614411) (lf 1035947767908483083) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 1035951066443415628) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 7305658335394219212826) (lf 16040730831) (lf 16040730831)) (lf 3211553)) (node (node (lf 1204243) (lf 8486484144393913319452) (lf 1204243) (lf 1204243)) (node (lf 105564995944592) (lf 8191102041038283653128) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869901) (lf 114361558663204) (lf 6241869901) (lf 6241869901)) (lf 3342667)) (node (node (lf 102815008776339) (lf 837764093791649836) (lf 102815008776339) (lf 102815008776339)) (node (lf 855786745484361882) (lf 936833394283855884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1071984270166769830) (lf 114361021169712) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 85770966990876))) (node (node (node (lf 1204363) (lf 1008908580441292858) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 981886979388653626) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 6125057705276382412822) (lf 127007083520195) (lf 127007083520195)) (lf 3195139)) (node (node (lf 774698310208405636) (lf 85767007567900) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 936825697433911304) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 936856484967907354) (lf 6107619411) (lf 6107619411)) (lf 3375405)) (node (node (lf 1220629) (lf 900819985864507432) (lf 1220629) (lf 1220629)) (node (lf 20669939732) (lf 7231979435594699227144) (lf 20669939732) (lf 20669939732)) (node (lf 105784551419033653416149022) (lf 891813892429758502) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539291)) (node (node (lf 10478164982626875817996) (lf 9150485875051465343020) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4228341791) (lf 7305676342096147333132) (lf 4228341791) (lf 4228341791)) (node (lf 7315497005) (lf 909835988728627270) (lf 7315497005) (lf 7315497005)) (lf 1116978477548142603))) (node (node (node (lf 4630814725) (lf 1116998268757737483) (lf 4630814725) (lf 4630814725)) (node (lf 94569074278532) (lf 981890277923455040) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 101165136805910) (lf 128107132035271) (lf 128107132035271)) (lf 3244301)) (node (node (lf 1187975) (lf 819740899189112860) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 6125012661583527231496) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1044926383752790048) (lf 52232775720983) (lf 52232775720983)) (lf 3408183)) (node (node (lf 10256777044239291965446) (lf 981890277923356712) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 5534689831825006821388) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457315872) (lf 7453277332776530870314) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3441009)) (node (node (lf 2214846491) (lf 837769591349788726) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 936857583540027404) (lf 35738356162593) (lf 35738356162593)) (node (lf 811059) (lf 130857454469230) (lf 811059) (lf 811059)) (lf 119852807553035))) (node (node (node (lf 1122439) (lf 126450682920971) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 1117002666804346952) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 999881586957287446) (lf 42336231399437) (lf 42336231399437)) (lf 3227927)) (node (node (lf 2214731789) (lf 9150449837458353291292) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 6125057697579801018376) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 999887084515426336) (lf 52232909840411) (lf 52232909840411)) (lf 3522881)) (node (node (lf 828750302433935496) (lf 136347495612456) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711622839) (lf 8781316788803793485836) (lf 16711622839) (lf 16711622839)) (node (lf 56631493189671) (lf 127555698294832) (lf 56631493189671) (lf 56631493189671)) (lf 3375485)) (node (node (lf 14966579355) (lf 9150485880549023481910) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595480224) (lf 7305604288900155785236) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7986798647) (lf 114362363347012) (lf 7986798647) (lf 7986798647)) (lf 94563771711499)))) (node (node (node (node (lf 548883) (lf 1116992772206690358) (lf 548883) (lf 548883)) (node (lf 12953329821) (lf 8265006138411358617658) (lf 12953329821) (lf 12953329821)) (node (lf 13490495621) (lf 1071971070456479764) (lf 13490495621) (lf 13490495621)) (node (lf 2105533) (lf 127558248693854) (lf 2105533) (lf 2105533))) (node (node (lf 1663115) (lf 1117012563684425818) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 1035951066443415638) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 936842191316533274) (lf 14966972615) (lf 14966972615)) (lf 3162407)) (node (node (lf 3422740499) (lf 819749693805658152) (lf 3422740499) (lf 3422740499)) (node (lf 417827) (lf 7231916385199915925512) (lf 417827) (lf 417827)) (node (lf 6241755165) (lf 936857585150640164) (lf 6241755165) (lf 6241755165)) (lf 3490125)) (node (node (lf 8043618172539944263818) (lf 7379562415175108132908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559213) (lf 8781343810401557757964) (lf 12953559213) (lf 12953559213)) (node (lf 15638257865) (lf 1071953475720118320) (lf 15638257865) (lf 15638257865)) (lf 819740897712504843))) (node (node (node (lf 1597587) (lf 900825487650652224) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 8265123232001670463546) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 828753600967917590) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3318163)) (node (node (lf 253969) (lf 1035913683047612444) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 7010429355525432049672) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 936859783502839834) (lf 1728707) (lf 1728707)) (lf 3506477)) (node (node (lf 10537312403) (lf 1008906378532012072) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 8191210127429340741640) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008928926708908190) (lf 999900283486847014) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342687)) (node (node (lf 88521223397517) (lf 1035922479140929580) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 1044931879968833548) (lf 106115691405471) (lf 106115691405471)) (node (lf 909391) (lf 127556637884486) (lf 909391) (lf 909391)) (lf 100059182333963))) (node (node (node (lf 13221568645) (lf 981894678989979720) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 1008911876090413120) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 855766398478565398) (lf 114912455598217) (lf 114912455598217)) (lf 3244303)) (node (node (lf 1302667) (lf 9150404801462079504412) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 7010456377123196321800) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 909828290536620064) (lf 52232641372183) (lf 52232641372183)) (lf 3440955)) (node (node (lf 12282224791) (lf 109956263641128) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 6124985642184786214924) (lf 100617327796375) (lf 100617327796375)) (node (lf 141302345490593) (lf 101166478983210) (lf 141302345490593) (lf 141302345490593)) (lf 3359091)) (node (node (lf 2080595991) (lf 9150422830154240180278) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 8191264172823892541452) (lf 175926222913568) (lf 175926222913568)) (node (lf 2023603) (lf 936857586895470654) (lf 2023603) (lf 2023603)) (lf 126452897726504))) (node (node (node (lf 1122313) (lf 136348770959436) (lf 1122313) (lf 1122313)) (node (lf 1333091880732508168) (lf 1117002666804428872) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 100344827939107644646129676) (lf 828750302701420570) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3162395)) (node (node (lf 3288604689) (lf 8265042150715703230492) (lf 3288604689) (lf 3288604689)) (node (lf 3288703017) (lf 7010501413119470108680) (lf 3288703017) (lf 3288703017)) (node (lf 12765561280206010400794) (lf 828753601907441700) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3342661)) (node (node (lf 101165808402568) (lf 1035951066443415592) (lf 101165808402568) (lf 101165808402568)) (node (lf 34638576115739) (lf 7010438364923710062604) (lf 34638576115739) (lf 34638576115739)) (node (lf 13208400242012120989734) (lf 936853187909369904) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473789)) (node (node (lf 1318945) (lf 1035927976699068470) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 936836693355659284) (lf 5033730115) (lf 5033730115)) (node (lf 16577781943) (lf 999906875724726340) (lf 16577781943) (lf 16577781943)) (lf 1008900880973791243)))) (node (node (node (node (lf 1138821) (lf 900822184887795723) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 900822185827434554) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 828747003898052630) (lf 56630687899719) (lf 56630687899719)) (node (lf 210014640652350) (lf 1071984269562069086) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 80999653353768227677749252) (lf 1117015860944044043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416811) (lf 9150593986731289870426) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085524113) (lf 1044931880908357658) (lf 123709085524113) (lf 123709085524113)) (lf 3309863)) (node (node (lf 12013707411) (lf 94563100622888) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 8191147077034557440008) (lf 3959840787) (lf 3959840787)) (node (lf 53332690001999) (lf 828755801064947750) (lf 53332690001999) (lf 53332690001999)) (lf 3227993)) (node (node (lf 18143888236557) (lf 8265006130714777223212) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8781370831999322030092) (lf 1564735) (lf 1564735)) (node (lf 16040681643) (lf 114361961480254) (lf 16040681643) (lf 16040681643)) (lf 900805696441352220))) (node (node (node (lf 1409359877) (lf 981890277923356679) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 9150593969139103825978) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 7305703369191469744150) (lf 40136939708425) (lf 40136939708425)) (lf 3178761)) (node (node (lf 253963) (lf 7379472334386467536924) (lf 253963) (lf 253963)) (node (lf 792728653582860428) (lf 6051207670890045292552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14161584277) (lf 999883785980543002) (lf 14161584277) (lf 14161584277)) (lf 3309873)) (node (node (lf 1286293) (lf 102260353220648) (lf 1286293) (lf 1286293)) (node (lf 11437512784544503578646) (lf 8191246156226359771144) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610177917086) (lf 1044939578295173158) (lf 122610177917086) (lf 122610177917086)) (lf 3490145)) (node (node (lf 88521223348365) (lf 1116987273641639980) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 114361558466572) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911023) (lf 122059750834270) (lf 16040911023) (lf 16040911023)) (lf 105562444922920))) (node (node (node (lf 11074183301) (lf 1035937872303685643) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360931) (lf 8486484164185122619456) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044945627757707400) (lf 936857584211116054) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3457297)) (node (node (lf 1433735) (lf 8043618171436002656284) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 8191047997842755108872) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 936856485370560544) (lf 66526963769431) (lf 66526963769431)) (lf 3244351)) (node (node (lf 10134659209) (lf 1035937872303685672) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 7010429357724455305228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668512) (lf 8191210146121038413866) (lf 140752589668512) (lf 140752589668512)) (lf 3408249)) (node (node (lf 6375596055) (lf 8043645207327418089526) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 1071971069919608844) (lf 106115557171377) (lf 106115557171377)) (node (lf 991351) (lf 909831584239665214) (lf 991351) (lf 991351)) (lf 819749699241558060))) (node (node (node (lf 79791760605864921497911300) (lf 123151745466379) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994466657705893576714) (lf 9150593976835685220424) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 6125057707475405668378) (lf 6375989323) (lf 6375989323)) (lf 3293467)) (node (node (lf 11879456909) (lf 981870486714155036) (lf 11879456909) (lf 11879456909)) (node (lf 4362477585) (lf 8191093033839028895752) (lf 4362477585) (lf 4362477585)) (node (lf 122610245001371) (lf 828759099465662500) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 85231410240267290920763402) (lf 7084369473998944649260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814563866) (lf 8781325796003048243212) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135805324288199) (lf 7305793455477668479024) (lf 135805324288199) (lf 135805324288199)) (lf 3383707)) (node (node (lf 53330676293661) (lf 1035927976699150390) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 936839991890591764) (lf 13624713411) (lf 13624713411)) (node (lf 25233924214) (lf 999913479773864006) (lf 25233924214) (lf 25233924214)) (lf 864791193073483830))))) (node (node (node (node (node (lf 155653) (lf 100061329932299) (lf 155653) (lf 155653)) (node (lf 10625756967207516209168) (lf 8486511180285328752694) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1613893) (lf 936856484565254164) (lf 1613893) (lf 1613893)) (node (lf 140754200477928) (lf 1071965570348023878) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 106507) (lf 136347495612427) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 1008926169741606988) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 6272640667264605274138) (lf 14027448523) (lf 14027448523)) (lf 3490077)) (node (node (lf 11879587985) (lf 1035913683047989276) (lf 11879587985) (lf 11879587985)) (node (lf 105564995961004) (lf 7305658325498614562824) (lf 105564995961004) (lf 105564995961004)) (node (lf 120410617757850) (lf 8191147092427720228900) (lf 120410617757850) (lf 120410617757850)) (lf 3162443)) (node (node (lf 102814874558611) (lf 9150404810258172526636) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221082) (lf 7010456379322219577356) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 131407143297191) (lf 8191246178216592326704) (lf 131407143297191) (lf 131407143297191)) (lf 85770966892555))) (node (node (node (lf 1204359) (lf 981886982408585274) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 981886979388571706) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 7010483406417541988374) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 141303889002688)) (node (node (lf 95118293049477) (lf 819740897712603164) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532859376786292748) (lf 6051162634893771505672) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1008921229322158224) (lf 101165405241370) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195179)) (node (node (lf 12013756563) (lf 1116987273641295912) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 101164197281800) (lf 12550824083) (lf 12550824083)) (node (lf 6376087631) (lf 792724799788285990) (lf 6376087631) (lf 6376087631)) (lf 3440987)) (node (node (lf 51129505521677) (lf 8043681230626878980140) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592303) (lf 8191102043237306908684) (lf 4362592303) (lf 4362592303)) (node (lf 15973564586) (lf 891820490707484740) (lf 15973564586) (lf 15973564586)) (lf 1035913683047514123))) (node (node (node (lf 4630618117) (lf 1035933476472012864) (lf 4630618117) (lf 4630618117)) (node (lf 10773096719422698307588) (lf 8486403099391829803072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1477229061188648968) (lf 855785094336987158) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 3326217)) (node (node (lf 647215) (lf 6863008536317934354460) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 8191029983444245594120) (lf 3288719403) (lf 3288719403)) (node (lf 1605780) (lf 6494001599448057430048) (lf 1605780) (lf 1605780)) (lf 3506485)) (node (node (lf 10256632915856606773254) (lf 900825483422728232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 127557308579848) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457348696) (lf 999913477626380326) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3285391)) (node (node (lf 846763051944411276) (lf 9150593961442522431532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144030826654) (lf 936853185493450764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 24696963120) (lf 130854232637528) (lf 24696963120) (lf 24696963120)) (lf 9060401192))) (node (node (node (lf 188423) (lf 119856096297036) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 981894675969966152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698537163) (lf 114359276339222) (lf 14698537163) (lf 14698537163)) (lf 3277077)) (node (node (lf 7600842271574581133446) (lf 864776896133988380) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 7305631303900850290696) (lf 16040452267) (lf 16040452267)) (node (lf 1549304248486510664) (lf 999913477223727136) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3440961)) (node (node (lf 12416458901) (lf 136347495530536) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 666609716570521612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15570862244) (lf 114361558761520) (lf 15570862244) (lf 15570862244)) (lf 3539321)) (node (node (lf 14966595743) (lf 8043681236124437119030) (lf 14966595743) (lf 14966595743)) (node (lf 141300197630113) (lf 936831195797438484) (lf 141300197630113) (lf 141300197630113)) (node (lf 974935) (lf 1044957172092092478) (lf 974935) (lf 974935)) (lf 900814492534374444)))) (node (node (node (node (lf 286731) (lf 1008906381149601846) (lf 286731) (lf 286731)) (node (lf 12953329823) (lf 864793388137316410) (lf 12953329823) (lf 12953329823)) (node (lf 13490495683) (lf 114359142121492) (lf 13490495683) (lf 13490495683)) (node (lf 140754200363192) (lf 122059750096984) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1155211) (lf 1117012562409111559) (lf 1155211) (lf 1155211)) (node (lf 11745452195) (lf 1117015860944044108) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 828755800259641370) (lf 13893198023) (lf 13893198023)) (lf 3244321)) (node (node (lf 1543675923) (lf 9150566931048665137180) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 6494019600652427411464) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 101166076330020) (lf 6241869853) (lf 6241869853)) (lf 3375437)) (node (node (lf 120409073868947) (lf 8043618180232095678508) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559227) (lf 693631314334793740) (lf 12953559227) (lf 12953559227)) (node (lf 1108013067185733798) (lf 999913478297468976) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 774704906874748956))) (node (node (node (lf 1335435) (lf 1035930177937129530) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 1008908577555529786) (lf 3422871587) (lf 3422871587)) (node (lf 927851487757353094) (lf 6272631657866327261206) (lf 927851487757353094) (lf 927851487757353094)) (lf 3227907)) (node (node (lf 774704907479523466) (lf 85767678656540) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390292621) (lf 630578720528236552) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 936857584479551514) (lf 5839151171) (lf 5839151171)) (lf 3391789)) (node (node (lf 1946329107) (lf 100060658843688) (lf 1946329107) (lf 1946329107)) (node (lf 169328146415636) (lf 7305766411889671651336) (lf 169328146415636) (lf 169328146415636)) (node (lf 123710025195727) (lf 909828290939273254) (lf 123710025195727) (lf 123710025195727)) (lf 3162463)) (node (node (lf 10478164980977407000588) (lf 94563771973676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 96111964126363120197550110) (lf 7453250294686092181516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1957999) (lf 114362498351174) (lf 1957999) (lf 1957999)) (lf 94560953106443))) (node (node (node (lf 9463472261) (lf 109960223096904) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 1008911876090331200) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 999900282413105174) (lf 114912455614601) (lf 114912455614601)) (lf 3293453)) (node (node (lf 1302673) (lf 819740899860201500) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 6272586614173472079880) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1044931881311010848) (lf 48934106488855) (lf 48934106488855)) (lf 3424567)) (node (node (lf 84023517546408279781031942) (lf 1008911876090232872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 5682263784414951669772) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401323098144) (lf 855785095679164458) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3457393)) (node (node (lf 2214846487) (lf 837769592020877366) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 8191246158425383026700) (lf 175926223028272) (lf 175926223028272)) (node (lf 679987) (lf 7305793463174249873470) (lf 679987) (lf 679987)) (lf 123154362794024))) (node (node (node (lf 1237127) (lf 126453166161996) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 981894675970048072) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285601153092) (lf 127553415872534) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3277079)) (node (node (lf 3288473613) (lf 900805692481929244) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 6272631650169745866760) (lf 1450033) (lf 1450033)) (node (lf 12765570287955625001034) (lf 127554086961184) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3547567)) (node (node (lf 87970997764232) (lf 1008926169741606952) (lf 87970997764232) (lf 87970997764232)) (node (lf 16711688377) (lf 6051207673089068548108) (lf 16711688377) (lf 16711688377)) (node (lf 61029808136231) (lf 1071957878195994672) (lf 61029808136231) (lf 61029808136231)) (lf 3391869)) (node (node (lf 12819095703) (lf 100061330112566) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933327044768) (lf 936833394820726804) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7986667575) (lf 999913479639646276) (lf 7986667575) (lf 7986667575)) (lf 981879285827190828)))) (node (node (node (node (lf 548899) (lf 1116992771199516683) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 8486367067296275890234) (lf 15100813469) (lf 15100813469)) (node (lf 1613957) (lf 999880487445659668) (lf 1613957) (lf 1613957)) (node (lf 2097340) (lf 1071978771064406110) (lf 2097340) (lf 2097340))) (node (node (lf 1155085) (lf 1035951068658057312) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1117015860944044118) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 7010555466210603302938) (lf 16040714439) (lf 16040714439)) (lf 3211559)) (node (node (lf 82814444134824463330082835) (lf 837764092583575592) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417811) (lf 7305703361494888349704) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 114360215863332) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 8043618172539877081226) (lf 864785691555921964) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 828750301761896460) (lf 12953559197) (lf 12953559197)) (node (lf 136904835915977) (lf 882809992917844030) (lf 136904835915977) (lf 136904835915977)) (lf 837755301658050588))) (node (node (node (lf 1597603) (lf 105558217064459) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 8486484160886587736122) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 7305658333195195957270) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3449251)) (node (node (lf 385041) (lf 1116978477548240924) (lf 385041) (lf 385041)) (node (lf 103915728511117) (lf 936830095480487944) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728659) (lf 114359544774682) (lf 1728659) (lf 1728659)) (lf 3522861)) (node (node (lf 1220755) (lf 864793387331960872) (lf 1220755) (lf 1220755)) (node (lf 34638307581975) (lf 1044939576281907208) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269373598) (lf 127555698212902) (lf 123160269373598) (lf 123160269373598)) (lf 3375457)) (node (node (lf 86322065875085) (lf 1116987273641558060) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 855785093665898508) (lf 106115691372719) (lf 106115691372719)) (node (lf 909359) (lf 1071965575314260038) (lf 909359) (lf 909359)) (lf 102258474024971))) (node (node (node (lf 10000375941) (lf 1008916276754251848) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1035933474257289280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 8191210135125922136086) (lf 128106595131529) (lf 128106595131529)) (lf 3260687)) (node (node (lf 1433739) (lf 7084387479601361141788) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 7305604282303086018568) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 101165807894560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473723)) (node (node (lf 100615985488019) (lf 109956934729768) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 6272559594774731063308) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345375905) (lf 999900283755282474) (lf 141302345375905) (lf 141302345375905)) (lf 3424627)) (node (node (lf 4228112411) (lf 7379562420672666271798) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 8781559983183671934988) (lf 106115691421881) (lf 106115691421881)) (node (lf 1728691) (lf 891817185730150462) (lf 1728691) (lf 1728691)) (lf 126450682626059))) (node (node (node (lf 40134926016521) (lf 119855827861590) (lf 40134926016521) (lf 40134926016521)) (node (lf 1333091880732491784) (lf 8265123239698251857992) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12249124504285601103884) (lf 7010483408616565243930) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3195163)) (node (node (lf 10035244966473436856328) (lf 8486403079600620503068) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 4362477613) (lf 7305649318299359805448) (lf 4362477613) (lf 4362477613)) (node (lf 12765570287405265141786) (lf 7010510435711887654948) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162439)) (node (node (lf 101165808386184) (lf 1117015860944044072) (lf 101165808386184) (lf 101165808386184)) (node (lf 34638576050203) (lf 7453160222693544607756) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805726957799) (lf 855780692129726512) (lf 135805726957799) (lf 135805726957799)) (lf 3506557)) (node (node (lf 35736342749213) (lf 1116992771199696950) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033746499) (lf 720657310145576980) (lf 5033746499) (lf 5033746499)) (node (lf 136356019617974) (lf 936859786455629894) (lf 136356019617974) (lf 136356019617974)) (lf 1035922479140667403)))) (node (node (node (node (lf 1204357) (lf 102259682131979) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 8043681238323460374586) (lf 12953329809) (lf 12953329809)) (node (lf 47834057990211) (lf 7010456384819777716246) (lf 47834057990211) (lf 47834057990211)) (lf 210014640521278)) (node (node (lf 81000833945388945089052676) (lf 1117019160485757030) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 9150621008329054142554) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329751240) (lf 855785094605422618) (lf 123159329751240) (lf 123159329751240)) (lf 3326247)) (node (node (lf 14161191059) (lf 94563771711528) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 855785093397463048) (lf 12550856883) (lf 12550856883)) (node (lf 6510338135) (lf 1044928583178731558) (lf 6510338135) (lf 6510338135)) (lf 3277145)) (node (node (lf 51129505521691) (lf 8486367059599694495788) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356244535) (lf 936838891842076684) (lf 35738356244535) (lf 35738356244535)) (node (lf 1949898) (lf 104465953390654) (lf 1949898) (lf 1949898)) (lf 85770967367708))) (node (node (node (lf 2483101701) (lf 981890280943468608) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 9150620990736868098106) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 792716003695263766) (lf 48933166964745) (lf 48933166964745)) (lf 3211529)) (node (node (lf 385035) (lf 774704902915325980) (lf 385035) (lf 385035)) (node (lf 846773498580123788) (lf 6124994647185017716744) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1720516) (lf 127553684307994) (lf 1720516) (lf 1720516)) (lf 3375413)) (node (node (lf 1220741) (lf 981886979388424232) (lf 1220741) (lf 1220741)) (node (lf 11437512780695877238806) (lf 1044943974328483848) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 936857585284857894) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 103914654638221) (lf 8265123224305089069100) (lf 103914654638221) (lf 103914654638221)) (node (lf 7084410014100092207262) (lf 101164465717260) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407076245678) (lf 15570960568) (lf 131407076245678) (lf 131407076245678)) (lf 109960223064104))) (node (node (node (lf 13221666949) (lf 1117002667811340360) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 9150566950839874437184) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044949476249747592) (lf 8191246163922941165590) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3424531)) (node (node (lf 1695879) (lf 8264979100320919928860) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1044919785072312328) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882121) (lf 936857584882204704) (lf 66526426882121) (lf 66526426882121)) (lf 3309887)) (node (node (lf 12416376981) (lf 1117002666804314152) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 7231790286609372577804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589553824) (lf 855785096081817648) (lf 140752589553824) (lf 140752589553824)) (lf 3424633)) (node (node (lf 6375858207) (lf 8265006136212335362102) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171361) (lf 999876089399148556) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121147495) (lf 114361960693822) (lf 8121147495) (lf 8121147495)) (lf 819749693805658123))) (node (node (node (lf 9740205152083120300038) (lf 126452897726550) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 10994520702001000833034) (lf 9150620998433449492552) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731147) (lf 6493992588950267789338) (lf 7449731147) (lf 7449731147)) (lf 3375389)) (node (node (lf 14026940557) (lf 1008892084881031196) (lf 14026940557) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 6272640657369000624136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120410684874907) (lf 7010555471708161441828) (lf 120410684874907) (lf 120410684874907)) (lf 3293511)) (node (node (lf 85232590831888008332066826) (lf 7379517379178834346028) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 5903651734897633214476) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135805324288167) (lf 936856486444302384) (lf 135805324288167) (lf 135805324288167)) (lf 3408255)) (node (node (lf 53330676293649) (lf 1116992771199778870) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161584323) (lf 936845489448812564) (lf 14161584323) (lf 14161584323)) (node (lf 25233924184) (lf 127557309087814) (lf 25233924184) (lf 25233924184)) (lf 864791188308672523))))) (node (node (node (node (node (lf 286725) (lf 981884780365135879) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 9150593966940080570422) (lf 10805829789) (lf 10805829789)) (node (lf 42336097181701) (lf 936857584076898324) (lf 42336097181701) (lf 42336097181701)) (node (lf 1153058410315186360) (lf 1044957172628963398) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 221195) (lf 1008926169741606923) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 1035947767908483148) (lf 11611234467) (lf 11611234467)) (node (lf 14027448519) (lf 6494001596149522546714) (lf 14027448519) (lf 14027448519)) (lf 3522845)) (node (node (lf 14027071633) (lf 1116978477548617756) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409680) (lf 936839991085285384) (lf 97318457409680) (lf 97318457409680)) (node (lf 999919527894007962) (lf 855785095276511268) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195211)) (node (node (lf 120407060603027) (lf 7084387488397454164012) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844155546) (lf 7305604284502109274124) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1108016365787996358) (lf 1044943977012838448) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 102263641554955))) (node (node (node (lf 1335431) (lf 981886979388424203) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 1008908577555447866) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 936836693489877014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3162371)) (node (node (lf 6346382602072256233604) (lf 837755296490520604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532857727317475340) (lf 6272523563778688778248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123159329702032) (lf 7305766421785276301338) (lf 123159329702032) (lf 123159329702032)) (lf 3244331)) (node (node (lf 14161240211) (lf 837769590141796392) (lf 14161240211) (lf 14161240211)) (node (lf 837769598262853778) (lf 127555697967112) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6376054863) (lf 855785095410728998) (lf 6376054863) (lf 6376054863)) (lf 3473755)) (node (node (lf 51129237020685) (lf 8265042159511796252716) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592287) (lf 1044926382410612748) (lf 4362592287) (lf 4362592287)) (node (lf 893005) (lf 114362364133444) (lf 893005) (lf 893005)) (lf 1116978477548142599))) (node (node (node (lf 2483200005) (lf 1035933474257109003) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 9150485886046581620800) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614661) (lf 891813891356016662) (lf 114912455614661) (lf 114912455614661)) (lf 3178765)) (node (node (lf 81605370723245044590002182) (lf 7084369465202851627036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1044917586049024008) (lf 3288719399) (lf 3288719399)) (node (lf 48934106587207) (lf 828753601639006240) (lf 48934106587207) (lf 48934106587207)) (lf 3522869)) (node (node (lf 10256777031044682629126) (lf 105558217064488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 999873890375893000) (lf 105015777091735) (lf 105015777091735)) (node (lf 12986944728738600517664) (lf 999890383050309670) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375473)) (node (node (lf 846764701413179532) (lf 9150620983040286703660) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 860289795624386718) (lf 8191210129628363997196) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 24696946736) (lf 127558248497246) (lf 24696946736) (lf 24696946736)) (lf 5771689995))) (node (node (node (lf 319495) (lf 123151745384459) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 1008916274136842312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 999913476552638486) (lf 14698504387) (lf 14698504387)) (lf 3162391)) (node (node (lf 1187857) (lf 8043645193033766928412) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 936836692550352904) (lf 12819226791) (lf 12819226791)) (node (lf 1549304248956297288) (lf 127557308776480) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3473729)) (node (node (lf 12416360585) (lf 123151745466408) (lf 12416360585) (lf 12416360585)) (node (lf 12953526455) (lf 8191020978444014092300) (lf 12953526455) (lf 12953526455)) (node (lf 1605796) (lf 101166881636400) (lf 1605796) (lf 1605796)) (lf 3187075)) (node (node (lf 10671579287) (lf 8265042165009354391606) (lf 10671579287) (lf 10671579287)) (node (lf 7121298999747529801888) (lf 8191029990041315360788) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 974903) (lf 936857587298123844) (lf 974903) (lf 974903)) (lf 900814488306286603)))) (node (node (node (node (lf 548875) (lf 1008906378532012043) (lf 548875) (lf 548875)) (node (lf 15100813471) (lf 864793388808405050) (lf 15100813471) (lf 15100813471)) (node (lf 1614019) (lf 999913476418420756) (lf 1614019) (lf 1614019)) (node (lf 893021) (lf 15570960472) (lf 893021) (lf 893021))) (node (node (lf 1269899) (lf 1117012563415990362) (lf 1269899) (lf 1269899)) (node (lf 12550791339) (lf 1117019159478976588) (lf 12550791339) (lf 12550791339)) (node (lf 14966972619) (lf 7010528444612839030810) (lf 14966972619) (lf 14966972619)) (lf 3277089)) (node (node (lf 1812111379) (lf 9150593952646429409308) (lf 1812111379) (lf 1812111379)) (node (lf 450611) (lf 828759097586614280) (lf 450611) (lf 450611)) (node (lf 6510321741) (lf 127555698196516) (lf 6510321741) (lf 6510321741)) (lf 3391821)) (node (node (lf 6862900449933387776138) (lf 8264979109117012951084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 8191048000041778364428) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365720617126) (lf 127557308907568) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 774704900767711243))) (node (node (node (lf 1597579) (lf 1035930175722176523) (lf 1597579) (lf 1597579)) (node (lf 6644097059) (lf 1035930175722405946) (lf 6644097059) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 6493992586751244533782) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3260675)) (node (node (lf 774704907278172292) (lf 981870486713860124) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 95119232770189) (lf 1044912088490803208) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 8191246166121964421146) (lf 5839151123) (lf 5839151123)) (lf 3440941)) (node (node (lf 1946329093) (lf 100061329932328) (lf 1946329093) (lf 1946329093)) (node (lf 20669825044) (lf 936853185225015304) (lf 20669825044) (lf 20669825044)) (node (lf 123710025195679) (lf 114361558679590) (lf 123710025195679) (lf 123710025195679)) (lf 3211615)) (node (node (lf 10478164982626875768844) (lf 981879282807177260) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691405495) (lf 8191120057635816423436) (lf 106115691405495) (lf 106115691405495)) (node (lf 909415) (lf 108863999901766) (lf 909415) (lf 909415)) (lf 100059182333959))) (node (node (node (lf 10000343173) (lf 109960223178824) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 1116998268757835840) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147913) (lf 7305766419586253045782) (lf 128106595147913) (lf 128106595147913)) (lf 3162383)) (node (node (lf 1433745) (lf 8043600157037493141532) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 6493947543058389352456) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470535) (lf 855785095008075808) (lf 52232641470535) (lf 52232641470535)) (lf 3359035)) (node (node (lf 10671546515) (lf 1035933474257109032) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 5903624713299868942348) (lf 105015642841255) (lf 105015642841255)) (node (lf 141302345490641) (lf 909828291207708714) (lf 141302345490641) (lf 141302345490641)) (lf 3482023)) (node (node (lf 4228128799) (lf 8264979114614571089974) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 1044943974596919308) (lf 175926223028256) (lf 175926223028256)) (node (lf 1666396739890462770) (lf 936856487383826494) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123151745089547))) (node (node (node (lf 1368199) (lf 136348502523980) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 1008916274136924232) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124496039062568972) (lf 1071939182068957206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3293463)) (node (node (lf 2214731785) (lf 900805693153017884) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622121) (lf 6493992579054663139336) (lf 35737416622121) (lf 35737416622121)) (node (lf 12765570287955625000986) (lf 6272640672762163413028) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178821)) (node (node (lf 101165808402580) (lf 1035947767908483112) (lf 101165808402580) (lf 101165808402580)) (node (lf 136352328261814) (lf 6272568601973985820684) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400242012121219142) (lf 7305766433879904206896) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3416479)) (node (node (lf 14966579351) (lf 981884780365316150) (lf 14966579351) (lf 14966579351)) (node (lf 9445602263833815416992) (lf 693635712381304852) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16712130791) (lf 127557309071428) (lf 16712130791) (lf 16712130791)) (lf 981879282806915083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864793387331960843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 9150449853951027707962) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 5903651740395191353366) (lf 1630279) (lf 1630279)) (node (lf 7449862207) (lf 127558247759960) (lf 7449862207) (lf 7449862207))) (node (node (lf 42333143932933) (lf 1035951066443415563) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055131685) (lf 1117019159478976598) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 7305703371390492999706) (lf 16040845519) (lf 16040845519)) (lf 3227943)) (node (node (lf 10134659219) (lf 864785690750451752) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 936845488643506184) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 999913477492162596) (lf 53332690034775) (lf 53332690034775)) (lf 3408215)) (node (node (lf 1286173) (lf 864785692227010604) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 936836692818788364) (lf 12684992669) (lf 12684992669)) (node (lf 16712016073) (lf 891817192172601406) (lf 16712016073) (lf 16712016073)) (lf 837755296490422283))) (node (node (node (lf 7158066364012550996100) (lf 105562176667712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 9150566947541339553850) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 6494019608349008805910) (lf 1646665) (lf 1646665)) (lf 3482023)) (node (node (lf 647185) (lf 6862963500321660567580) (lf 647185) (lf 647185)) (node (lf 103915460010125) (lf 5682272789415183171592) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 999913476821073946) (lf 14698569923) (lf 14698569923)) (lf 3178801)) (node (node (lf 10537312403) (lf 900822184887795752) (lf 10537312403) (lf 10537312403)) (node (lf 65425170161687) (lf 936856483759947784) (lf 65425170161687) (lf 65425170161687)) (node (lf 1008928926708908190) (lf 1071957877524906022) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408225)) (node (node (lf 103914386186389) (lf 981879282807259180) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372703) (lf 891813890684928012) (lf 106115691372703) (lf 106115691372703)) (node (lf 7449927759) (lf 114362766786634) (lf 7449927759) (lf 7449927759)) (lf 105562176487464))) (node (node (node (lf 11074117765) (lf 1008916277022687304) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 1116998268757917760) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107132035209) (lf 1044939577221431318) (lf 128107132035209) (lf 128107132035209)) (lf 3293455)) (node (node (lf 1695883) (lf 7379535384781250838556) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 936833394015420424) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038389123694614) (lf 936853186835628064) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3506491)) (node (node (lf 819742003734659206) (lf 981894675969933352) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 6493920523659648335884) (lf 135802505322663) (lf 135802505322663)) (node (lf 140752589668560) (lf 127555698245674) (lf 140752589668560) (lf 140752589668560)) (lf 3252619)) (node (node (lf 6375596059) (lf 864791189114060854) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 114358605250572) (lf 106115691389105) (lf 106115691389105)) (node (lf 16510501042) (lf 8191246185913173721150) (lf 16510501042) (lf 16510501042)) (lf 136348502523944))) (node (node (node (lf 9740061023700435124228) (lf 119852807929867) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 9150566955237920948296) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 936836693758312474) (lf 1695823) (lf 1695823)) (lf 3244315)) (node (node (lf 9731940489) (lf 9150485866255372320796) (lf 9731940489) (lf 9731940489)) (node (lf 4362477609) (lf 936838891573641224) (lf 4362477609) (lf 4362477609)) (node (lf 122610245066955) (lf 7305658340891777351716) (lf 122610245066955) (lf 122610245066955)) (lf 3211591)) (node (node (lf 1269787) (lf 1117019159478976552) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 936831195260567564) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407277777095) (lf 8191210149419573297200) (lf 131407277777095) (lf 131407277777095)) (lf 3539325)) (node (node (lf 53328528793629) (lf 981884780365398070) (lf 53328528793629) (lf 53328528793629)) (node (lf 6644359235) (lf 936838892378947604) (lf 6644359235) (lf 6644359235)) (node (lf 2039929) (lf 1044946177512521798) (lf 2039929) (lf 2039929)) (lf 1116987273641295883)))) (node (node (node (node (lf 1335429) (lf 102263641784378) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 8265042167208377647162) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 7305604289999667413014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17249018081)) (node (node (lf 81000834017446539126980612) (lf 1117019159478976523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 9150621011627589025888) (lf 59926403964965) (lf 59926403964965)) (node (lf 1008921229322158224) (lf 891813891624452122) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3424553)) (node (node (lf 10403111059) (lf 981879282806915112) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 882806691161735176) (lf 12282388643) (lf 12282388643)) (node (lf 6510338127) (lf 828759099599880230) (lf 6510338127) (lf 6510338127)) (lf 3342681)) (node (node (lf 15944730714125) (lf 9150449846254446313516) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 828753600296828940) (lf 4362592315) (lf 4362592315)) (node (lf 1949866) (lf 999903583229689918) (lf 1949866) (lf 1949866)) (lf 85767678558219))) (node (node (node (lf 4630585349) (lf 981890277923356683) (lf 4630585349) (lf 4630585349)) (node (lf 801734203301724323) (lf 900825483691229248) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 48933166948361) (lf 8191147084731138834454) (lf 48933166948361) (lf 48933166948361)) (lf 3227913)) (node (node (lf 385031) (lf 8043555121041219354652) (lf 385031) (lf 385031)) (node (lf 846771849111306380) (lf 6493929528659879837704) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1720468) (lf 6125057710773940551712) (lf 1720468) (lf 1720468)) (lf 3391797)) (node (node (lf 10537312389) (lf 1008908577555300392) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091763) (lf 936859782294880264) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690051105) (lf 8191246172719034187814) (lf 53332690051105) (lf 53332690051105)) (lf 3539297)) (node (node (lf 720662262378037388) (lf 8486484153190006341676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299327662) (lf 127555697999884) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7449976881) (lf 130855843856494) (lf 7449976881) (lf 7449976881)) (lf 109955994943499))) (node (node (node (lf 13221798021) (lf 1117002668079775816) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 9150593972437638709312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1044943975268007958) (lf 1663051) (lf 1663051)) (lf 3178773)) (node (node (lf 1433759) (lf 9150422815860589019164) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 6051252706886319079432) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 8191246169420499304480) (lf 66526963769417) (lf 66526963769417)) (lf 3350935)) (node (node (lf 10805764233) (lf 119852807847976) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925142) (lf 7305577262904345001996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15637979301) (lf 882806693846089776) (lf 15637979301) (lf 15637979301)) (lf 3449251)) (node (node (lf 10805829787) (lf 8486367065097252634678) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 127552744783884) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121147479) (lf 999913479236993086) (lf 8121147479) (lf 8121147479)) (lf 837764092583575563))) (node (node (node (lf 13490069641) (lf 126450683002891) (lf 13490069641) (lf 13490069641)) (node (lf 10994520702000933650442) (lf 119852807929932) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 7305649328194964455450) (lf 6375989319) (lf 6375989319)) (lf 3391773)) (node (node (lf 10805715081) (lf 1035913683047907356) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 6494001586253917896712) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060489244874) (lf 7305703376888051138596) (lf 122060489244874) (lf 122060489244874)) (lf 3342663)) (node (node (lf 85232590957989897410068490) (lf 819749695282135084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 6125012663782550487052) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608413863) (lf 882802289893998640) (lf 128108608413863) (lf 128108608413863)) (lf 3441023)) (node (node (lf 10625612834976808796176) (lf 8265123229802647207990) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624729795) (lf 855785094202769428) (lf 13624729795) (lf 13624729795)) (node (lf 141303956299961) (lf 1071971073811923014) (lf 141303956299961) (lf 141303956299961)) (lf 900819990092513334))))) (node (node (node (node (node (lf 548869) (lf 981884780365135883) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 9150620988537844842550) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953832472922519257092) (lf 8191246162823429537812) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140754200477880) (lf 1071984267951456326) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 352267) (lf 1008926172627337306) (lf 352267) (lf 352267)) (node (lf 12550774955) (lf 1117012562409111628) (lf 12550774955) (lf 12550774955)) (node (lf 14966989007) (lf 828753601236353050) (lf 14966989007) (lf 14966989007)) (lf 3178785)) (node (node (lf 14027202705) (lf 8265123215508996046876) (lf 14027202705) (lf 14027202705)) (node (lf 105564995960976) (lf 747672310840082440) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321755) (lf 891813892295540772) (lf 6510321755) (lf 6510321755)) (lf 3244363)) (node (node (lf 120409073885339) (lf 7379535393577343860780) (lf 120409073885339) (lf 120409073885339)) (node (lf 846779546229620890) (lf 7453178237092054122508) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1108016365787996326) (lf 8781541988576371720240) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 105562176487435))) (node (node (node (lf 1597575) (lf 1008908580172857402) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 1116994970222952506) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 8191075027137100775446) (lf 113812943986883) (lf 113812943986883)) (lf 3187075)) (node (node (lf 702640716170477700) (lf 900805692213231644) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068532859376786243596) (lf 6493884492663606050824) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 855768597501820954) (lf 1728595) (lf 1728595)) (lf 3309867)) (node (node (lf 7748434236364146507923) (lf 864791188308672552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20669939748) (lf 1071957875511640072) (lf 20669939748) (lf 20669939748)) (node (lf 6376054815) (lf 882806693175001126) (lf 6376054815) (lf 6376054815)) (lf 3490139)) (node (node (lf 10478164982626875818004) (lf 8486403088396713525292) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4228341815) (lf 7010528436916257636364) (lf 4228341815) (lf 4228341815)) (node (lf 892973) (lf 107764488273988) (lf 892973) (lf 892973)) (lf 1116978478555529244))) (node (node (node (lf 4630683653) (lf 1116998269764829248) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 105558888251456) (lf 11611185285) (lf 11611185285)) (node (lf 128106595147973) (lf 114361558548502) (lf 128106595147973) (lf 128106595147973)) (lf 3195149)) (node (node (lf 1187979) (lf 7379517370382741323804) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 6051225685288554807304) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 936839992695898144) (lf 52232775721031) (lf 52232775721031)) (lf 3359031)) (node (node (lf 10256777044238822162438) (lf 105558888153128) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 127552476348424) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 1044957170481479718) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3408241)) (node (node (lf 1302559) (lf 7379535399074901999670) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 7453376395475658784780) (lf 1581121) (lf 1581121)) (node (lf 974899) (lf 1071978769453793374) (lf 974899) (lf 974899)) (lf 119855827861544))) (node (node (node (lf 581639) (lf 123154631229516) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 1035937872303718472) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 1071971070590697494) (lf 981897982089117834) (lf 981897982089117834)) (lf 3211543)) (node (node (lf 1140957193) (lf 8265006121918684200988) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 1044923083607244808) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1071971071261786144) (lf 1794139) (lf 1794139)) (lf 3506497)) (node (node (lf 12416458889) (lf 126450683002920) (lf 12416458889) (lf 12416458889)) (node (lf 136902151184567) (lf 1044916486805815308) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 999900284157935664) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 12819095707) (lf 8486403093894271664182) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 828747003763834900) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798679) (lf 936859786321412164) (lf 7986798679) (lf 7986798679)) (lf 94563100622859)))) (node (node (node (node (lf 286739) (lf 1035927976698888203) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 8043645209526441345082) (lf 10805813393) (lf 10805813393)) (node (lf 1646789) (lf 127557308678164) (lf 1646789) (lf 1646789)) (node (lf 25502253148) (lf 130855843250264) (lf 25502253148) (lf 25502253148))) (node (node (lf 1400971) (lf 1117012562409111563) (lf 1400971) (lf 1400971)) (node (lf 12550758563) (lf 1117012562409111638) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 7453250302382673575962) (lf 16040714443) (lf 16040714443)) (lf 3195173)) (node (node (lf 1812127763) (lf 9150620974244193681436) (lf 1812127763) (lf 1812127763)) (node (lf 483379) (lf 7010555456314998652936) (lf 483379) (lf 483379)) (node (lf 6510321693) (lf 1071957877390688292) (lf 6510321693) (lf 6510321693)) (lf 3457357)) (node (node (lf 8043492070650799079562) (lf 9150422824656682041388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 1044919785340747788) (lf 12685107357) (lf 12685107357)) (node (lf 16712016103) (lf 999895880608448560) (lf 16712016103) (lf 16712016103)) (lf 819740903148535836))) (node (node (node (lf 1335443) (lf 1116994970222805003) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 1116994970223034426) (lf 3422904355) (lf 3422904355)) (node (lf 1035937878814244998) (lf 6494001593950499291158) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3285391)) (node (node (lf 139275) (lf 1008892084880736284) (lf 139275) (lf 139275)) (node (lf 103915728511141) (lf 5682263782215928414216) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794259) (lf 1044943975536443418) (lf 1794259) (lf 1794259)) (lf 3457325)) (node (node (lf 1243008891726479364) (lf 981884780365135912) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1499191) (lf 855758701897170952) (lf 1499191) (lf 1499191)) (node (lf 123160269373646) (lf 101166210547750) (lf 123160269373646) (lf 123160269373646)) (lf 3318163)) (node (node (lf 88521223397525) (lf 1008900880974053420) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405487) (lf 8781415867995595816972) (lf 106115691405487) (lf 106115691405487)) (node (lf 7449927727) (lf 999907981276201030) (lf 7449927727) (lf 7449927727)) (lf 100064618266664))) (node (node (node (lf 11074084997) (lf 109960491614280) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 981890277923536960) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035269) (lf 936853186164539414) (lf 128107132035269) (lf 128107132035269)) (lf 3211535)) (node (node (lf 1695889) (lf 8264961085922410414108) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 828747002958528520) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 891813892027105312) (lf 47834326425623) (lf 47834326425623)) (lf 3391803)) (node (node (lf 12282159251) (lf 1116998268757737512) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 6051198665889813790732) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025113761) (lf 114361558712362) (lf 123710025113761) (lf 123710025113761)) (lf 3539313)) (node (node (lf 6375612447) (lf 8486340043499488362550) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 8781541968785162420236) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2023635) (lf 882809986475393086) (lf 2023635) (lf 2023635)) (lf 123154631229480))) (node (node (node (lf 1630343) (lf 136347495530507) (lf 1630343) (lf 1630343)) (node (lf 1333091880732508196) (lf 1035937872303800392) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12249124504285601153036) (lf 1071984264730230806) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3326231)) (node (node (lf 3288473609) (lf 8043681221830785957916) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 828752500516749320) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765570287955624935450) (lf 6494001601647080685604) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195205)) (node (node (lf 101165137297544) (lf 1117012562409111592) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531963) (lf 6493929530858903093260) (lf 1531963) (lf 1531963)) (node (lf 13208400242012121219110) (lf 7453340386469849055280) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441021)) (node (node (lf 14966841503) (lf 1008906378532192310) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 828750302298767380) (lf 4765294659) (lf 4765294659)) (node (lf 16712130743) (lf 1071971073677705284) (lf 16712130743) (lf 16712130743)) (lf 1008900883591462956)))) (node (node (node (node (lf 1106053) (lf 900822189115768890) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 900822185156345914) (lf 123705863938193) (lf 123705863938193)) (node (lf 47834058006599) (lf 6272586621870053474326) (lf 47834058006599) (lf 47834058006599)) (node (lf 210014640652382) (lf 130857453863000) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 42334217805837) (lf 1117015861950873696) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 8486511200076538052698) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 792718202718519322) (lf 123709085573321) (lf 123709085573321)) (lf 3260711)) (node (node (lf 10403094675) (lf 900814488306286632) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 792708307113869320) (lf 3959840803) (lf 3959840803)) (node (lf 6510338139) (lf 999889283538681892) (lf 6510338139) (lf 6510338139)) (lf 3178841)) (node (node (lf 18143888236565) (lf 8043645201829859950636) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787617948) (lf 720652912099065868) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 136355080093896) (lf 909831590682116158) (lf 136355080093896) (lf 136355080093896)) (lf 864776894657298443))) (node (node (node (lf 872488965) (lf 105558888153099) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 8486511182484352008250) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 7010555464011580047382) (lf 48933166964805) (lf 48933166964805)) (lf 3383707)) (node (node (lf 90119) (lf 7084324429206577840156) (lf 90119) (lf 90119)) (node (lf 846773498580123812) (lf 5903633718300100444168) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569875) (lf 127557308727322) (lf 14698569875) (lf 14698569875)) (lf 3244337)) (node (node (lf 10537312389) (lf 102259682132008) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 936857583271591944) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269275294) (lf 8191210143922015158310) (lf 123160269275294) (lf 123160269275294)) (lf 3440993)) (node (node (lf 103914386186381) (lf 1035922479141011500) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309487) (lf 909828289194442764) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040911055) (lf 13960151128) (lf 16040911055) (lf 16040911055)) (lf 105557411561483))) (node (node (node (lf 13221601413) (lf 1035937874518523976) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8265123235300205346880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936859236700815496) (lf 936856484699471894) (lf 936859236700815496) (lf 936859236700815496)) (lf 3326223)) (node (node (lf 1302663) (lf 837755297698627612) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 693629115311538184) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348809) (lf 1044939577892519968) (lf 53332287348809) (lf 53332287348809)) (lf 3522875)) (node (node (lf 10805764245) (lf 1008916274136809512) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 828743704692031500) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709957996704) (lf 7453340383171314171946) (lf 123709957996704) (lf 123709957996704)) (lf 3375481)) (node (node (lf 4228112407) (lf 864791189785149494) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 999913475881549836) (lf 106115691389089) (lf 106115691389089)) (node (lf 2023543) (lf 1044943977952362558) (lf 2023543) (lf 2023543)) (lf 136347495235595))) (node (node (node (lf 9740205138888510980100) (lf 123154362794070) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 8486511190180933402696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 720660608680460314) (lf 5302214727) (lf 5302214727)) (lf 3277083)) (node (node (lf 10805715085) (lf 85767678951452) (lf 10805715085) (lf 10805715085)) (node (lf 3288670225) (lf 738665111585325064) (lf 3288670225) (lf 3288670225)) (node (lf 122610245066907) (lf 747687704002871332) (lf 122610245066907) (lf 122610245066907)) (lf 3227975)) (node (node (lf 50031738724379) (lf 6863008545114027376684) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 8191029985643268849676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407277777063) (lf 1044939578966261808) (lf 131407277777063) (lf 131407277777063)) (lf 3359103)) (node (node (lf 53328528777233) (lf 1008906378532274230) (lf 53328528777233) (lf 53328528777233)) (node (lf 13356277955) (lf 828753600833699860) (lf 13356277955) (lf 13356277955)) (node (lf 206716307161176) (lf 114362497564742) (lf 206716307161176) (lf 206716307161176)) (lf 837769590141796363)))) (node (node (node (node (lf 1597573) (lf 102260353220619) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 8486403096093294919738) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 936833394954944534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17249018049)) (node (node (lf 81000834017453136398098442) (lf 1117019160754192486) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 5460866824533992112136) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791167120) (lf 909828290133966874) (lf 114912791167120) (lf 114912791167120)) (lf 3457321)) (node (node (lf 12013723795) (lf 1008900880973791272) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 891813890416492552) (lf 12282388627) (lf 12282388627)) (node (lf 6510338079) (lf 7305703377987562766374) (lf 6510338079) (lf 6510338079)) (lf 3359067)) (node (node (lf 18143888187405) (lf 900814488574951468) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 7453232280287582666764) (lf 35738356211743) (lf 35738356211743)) (node (lf 15973564586) (lf 127556101013566) (lf 15973564586) (lf 15973564586)) (lf 981870486713761803))) (node (node (node (lf 1409392645) (lf 981890281211904064) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 900825484362317888) (lf 1351717) (lf 1351717)) (node (lf 1477229061188665412) (lf 1044931880639922198) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 3260681)) (node (node (lf 385055) (lf 8264916049926136627228) (lf 385055) (lf 385055)) (node (lf 846773498580074636) (lf 7010438362724686807048) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14094467220) (lf 6493992592248802672672) (lf 14094467220) (lf 14094467220)) (lf 3424565)) (node (node (lf 1237015) (lf 1035930175722176552) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 114358336815112) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690018337) (lf 1044943976341749798) (lf 53332690018337) (lf 53332690018337)) (lf 3424615)) (node (node (lf 846764701413228692) (lf 9150566939844758159404) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864796144299327646) (lf 7305766414088694906892) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 24696963180) (lf 122058139484248) (lf 24696963180) (lf 24696963180)) (lf 109960491499560))) (node (node (node (lf 1105927) (lf 9060401228) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 9150620994035402981440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175202411205714526218) (lf 8781541974282720559126) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3195157)) (node (node (lf 1695903) (lf 7379562406379015110684) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 6125039683181291503624) (lf 11745452199) (lf 11745452199)) (node (lf 1549291054346977352) (lf 1044943975939096608) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3375425)) (node (node (lf 12416458903) (lf 123151745384488) (lf 12416458903) (lf 12416458903)) (node (lf 9076626847213796245654) (lf 7453151215494289850380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1900740) (lf 891813893100847152) (lf 1900740) (lf 1900740)) (lf 3473785)) (node (node (lf 10805829783) (lf 900819986133090358) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 1044957168736649228) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121147447) (lf 999903577189843006) (lf 8121147447) (lf 8121147447)) (lf 864785690750451723))) (node (node (node (lf 900799099506311300) (lf 126453166162006) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082665643) (lf 126450683002956) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 7453223280784909303834) (lf 7449731143) (lf 7449731143)) (lf 3440925)) (node (node (lf 11879456905) (lf 1116978477548535836) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 828753600028393480) (lf 106114751766673) (lf 106114751766673)) (node (lf 122060489244826) (lf 936845490522554404) (lf 122060489244826) (lf 122060489244826)) (lf 3424585)) (node (node (lf 102815008792731) (lf 8043600165833586163756) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 6272586616372495335436) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805726941383) (lf 936857585955946544) (lf 135805726941383) (lf 135805726941383)) (lf 3506559)) (node (node (lf 10625756950164884652048) (lf 8486484158687564480566) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 101165002588180) (lf 14161600707) (lf 14161600707)) (node (lf 136905775456441) (lf 999907975236354118) (lf 136905775456441) (lf 136905775456441)) (lf 100060658843659))))))
set_option maxRecDepth 524288 in
private def p29375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe844694f8d85ba0c1a331c7430cc53e2e0438f1e9f131bcc31c4f878e9e1bac37483d09f0b19cc37a4f8380da11242be84309f033d1c1004f7f87e61182778cef101893b4e1658ed29efb041c7794f7b8dea1c163b387049de7023c16b80e28c9b0184062864d0eca18e403c80051da91bde0628ef302891946062864d0ca21d943aa86390dee01dc003841c9ef301b416c80e29eef033c07083049eeb121c29c469986661a627b9c3331e3d3dc606783068d4b18f43524f6f818a194431e80788caf195c0624f6d85260c127b5c64d01893b5676a82529ed30e744924efd80c209a401d80748d6f18f435b4edd81da09ac162869980c23bf4397869904a2003c0028edc9dfb0184320866d1df93bc677882549ecf19a433a4ee3802a031477186288d4f1cbc3534f6584660aea37ec6dd0df93bbe77780c4855b01541568f6384660922327c64f01893d8607c83009ebf3c8c0fe4677846219da792c0591e493d7631e86489eb7043c0a1427786e609da7acc507095214542764f5783ce3d5616d83c09e8b03747a24f53810e09da7a8c26f0d3e1d7a7a7c2ef07a13d3608183df1e813d2e1ce83ca9e931dec367c76d0d9d199633287650cba04ba7a3c6690d153d1606583069e87040c183442b80de12141fb842a8c971a9c397864a9e830b641834f3f843e156a79ec2d904b93cee2fc8f398c1e1d643b6876a9e6f1b0434fc74d0d3d3cd62ec85f89e671dec390c76d0e413cc62c785609e5f0bd41e5475b8eba1d6a32ac65501893ab618783288d9b3ab43664f2d8bc6146c30d4f2b861e0c9a794c1e707893ade18a83a706ed1dde3bc87771d6d3c9e24480e28d2303d43484f258462092278ec30f1e3916d603286530d2e03142da82568d4709e40628ee30d451a863b286a08d2b1d5434a4f238d1618f63aa863c9e2b01941358f149e43084c29a4f1f80c60314779814a9e3b0c9c74e83769e371de43664f19864e3c5e75a85f89e2b00e403a46478ece191a789cec50c3518de31b87770c353c0e043806504523c0c13c8f118d263c3e3b386a29de33bc434a4f0d80ca3c0a777c64d0eca1912348c08b00960292318c04b009a070a313c6910d32189c31886390df63bba785c65101893bbe77780789e13031420f86511e0f1d5437b4f058d321cbc37d4f038452094a780c3f309a2109277fc10f0c5d3bf603a800302853bee0278e669df3024477bc48301c53bd677980c48c5f18bc06246698eaa19a2779c6691de31d54328462f8c5e194a35cc6310d713bbe003841e9ddb1d943324eeb80c600ec0768ee980ea3b460628ed10c7119de172806d06860972335c7430ced18be317866b02853b6676c86909dcf07440a14ee58eca1a42339c7670ce51bce3b286f29dc71d9c3274ee18d0e07fa0c8c08d03213b7e33587430d2d3b760a180751db7199476cc7650c71197e3b3865e9daf18c434c4ed58d3203143188654832702340c94ed3845209420c9c11d03251ad617d80c50d6a3b463b2864c9d9f032c06683c49d9b01b4172823104bd1d2e2e086358c6a1d2a71ace350bed3b2e03783f7085d3b2600f80330491394e0288e529d8f1864762c7770c6e1da63b4860e9d87103c25d4ec1811a064a71bc4910a710efe2ec8e36877b0efc06e83bc9d7f137439b4e9d9d3a1b3275ec2390ba93aee2c986029d7304a40b54eb78bb2186a749ce930d993ad63ac86bd8eda1af2319c75b0c661b8c1e54eb3820a0882752c4af0979151e30785471d4a1daa758c5ef0c3e0d9c3034eaf9ce600d2756c6370dbd3aae2f2861a9d531b7c363c7790d8d3a9e07085369d4b1db439a4ea3841e3a8609c81be8d7f1afc1e686330dc53a7e3bb8e9d8ef21aea74dc3291ceb183c73a86be9d33135c20c8e029d2f0c3412683368ea71d4c2e64e958e4e1cec36a471f8ef21c7a749c7790ead1c4e3bc87129d231d7435f4e8f8c3a180a746c6170b7e1ddc3bc87448e6f17dc252c5430eb61d7439b449b8936033c2524e8b8bca0e8419b4e89846a08cc1c34e5787fa395a743c61d0c153a161c683869d070e443094e8180de10aa73fc6f91cfb1d0c3354e7b885a39e62bc85d49cef035406d80349ceb1d743b74e73846a1752738c06f091610aa609c06f0c0617b42194c07892a038a5f2cc1317ca132c6034e6f83c614c2736c5ed0c1139ae28b85468e571d943954e698192035c1104e6780d2115403f4e658a9e398e24384a29cc303741104e5f80d203fc03f4e5d80d2114c03f4e5b82060f7c1834e5985ba16ea72bc0910916119a72ac5530c25393e31086128a6702441fc8e4e8a5f14cc06f852e9c9712147254e5380d20404228807e9ca3078c2a784870a69393e24184669c9b1214225842a9c97112c2514e498c1e0f2c3b5876d0dc1391e1ca86129c8b0e4c3094e4389d6183c38f87790ed1390611b82909c7f0a8471ec60f0d5e1d343b84e3b8ba6173c0f281e706b9125e24b849901c538e62ec858d0b5638de2fc86191c6b1d5c719c7790eed38c62e78e2f8c3a38b61b486069c5704940c74e2989ba17ea713c4b1096600d2712c5a705e61712711c23705be0992710c5070a2a12a4275446b8b4a14342354e1f9c3e136426d8a409c3f28fc26e8a509c3b38744f084dd13ed387626c84db13c9297652a8a5d09ae291270dc2f30b4e0a8221fc419087d) (ReplayFast.packedGroup 6 0x130a835c6210aa941a618683a10671411609c87a3208a1444434506789e6148443e50658da23a447565063850e3a12822d04520c3176479d505f8742211282ec085010e40da82dc21907cd416639a8542a0af100c25d5055830e13fa277c51709dd414e2d2846ea063143c8185051895e13f2827c187209b12bc27f5039810a021c1c69038842f0e343f94209842e0824071504b827212f2824c2f30545411e1c68612a08b16944345043850e1672820c2a504821f4a81fc38b0c2540f61c7882ca0770a1c1c05039905a40de187837aa06b0224041846ea0673ce42fb502da05a19fa818c085010640be0fc81a8a05b1d6c2fb4f2985c20dfc79446fb80ca1bec7838ed71e16002c129502b811211ec3815029811603dc0715027803609227edc1fd1fb60262812c057014d3f9e0828fe6a047107c7c48078a043078c0828eeea03f018c26887671cfe052a3aec03f00c603a480f875d1dda191280fc19f013140760758469008602723bac0eb08d2010c3ba501b807a10e420f90199f1201da80bc04b014d40560f2811d0319404e27b8e2aa02303fc72ec0511cb9403e0eb83330285403608b81dd035e0632325c2cb0452192a805c30501c2127a804c1070609401e2738530a00b121c29b500389ce14e2800c4af0a053ffe1ff85d49ffb3b7c0a14ffb85b60f547fa43e38ace10ba0ddc1bb07bb0f8c1ee8612837706ec72a83071ff303842504ff7844a3bf476c82509feb041c1834ff3888e10b27f8c06b03d6038a7f7c3d90c253d7603b8f5d01353fb675483ca9fc70f041e1838f1fc53fae16e83049f3301ac7cc4fe9820e127a7f3c54f04413f961b982cd0ce21a847f2800f04f93f961b981d302f13f8e18d838687630ec40714fe185b607bc7c74c0783de301a7efc3ef08393f7608a81549f5707ac0358faa9fb7191c3444fd9806e06647af4fd7892a3e827eac4910865301e1748c069fa712442184fd187ee3f3e2488e809f9b00dc073864a9f970c3c1ba4e678202399a7e4c03700e93f1e2428e809f8b0c9c7e1c6bd0dc20f2a7e0c1451f7f3b7c12b4fbd828a39f400a4fbb890a12727dcc0f7093d3ede06680cb07810ad615a86129f6b0fdc7404fb389a2052a770c7031dc13a2674482489f430ba42dd4f9383de14c27c8c3f708653dfe01282489ed708a477286a104a209f419783bb86de0eea352c6a504f13c160ca812e9e071ba43074f0185d20f02778c0fb0151192e04c864b04f119263248661025d3bae3078edd8dd20f321fdc3fb0ba93b5603a8edb1dcd39ee17483c29c3f1b1c35d4a5d8ea2234e39c854286c31c443a8435986b217441b047799e0a107a3bac08311a51dce0328ed48ee3019477845b585a616d23b7c06f1cf5189e03386268edb072c7754277810e09da3b5c0891efd1d9e23c8f008ecb387c52e475d83963e823aac06f1f251d4e0378f908e9b072c76e474385963c0a3a0c059049101e6030807880eb018403a407780c201da03dc06100f505e6042817884a30194128409d8106027213cc08704f105ee042817a82fb02140be442180ce108220fc067083d0266041809888bf022422f441d80ce1072212c0670849108e033842284af019412b425380ca094a12ac06504a9052e031814a828b018c0a2414780c6051a0a4c0630291050e03181428137020c04d409f8106027a13ec08704f91186044846084f7021c13d473f8eba1d4a089c75d02251cee3ae873e8dff1d7437f46cb8eba1b2a34ec75d0d39196e3b6865a8e1b1db438646ab8eda1aaa33ec76d0cf918ae3aa862a8e331d5438c46618eaa1982381c7651ed518963b286248dd71d9438146e98dd61ba236bc6eb0dad1b1637586c48d671bac35946858dd61a1239cc73b0e711c9e39d87268e231cec38846838e761a0a079c74d01e51cc63a687408e1f1d3438747018e9a1c022e6c7790b991b7636e87308e3b1b7438e46f18dba1bc238dc7430e351a363a1868c8c531d9c31446ef8ece1bba347c7670d1d183e3ba860e8ea31dcc307465b8ed6183a32cc7710c1d18b63b7860e8b9b1d442e641138cb6044a079c65901e5005631680148c5718ac00a46298c520052312c62500293d7e07680611ebd3ec61b981d3059a0eaa769c0651da53b9e08780631dcd3e0e2428f829e7b01b479e4faf8bda3aea726c06f1c99392e0808e4a9f5b041473244678122119a056c08b015902a604580a884bb01b412e426580da0992130c06d04c1097e036825e84c701b41314291811e0a42720c08f1c8110b6037842c82ab01ac0aa40a78116029a052c08b014902ae04580aa80ff01a403f4e2b811a38aa0c7c08d031d0636046818c885f01bc217443180de10c2738c3fd1ce1397e0278e5e9df7040477d4e2380da388a7d5c2e91e4d3d7e7af80749f531b04357c74d0d5d3c560778f149f4f0b1c07883c905f53d1e0e9872f1e8e07f27adc0cd0b751cbe0e9806506663d6a219c06f08651b6633486d88db7078c29b43eb8e5e1b6a1f2c3eb0c220f927d2c51b13691c2636e87088ce31d943384fa3810603ac14f804101313e8608581429f3f03e41834f9d820e0d941834f9b811a07a47c74f9983be038a7cbc0cb019e14e2329c069009e01fa062c65301893e560b083629f27113403f4f91820e12140714f8f820e3bbe24380e291a73bbc04e48c39186)) (q (ReplayFast.packedGroup 6 0x45ce2ec8616a2e30ccc1688ef4a2df137426b8880a1670e3c1e04b1983a242ca584c7590d7a0c9a57cc06d00d22c2457c826716311926324809aa297004c00290228ddf0e3c8a5440988121bbc31d516d8a0e3c4a302c5ef06ce18127e2c30d1f8945ae17a83d0a2d3132c614501b87de406a8b3c06f00da01a4581916599ea09b468f5159895e14c28a3c4d70f8538668a3858f1c32135c8ac51478b1e16548a3516384ce09a458b516181ae01bc0358c631bee0ccc2b58ddb1cf6383a8afc3071b11455e1cc83629c33202c1268892866345548ab836b1c3201b46a2806b18d2382c1988b3922ae036406b836922be1ebc19983c31bbd457e135915d9fea363a70cc06b1c32319406d80c9094138668ab836b00da01bc19884cb1a7a37e459c915701b2035c1b48e190f5e0ccc1e18dd49c3301b40378d3d01b209ac69bcff51b052ce6037806b00d22d1456184cb16710cc68ab80d901ae34dc198836b06d20f0c70c88008663455c1b5806b22ae036406b883506620da41e188010742314a198c83522ae34dc1b487c3100209ac134833306623f1269bc0d901ae01b41b58369106a0f0c40083a11a6d455e8aa9156a2b701ac03780db0192128c7058c651bf210ec265884ca2af01ac037806d1b7e36e46d78c4b1a62132c8ab85ed0bde456643d8801049a1f0a8abcdbf00de36bc0358c4b09960364303861f106a3fd43e182f51acd455606d80d70a6d3866035806915860ccc5984d479a8e38142b58e18a083410439951538b5a185a8a8c3a11d56453e1e5914d8dd21e028a5c187037d452606c80c9060d33e6135826919f1451e3fe824d10ad4516037806d0b15450e1358d5ea283036c06484a2a27f0b143b946278c4e094a89ec123023206fa89dc38d070544e61f78437083944de1698252a26b007c013802d006644ce71384be9cef39dc2165131892610b2665c57d217d3326665826b199144be1fc8466a25b0b240758f0a89ef13dc760512b9d7a0972894c38f0c25449e274817ca24b0744087814aa24713e472b51218596095a88fc12102a94476273819506de05dc0c88ad4a237075c0a5511981ea01fa88bc41300b215920dac1b51139417e1c5905ea22b01ac034821f02d5444e036825f0056038a888c5db0bed443e3108e82a21b171c2fc510b83c24232884c1c1037e014c05451078cb21c3c23951058a1a0d84235510387420f32880c057015943fe30f8e828e272bfc69384391a51181630f8604865704a41954459881e1162269c71309a543f62c8855ea1f7024404685009fb307247ec4ee387e63b8a5f7ce330c312f9e5f78be703322d5a87cc7590d7a3ab287bc5df1e7543d619490f38d8a1d8c2fb4fef87c23fba878c08b011e0aea877c6bd21db0c3419450eb8116023409c81c2a1bf0e4c045808d21bd3c661868f18a1d30e9c1df50e78482439673a8f2aa1c703540688091011a14dc28050e18eb21af479550df8432070286ec891200302440469000a1b700640158248a1b3144c75550d78cb2435631a85bea1a70aec06980c7060d43463a58658a19f024404785a0a19b0c3c74d50cb84220f9a864c6350cb12e5e0ce8b96a18f0b7c11b825ea18b0b6485f50c380ae02a2860c23b0ba942fe118825ea17b3bc41ca80a6a17714dc85cc0cb09413dee23b83f3084a3dec23050b7820e12827f9c3f71fe542d623d83f30ad61092859c10f0ded42c604484790e0542be07c82ab015142b60f3837f031942ae2f08618a153040c0f080e2a14f040c0f180e2a14b124c21850a385ae0c12850c485093d427e11982908eef1ddc3ab509d85e6392284dc5c1213318d43af5019a032107284bcf3309d9168e23385a2a12b041407b8b60a12707440878178a123153c24e508f808e04ba846c08f05c2038a845c2e504b94226085810f1695421e0918ec08def018c37b4f67821606740e881791ece0512842c05d0069420e113829b1ea542062f885d4a0ff0b0c113829504f141f607080cf04be007403f507b83ca04740aa47a389161e8a77ac1cb1dea052283cc39904ea0e02184c0f901510c0e18480cd0605419e74886e2a0bf0eb418d8380a07b40f41f650458b5a1702820ce330c2d1f4e10f87d2a07b3f842ad50398e721dfa44ec1170319085e10b9045113a225620788898b2a157a43ec1391d4921a625784ba90b312542dd482d81f61282407c61f0fe70dac30347a387fa10b210bc859208a227410b861d112a1e8c25d84af20ce222443e87210a0e145c26b90588fa7156c2ac83ed1fc20f9a10bc613101e04a404180870fa6085c36086bb0d5e3c6c81c87f30b4e090415242179d5a0cb44168241042d1e8e822889d0106021c43485a520be143428888950f46187472387f3207a1aa4820503da08a227430e8f1b207a184a82fc4030106022443485a506c211c2407c80f10b138c632c86350b89211618686c5064d203e7528889097a419c43e87270e42178c290877f0e6a211430d880f112a141c2a1480f8b9e411444e861d0c0e411444e8e3106d6417c40748458bc6173c822889d09ae225430e8e310c0e203c1b588450742186a833c0850112129c2579067111141de29084f2a08b41144345075895e130281ed05d207941ce1ce8378a08b411483985091d4a2222839cf350eb641c62d2862ca0df061c0e1506d881e) (ReplayFast.packedGroup 6 0x46c27edc48d09f214d27b3c287056d3c562d686190efa1b2c39d83370b9215ba782c2d904bd1a66250845687c315ac89b422d87c21a640358f05087610d41168c629e0b01ac0348435045a2b0271ac19f236d386631c8074955706c40534aa99c6a185a43bc225227d1cf627c818e8dbb072c07886f68aa7067c0748fda8a6339fc21243e187c21a64094806d0aa610ec21c8531232245746a08de9222a45246c480ef1e2a09ac16286391dca15746898ff7044a45822a4c19f032e2e2a298c3e10aa61a6401c810b230604a406b80c900d601a4298854909a237d4333888102d6197c1b58f050441152634c85310dba154c21d83e10216460c094806d00d601a4198816b03e2152439e86e92282350443b8847232a362478a86391dda403c1e6487780da35041ef8d8904d61f5236ec8971e1a0cc2298c43501b6032425186990aa610ec1f0812901b6035c36e84d11c163a9429846dd87c2154c34c80390876042c094806b00d221dc2fd816b0ec207c439c85490a9637d428786648aa71a6403680690dba132c2a9915d160a2aa443b84dd230621dc44083691c32451a554c6990dba154c1f084cb02523a9409480d7019201ac0348023002e21cc0b582130f36063c88e8ad51ece029c554455387c21b7434c84cb025201b403591a903e2450429d85530a9e445441a8aab110212f42e785d31f720f341cc8363074220027dcc6e315f31d6c79a4aab8996042c09480d90bea1f0c27084bd09861c5c2e78eed0c0637d47fa855d15f11b761f0812900d601a40b58069167e1a641f0843501b60324251810b01ae03240348023002e14ec2a78b4503b211f42688df50cde084c36e879b0a52139c0c78ad7033a029c5554e0580d605ba6fac1d909a2051234cc3e100d61a64034812902dd1a668d791ad086a036c064806f00d6459c8d98df51b0230e46bf8d85093a153c2ae8d830d32464a6fac435236646bc1f091ad007246e40858df51f72461478a863b0cbe032400b8f05014d37d68dc80ef025210d406d80c900de01b402f91bd1bf646fc69f8df5058a3c5431c9091237638128dfcea50a6546f601c843500de08b48c2826b1e2a18ec347855d1a222f24112829f048546ee0ec90b0a37301bc21a806b045a31627dcc0db1f7146de14f8098a36746cc1f051b585e60f428d9c1290985459e1ef9148825f042c09746998d3201bc8b391b184d233f28d7c3e1235304a48d44f7f802e3dfa8d6c06f00d210d41168b36a357021c11486288cc3198433a51a980d2469e035816aa34b173c25e4649807e03a432451a386661d328d0c29f0139466e37a91998e0a117a8cacfef2291461e2d683a1215545c6362832c8a9b17742fb43e18a9a01a41f0919122e2461c8cc8b3f2336144c03484c7234221dc0b19194a33701bc0348b36a33301bc035919b230a468c62c8d7f099246628d1c06f1bed46860b18556a33701b4035843b1a82318c8cd8d88a33f17e475a8328a33b03bc13582c50e061bdc31c800300e9466e268919984d61f0a8c9c4c90f85461e0379187180a10ec605518780d22aca1f0c54d07c2461c8c99170a32b14fc572519387b245228c3c6110a2610d406d80d90192128c2ac83dd1fe90f8621a83e1045a45c28c1d19122e301bc8c98dab087636da8aec0691ebe2d0a1f0c61307c245227afc43b1c193c3626888768f0f08a43b9454da3063d7c3c38f0d0a9a464421d91951b6d3c368c18f5f0f0e15340379191232a36aa69ec2cb1e1934de1348ff68d330bac13591668a9b036403786210d3234f48ae854d1a6d457603791491afd34f631080d9087634f42a691491b1134f68ae8e0a8d3310d406d80c900da1a6421d8d3d22e2127c70551718c42036406b806b0aa215346708c630e9a0cbc19983c31bb534f66a2854d1a811a66037806d0d3234f42a691848d330b14135917101de461c0eb8698a30f18748cb87d4a2e301bc0358c5b0a9a31623c3cf5f230601bc0349191166e01a459f919300d2461c036806b086e2c145608b43166a132c2ae8af5232a188430e855122922b9458a82670faa03c402f85d91e6a1d5c71986170c3611fc1e4878722e1465e3bb8f34a32b058c2ad519380d22c828c8c4350459463e2f8836ca27f099c89f518d87220afa8c5c1cb0401462678b90eca30f10d406d80c900d2127c5a0515b830e0c6c1c150f3a1e63ab27afc43501b6035c7af853722b53d7e06d80d700d23d7c29b8b44a2b3456425d4f5f9ebe0cc444b84db10ed4616037806d1a75450621a9140a30710d48c180db01ae3a9429c5183981a08b606d80c9093d08ae116822b0b9946060f8816aa2df1be47838e7d1e1600240a24f5f8a760cc48b78f5f00d2036c064843509462cfa8bfc7a703f2211a7afc435230210ec8bf85fb0eb21d8435e87390a92150c2878f5f047e0cb28afc2d10d313d7e07680db01b20324036806b0946318c6a08d13039600ec134822500ea3d7c31c83c71dca457c0368d4100d6318c162874d22c3094c1979160a2ff460421d843922fe10d419880db019201b42518d411bd2157468982690fa94606198916f086a036c064806f230545fe8bf9180a307128c6fb5181866245bc0378e00a2ff10ec21a80db0192128c706517d8d7a0cb28bdc0371dd145e621d8db0a2ef10e46d25175801a1092324c19f0c91))) (q (q (ReplayFast.packedGroup 6 0x2448879313050e16842ce848f261e4c442e983950122119c01383f9075e0e140bf80e305fa497415d43af875e0ec2989d30f072a061c8d7838522aa301a988c091072a3a141c0817f030e0ebc071802708cd4c3e1ca80a105fe0aea986c5dd10994c2e0c38502a613173c25d4ea1871e3a82983c5e115294c1606680cb07854c0e16d83c2a6030e841e551fd8d8a47f2966d2cd0ed14bfe2f185e513f54bf68a686189d7717b430e8ebaa12f178c29084a9212e185a762c3a11d8a42aa31bc5130c6d4be618692f8a5f741e41e552f9897a04a474d52f789624a0a3bbc5d90eed134e26987568e7f0c342f2873e97df2fbc3a252f58bc612a429090970c354bce1d089fca5e3257c284896aa5df05d40df52ed901e4bae2e7904aa5d31b848da5041a08215127d2c5171f493a7e74f922ea51f145c94751a985e646a2973d2d90b893e1e7c385c4a5cb0bcc71292d907954b8e8338328a5c309342b752df9ffe10ca96ec2f10b854b6e173912aa5b318d437252d781be127296ac2f513214b4e17982f112914b4617885c08deb100c2b2465f8cbe1bd2967c2f321a14b3638f84eca597146c8a9491d85ea2472964c05703854b1e9548502a58b178453752c385e61702960c74720894af695e899905ea247a95ec2f325794afe1779150a57b0bc44a552bb8cb61dec30b5111a50a426488852b985ce097295bc1bf038603dc05452b58c1e1b1419385c720654ace4ad824113514ac617882a09e2b179478a52af85de0f2a010c08d00424a9a956d2a107014aae09c8ea39d46430c0e152a9891a14da953c383070a023c95052a5811a023c1c252a39bba14fc66a52a186420c8c01a529f841e071407a816aa53b14342a1529b8a1a141c4f652998a1a297294bc36b0c15416628a90591c413bfe0318efea52b163c3045293842a0fa2920c13924814a462d68e8ca51f146c527528d8b1e2a5a945d14f0c314a261208326a30714848c15287a1363cd2942c5ad0b7d4a0e2c585872503124c740527f825243d293ec9fd0a1227ba93dce73049113ae25484eaa4f3386c35786e5079549de26e8f38a4eb090491752738bbe40ca938c65b24df1b841e8526d812e11ba935c61f207d1ad616486b4a4d304e426151cb8a1e472a933c3a11e59499693285090a0e2a2a932ca990a1a2a1a931c139098149862548a94a4bf148428b8a92a4b7173c92d525d8366130292dc25b0b19496606f818ea4af04a40d552559ce21622929d25311fe143448652538a22143c5455251a1da493e0948ea4915f1444457524d83f2440a925c4af2493017402c84c0a48f0e84724524585de3922921c31b0bde1752319c6330bf1129625285fa9f8b0e847e252418422071291fc6c50b8e0c9a91ec1f9205d48ee00e8f3ca473146c30b43678bde0d9c1ad52378832136c2fb875f0e6215b291ac5db0bf148ce02a80aca463087c2ac522f861a0c9a916c4010ba945c68b8860ea45705d427f4471812e11c2422c8450c1d48a61c5831b075a0e0a913c5cf09fd489602a80a6a43b0c3490e522389061552817c3a123d50f3e34286e903f20e34742838102ea0e6481783cf01260bac15d522181f6029a90fc3990795487611f8326a4370c6c8404b0996123cd276ecedd0f014866742838103ce063a8f1d1e30bed485e0488e27097612f41fc8135006913ae29084eaa42b178c2908f12a42740e42a1521181be0f0a907c22d10b548361168830a4170b84904c1e7078141663909058a40f040403f5205805e3b02901c3990c35480630e8612a3ff0bac1e851fd8b960c9a8fdc5e5074218628fcc20501c53a4e1ce8f351d263f2a75acead1d6a3cd28fbd15323eb2be43be51f39d3e18628f8c35d23df079408e818ea3db041425151eb8d7e43b28f4c58f23c9479e2c7855ea2a717848a951e58bda16128f1d17d0eb147861cc9196a3bf14846ce51dda24205c28edc2ff057d40de81b8e9d1e551dde3bb85f6a3b3036401a51d78b26161a8eac2470ac942ae2d690aa9deb018c77a51d386ca0d628e8c2f51c61473e16b8306a39b08b43cc51cb83f2069a8e4c51b1d7d471e7a486189e733ce42fd51c583da055271ac0f11c6944b6041912ca38703b40ff50bb890e42ea80fc1d9203d468602091a0a35701948d5512783aa449a8e0c2130ab146f608390a0a1530b6c8545077895241da277c50709dd40d62d2903484ef0b3413b51bb88ee1daa3b3c0670ecd39ae2838e6aa2cb08e48b24fdb83d23f6a39ec1e90e7946e616e8e5aa36f0e8475551b383de39ea85ec0fb21793f9e0f18fe68eab03fc3aa44f783d213da88cc04b2231404e0f490129c830b7c72051b18a0e143443046278ad6189a8d7c4ff0ba60e1a8d6c23104b946a671e82a2a32b38f4152519386360d6a8c8cea510c1461625d85cf0c0d460e2f18616a2cf173c301501985b2098a328c6510002003480c5165867e09828b0c23104c145762e290990bf5452e0778626a293174c1af4edb9db601da210c3ef084144867ee81729f270a547d34627a296189a63bc4951f252e5e11491208a9315245cb8c76a28f17c42c2514181fe0c1a7afcb431ebe37ea27bc12509ed44fe0258455223144de11282d104a1405e07a9016a26307a444e4aa98bb22aa288ec3c507860e2c1c350918aea44c227dc12509f63b027fbd16504d6) (ReplayFast.packedGroup 6 0x4e40c6489381ae008c81f861307260632429c51b10011fae06d802710461fac14385a2904f42642fc47ef95fe15ac58f47cb8fde1f2a405c31507360cda3f7cf0d045a214c3f78591273d1fbe9ce88971e1a224c2d585d10be2202c87483bf250e209c1cc87ef20770e3481d539fa28a3c329cecf0d1f9b01bc0368fcc9e1b224c06d80d90b75224e9ce8897066208b4429939f112616b4037806b0b2a31bc7868e06a73f01bc03685930b114e769ce88930bb617e43ac86bd045a214c2d69287273e3cac9d1c23f2743103c2b2539f8fde410c413528785e2169c943539d845a214c036806f0b2216229cdc40f10d1170e2d685c2a733103c87e53978b064c8a71ac03f1c694a5e30f92969ecf0e347b351a181d646828e0c61d238146f622491bca06b143481a4e2f8bde38ba317c0630c5d1f4e31087d2837703ec0dd4f6b85963daa8b7c06322dd1de62b5877907c14e560e593428d2f1a5c31f8075000a094a58cc08516314e4e2a190390c354e4617f82fd01c54e3e284862ca71b041479352e3a5c64cda2a2c1f90a1e15129c5c5171d55476e05091daa7131674720858ca70f4d3c1825385873a4a2a9c1c08d0122140a9c0cdbf09a236b27f1c5cf0ba2049a010c38f011a023c06880d31fc600829bfc0f501514df6206855ea6f705440b851d981a647629bcc6730c754c1e2ec9306a6ef0e4c10c81c4a6eb17c42c55373895e12cc7605371848a15829b7c31f1d814db669282691635455e01a8183254d18ce8ab863294bb146c52e536b8272084c2ac81bd09ee12f28f9c39d23e63caa9b4c07f02d54d9e1879352a66b090499a50598a0e41629b2c40d22694d8e9b18a310a1228929b1c5070a1a288a9b0c2751f954d7e046808f070d4d7630881c4a6b70e749575205a40a0a429a2c09126894d6629a8fdb26af07bc1c1535587420e744bb5353873a0dda9a8d0050a0149760c2925ca69f0b5c16e859ca69b0b5c14852d781964b5a9a5cd5b17660a7c682534980ba157a9a3c1e71d81409e0179026a68b0fe401a5343821605129a0c40108cd1afe35f8326a67f2c8c6b2826b1a5d4c1e2f19306a67b0b9412f533b836206cc0b950698bca41a299cc4d116314cde1ce83cca66b4abc8338f2aa667366c6df86151b854cc62b58974a65f17c499485d4a64f0e744e35217807201da7b4c5a9054d33e69938f69124d2bbe90b8aef19f233c2137c24104dd4cb61208f2a86bf0d7c09085d4a6530c74994532b80ae3bc298ec1ed02e1485e98e9216906320c42ce4e159bc2185470a5329863e00d269ccd77166609ac69c532787420e9c4995325845a1eea991c2e704bd4676032919ca64314342a5531f873a186c7a48378a63b09b41338afe8303060410281bea6372c946b4931984d634ca98bce27006a04d425e5313838a070c1028ec0a61f174c1ad51c7873a471c1bc49cb873a0e844e552ff873a0dd290bcd1d19f22c328fcc32507f519460338650a27b3cac49941198232046c2ea50e18bb24bfa7e6c58f0bda162a107c20f23f13a7e1b4835a9c73438479a4bbd9d3e47ea418cbbd0ac209142af805d0b420fe4418848f01220e547e693130c26188c71c85ed0b7245142ea8035023244f409181c309fe078c8144e39906216845de855f0ac201741228fcd07f24c4c24780910b76036406e8035030a38e28fac2f522a13f361fc8d9f891e119a5decd9f10620e542ae8bbd23ce188c3094bbd8b42123c2dd8247048a20c42d0848f0122036406e8bbd08ca00d40c284b71c7314dc27f4bbd8b42119c200855d09752c261ce90aa9063168424780911b3e09141238bbd1062157c1fc8467161217c42dc9145262d2c2624785bb01b2485a418c5a1091e367c1d88bbd048e091411f85ab0aba3f342dd90fd072a48040488831241e2c2423293169613119c2009081061638e458483270d821af431a86e10b820f2c2d2839d144d2c265848a549c7347d458482f5064e25bc4b186c50b4a14243074b098bc64c3a418c0911612119498b822d106238e440b5317872a082401a9317030a02840e05317a62e038a584c467080242041858b08a62f0604296803524bb12dc27f4fcd8b42123c1ca86131b3e1574123824501b23f3492e5315a2fa1d1a988c5a51c614c3e526930f14b5497692e8466a61f14842d28e8c9f9b02442328035030a12dc27f85511aa938e61ce83be9b3f0e5415e82b701423e325dec3b1077a0e5430992010b42123c0ca8245048e0db471c855f07f2119c9899311261e16e412e8bbc9aab04d40df4bbd852634cc6aa8d9f1ad208a416882b122822ef47e68b24a627123c04885cf096e00d406c91450b754c3e1ca82eb057602842d0848f05260ec49008613048a091c71c855f07f2119c1b680912622159c2dc825d261e34cc6aa8b2504d61d0a987c0691ca60824071852d0aad38e62478091261e119498985cf096e00d4036806f01b208b42dd8591241e1ff440b83a71c714c4e232848f01224c442dc85730baa0c9489e802304114c4624780910b76036401a818509fe15442f9913d0ba94c3e24784670062100419285d50ae617ca8d7c5a51e750ec61ca82870b3a0ec49878187235e0e1417481ef1fc54c3e14385a10b3a123c23383f924bb100425d50d185ea43428faca5505ea25a28b9d1f522e50ec6143859d0b42)) (q (ReplayFast.packedGroup 6 0x2eec66987c7833e06645ff913119451cb6294817b0ce61cb21dac20b076a0f923cdc46509f91e4e1b2821107c91e2e285865a8f131444830478380ba4d123bbc56b1b611b66162914a8093077404681051ded00561f8804900291b0e0308f6e8d333af41304663a2ca10cc96f8033069209822a2c1d909924d0a28cc47d2271134e080806903de3bba267c08f05be038a22dc47707e610721d5c4451fa10cc608681c902f50c0621e84691eb908ae08e873c82d307647d9409f825241d2013c02701b6035c29b87cb00de01b4035809f0bb205a42fd87571c661a6428d8f2d1bfe35146348be5276a0b4426793a90216075c0a1822b1f7d05a69d9809f8f96009c04f851b066241b4907409f804e22041988ea510e5017e2d29104804f009c02f88730662027c0b4888082f343bc3bd416982d220042ec8129231105a6036806b02d2465c1cc8363063620741ce8365106905a6036806b23c20d6204fc05f10e60cc406d80d70a6e027c44680db01ae14dc0b487cb0bc60cc4094813902f2204487686bb1c661c7c30b8e21049f16ac127416980de01ac0b48c4a82f30cc406d80d70a6e1f2c0b1836522fe0c0467441699b7e132c6d7409f9672178c3e5812901ae01bc036806b004613646ff8d4518d2133c269809f032a063c65c8ee70cda3b5c3bb91e304d244da04fc5e30f9613640368d4500d631a40378dff099e134c09480d7004604e40c78cb903a2043c77386670ce643cc0bc405f81b6035c29b809f00be21a401387cb02d20cc4207920e82d3178c25784ff02ea04a406b806f00da01ac01184d91bfe351463484cf09a605a40ca8519031a0dbc87a877706260b440eb900f0db20eaa0b4c06d095e13fc06b806b0046412c0c6878f0636474c1b1405f866212bc3e580271102116c2ec84af09fe05d4094806d00d6143c0b4883503f2472c817805f0cf620041858e3324060d8a0b4c16910024be42d2885e8a3340b48e5445ba0961e6a04fc7cb10d208b420793a480bf4b8c194809f0d861a0c8e540278b9e412c0138e690f96017c198806b00d205c42ff822d08b64e9202fc7cb00be4ec401385cf0f961464825917e8a33009c02f92eb1cd20c0644087cb01b6035c037806b1e1a14dc61384cb19b904be8a6933680bf009c02f830101b6035c29b83310f9604bc2e7806f00da01ac6ff8d4518d24e7c3bf87390a8a412c3d34301804e017c09787cb01b2035c9d788810bde0f0c42983a11b3617fc6f0412f8f96211c097833080bf009c02f83010f9604be28d883480bf0c0443987cb0602173c28984ff02ea017c0fc87cb0a26175c2fb87590d9e146c2e7812f2456027a02fc5cf0602144c27f87cb0bae17dc3ac867d0d9e1e0c013805f0f1104be2e7839d013f1e6c82a881c80bf1f2c2eb85f70ec61ba41e882f500be14643e1405f8f9617dc3b186e907a20be417a91b50a1a143c30683cd058e076c3ac86bd045a01bc036806b00be031432b864f0caa39f437e86471dae027c09790f523c60c3418991370a36444488d8423186504be02f81db0e0618e432a8ed7018a39f4331806d00d601a40978003000a011401c922f0c5e094455d412f83b601bc036806b00d201e40978ab715c62b7c199810b1f6504be3e5850f01ae03240358069044206c40978aa08f13175c3e585f70ec21ce42a54783a0621e0a180c7cb004e175c06d80d70bee1d5c7198e090be214dc180915310850c062eb85f70ec21ce42a285f10eae38cc06c80c9002e00943bb8aa9073a16ac46987c70fd61e4c3c4904306021e2a3f5c5cf20aa20aa3e3c0d90192005c01287c710461fac821830185de090418082491a05234e46985f69c131f2c2eb85f70ec21ce47048545004e173c0358069209639a43c7816b061a49fa704c0270bae173c03580690ff20c348258e691d7243d25edcda10ad6365244bc38f0705214623f82250ef1093e22e859a804f4edc913889722aa036c06b85370b9e0324037806d00d601a402f80270046005c42884351a8a31a45a28dff2096119c053818f1c122f6c65c808907e611dc01b80e703a201dc31c86f31dda1c0c20f824f1dcd21463e585d7045a17dc42888d38ec2141c46953bb845a21329dbd15527671f2c9d8c4d90d31489e3e59155244e136426e93b110d1489e91380db01ae14dc44b91550f964ecc2eb80d700d601a401185f70eee1d8439c93b7031a08449dcc13902d54ede2e79055276a1e3c2878542a76b01b40358d45066631a29d9c169244d20ae8a9882aa3a70e643bb416981ae01ac034802306ca474c1d6818d042204e40b4522781b6035c29b9226a3a701b403591d28f0b05dc7ac47838f06417482a87848d3308b442680db019201bc0348699045a4ec6207884ca4570c3c1bb48978a2621cc91585cf01ae008c752889709fd48ae3e593af10e6144c8aa85d70b9e41543cd850f2762214c186924f21da43d4361853f0d0648ac0d353b180da01ac1d691d2a75f146c3e553ad862a0cda9d5c5ab15514ea62b58aa889a71ddc19984d30a994e9e7918076a73f175c30d8617066615ac40885f1113521ce3e5851b0a2e21ca8aac7cb273e0cc48aa861f0a36173c28b8873112613fa9d2c51b10994e7e116939f10b5116e06d80c900de01a4250845aa73f036c064806f00d212849cec40f08ad3c3628d8880912f) (ReplayFast.packedGroup 6 0x2c3e2ea858d1d7a2c3a5c9c2831d092c3e172834d04b92c0624a848d0b352bee0f49356904f09349d646b7806600ac012801d071e4ab2347c20304da1ada1bac04b26fd0c561d3831506e9090e2ef85f8833b2bec0ce8826800f0a7c00980070d261a3c1214afd811e0b8c9c64afb833e209a578c19f032e2df2509c5cf261d277650983a713b90d4e11883532115189e23f862695d30f7c7c64409807a0fc4234840901ce01e2405c5e9049a202a56dc48508612b5e6868d6904ce34ca569d14d22052b3e2aa81050ab12b367e3801f00fd2b265b18bed03322fca563c47f07de10dc3bc48279726065c5c0419d833a31c2344c8270b8917ce027927a87f3169c718433584d62e92101c03b183106d601d807682f706d40bd85a0836b443c310861303e203a45dd833519ba06d41e3853b04061a2c344864702f60fe438c85590c7a40fc8988ac70d2a12e402d817107a60d941b58ac90446430456985670be52b2614882e30b352b1e7f78170958b00dc04c4799890e3e5c24f47198c4239121fcc3f903e21884215855a8b03043c0a243f9878e14ec19a80e904061a2c38c863d036a07c4310855b177610d422784451c422b145a387cb167505ee0f8862119ba15642ad853309f20f1c29d833501d2080c34486470ce61a2c34a863d036a121c25c8bbb026605c41b2836b02f60fe4207903f0baa0c9473985970ac10fe607483c70ace17542c0842b1fd240fc309832507a6088c8608ebd1ce60fe45678ac7185233cc6768c7906e6424a2c0c44f088a0f662c592db0b0905ee66e81b5177607c40b8836b06ca04cc04986210ab2156c29984f9155e016c19a85f302f608b4207879882f718840f885590ab614cc27c852d09ce02449a286130446159c1e3853b01d2080c34486470ce61a2c34a86690c7a1a1c1c8838b07b20f4c145849708562b4c2ce85730b022b245668c85185e0724087817a959b03a4566803700ea34e461f8f4719312b365878acd1e8e2af2564cac9058a094c1358ac516661cbc56d4ac995ae2bec5648fe516012b5e01b8099052e346a569c0e91c823d8c1fc8acf158e2ba467b8cf508763882563c2c504a609ac5788ab91e8e2b1a567cc2d19f631ec7a38cee87f303a47d183f9161e2b3455e8f4715f90fe60208e2100ea3bf47fb843b1a450a2e2dc828b0b3906d631081f119ba15642ad84b900b601ac0f6815b036a02441fc8fdd265217541ab83e5156b4d3c7c741b58c4215640f6806b09722ad49c185030fa60e2c0da4ab58c42156c2ac81ed1ee92abe1c981c08f8f430414843b3846e15dc12f4335866a33721d5c4e7031d0cd6310903f0c4231a41d98bbb032a066419a81f10ab244c472783d307562b3c0cc87c70876327235bc6b705f50cd61d98c6903e2188419a83e50ab2121c0838435093d0cd631081f10ab20ecc21a8c69033e06640ca8bbb066a12f4215901317d22abc21d8bec866b18840f88c69076610d40ca84871fd20fa41c591310c4207c463483b3086a2eec0cc84871fd20fa40d183c70a76103419a8ab502b60e442b08f251d022b4c60e8c95194a468c6444ab58a760f1c5dd819903460ecc6348435090e3fa419a815b18d20ecc21a819901d22eec1e3853b156a1a2c100918b15a3073460d4ab58aba103431e8fc71841105e1998148866b03a420a8c270aba056c55a84170396000c100868b0d1218f433487190c8e2b5c21d84cb159a2b1c568814909c2468419a91ae95af2b5c64b8c191901309e65d843b15b5105e0748083156a018c0e582010d161a3431e8669028a30842658417194e325c16380c498432b4c63e8c95006e30661368074956b2ad4610843b18392b2e7f881708f97132c26f4499888a10aa1d9cc690c4207c466e8559090e06640ca80e917760f1c29d903f2262184c3e58499088a0ecc6818acb23161a2c31e87191c42137c2658ad287670654898819901d2056c1d9863f1cd10ece0f683c70d1a08040e68fdd193607b41d98c271fe12b2e1e3819901d22ad4710863f0d1a08040e68acb18311f2e31080e9177606640f88cdd0ab2065481f91310c260f1c29d87cb1c4218fc3468201038e07340e58acb193612e40b88fdd069e0d5c2ea47c7832a1f1a565c3d302b6306a3e5c7cb0c4203a45dd819903e233742ac8195207e44c4887861300b6067c1e3853b15ae38240e682010d161c6426f85dd1dce3bbc5668297053e2b2c7b18ac69def0fcc23b841e9dcf3b9c4c34eef9fde2b3a773cf171d59382656883d3159d1f2e3108bbb03e233742ac903f0c2614ec0ca91310332024c0f883c71c121f2c0ad8d029c1303a40f883c709ca1c6438d868b0c7e462c10081cd1c12056c734cacf1c4300dc03b4e0982e20f4c60d4d0381d22b5c610803703964e9c1004cdd977607c465c4cd38196037c24f4cb98c4205cc2ac816b097a0d94651c1ed223d31a60f886210ab50dde18a8376986707a40c64c2781aa400429c4bff810e02145bf4be5806600c48fc414383963e040a14bbb83e21884729855a967308941294ae39a520ccc6ca4ab7872a4802554c61d0ab52a869518dda91a708dc16f825c911b03fc7a0487389160ff4219485f889601fa429c6fb083e1dce00680130ee520ae85582f5229d208e16e8f711cb120762d8851d0c2d204617382628fd714ac91184fc8f97)))) (q (q (q (ReplayFast.packedGroup 6 0x748938b5d036a2d2403f8b63099644145a68b650a7e25943b68556836b2d4c0f581e503da2d645a5838916ca2d8c1b984c7127101ce0da8b491f7e01ca0dacf9d036a01ca211c66f0dfa108a879d20316cd3e7606e825d003a032c8f18072836b06d45b385770afa2da45ae84d388fe0cbc8828b4d01ba2d8422a84d316b24c3c0788b571f3a2d520dac0cb01ba097c00e91e280e7037454f8073217e098c5a7826d22fe2d545a490f31fea2d82039cb67153e01840e380cb01ba159c2bb857d0af62da45ae847f00e62d240f581e503be2d645a58b4d05aa0214076901b0c9e2d6c78781b504ba234c1118b5304ee0a4c178830516a906d606b80d104b645fc1a88153210a2d3a039cb670aee2da42be8b5d08fe2a7c9af807316ca07bc0f181b4a6bf2a7c06580dd04ba08c45a7826d16aa0c1c879ca9f16ae09b45aa83df07aa06d60da8b4c80e72d742688b690ace071c19781490cde1bf497c842500e60034008862f05aa0b3c8798b589cff39fc0a4535781ba094c12f535587fe130297cc4d10845198e19788d316a60b3c04380dd04ba08c45a7801d04c6032c8f186628edb11545b34663953e1db45b3847f0afa2d720dacb67153e03b45ac81c701ba0184331832f235a234c1318b4f16a615f42bb8b5d16d211fc8cb863d201e06d2331cb67153e03b45ac80df25f22d3c1368b5516ae4d545b4930f16ba15f43315355819603742bb8feb060e431c993c39105794c3e0e382d508fe4bf42688b6503d22d2c84480850c5d4bf68b78ef5010e00345a984250ace431a97ccb67153e03b406e8ccb217e2d742b3857716d211fc80d855d16b54b8e197825ca5c307ac0aa50f3a1e62d4a962ce270ba9134e1728101220a2d340e591f91ca601fc2698b5b003a2d941f7825f09a2159c298c53102914a8e5b082df16a6021c16c8b5505ce2da403182c10e061a1c07080dd0c2a2d9429b853b0a9e2d3493fc3c9040148ee0eb806306663f047858f1f0d2a003c12b4fc18012002c7e0512585820b6416d8b5116b208a419982571dbe449259cc2691671489e15c829504da245a911c10716c139365af887316b9094e2bb8b668027004400981451dbe094a20bce5316b6040403f86531c9a2d3c5ae82671f662d5c5aa86f91ff639f420b8b589c9b007c7268b60a40711342be907d085947e600c80c723c72d9c03f845516c1478603480ff01c547560ca818ca3a707341638702a32f021c1668f0a816b02d48cb815f16ad3df616282cb16aa3df45a940b582ba2d8405a8b59069e0d5c8e58b5d08fe424c1748b68a3973ffc726519782e60d145ac8b61016b2d340a8806b16c602d406380cd020e04045aa8a9f02e60f241a3836506d22d44135894f128e136426d894b092e250a05ac15100d60cbc5b18fbf153e05cc1a3834b06822d4405a8b5d1ffe3f1c76cc44916cd02d605a80c308ea10ec23b847f16be2da404880e305c60b745a98b55045209ac1288ed900f545fe1348b57068e2d42842c3fb210945960eb8b57068e2d228aac5bb16d1453e06680cf0b750ece16082c3058a0b245a98b5107662da28a5c4c716c5449e893801d229601fa893c0cf224e452e2268b66a24f00cc740509388fa424c5b2511ba272394c5ad511187be2d5a882c16716ad440e1a38b56a1eb48ec03f50f391a643be1a18b568f0f021c3c34e19823a42b23b8c08701122d4c5af84832119000612a87711dca000470c50e39df62d9a86ec26704d62d9c5a78a9f1df62d82860c56b08fe3c1c34a841f00260f82849c47716be2d8404884d2a1172d5c832c161205b2a7c807c43b16c53f960af8b4d039241ec5a54fbf82c22d5a7d9c56b07de11fc2124fa1a0ca48aa7c7c5730ba93e16223909097cf0e5405081c496df4abc833928893bb12f4825889c939f37a421c8b3e833b06745f3498593ba0e841ce89ce92f34d544bc83a713092dae4ed83a714210a6e5b5829b052a2dba5b5cb6b052e30b27c0c0a705713dbe604846916c13d7624993970b0600cc2194f478396132c0a44f25821618ba78cc49308653c5e37b916f1e1b004420e4eef841a155a5d8c20d0ab10cd65d88335155933266648ae69dcf0e741d089cc8a6b14d487180e29dc70e849934e738b520a92737c5e3258939ae1b483589cd3014403f4e09873a392269cc4450abd2b2681c8e6a910f0244047808d0712174c28145498a922b22433c88710ce141c43148878a1214344434ad395a646da68dc38b26bd343628490dc9a073a542784cfb8ba2161267ac5a7213933ce18792e295db11dc7714aa786364d7a552c08f011a0c6c7424aa3954a2bb45518295154d2bb614b829b15d933be1d38f1299db06640ff4b0b81aa034429b4aeb87160e123b3c7671f0a449a552caa515d60a7c5854cdd860e0ae2192c03300620c92652c5110cb530ce2818c3309f9062e01a818b254d236e286851111b50c8e01882870646410c2d08e85091e062c2334c998826475264bc287071a3d9c64ac2bd191303e40534c85873a4bf499b4c81862604ac1944c7d8a1e196a63dc2ab0d2131e6174859c98e3123c7d04c6989f239ba0a3c10b028d30fe2ef8f1898531bcc38b4c279f12116a610c2190ab13076143905e98370b141294c1983ae4d0a5f9c5f106c52fb62f492e097d33cdc1374bbb85ca44aa5d2c1190069) (ReplayFast.packedGroup 6 0x2d340788b551e4e105c2c44f2796a22d842428b5d0ad625b2787d0dd16aa3bf67fd8b568ed7125c5ac876b16ae0d147f2476b8ed6120c5b0476b823a2d2c042825308ea2b1c5a880650cae1c243b5859a9dab121c5b0476b88ea124c24a848f16ba2d943b58b5e892f2b1c5a88065023a2d2c042825303a6125c7268ed508ea124c24a848f0cae2d745b28b5f0e121dae274876a9dab125c090811f1daa3bbe7c78b669db73c3c13e4ed58b76125a72dcf1916b93936011802900e603940718ccb89122d8224bc023005201cc5b4849701ca038c5b084870c2a2d9249ccb5d16ce24e45b04b0188fe11ec726449796d22b1c5a88065023a00c4011802900e62c0423a848108fe2d945b08b5d0a6e125c7e34b0196d22d2c0e9808504a60314335868d0c2a2d9458081d30212008c014807301c614e429b84e70a7608740be8b4d073a0802563d1031995094e72d8b69158e094c56382c1005e097a72dcac7058200bc12e82d516b243bc5634ccb805e0972574c53916c92b1e0118b5116c20b4c5b4807309123df249cc4491f8d24ce18e925b210122960af8b4c911b18e4379863b086a3fec224844f16b22d745ad82d107de08dc5a982292356042444682dd16d211fc2b5841e911b08dc5a98ffb16b218fc34686390d4201cc7fa90091cb60f1c1498b4d1ea609dc0e6836f169647540fe423785ae08da215c56708551db65a8822516ba0f8434d86950dfa1db4446914b16c91db623f82d30ad601947d9842516b60034028876d16ca22361a88b608edb44145a681cf1e16039403f441788aa041c039806923f21cbc5b4807f003e40445ad8efb169e1db45a88225082e3f1c5ae4417a20a2d341a88b65039e22347df8b4909a2105a446cac716c51db60838455111a43d41b28b568e5f0b74793471d84ce438c5a7466387de11fc21b8567083e1bf4321803d0b6a2d343318b510b0a43745aa4663807a0fbc23f84370ace107c37e86430cc62d5407780768cc710dc01e85b51e9a2d322dac0ed00ed16162d58b571cb60b5c2ce44d389ee2c3a215c56b0713431c5a8435196c62d9c080848706a22d748828b4d00d201cc77d8b4f07122d5480891f916b6038c7bc8fe107de10dc16e8b5116b22da40e688511f7e2d2426584168713394c77d8101090e0d445ae806900e62d6c1f7843708562d7c04880e316ae0ecc8828b4d01e20bac5a781611692072c26584d308fe2da417382e316a22d4c15c82670711134e8b7841c88570d445ae8b5b086e0ecc8828b4d01e2022423b8b5702c22d240e584cb1e2d0e2614a891686a33f3c00f8b671cce2d821a1ced7172d01ce0398b60867f159c8aa42a98cde1c7426f407380e62d9a11ccfbf153d01ce0398a9f08aa334a101c47d067e2d72039c07316a201940e38b6704062d640f081eb03ce07bc5a68b49169642245b280ed010a08e41548b5d067e2d5c7fd842b16aa2d6c162826b007a3ba219fc48108f22da41a18b5e8553080c5ac81e7169602140f08b4d01da07bc5b281eb169242240398b51038e037423e84d11bea467499c8e7d16aa0b2c31f8b531dfa08dc5a74239886a113c2248b5b16ba00f476d8df484072d9c0398b51038e03741688239169207940f681df16962d945a6808501da080c5aa833f06a21a1c154435180e62d4403281c721621c0c5af848108fa2da45ae844906870ff4848433f878e3fd2101c2391692077c5a680ed03da2d940398b51038e09ac1e482030553080429f8b62840708e45a481df169a03b40f28b4b010a07b45b2807316a20b4403281c70d0e1a34381869708fa159c1018b5c847301cc5a88333038e08e43978149169607a45b284c916c508e60398b510666071c06f80dd0cda39f476b823904d209ac5a78b5516ae402472d82a9169a2d4c076808704522e5c2da85671cb22da211cc07316a20ccc0e380dd22be44dc76980ef169e2d4c5aa823785524022105c59916bd080e23c887316bd06d607880ef169a441454f415381de080a039c20b00e62a7c88181b480e7054c10581df169a03b40f28b4b03d62d6403980cb01ba01d431c86410d421ae411b825d11a6088c1188b53169e3e4c13b8f6d16a908de881820a82a7082c06e80d701a200ec01e8b4f16b608c412f825d0be20d440a99084841701cc5a4823716d20cfc11c8663041508e65a48073038e037454f820b01da2d8c1a181491cfa18fc03d8075087600ec5b38b5d19962d3a11bd357067e4604118823716a608e403980cb169a07740f08b4b07122d645ab837315d22d4c5a78b5505720a54489420b969a07845ac81e316ca082c9ab83498c2a2da2105cb4d03c22d640ee8b4b00e6037c06e80d701a208e41188237169e2d4c1c48373041a083c105893d114a24cc28781ad0d0a1a0c30786e7053a244c8ff82b886872a7c03980dd16c613242658b6516ba07a40f18f5d16962d345b38b6901da332c3318ed500762d3a19fc1b5220a05b419f834906863ffc8794343a20a05b45b18b49036a0cbc5a6807316ba132c7a3866f0dfa0d0c5b2847d0a7e446c777896486872d740da8349067e0d0c039876d046e431c9ab8b6909a616123b6c1e916962d6449c8b52836b01cc06e825d11a608e48938b5316ba06d45a48b6309961db40f781e916b22d2c49cc38906e624e23b6c07311a6037412e82390196)) (q (ReplayFast.packedGroup 6 0xd768108b60824b00345b2812505be2d4c043825305b22d540da81211692018c1728b5903ae195c384835501c201cc29c4355800a2d2c2bc8b5d09ce13e48dd8b5e86931234634416989f2119a092c00d16ca048c2bc8b5d02422d24011802900e62d848108487169a038c0e58101153e0eec0068b65000a2d2c2bc8b5d02422d2412981090dee1944044843916be2d6c27c85328247008c014807301ca3b54071400d805e0f145a8834905ca4b8c1e28b5106920b940908b4903b215e45ae84d1000a2d2c092812304a6042401781690cde1bf41ae8f1f001a10942b3826506aa17521aec02f06b90d261e28b51005e2d641ea8349036a2d5416c835d86ba159c12f434996b215e45ae810902422d241ea81d909a2094c78f823906910f561e28b5107d62d540da832f02422d240ec802f254609721e2c12116920f1419983e116b10f161e28b550af22d741ea8b690ad60f7c0908b4903b21344129810906ba3f0478f43e1878a2d542bc8b5d07aa2da42b583df00e60cbc33a8b5687bf15e45ae81211692042416b82db16a62d64199849702d10f561e28b5502422d240ec857916ba1344129810905ba39341ea43c582422d240ec857916ba13441298109036a0f145b483d584721bda1e2c1b502422d240ec857916ba1344129856b21ba05f211cc0870112082c5a9417d8df61dcc21240058af22d740908b4904a6021433c8b55036a00145b2812788fa4ce2002c3d516b200a433c8b550472008c039864d01c600145b4812716a204840ba857916ba2d24018801b02fa11dc8498b5f212a2a7c5a6874d065e0f820bec3d516b200a433c8b550472008c03981b50c9a038c0908b4903a2021403182530212193c3398695065e0f141b783df02f91a5604281211692074433c8b55036a1a521eac67916aa049c5a8812116920ccc1ea4679800a2da4011802900e60b74326922301c519360028ccb16d10f862cc83c5254244721eac239036a049c5a883d50f0d0f7e2738f9687ab04845a48023005201cc23a80e316c2040484a8a9f23462d3211cc1b5000a2da40938b5102422d240e8857916ba094c084807301c20ba41718b5916a60ccc1b982390f0e05f423e84e715d100160938b5102422d240e880850af22d74129856b08fe00141ea8b55036a1db44298a9f066619345ac43d5800a15e45ae812716a215ac0908b4905ae2d4c89283bb89962d8a002c57916ba049c5a8856b02422d240848023005201cc1ef800501ca06d41ae80e316c22d54199848709062d645ab8b6516be0f541dd8766800b15e45ae847f024e2d440908b4903a2021403182530caa3b5c33c8b5521ba1db41f08a9f000a3ba233cc1211692049c5a8885316ae0ccc5ac83df00e619d21efc57916ba11fc0938b510ad604845a481d1010a094c084832f0c5e0d762bc8b5d02422d240848023005201cc07280e316c2121c2418b65203e2d7a093c02f06ba049c0da8f0516a9049e0ba835d024e00bc13b8786824f15e45ae8121004600a4017807308ea11fc23e8b6916ca0b9c13280e3063e049c25b8f9686bb00bc1ae82e521de09721aec12102ea3f8c0178b670cf206d45b08b551e7a0b6420b8ff5063e0d7454f83df01da2d3233ccb5916ce15dc5b4867910a715e45ae847f0f0f04845a4808503a21a5608482530c5d19e62bc8b5d16d211fc0908b4903a202140318253021200c4017832f07d62d540da825d11a6193c0708b530ce60dcc0be85a389ce168a33ac3d50785193616d82e116aa2d4c0da826b0f0d16160908b49004600a40398fe1020e2d647bc833316a115e62bc848516c115ee76c8b608af300c45b08ed91d01125e76f8b9687d70b6401792e284ef0cbc13042398cf20fac35386750d2a08a4199827704a20bbc7d84121806215e45b481211cb6125c2bc8b6905ba2d541738b51047204745a582e916b20b8c5a98373045206d41298b5702c22a7c832807b0c721a8413e423984d608e2090c57916d2048408f8eee8af315e424b811d16960214090811f04a615ec5aa82d90c9a214c7df8a9f16ce161473c8b5c8b0b2d44032847f0c9e03b42c248538c9a125c2bd8b5505b22d44032811d169615e404282531602193c7df8b57153e03b4452464d823a2d2c24b857b16aa0b6c5ac82d716a60dcc16c8b510452094c76d457b8c9a2d44017811f02422d9c5ab834704c215ec2ea464da1ba19323b6c1b50ad621dc5a790e316c11936018864d08fe24e2326c24b036a125c0708121023e00c43268a9f16ce2d8477d8455169e1dbc3b6464d8af2019408e8b4b010a094c785849701c200c43268b5d21164302326c4331d02159c21a864c8af3125c07080cd023a2d2c090811f04a600c40118029016207540e481d316ca2d345ac8c07220a42a41728b69153e2d545a8826b0af22d742c4d00f0c4d125e2c4849716ba048408f80310af317545b385790865125e7878b69092e00a401180730b12038c0728ac716a204745a582530ad611fc42981c9212a2d32429d08b10a5125e014802300e61624071849716b22b1c5a890dd16aa2d5c1a283d526093c3e2c48b670242047c7c785ba8ed70d145ab45898ed6125c5ac8ac716a204740908e4d16c22da424384830a0a3c3c2c48a9f01de03b45aa85858b0a2d322c4cb4b16c2120c5af848716ca13a42428b69220a) (ReplayFast.packedGroup 6 0x120c17e402396c200ec0118b688077080c54f814b00762d44162826b036a162201dcb6102d20b7c5a982e716d2052c0da8203153e048c21a803b169e01e45b38b570892113c5ae8b6316b6198c0604079886a0b7c5a9808705ca2d641738b69058206d41018a9f16ce11242278b5d16b611fc01e80790d8618e40ed81d3039a04945b28b4b169a2d7c2a78348807700ec13680790c721a8483f412396ce048c7c18b5c824705a41738b69046e03840a58203153e094c2ae8b4f05b6048a129c203153e09b412a423784062a7c5ad8439046e05a416f8b5302960bac1299161244e2d3a129c203153e2d6c21c803d046e05a41738b6908fe0b7c5a9808705ca2d64160814b04a609b45a780c116ad094e0da8203153e4594361423782d20b9c5b4847f01c2052c0da8203153e159c17e8b5b007a0fbc21c902304062a7c1368b4f16ae15745ad866316c505a6036807316c23be45af8b610046093c5b4414b96c22d545b391bd04a62d9c5ae827d16c2008c5b48169093e113c5ad83ef04062a7c2278b5b007a10d423f841f0dfa190c0a5416985322d9c5b0827d16ba080c54f82fd16b610e45ae8b6704fa2d8417e8b5b07de008c5b4847f04a6080c54f8061083e08dc7838efd05ba0c1c5ac8b4d05ae03b40b442fd889e127a16ecb5d16c2008c5b4847f16ce09f41298203153e09a477e8303169e2d5c5ac82af1caa128c227815f16c62d6c5a484cb07de0ccc0eb8530846f11fc3bc885104522d3c11b8b5285b7080c81642999e822d4213ec0e1060e3fbc5ab42558aba2d3a129c25316a22d9c12a8f8d16d215ac5ae91bd16c109561298b510ace09547f5830516d20b5c2b58b5d0af61e8c2d0414b8b6a052a12ac25316a20bf412a8b6084ef16ac2cd42558ace2d9c039802316d215ac5ae84850ea61124016842c84a7159c16c90c5218e2d847fa93270609080e1018b6684730b24785420384062d82111c44d0afa082e83e84308407080c20b8b548407080c22a81011599080e1d981b500462da422a8fbf169244145a6835116ca12040e58b5d1cce134400e805122de2d6c7d983ef16a210942b3827725f9030623f8b63059206d421d80c116a6021c1018b5121ba189a101cb63087619dc8b08b59068e2d2426581d71e2d030616481b50182431c86e8b50824700ec16481b50c4e01e45a8863900da1a84091416996a607348cb412380e60b2483f862716a6133c5a840c18876189c1c4402384462d8c5b3857516ba159c0118101153e05a45aa848916ae080c1058b5104d60b145a681b50b5608e403d86970db218e4320868d0182048c77286b905b62d9412a83c707920cbc8d98b588447008c2448f5a841703342bb85ba804712245b3807304462d8c5b38b5702d22d541058253153e0b140328203169a06d424485ab00e608e403d863f0c821a3435c827d089e2d6c01e829905ba2d648d380e3004602340e48b4a8047122403980e30ee2008c77442db85b60bea16ec1cd1f4e0f2416dc5a705b50a660da85ab05d20b8c5ac8b53039a3e9c1e4829905b708042a090d684fb06d4244807309461efc992853b01c60ba45ac81cd24fd094e73384551cba007c5b1816116b642445a48b5d086e132c4a9420b891201cc1058b5104d61c7454f4203891201cc8828105153e080c135822396a2082e17385772225080e5b18105036a1224105825316a618e4350822316a20b9c1014253a20a2a7c244807b047310f421d8b5b16ba15d47f9422380e63b94769815f16920ccc5ac82e907ae3daa105d105153e04142448073011e0b8c57e8f9900de08b45a48b5d16c6132c03d8f8908b6082a101c07300da15dc26790bf16a641fc5a7417d87ee3e120b4cb670912041c0b4849f0aee2d4420b8a9f0ace10d42278b5b007a2d5c8dc8ffb169a2d6407685b505a218e44468ee516722d3a0b4c4891cb1052e8888b4c824b0fcc23d86f3083e15ac5a8856700ce1bac3508089000a01cc0928b532376139c0a58b5505b2097c111827d06de0dcc7608b4a82971a8403981b520fe1c0c8e98b4f03ae076c0e98b4d217e2d245b28b4b01c23c848f7412587e611ec379842b083d048e23e8b5d0892080a090c1070e5d008e002802b003200b40488b5f16ce11dc5ae8575089239da006c13f02d50016018857916ba00145a5800d08ea11f423b8b6502d22d7a006c005169604845a482530212008c0148073001a2d941dd814b02462da411c849501c62d8484a8f9b169a1b745aa4123801a2d940a580051696008c0918b551f362d82091c57916ba04945a8856b001a2d940a58123077604845a48253004600a486e817d03960d745a6414b877604945a8857916ba04845a4825306aa052c1e28b690ad648ec5ac82db05c22d545a990dd1a7a2d8434d86fd216a3ecc5af853316b5052e07083bb024a2d440068b650af22d740908b49021202c40da8b6116aa161416e82d702962da45a9866d0ad60d0a1e2c3bb024a2d440908b4904a6042417482e316b22d4c0eb83331f150d561dd812516a200345b28005169604845a48253021213e45af808906aa0f145b482e916b2075c7b943c5800a2d2c0068b6509f22d7c27383bb024a2d442bc8b5d0ad63dea1aac0e1077600345b281211692042405881b516c22d542c2814b0cce1c141aa43bb8af22d7409083bb1691))) (q (q (ReplayFast.packedGroup 6 0x4d021a8c08d1c7639dc1a84ed982ee4bd2210cdfd084237ba76bc38d07013b561f78e9c9b07132c2648d82824f02140934eaf9d5e13442648dd29d5f37542658dde9d2b3a5472a4e9d80ce11fc7844e958b2208c473cd323218e16720a7c06902b2053c89a80349cef175472dc4b7096a00d272ac40f0abd393672684cb079235fa726cc4f09963742211c47f084538f62ad81e30aa931ce5ff8584984702d42479042915f143445742cb84520b2c13c4c1586624de403a472f819e1cba568c2850b39074e0e981d10396075c63941d395a207240e98c2295a32b4460a4e21871a0a1c15d4e1f899216026e4c489093d189e073862699cb3724672407380e601fa5d2c069009a2e926e4c53f1c191dde6e487771a653856265845a80eb00e407680749753021c0418ba89b3f3cdc1394d3d9dba42aa69cc4f7226212f269bc4c709923132677c5d10b0d30a61ca88ff071a23741c888e9185216942e2874f0dd23d2a676c5a50ed1332e142823c9987178428b861a866f0cdc1e64cbf8b2e157a405c39b1fda202a65ece9509dd2d9e8768e9d16cd32e687c8e2898d303f43294c359a1635941338d2e985716846cf859c82f305e48db4c2985ea22ca610cfb907992ffe2dc859a97df112469c4be797ce1a2a462c5f506d9230e46288c297cf19a42c048c5873a0e9c4624b9781ce3f225b4c39d0ed23c4c78d85c726a5235e512850f11ad2d9e1cd837696cb16b42df4b63873a20aa5b0c1f919090b3616882cd1a310cf619e83bc96bf065c99b4b5d83f233ca5adc11f25c12d661d38f2c96af0e9c7554b55826604ec01a49d78392275a5a9c5a725852d4623e92f8969f178c91c4b4d87264a4a5a5c21f19712d261c991da9673041c0204b358c4248c233cc61f0cf12c063108c2085330da414c4afd81ce3882416c4831059146626385188663065c19843b586ca0ed200cc02d00310d1e0dc8346869306bc1a44aed81062ffa0c9c1e503252ba607d902495c312349ac435f871e455a18fc31f06bd2b7e287926c95bb169c96740218bba48da00cc01900412b1e2869052958b0c748404a6b94d6146c5394aaf888a3eea555c0f715552a7e02c8eae93af03a4676458183a216024e7c2971589195603181d70ca924e61bf80cb019a4d1c902811717cd22960f3908c911b173c8a4485390a6273c21d84371669214e6fb8de5087a2cda428c61d0aa9209e5918efb1b6d203e17282628fe70f841bd47878a364e4a3bcd16720951dce28d871c8ee316b486b476d8a3633ba3b5c5ad0a811d9e2f691e90b161d362b082e723591cbe06585368e3b07e45694705a18e0e022dfc5a50b7d1bee12d823c8dd7084c55446dd8b4a3e1a36cc5e3073a3d2c8a6861a8d8f38bc361d11f1fba12f211cc621072640f411c46a3881612ea34dc50b02ee4b3234bd09b0bf11a5609492ee8d271ba498046798bda1fca302c58f0c0919d62d392b08ce72b3c24f85548cdb156c331ce5302d518a6041806101ce45ea020c4890945001e133822500ca01040418693000e191c3148fa323420c4c28885a502563a6a328c0970a2238f4153464d871e061c95b45858b42166c171c2e30b7515065f785be87c3021c351429b87c20a6c5b644cf825215044bd84cf0b0a19344c88ead0d761b1c48b880b0b1e269a326c80f0bae17b44d383a7122e3ab470f88268b0b16144d0458985ea1b847a54585899e1504094897b252e26442f58ead0d761b1c1cd830d067238cc1b791b723f60ef428984c91c29133e4c384cf122d15ee17a9300899f133c2b04579851e08f22a6c2f51f89133e2a0926b099e26422a0c5411d6226422a0ce2f134a04e445c850f122e0bd471885a5133d14c628788b88a53144c82643379d520cda267c59512f60e842c7882b134d125e26c854c885707b429b4425873a3cb220fc1c5037a0e3c9b94417882e0e4c24a8e4f0181105e17481ef082e12541e081870a710efe1df920e882f070455790b287d715dc40843e181260a6c615829f18690f7e7ff8e8087af188481f43d588fa14fc263841d1852137a1e2c48308cd0eee23c853f0a510ece06f90b88713070402981be86e7016402a81c286bb02245764355871a0a1c19183b124310d4608b818e8697014c9104349822e07740c7434781ee0d0e02980a686834eac2c6433f9396275a17ec51720810b7e54385a9137d0b7616e82df15c209a466142df84da099c56f42dd997e2b741358cbc85b70a1c1c682bc855717e417a8f50853317bc304427d8a22183a12ec395037d0956288907084a70c6c9b742398c420e4c82d400580da001211bc5a9012e14448ca42038b7e076e2d5859c836b39d493a4123871e048a0b4c5ab0b7d052e11f8560824b09b42214123a0aa4c2c57d92a8818307bc29b40b5850e168203cc0f10471008e2dd848f0b41003607c82ab214500060119095040600040068b4880e7033412e400584624212000c00500e60554000876b16b10006011800116ba00140398155016a0cbc06780cd00f22d44060856b067d030601180e504062a7c1688d37169e406c5ad855d16cd01e6002807322060552000c00500e6055405a832f004603940678203153e2d8484a8107169a05cc5aa8347068a0d2c1a08b5116b24b7c13582c5039a159c000402396c2008c5ae8485093e008c76c8b5c8077) (ReplayFast.packedGroup 6 0x75e2b68459034e00ec03580690e620bd40eb88170eb21d8c374916b03e21af475c8328902f17e42ee887a8f770e5415b4731807615b417a92350ec61ba41df81a700da01ac319c3cb07320d8c2e98ec28adb0efc22c80d7034e0da4036806b0faa1f442ed85f90eb21d5c35e8e33274208fc193830b106a0d8a22cc3bf034e17c42c89144877f035c0d38369045a00ec037806d00d611642f8858d0b560efc1cc8bf306360e7440b445981ae069c1b484590b2e052a22cc0d7034e0da4907822d002e009422c863310ae48d42ed87590ebe1af439883271e56172418588170ac20924400856d0f7615ba400c5ab20851eee11688570ad60efc1cc903a8c6701bc036937488b300ec06b81a706d2483c11687bb0b2e0bd42f881d7064e1b143b1930d0bf1075e036806b0616171c31941a788b208b40d3885b0ffa08b4426822d0f7600ec06c80c900de01b4035830705ea3f340eb88568ff33abc62944598ff201bc03484588ff3035c2ca836c8fc7144474d47b589a230ea058c0b100ed075e1268c2f1a3e132c69141ad81b60364037806b0b5a16ec3fc41a7918a035e0d380d7019201ac03481d702e204e411041a7834e01b403581ad111a3b0a0d6c1ad00d201ac0b881d703e204a401d902f100106b6034806b034e05c4109806f0f6a1f8c0d693808fc701bc0358c451892131c62547b580de01a47f3939c835b01bc26584c91b5e3f9c6d541a78f6a210c035806d06b20e640eb81f1045a00ec0948139239a212c1e685110dc219f435e81ad034e3ab4194809702ea205c18590630fc5210e035806902e120ee2ef91888f6b08b43fe803b00d601a43da839902de05c409481f123d51ed6116884d00760e8403587b51886132c6cd475d8eba341a3dac06f00da01ac3da48278bda181a3fccc411b0e132c6c847b595c6313201dd20d00761ed442385951d0e009a3dac827108600ec06c80c900da01ac03487b5060e48d457787590eae08fc35e8e33245e1fe41ac8835873242aa413c59100760364064806d00d21ed4183931a8ebb15ac68744d380de01ac413403b804e20d401d80db01b201bc03584d30eba159c2d685bb104f380c2688c6c8ebb01bc035875d18d61344700475d90861644906467784da2c1a2bbceaf18a1134e01d84d3108e17642fb87571c6619da269d20d01b6036475d88430b7616b42ca8e16807700ec2698846807720d42bb85e3019201bc03585f90eae38cc33b8521098e132441d8c5d1d4a414443481630076155a33bc5f500de01b48b991530b56210c8c7858c8aef483406d80d7273614e2269c835241a036c06c8ebb108616ec2d6806f00d6165470384cb18dd108e035806904264ee2210c5d31cb61006147838687df016c9644353850e418c1c2831b03de39ec8214351895e38aa1a6c5d10ba6162c96d8cfa83af01a4702414f9ce2166a0a4c5ef1c59046608c84b9153d043e11885608187013403f4073809e3a5403f80cf00e6088c7da855e80e701a402782311d2a01cc03f80c7019a42fc2f880c30aee4b149be9328818708c40278e9500e601fc06690bf020231a488c8069228e030c2ae8401029e043c2f88567065e03941a68c2519b22e5467384cb07de10dc041847f16a23a7458c8ce303ae31d4587814909ed0d362f88567065e039406780cb06a20d340a4835309963d1c33786fd084211fc8ba8ef4884337bc21b842086a7159c6338b7518ae020c21b8ed5039a072462784d3183d0d362ab834d098e11f45368879086e3bd462b4351865e14ec29f9159069b31947098bd7099611fc0418ef4821f013c1188e9500e601fc20080cd217e451c2ae8101019e032c6348cdb021e14ec29f91591bf1043e0278e9500fe04046fe8c6919b6397c6bf80cd217e08c40399147029e316419780e5019e032c1a6848108f637e46f983531ba214e41e484f90286043c655434d80d2013c74a807f019a42fc1188073228e10040a7810118b231a466d81cb22322f240418063018617c419780e51cbe3bd4381862f1cee1a1c0858cab03fe462c60281951c9a05941a68350829f013c74a823100e601fc2ae80c7029d1006200804f1d2a4464118807300fe033485f9147065e0404634842319c22f54605824905261d72211c07102ca209a200c04f1d2a01fc06690bf046201cc8a38401009e3a5403f810118c510060388161104d030e74a8e5f0186013c03f81010b360d4c6fe82d5059235b21a9c231009e3a54039807f019a42fc2f88c6906a619dc1a6840102d90526063831b2589030e0278e9500fe033485f823100e6451c0808c370846383c06180bf065e132c0a4866f0dfa44e42ae8dee884730dc0278e9500fe033485f823100e6451c05f8567065e040472f82c91ae2132c21184370aba35ea6b8ce951cbe35cc0278e9500fe031c1188069019a42fc03985f11ae135ce16482d51ae535c67138b0e986f39fc16482d5009e3a5403f80cd217e08c403985f11cbe31a46b88c370cee0d340b684010b3535c616482d51d2a013c03f81011cbe0d4c6b84e7f9d2a397c73f8c4102c235aa73fc2c71cfe0d4c0b08da09cff013c74a807f0202319a1a8c351161d108e211814896a307642688e7f16a137965e48df308d237920ebc1cb03ae33525c3c08301122e1a73bc0851dfd100604885d508022e9227ac4f5091a)) (q (ReplayFast.packedGroup 6 0x2c965928dc09a4738b46db4d019ce242942cd4cf791a60fac2ce48278c3e209a670c01f085d2bde73885750b35040e08193868047008c2ce46778cee458c57b826b1a0119de691867719ed0f9e67083e69cc303b41004cc9890e1562592d17916490cd6664817b0669396e083900a9c9b36ac8bb8b209c5b2c8421d8daa9c57104c09e907491ef29f428588f698cf430c7788f970aad2a266338a850a0e2a22713c50d0a121444483420984120e226c8cd910a22142445e4d919176142c4d648e19b22292428588e091f7142c28488fa96bf4d9c5af8eac9c2f08fc1524e1398a6232428488cc9c0b233c28589fc8ffb1ff42b24e038806441a6fed29b24f937ce047808b21a51ff612387fc9bdf08fc61f4d918a221424472439f89b626aa19cd00110cd05061cf8141067135ce6b98d878c2235ee1c780f89ae7084c09c906d037e130c83d8413253e4da26b8c275062935b617889949a8b09ac6ad4cfb8a1e3ce266cc1a123692e1e66c88f886030ffc25d418981ce0c02014c0290311273e07389ce83cf02ec67d406d83ce01b25adc085170d0d3e1a78b5a9a3f018477443cf8a1e0f3a1aec06706b90bf628382fc8603010c180472d83aa1cb23b3c58f0ecd0eee0e783ba99f702e47e049dd81e2474a443d37313b9062e443818a8d1f03bc34740158112005256fc5a915bd1f0e86787c28f5f4a943d740278b56009a677c4b90ba91a4e179869299c704e412e43098c220ada158c2b106111a6e25485210d3533860b88c6f25c1336e3108f3e99b3141c47d4c6f82e604540b84c6d8ba617448958cee8d470d4c313c4bd0d461f8a0c4c38d0062006c3d7862704fe06240714c6b98d6143c28889ee915f22bc4af850f115122961c588a498d7232428688ce98d329dc2868a6698cf14242868a96980f301c15b4c638482254a62fc1290979315e57484ba98a7144428589ec98a3015402c81c48b17162c1fb92829877103461d49b18b4e16944d84c4986a62b8a1dcc399077131060668ff89877104c5834c37881e49a2382c6110e0905460a88358985f079c7804c25a5ae3aca603d22505752fce06780df04412f561ce921497930e4c9204b9582da05c45aac04d240d2d461c981c49633015c0e24b0f895e1752583c3530fa12c0602684c287733e541ad43b7876e0ee40714ae38fc612f239bc5d90a0e145c39b4ab5890a0f7a551c31b075a47c491446518b52194254fc50b1db129ae79590671e95268e2d2938e91e30fcc74e48ef84b64dd2425c1350069211e425884711dd23161758688914b0ebc3d7489b88ca166a449ca6b0a2e1484536488d90fa29d2440c50d14d121ee28b916c90db28742868a168473086486f8239160116e62db85b901c5216e77189d31dc60e9c504429b8536166a42bc50f1e7521361a984bc9097142c2888a62908f1424475484391be143c520483b907614442878a64907723c428688ea906b033473047a782fe1e9a40bcbb91b6a11a46d24697934a141c4d144f785e61a5a192c32507bd108612e932a81f34dac82581390426130c2ad855900ae13dc03740ab81f202aa001c0030841046600181188ffb000c89947e380062d523ecc003114908e600182388fab000c77c47d3800642123c1c0030f05048600181208fa3000c997418b8006062a29ac0030a691f0e0018ab48f5f000c95647a780064e42024c00300910d7e001835e841f000c107479b80064d121d7c003075d1e3e00193168e63000c994463380064a82313c003254d175e001910a8adb000c77944d38006429a22cc0032119108e00187d287b7000c8144209800608221e9c003180d0efe0018f9a81c7000c0714035800600d21a9c0031c4d0b760fc916a853739c42c6429181ba032c18283b4845b0e341a941db8826445c26041d7895e075a056c0ad220201542b241d780060e3c0c3930b225211942a88389254d074e1c78187070906460018e5b0f3600d20a1c38f20dd03661798916819346d496c8b52814b09d40ed406d86fe064201dc103239d009e2fb90990b7d000e001803b06d6075c013406985a6189a001c00300d101ae310821f07cd01a63ea803b004e075c88a8365025220ec3d740038006483c00193bb00061774013803b00d2075c5a58365025208b48c487fc804b345c5a282691a89000e0018026802f093478a40038076000c1b2803b0c423a0c06c80c900da01a400b8025060a09245774003877e000c211878e8007000c887803a80070364064806d00d20c147bf8aef00da01a406c80c9060a3dfc00b8195014a0efc01d86210a7610d403580250c2640fc44983db07a60a4416e81d308b200ec1e3806b00d22a8c14d80ed0286080400193a688b300ec1b287d8877f00ec88a8129027220ec43687a7061a16943f141d7807601ac034821f02e106b61348c2e834f469474740db871e456a06bc4e708cd01be0df90bd037900ee06b80d908b2036c2dd806f00d600ec3e887c323ee16b426984c70992317a01dc0d703ae175c01d85f90ec61ba43ac86bd077e01ac034916b03e205ac09493a30659035e06b81a708b20da43ea889b1102116401d80d901920bd418381ac83af0efc0d3803b00da01ac2b682f503ae1af4370863283af15b40eb873108b2035c0d38369113600ec036806b06160d8c1cc882a8e630efc194812920d9) (ReplayFast.packedGroup 6 0x2ae9d080aa824b16442b140ab91ee049470e812501560d0447b85df0bf21d6436781f5072215942098c9504ea0a1c17f84dd0ae507d62ef85f90eb21af405588f70b4a07d42ef85f90eb21c341a083910a9107d69288e26824b02ac1a083910aca104c64a88d3080623dc24d81f50bf61d643af87610d7a1c0439c8125088631ac4f789df11920a1c4e48cb90a963caa221c12501560d041c885650826325446988f703ea17ec3ac86cf072215942098c9504ea110c1438573862a285a221c5fb0eb21af4917875f0e021594201849b088609b41348d2d1fde34822a5c54b0886067c13682691742322469042ff84ea0a1c18a8a24824b17ec3ac870d01560d041c888f7024a31ac17f41258b4a23dc092883b24e504962b285fb0eb216943af87010d7a100c0fa85df245e049434442ff8b4a457417582fe8a93231417fc2bf01261bd423941f58156152414988f706820f1c2b984dd0bf60bfc3af876112561ec445187ad0c6a1ce42d29321253a16fc2e281f503ee120435a4573915e25442d28ee285ff177c2fc875f0c6a02ac2a488f7068215cc17582ff0b8a177c2fc87610e721d6435e849b115e43b42d288a9190215942a58649204a3fbc5dc45738bbe17e447b80ab0a9222bc1a08391056e09d493987610e721d6436786bd061a43b42d288a91ece152c49b819706f5152647b88af1262257c2ef91ae815b169432d40ab91ee152405682eb0156137441d85732622277a2b9c4dd107622ec87b40ab91ee126c77c8549015a02ac2b9898113de233c1208097173515ce2ef85f90eb21af493a8f3d19f5152647b89ab0a923be2056cef911ee02b42a4857319f733ec26e883b21ee25ea67dc8bf130226bc28890f68ae723dc24d82f1048233fa2a4c5fb0eb21af479f854919f63ce22a4c8bf130226bc2889272815b23dc45d8ef90bea15842cb8565082602b467b86770bf630d403f816702ca1d6406680cb019e3a9435e912f0b361684788920517621524996857299f731ac2ef8cfa9e7f090493a8c6b256926ae47b8f3d0c1a16942d3897d1356267c2ef91c89e7b16942d389ae9df323dc78288af1dc73ce487b893109ba24a24bbcd0b164609b46b248f7a7420d0459a8cdb090e127c08380fb231a0d0466d8b35090e127c0808b4b02520f5c47b85d90d12467c8c4830f124a0bc44bb48f79d6a2ec2423c8f709b6211a769c513166922ee2d285a71df2267a349c489092a41aa2b9c5a511750d061a085650d2634142b090cf0bea103c206836d19ee3b8c7528ed3077a17d42cb85670ae60a143f145739a4a0a4c2b98d4b11b61d0a79bc28515a216842db84668f130cfc42d841913090d062fa836d0f120d04793c49b1b6d15ce88c901105710d063498565081a32648678341005e31221a0c5f50d261e242b0859715ee33dc77184af0aca103464c8d05219e00d4619828515a2118c64a85730c2219cc28983409dc715942068c2b0aca10343498c99050a38b68678c489a0b325c02b82da8f1315842b2844f06da36da349c8a50ac233dc34983030bea0db42c88565219e10347168aef1cd24c1468287891d4a1f8c7858ed29c5b1594209840d220222942b083030bea0db42c890cf1e0a38b43c484db1dc63c2c6244ee3877a3b4c9a5891a9a0b341469282671ab51a4e4528561060633dc2fa836d0b2215943498aef1cd20144067912f1dc6188c2cd8f11072e184a788c565081a158486786331e160d4c7c74ee38ac222942b2859119ee17d41b683030d262bbc73480cf0196394c10e8ee28d273c1479a90610ec6384c47086931b211e262fa836d0aca433c206841318921e24785c3211e210e7e2d385a5073e267a452c5610aca17d4785446b88d6093c2df44718a2211c23c4c3bd0f12366a44dc5751cae166a050c0a1014616e444d428985122292788c56119ee15e23c4c979118627542d4878891b74db468248d791b6235a769c33f09b6216a5d8c5a70b4a2622336c20d176207b4336423d847a175266ec08f0116031c0698cdc847b08f41a94e9d98823fd2165ced31e220b2a581cff71606099c58943f587ea3a72158c05505613c2678492f09e4309d422e85a09e3f3c7c485850911fd3c7e288850b150d3c5e2c88af69e2b166c9c493991ce1043e1308cf7021d3c3e2b085651e17103c2cb4cfb99f640cc28688ba9e13141c286895c9e0f169c2d289b29e0b169c2d289189dcf4c4c7738ea29e0303342514eff921e144454643d3850a32521a5c3470696156a029cc9700a60b6a0a8cf970a720f4c0a8489b8b3a023c44d80349dfb36445a988e09ddf12542c24ee780ae3bba5b5cee716d53bee9798a569df313744d7426581c209923c4c78913a93bd625e85cf25ed3bce0ef86c297ff4c748ee4a0b97fe427c2d049d593aa0e9c1d08a0a93ab27241ce89d49de34adc777d3130152032c7604ee9830e12d4232850293970384908433f867e0e9c4e58a0c9dcb0ff42138584992b325415b4ee38a72155a76fca9d0a362a5276ec61d0c0d3b6e2878a829d7300c475c4ed981be161275cc46518651dae2f0876a9d674b1c27f4c47988e36641998d2c9d5f156c2ac8107090e127a16cc2d922553a5604b8f689cff44bc2c24ceb9ede300a65dce0d1bda10f45a14b47968e33ac5ee8fd9197539ee28d89569c5b25444ad8789114d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b495c858a85370c544d0859d04ea38a42f8829b12a6092c12082f10cea09bc34e86ac9c530c544d089e11c521d6435e927512a538a60a78a710486278218ac14f14e216748218275143238a44f082430eb21b3c18a4e29829e29c48218a1915a238a411f8e389c53213c61d8564829f053c8f44e27a19e001625885cf112a163c94184b30ba6130c0028f309c3b03f472e4b5f8dd21b1436b8b5e9c0b29141ce8a209bfb3b24813925908cd360e1238245006935b628d86d89aab361459d826b1a7d34de55c8d809a430e9c23542519a122c846968dab1b7a09a49984007844a099c00382c504a1306e112800704ce306a682c61106063d142b682bc95f73a9425e84c309663b9a034cd25163636545d980691b4114e657d853899ff1e042124cb98b42137484f4c3d847e4392192c3251d0130e609c8d8704260712616c5752149028686380a11cf12c0e11f800295e7412c2e78608957b3bb437984d108fa3c346fa4abb9b1e2ae66c18c3d098e30e20d6c1ad157a2ae41338b0309962aea55ccaf309962ae255ecff704da09ac8b441ad9972132c61681ad15791fe669b87f8916f0bd445b4cfd99fa246c179894699fb0bd46b64cfb81c23dc267bc8d320320ae2664d22d08cd32e65818cfc992f17bc76e4c8980c2019c58f4c81890211fc6d74c73891216ea624c51311f5308e5c38b510975040e14181028b23164443984291e32166a5d0d0c7267a0e025cdc4bb081a1f8a5c3c2450ac92d4664c8352894b13642524b4998920d4c20684ba96333f4c439842f07fe13f2583c4af249649ea575c5a70b5a2baa57bc5a715d7432496849ab8a3626aa4e4c4af10d2076c20687310ba926be765855e9357150c81c9152933f12bc58785b903b61cc21e7c28720760f3c1cc87811e5924e671d937282a305442f88aa2926717842f1896691f74c1c30d43ef827a0fbc26048f7953a143454648cf863640ea464c2f3258123162f385ad0a364aea45dca8108322a320c0ce27030116de5468edf253906062db858d1db5028e051818091371af43678694910f3bbc2cd4847a4ba06423d6c1831aa91e9e1478022885310a4772478786a6175234acead0d2a48aa3b6c76d06bd1a2610f8b350d12336a3b6c28f0f5d1cde702850f0a0e233237dc52125ea065c56946f58822130a35ac31b161d1a3e83a8a30804316b4010468990d2394c5ff41d783ae413a2dcc4af1d7116de7138b868b1b141c47d45798b4a4a622b9c5e30ed9064687d819089ef074473b44dd81c231ca235c5e30f0d01b649c806c875f0c341878924863b0bc432842db9ece0b6c5a4808b063a308c1d74053992e3414029801f20ea0ee605a8c2308cd0e7e57d8536863b0a1c05a8aeb2086123c3d3428b85e20a9a11cc4dd2539049609c8239024a2d2a107c399112d04961ba816526ed000e0018027804e2294092856519ba3264206825b1e6e30ea092c8a5024a083a12dd001095e1f42107c003114a17c401385f50ac2433c2b28c3b08262bdc145831d0206096c4998579161e33bc13a85ab0b6e0ee41cf9061041e1d947499362841f083c6c888e10bb213da1dcc8a5000615948678c3b063a096c2bc84130be22c3c013856115ee24cc2db85ab020609d4677828b060617ec3ac875f0eb61af4367863507723ce42358efd041f083c07c8c6726b90ee67828bb10cee0ee47e5446b9e724d8c235932d1e11158e09b8b188a97169c2d28992888714ac231905087bb33242ad42ff89ea166a12ccff716062bca0a8d05f2452431c0a8418b895e062a0c0c01b027a4c4a0a8d1ef06b1040e18e86fa81570b1c3474027800615848678565004e1034209873106ca054480880ab114a17c45838cef1e6e040c0b940ab86ca02ac1ee937a82a3000c2b2840f004e103486784130e6205442b083b5015622942f88b0715ee33bc01789331e6e096c2bc85ab1176060486b8e27108d02ae25780ab0317221c759418187263bc20a8c565081e009c7938365000502ae1c583ad20be0a3c0c540a184b2008a013c5650ac2000c2fa83650826433c206873107ae443c20786210b2e17c45838b0f1e2a096c2db81510ce5000e05580030aca110c01382ff1c8e103c20185f50c463cd40c087591d6a04a42a580a11bfa196a050cb490aca103c86785610bea084405085968a97176430685a513de277c75f851b13d515262868e30830327344e381811c510bfe17f840f0a923cd43ac86bd0cb63ab49278dfc8a9327244e689c70a1a49da0c0c9c906822732013c565219e3c2c2a540038bbe000c05585f90aca100c1d88443004e0602235c5490a1a141c4d64003800615942018443004e02ac2fa8623225211aa001c0030886009c7828f0920c1152e209840d0f1d000e05584430aca100c013800308d7177c2fc81818eb21b3c0c0893d068224da001c3930aca433c0c38ee907de18cc0018122830343a40528314804f177c05585f50ac2159467b8403081e165c6b985f90eb21d6c35e92750302226c23580271176152426e8341133d15264dd938f135d11ae2b085f50aca103c2cb8413081a433c79b878e804f009c1a087371359009e97589af004e16320c0c87d015502861ca8b5104ba06040c280a10b722b42092c40f0249110e6b980aa86831d7c31a87590e1a11aa17fc5a70b4a25f20fac5a50b89) (ReplayFast.packedGroup 6 0x34c424081cf0e0502760728107020203ec5ce8105198a0d5c6938aff006e10f42da81170c7e1a3431d86470c7a018468e80cf019a02746438199039206244e7809903fa44b46958d1905260f2423f84f5213e3494694837d07fa2fbc3b7855e813b18ec323863906ae349c0838d1d0592040457f806101f62e7401b8083020a331407281f313ba1c0c69281cb1862047404d84691a5613e41158193032a273c1bf8d188137027404d8297032a42b468c41f388fe11ec69491231a55045e32086b90c76191c31e8d1d05922bfc0308aef19e238d48d08fa3053e2fdc234819503320bec6958c8703e6045c896873d090234c21abc1071a3a0b240808aff00c203ec5ce80370106041466280e5093234a423f8d2f087616d431c863b0c82277438186470d7234940e58c31023233c47d1829f03e62bbc17d4119820204140b98101020a032c0639121069e0d5c1fd8118829f16ac0a7472d8dc24d6a368c5e9074216b49454649873a150230cc77b03e2226a2cfc5ef1d3d15de1798fc48a530904177860d0e8e1d3c35586bd0dd20a9c944832d1e9e0c4c32442958bda180a0cdc1cd0e0504960928295033628ec276c38d0f2504964ba812514be0a5448789c505de09043288a8c853b31dc570859e852b0a542948a9b053a1424546429d833628ec27685a7053913b60cd8a3b052a0e641c7812514be0e84503831b070605d42948a9b0ed21c7c930857709d914a61cc819b1476049452f80db0742281a14ac295024a297c0cd8a3b19ea0a761d889c4852b0a544e2812514be0bcc1e586df1c66066c51d829d15362a5429088fa853b31248274295951a04940cd8a3b0a122a6c116c187045a413a0cdc12514be0e740cd8f2b1e3a1aec74881751c661864546419b824a297c1ce819b1f961b447488ead02523c6c5468ced0a121cb20cdc23f053a09d414a819b13890a760928a5f073a0f2c374829c8337049452f839d03360e543fc85290dd21b5c99b81f10d2914a60cd8395053a0bac15b429d8f02049452f839d079629ac37086cf1f9648ac13a81750a52183c14e89c51062066a294c12514be0e7454685090a511fe6546812514be0e7435d8e911c663c6c91581750c3316949c78529953614a447d419b824a297c1ce890f16be1e043fc8ead19e61aec35e8f1b0dc248ac7a5819b0c1e4c1c2de86188ff304a454a88fb0a421cb67528a9a8aef148454a4125824a15dc51d872d07221e4e1439043016a123c8a78e59180d19de14380228aef04941c8872d121e19dc2bb8a070bca0e9c3c98ec70c1e16ac36b8d710b391e4e2d28a8c8e5b1c6461b8a7b153a2a5476f84d70af22a322dbc5e5074e21ea092c125121e27142bb8a07151a025c4ba828b8b4e49d412086c10d5e0a2a092c125138a2a342d488f70aee281c3168e9124ea25d22bbc57704220d941c9806b027206fc49c904a8aef2a342db89c50b523bfc73a85b7138a01ac51d830f0aed16de1b28a8d0b4a0e440358a3b1dfe227c8728751047e1ce42118a9d274229ec54a84d70b6d1ad612086748cef143c7278a9c8aef4a244ba43ad81da3b821acc3a112510c166a08d8904d62cfa0d6c1ad0ced0a463fc857684a3258c12089b28437146c9098b4e842b139c297419189d21cb20c7d1531519054610a80e280d701ac82f828f183a0544001924b0491054682f828f0d6a01ac60e92290006409c0a8818f1bfa3b620a8c38b04223144124406ba0be0a3418d8d1b183a0eb41b28291109e01ac3c983e502a2086c23180e280d70e2c18d83ad06ca417c35a828f1742284c825905f051a307418281070636346c7bb829123c20eb41c5828f0d6a2e841b2922900d6213c7ed88730b323ac41ac811d02a206449258250909f0eb41c5905f051e0c6c35a8ba106ca284c60e88870b0a13f47bb879302a11ad682f83ad0be21ad41b28aa30f2600345e4413d827a0d4a35ac5f10d6911660f784588f7717b494a44f38b5618542cd845d09e51d2e469859c8e0b183c91f8f3a8c0b181c94a8704863b146c06443158762014a14dc58f0bda4a0c8d680e105ce3a048f44243819204be0978424834716b453d416985e209345f492748193032451f81a325da068c0648a3f02d229bc53891f70a26090c4d0859726e2157c2b0910f00ba211c449424382d229bc79a875f0c6a169c94241a391da254c0d189a104820c7453041a382d223b473780c9147e068c30f862114e229b41218856834703247418a3e819305a453785ad02d229bc06483991056254a064c315177a278414d8a19063640ec4d082f30b4e2d4c0648add0e8e1aac70d82a704ea068c1c0838f11d90c5614d8a1902d239bc11f831525160bac1798f6713410c561d089e107320a6c50c8c63119e268214dc1691cde0c3c1ce829b23e6186411f877b0f021b3c3748b5f25fe3d2c476827505d60a543dd89a0853705a42d68a6e82d305a4121c5a514c105a6121858f14e205a457c874882d305a414d4243862a26849b8855f0486213c61d431592a6090c2d385f1053616ac1788241250e29c43028a3f14d6286418d8a61063a23b41c7831519ea41e471f43158a1a3a3c5364243853616ac4f082431342169c4a982f124ea1d2c360424393c20c542c78a7104861d6435e921d062a163c0018a70862b278414d85610abe4dc411f8c3f14e2)) (q (ReplayFast.packedGroup 6 0x1cac28c83bb1a5201d48504047821a065c274908f0cc20cc200ac27b013600540238aff00ea01345668d28809b013413d4075889601d2023c01504f6011c0618075809a34a2023c00d0086349c13d80471a524d547e3404781660b040e68d2b08f2406c2b38c73017d0056059804317ee00346938047039a34ac03a8c31002a2bfc05e80c51a521c4c0ab40c58582026c2428fc7086200b47f88d331a4a15d416a8d34817b010c5fb800d1a4e011c13d843500ee18fc38d8d2f0a7e137a00ac1cd1a56003469383f104f6005421a844b1a520f54697401580ea30c40628d1d05820034693804317ee00540868c87011a07943a98d29019210dc697401580ea30c40628d1d1cbe33c405e80b3001a349c13d81cf039a34ac0218bf70136038c68c82cd059e089c6928d35002a3eac59c868d011a022c29d8af103fd038e03a8c31018a3474160800d1a4e09ec0218bf7011e038c69a82d51a4a07ac3a98d29022e0454697411780862fdc0ca819f18f62e72071c1cd1a5609ec23c804317ee048459c81e50a76321c0cb8190818b026c16382c30592349468c8d35011e3eaa03ac00d1a4e010c5fb827b272a01d457f813f173a44640218bf7021607346958479086a112c1158d2880eb39f431f86690d1602cc160804317ee0034693804704f6073c04d807100ee01d43898435090a128c29d82fb0401003613d81cf00862fdc154800d186203149ca86691cfa1a2c31f80e3058202cc0fe83c71ca62bfc1768074818b134408b400d9ca6031464381f1001a038e0e68d2b028a394c57f8061086a0aa413d8479039e02241d6853b0935003608e81e5011a010c04d82c101c6122469a82c905aa0b3c68e8d251a323fd48568393001a0712062caff01da010c5fb806105520734695827b08f2073c04484e9182a0cc43358671018a1a1c16081fd05f70f1c176c2ed1fea34720a2cd2f055209ec0e7804317ee14fc0a280390b6a3c8c8e142a980862fdc0ca819f15d22e7214fc04303e205b214bc0611da216d20cdc061087a03b4768819a84f707c402181731a6234b4243809b1a66115424f422b9bea134433786fd1fbd07ce2a784a0839b010c69691bf0985055e6138076827f010c5fb810b033e00fc33293948237139c29941158a32197c847404d898e34ba021c043022a046c694804d186204fc43481570aae07b471b413f823634a4242813f1d02046c6948115060104fe08d8d2901871124699404d822a349c697809b009a10d421e80c2809b04fc08d8d29022a010c02681cd15fe12ec2e785d32396155c24883df089a34ca0e6c07102e10136021804d1a62153c696404d809a321c69780430a7613241548e1e809b04540268869069101360e68d311a5e132408d8d29022a349c021853b013633142ab804d15fe066c31f871b09bd0136026885e839b045409c90130975066e01e85b4823704546938d2f0272010c29d84370976046c0cd8c3109961f2c38b86f31dda2af422d85811a6207cc695419b808604544348d271a5e10dc09c853b0136055c8f78cc5190e056457f803d01da01dc31f868d13ae073208ccbe713ad04566978139008614ec04d822b1a52019c6968ae9173a020c08a8d2b08ee09ec08c8aff15fa039c0e486390c7e131c265868d1a6230c4243854f03da33145ff89d7190e023444e80e3076e0b040cd8d24823309ec1158d291a5a34bc2288159023230c213dc22b1a5234b4697843b02890456696822b1a5234bc7298aff087634b47298aff02722ba45ce822b1a522bf431f868d0e3634bc09c80430a761f2c26f8c31098e04540ab8d310e7a321c4eb8cc48457126469641459ca62bfa008c6f31dda10740088144839b0d0c5ce40c381862bfa021cd2d0136073469380431f76398c6988d291a5e10dc26380c880870734693822b1a560fc404d84351a5e04e41a18b9d008611a420386ed0de21bcc3218afd15fe112c0ac8d291c2a30c2115c09b0455073604d81cd0457120c25041cd8936114457f843501362abc6948d2f1a5607346988487094107361f984c707aa072466283471739072621d817c831310ec265817d984e2bf208cc4cb0191045e24c8d28817f16bc69a409d89ce44ba04dcd2d01ca041c07d8101173a2bfc01b809d1a6a026c03b8b97017e4cfa04dc09d1a6a040457f809b1a5e02fe21e843b1a4e34cc0be8d28813718ec32386390d42027469a810115fe03ec5ce8037020a33140838d1d01ca045c05f81cf039a07240e58d311a4a321c6188417202a386408e822b06de346404d8d2b210611a467881191a4d045e0c4811683e71cf464341898c76191c31c86a1013a34d40808aff020a331407d8b9d020e347406585991a320b0c4e78297032a066413d8c8706de31bc0c6411782022bfc07d8b9d020e34ac0c48d29022e1124222931b0812349a08bcd2b0312045c69441899a5e18e4379809d1a6a040457f806101f62e740418105198a041c68e847708b63bdc4ee84c70ace34947eb8d30822f34ac31f868d0c76191c04e8d3502022bfc0828cc501f62e740838d1d022e062429d8e6105e6407424c8d26822f4c640be81171a4d0626697809d1a6a429461680c90afe18244ab84d912b5045e178901c813b34bc1ab8d27020e3474164810115fe018407d8b9d006e020c0828cc501ca10f42da8639013a) (ReplayFast.packedGroup 6 0xe6478985a90552245a160c27b06d2032473d84e70a5e126c6dc42a9876204ba0fdc7bd0552196c7758e491d8a1b243bd81fb03fd04be16389290586255c1608943114e07e4064812f126a0c6c73d850f0a8e169c1e78916858f032445382c312ae0b044a18e7b0e390b0e160894304f638bc1ac89290c3a0b0c81790ed03e21aec2ac8e3321b10b0e13d8e2f12520b044a18359114e04a475289550192142c37d42c184f619e44ac80c9114e0b044ab850f05522312160c27b06d63ac430f821f0ab62cd43448798855316944a8429f8b3a09d470d427b92b62c0c4ad895104f60a562d2870481370c6c04d835484f7256c4a8827b1286000c3df850912aa176471c81e5126a026c48b427b92b6000c11f827b1c7224d213dc95b000608fc0358c3f1251094e2c7937d053508be52282f3135108ae2d28a68844f07e4097414b871e0e020a1c14b13be08ac463822713d2000c79a87590eb61af40a142278b4a163c4f3822713ca14343b842278456231c113861d0b1e279c2d6892915ee391c4bd422b8b4a144483089e90b1e1dc44f3414b93be24a40a588c7044e169483089e913be169432d874704563a1c1b591d113a508ae4ef85a5093617146dd82f506d6274a113c50d1ae627920a5c9df0b4a144432d86e1029604a4113906113d1089e94b81a713a60b744f2414b93be1694288862d1d22052c1964143847e3cac4e3838f13460cb419389e302520c2c0c38143055a0e1a058c0b1030e05fc7ba42019ada03220ffc30d23f646dc4228e8b0902073c43b41fd816a0c8c3c141f382ee340c83941e58bf21d643af86ab0c6a074670d80a516a5073630f90ca8393038423341bb8c1e1b5c5b4935320e6148c11783e0833f169c3a840ab9a1e35ac6d080ab164d064604d831481b303644a1418999f63fa20abc2f10482367c944410f82ae28e444a810e82af055c51585dd0bf21d6435e8b030659055e512810f025228ac2ee85f90eb6268c207868e821f28940878a390322055c51b85db0bee1d7c31a8b6482af043c51c81910bf61d6435e810f147206442fd875b021e28e4001823f02ae17c4193830b161e28c44d18a2482af043c51c8191139a177c2fb87590d7a0622087c93d032228740878a111d6206ec1b59297146e28ac20c85ad1b5a30b46e1410f821e17bc0cf88291391043e49e89cd078e055c51b824d0322126c0878d40833f064449e82f5078e0da43dd8d650a5e3d144118f552665064641481911472067c2f78eb1142228ac1b487bb127a28dc4e482f50b5a28c429785211ace208c6e3419f833e235c43e9362833f28940c88a39127a06ec2d2819e837719e40ab419f939a24f451b8169131a067c87f8a10833f27347628a368323287426d8a2a83134874001417d9bde000a0abc9cd1422163c17a8561047e3f120a3c36d0019051628690e4827f26ac306929082430bd4704411d8b1e0a5208bd34f1f3d04569a48560821b366c6ca843b1635042e28885a90c59038e5e6843b155903166a28b1a818704944b4841912b502fe6c28d3f18ba337c6eb91a3167502f6134875c81670e2c76740b1838203ec24f409b816a0914123832308ca00d203ac513108d019e482841911e90136593826b1ad5011e3f78b26808b169c1208af7014a38fa021c4471d9500561d7832880233394708400d802200340618d2c802334b4006809b214100360068cc5002205746948aff002a10ec697401580862fdc6968045002a07346958d29001a33140be845b173a1bf4321921701de06ec68e4045802a00346628011039a34ac694809b02ba2bfc69781c908762e7422d86f90e36138c9128002802b00346628d29008634bc2638d311a5a3a9472840119a5230c400a8011039a34ac69483f308ee02c40e68d2b1a5230c4008804d08b610d41f98477008e010c5fb810b00ce022404d81470b0230641978c871a4a194c678804508be1c1c31582271e523462026c1cd1a560fcc23b919a808f30c469481cd1a56010c5fb8aff0072013403a804708b501d60218bf7002230c408581cd1a5634a41f98477086a34b403a8d311bea02c68cc866680eb00347d68cc4809b30c46948015899634ba008c04317ee30c408581cd1a5634a423b800d198a026c69680151a4e11a45ce80110e2608ac698848703e5011e37c86fd1cfa190c05893428023010c5fb810b039a34ac23b800d198a012c80b8aab032a321c69781d1086e132c84780110cb900566188d2d1a520034662809b002a2e740238aff08a2399469881d9008e2bfc69784cb08a2010c5fb81cd1a5611dc033809b268619a469990111a3a127c89684891a69011e0e68d2b031234ba00acc311a5a07346958d2908ee0034662804317ee2ba40d88c8703a2005468e8e5315fe00e40778d2f0876132c03b80110c7100560dd8ae8801b34b4697800d1a4e0734695804317ee09ec0238c87011211e40e7801503362bfc14f804d09ce47bc0c98d33071e07c489f81c4809b07346958089001a349c13d8479039e0054697819b15fe14fc0268717016610d403a84de816734bc026871700862fdc0e68d2b04f600346938047190e14fc04d829f0166137c21b90a11a5102ce0f28513039a131c83d8d29090a3f1c21883ff210213f4129404d839a34ac044800d1a4e09ec23c81cf002a066c57f809b0de6))) (q (q (ReplayFast.packedGroup 6 0x185c2d590430fea0b6e93a87d6813f005444c4055802a027c3d4889901020dac774818710de143481a8711033e1fd414382db20c62bb402a863286d720bc1a1d05d0da61c3c1a1409f9132143c042808306d61fd41b7860f0ea21a1438881ab04ba027a1b7c5a70fe90dae1a1870b1e3641740c8882e868722640448083158e21ba12ec4030112097443740a3896612bc25883430772028c01a435d8c6a3892091c38f095e3ba40c3812307de18ca1acc56b18350d5e8678d8307a600d21a4cf65057d0d0e019828518550c6601a8633172502f605e8046862f183c74d86c5061e0cb44a08241131d0a5e02e804f08ad01462618051109909e65bb84cb179507de29f8d14825f04bc7e74197888e3f3a09fc4af1ee904be2488fd50b26304a086c3a7002d02ce2178ecb226902ae7af8ecb197500561b581f7021a187c3058eb1015604bc14b859502860054635813f0ee216944f540ab821a16b40fb88270c3e182c75883c70aba02cc13c824d02d2005c006839907d6406405540b3a02238740cb8e5d01660f9213cc61f0c16165413c80b0852f187c3058eb1072608440cb83e684f304bc41381f71d96126c6914265a29e3722113d31525b907de30f918483d310bc218803304c9043630f86070b9e043425d41578b4e06d2086c61f0c16165487f812f0c3e182c4138eb11d9615740868a0312e229dc0ab89c0821b187c4138ecb21fe043475881f7134e050c05885a7061a0bc474d854903d107de30f860b0aba43fc4138eb103ee27e44b389b702af0c3412081571a0e10ec68541f789ae146c2bc81e9136229720f4c50f1c8a23f20cdc2f11d2904be30f86070b9e3ac4097860a832f404470e83ec821b187c3038129234901a60868068822712cc2588d8300050446756810e8213151c0f881c50986024c7014095819639a2031c0b105e24b5200ad2ed0cf2280c4f78c6b16ca43242d289ee801f143c28d85e30a76062c00a85a5044e16b42d885b30af21a6c789865b0ed21d442b9854709ae0ea41ce87151e361a0c38881f7206a018c007817506e2066427b8197158e129c255845d08c2141438486571072222c7588804801f146c28780150b4a178c11385b10b6615e478985730a8e0ea43a8871103ee40d42d684d70d06196c38a800f08e606ac2018ed502523c9426a84a7097d003e28d850f002a169429d85e3044e16c42d985791e2615cc2a383a90ed23c6c3a8871103ee40d42d684d70d06018c084865b0e2a0e74316819506de025404b8553052e003c0888113032e13140cd901515b2392c656419b98b6392c561419789aa0fd42e641138a3615e426b85b30b5a178c2e5831709aa3b541ae805e822312b418c8112821306541b78109012e066465a901518ca003e32a862f0d4e003c088827906f504262398bd70336405c5a04063832a0dbc85d872f00c614dc246849102120664239840303363b546f29017166d04260848197202a32c44788caa832f31844788c588213132c3178cab02120632031c1e903da065c60f80631e4a18bc0d5800f0222025c3f94197832a065c0cc84f717c60d0c5ba42278a36178c7464015844e00520bbc4d714b900560bb850f032a0d2400a8357147a135c0a7821a86af19e400a4349912a05de0bb818b10e2143c0ca836f0a36005453484d708d6150c1d3873513e61c842f88785133e2a1a0c5c50f0a3612920bbc1770a1e4e6c0c587850e461d6c24b93990249062e28d84a5150d05de965877b0efa1c843ad8785092e22549cd8a86802b146c2f1853b069205dc0c58a670b5a4b2c8fb8b610efa29a400a8a3c83170d24287817706de146c2f18ebf027e135c235886b024a0e9c4f885ef133d05de1a4853b030205dc0c5434991fa04fc47541778a3605dc3c290970e4216b439a8a6709ae150a0c5ca8514c604fe26b813e802b12bc748856720963ac4752813324d643fc619818b10e6118c06e80230b76427c09485ad1d3222540a184cf02d20052198c50d19d90c0617a81f485f73a4490e42eda6fa1e3a16ace910eb64434193425384a63cc2167ce4921ca183c175823f0dae4d8415b41ff8cb61dec370862d0d960e8492383cd05f207fa166c4191bed04fe2f1851b027d0b1e09d85b90e622c3a0c8d0cf03210b0e1f5874c8583458467b42a9881e308a051c39501450a261c787ac84bb16a4238424381a60a2210cc5a7209105062f5814083f72e1c3fe41cd8c3a006a0e0c87d042649a461c8d870ac6319a00dce871c5e2aa42ac8bff08aa399c5ca801b238904be10f8cdb166a076c7338bfe81630324097827b209604e43df800512b2179c4a880d912ae3a944aa850725da250c0588935073a21ec12192f50b5207c40ba825d122d03660588935019204bc2f180d903e208644a1839d19e64cdc09486df1c663a9430d852112a90366097827b156e09ec30e812f0ab22aa424380d9016224d424f8e5b01f607040e2817502523e841cc839d169a250a06cc27b0c3a0364289855881b302c449a812f0726250c1ca80c901b21b62058c12f04f60e3c0e686eb2382084c24380b0839b255c06482a9039a3cb43bd86bd125239ec09782c112862b4c87681f102521bbc4aa850703f50b0609792ed04f50736097838f04f60e641ac894306d60732154c95112ae032473d85e3025e1434160895501b6) (ReplayFast.packedGroup 6 0x443f8880d07420c345b787cc8023002405b80b9001600443f6880700920c345b787c88023015c00841238b4e46a2008c507010a022400887da80af0e84042808909de3ccc9c540498742201a005c00b02460a3c18d85ef01021e1c024805724d10126005813d02460a341c78089010607140e18369176e01245dc413d8016048c147831b0bde020409e85d48247002c05c8369063617bc04480871a9a48b41e28d4e8173002c0408122816f00243ef8841106616a42868361206900460cf872709dd002e0d98011001602dc1b480850112021c64f8d4d24160e746cb40b7802217bc00580090112020c04387dd016e0e6405c8369176e35340d88e4119a20d6c1e4823b269a358205cc0850112021c5ad8c8f055a1ecc1208c7e816f021404480b706d2327a05bc089010e02dc7ab920b1a920bbc3d940b781120da46cb4011801600240448083010e0ef400880b70fba1fdc1d08d5717820bcc6b782d71ec102de0048011010a021c83986d70f0202dc4068425100502de042808720e61b5c3c086d30d5e0df43f892670fd10046042881510821fec75b86d70f022d6441b400b810a002c2898011016e20543fd8eb71e922d5a05bc0090016144c00880b701720daa05bc085010e0dbc3ee40118016144c00481b3002202da0d9c0090fbe20540428087036d004604280870022043c83986cf0e5a1f32008c00900223904005848d03ce1b843bd81b326b610943e241b38f6606cc95741e78106021c355821883670e642158e6a80230024042808700221f7c0db88148023002c7ed8085010e00440d983bd0fee0e8464641b3810a021c1b48c8a8023144c0428087263e0e742f085e50bc632341de81ef07820b946458c83068a079c60b400b810e004400581b3102a06ec1de87f7074235620ddc3691aa506ce004800b010e02dc04281b30bc64c7c0dbd03704821eda0d9c8370012002c05b80b9873a02e205bc085010e1f7c3ee931f0bc61fa2005c00900161fc428d87e88017002c087851b103d002e004800b016e021404383790da61c3c05c80bba06a20ca05cc085010e0de436986af0106086205bc009016e146c00540af8ff60e743fb4011815e00242cc8e41002202e405d81b30376085c4398d468367495410b87a31a8d02ee0db86130c0202ea05cc0110172020c5eb40b9802216644168083001239045ef849b010606ec22483b7042d004600480af017200441d981b2837717b48eb41b38906166472084fb032617b42c385931e021f1a0c9c5ad042d004600880b9015e482c04186151785004600480af036e06c44168613001602ec300801081770dd499d40b9815e020c004800b0b3202e405d8b990a7a146c3f48add106d02ee05c80bb1882012205dc59901062f6205cc009001616640d8882d19ce14fc70740af810a020c0578b8d105a32d2057c0b9015e20b40428083171d02be0428083017620b45bd8b8b0a7e02ba05dc009090620b48f68593075d02e6004808501062e2405780b918ea03dc0dc90c3098502e6042853f196502be004800b810a020c0438841021e0dfc3f8400984f202bc0d98b5b010602240438bab076200245e08fb70fb1002604481b3010602bc0048bd3037618545e84009815e020c04481b307622d6c6178bc104f221f40c98b7303762f4405b84d1178e00240418089010e0b8c5d54009810602240058009017202ec2b38583173e0ccc7fe825684f321f41d880af036606ec041808901c22d6c0c98b7317a248245e0827909260ea45e342798112020c5e8861517a506ce0dd83b110fa02bc04181b301c2037c247848b078209e419e8193210e13ec2ea85ef0bda0f3c10b8e2307a60eda0d9c1bb076221f405781b304f22bb40418087185e2e9c043808315da064c5b68bad1cae2ea41d4c4d1016d09e60578aed07620e5413c8f57057509e604180af010e2ebc0dd8bad0c2a2e9a0d9c1bb076221f405780830b3206cc2f785ed077a085c4398e23067a0edc0c98278867b06ec057808501060ea45c641b38b3206ca13cc3d3079d06ce0dd83b110fa02bc0418e5708ce3324018833d03264d1c1e780b707a609e41ea81b310810f568d883bb0e66150a1e9c0b7010618545e784d116f10f3e0418bc5177e2dc426888790a2e21d219ec1bb076202bc0428083171a2e4430a8b83067a2e020ddc87d0a5d06ce1ce810e816f20dc1ce881e815f0a4c05780b7017202ec04283d3036606ec04280890106021c1e741b38366021404380b5050e20b464843d383660f4c1ca80850c2632843008cb687a720b41d99350879f0eec3858ac71066206c4308cbd20e50eee04280871e360eec41e907310490eee38f8085011213ba0ddc84110ca221408785a50a1206ea0d9c1b30102028c25e43b797462f842b58bca875f085c0428083010e2dfc5ad8e410b322df45c8856b170a11245c743a9970618545c8437f84321aa478d907286f70dec900437d8106021c10c437b8c3a35ea1b7c7db0bca4c7a1b5c8150fee4afc3d9425d8d5e086202ac01500a9027e04f84f080ab0dac3d4836f0fea020c0438055071620bc82e86d30d5e1c3c12e85650b4e385a1b8c51110dd0156727805486df443c02a436b8e32015204fc4a91105015602a809f002a223c042808909de145c39187290e4e3a4436b877f20ba20bc03588130bca)) (q (ReplayFast.packedGroup 6 0x24327417980121c0a0b9cda50aba342206cc24101b1053e1e58a44829738e44c34149a3b2097a09ec5a50a1a435a091c50d0b4e2b7432c805f0b561abc11f829e81ef143431682fb00bd03065a88b9b097902de4e580c0815309040cd409f85e20fe2047c5170a4227da044c5f90eb21d7c35e86351e56283c49d83011445021e02f8a98810b4b4c48e899681070e3c90040558b4e07e402a4081810204046dd40819cd201b6580807e80c30b8404785d71595017e2d285650806017c12790d680af0c2c0a5405598fa4ba2024c6191909004626880c880170194030827080130024005875900a9002e00586cf20ba002439086bd01020214044881b00921f740088327245e172418587f7103e000c64c824506a6420410b9077104a21a420780211031012635580091606027a005c7210d7a1aac04280890106021c06d8049001608fc19683270252172c83a8057013e0a9405b886080af021404487e700ae1fb2024c0db0012000c00486bd010208fc02e832d0252103420780490fca1fa426d8123015248cc07b838f0c9a3a8c3b6806d1855048e2ae808317b9036e35e80bb862a08fc193830b017306441aa40b78c1a13c204fc083010e39ca02bc50909e101562fc85d90011012635585a7010e020c1528011847e002e0018009801601543db800b00aa00243fd80570fbe020c14540098092027c02a8057001602140418e2f1082143c00881ab025206a40f8836900123a940b681730a5e4a3c8f786911719004604f80550016012471788410a1e1a0c02a80570016067c3ef400b80ae002c3d5809f00ae002c00887f120621a0c37382dc8023012430e800b00ae38bc3ed87ab05ea0124368811d042d002e04f8083010e02dc00880b903e207e43e6800b04ba1a02005c7b10092187404f8009010a020c2ac851301761f24005850b24ad02ee752812902f102e6179809f24de021404180870cfa1aac0d4860d054500461208011013d02de04f80490106021c10c86b10d0640c405b8241002102de71787cc80230bcc041808704321abc37283d10d5a3a4419681a1002102be3668f4a813f002404f879f010601543cb80570f1a021c10c86a90e3e02e204fc009010601543cb80570f1a021c10c86a91e3641743ca86ad1d2201242578ea5025243b4921879080af015c05b809f010a221404480af20ee21e2057c057016e02bc04f88850a161c7c6768864816f02bc04f8055016e20f42858055013e20f4024861d010a02ec84b811d032502de02480af010a022404180870246142c05b80db20e607cc36a84a70d06317c0d540db8092187406d4123813e1f2404f80490c3a411c08e882516c6085a06dc0db0c2502de042808920ee1c9c3bf85210952142c04381f3236e425c2d59043016d036e1c6881e8177015441b40af8012015c3d0809f00121e7c05c8727015d02e6042808920ee1e72057c0490c3a1b5482380b880af027c024800900aa021404480870a7602ec3cb879f015e13bc28b80570e521e4436b80b906360a1c81d829d037502ee04f80850112015405d90310cf61c7c27783bb0cfe3a4404f80090102014c11f922f0136201a05dc09f00aa0214044883d09de1c9438780ba813f036c02a809f00121e5c2878833206a16941b040db810a021c04f80db206219ec78d90730d021c3c0448083158e064440d40db83220024091809e815f0024308838d01b602bc091c79501721e7436b8cfe815f012402a8085010e40c433d8e331e3641cc40f8f2d24ce02ba06dc04900aa205441b905d0dae1e047968b59015f0524057409f8092002402a80850106027c3cb88410c3a411c40a905d0daa1a0c7528129106614440d5409f8322002406d8795010a020c40d85a50a22027c3a840db8012021404390731e36036c3d0812310c9036e042808720e61b5c3c08b09042e01240048ebb01b61e742f1814f238d036e042808720e63c6c27380491c5e048c8c880db0ffd048e2888cec81b704a45b340b98012015404280870f2a41cc3cb40b79c5e1fda024c0090f520dc40248055109200243d480850106021c05b87f504321ac404fc683013d02de024805510920644417905d0d9e16243eb409fa49e06aa024c055109200243d4888f0a1600443fa80090f52015442480850106223c2858049035604a40448087097a129c25881f3077220ba024c0090f52142c04280890cf61c7c04f400b8ab6130c25e8ae90a6615648098b5a80130024044808501721aa438f800b0092223a005c0b90d5e1b943548f1b00aa002442480b70fea002c042808720e620bc179921f03ad02e600480b70fea01541be8848816f015405c822d0012223c05b871f001221bc2848cec81730024417800920ba1b5439380b710fa223a05bc009010a0224024d0771105002e00488990092223c05b87290dae002c82e882e8017002400583b10fe902de0428f591105012602a800900161fd4024822d105d012600483428017002444c800b111e141c02a88490023020c0438122801700240428087001620bc81b82410fad002e00480551092002c409889901b621bc1cc85a90a1a49143eb400b8012226400587f5001200444178055109208b402b888e8023002402a8849010a0e6c1bb886f1e360cc2005c00900aa2124041808705b60974360400980aa0dec00580b70012) (ReplayFast.packedGroup 6 0x26c51e882b073a285a04dc38d07621e4a005c09b00162314064409b809200442b3802701362adc2768e2f0162216c00b8142813702c402485ad001643445204049802243fc01340118016004402480b1004e16b41e3856705ea20ac181839907420e744bd89870bde0da48c98d6b00e3431c173802280c716b4961404981362644005801195d602c2005c00b00220434058401180160c3400880270092261c93589910742461c2d68d3d0ef62ef40f886bd047e0ca426781a111720e3c90086ef0d2d012600580490762009c1c6920124d6210c1d080170161012619780270162005c87f885a80170044013804912f6002c4c880631c5e01c2031d2ed004d002e008800b0092261c1ce882b0161012600580491c8e20ec03189c7118e03b488789d280c738bc0134049804e187441d800b004e187c30e861110da018c2d685e10091002e008802724d6002c4c890470c3a018e520850d1479002e05885ad0bc21834013882b05ea17041cc83a507461d1c3a487450e9e1af434e873b1c661ba48a9916b02860c6c00583290b92052c2b7400b8a7a002c0d080630ae209c423e81b680c70c6c0a580268023178401380110b5a053c03182f302864a2c18d80b107324b743a4869d029609ba031c027029e49ac2d68011052618344e9831b0162018c96e82410e8e1d1411386ab1c661ad415390ab04ea06941cc8381071e237a0a7c011029e02c42d6802725ba0bc412081430e8e1d243a286bd0d3a38cc996832704de42ac504830b04960e641b3414f8b5a17840a780b125ba090429482270a1204a47528a1a829f0bcc9c2414b8496167a008c0b10bc209342d692dd0e921d14365873b1c662fb42b891530b92004419d40ed96122d7c3c04049873a0124584409b802a009a03ac097051501c629889a4808b0e7434a4027808a009c79a875f0c6a1d643558003047e02c402bd2dd014a19d2013c04500ae01c411f802680e3011403a80570bb202c43f08f350ec61ba43af869f0eb21af4193832d02960c44189806b13220c0c03182ab1e5e45ac139824b05a20e9403880ed242e00e431c8103019234040cd81790b2e106c6aa407580ae01140e18f350eae38cc3ac86bd0eb6040c452823f1e560914867809b142e287c4d1825522a6286c03a88d480af050c0be804480133b140044045808a23d411582db148a015c1ca814f0346288470282ce8347011447a83b100ad053e534804511ea1424446405794d208ac16d8a451352053c094805703e246d4370865b0a123a9453a4057829e04a416d822f1352068c02288f504560b6c52281d30c1e439467a8e3f0d8a28841cc827500ae0c9a0e9ca69008a23d416d8a450a1229d43778a6b1441053e16d822f135229a402288f504564acc8b8832d0a121b0435e8a750d5e1b84150814f1c0a09d41cc81d28347090413d404585b629140228b5f14d203662d2827c808b288406c8045062a26a206cc0451352217412381d6808b0a0c4f4831b05b62914179805514f202c406c8651008a142c2948a7516a612bc84081a2808b0b6c52282f300890a0e16d8a45050608ac1178a690a22491a141c38d032a2174060801d0506091464a42db85b6288417789a905ca23d453480b1265a3ea405442db85ca23d416d851114d10b6e17789a90b4e1964357830105b627a2180c2ef1352417c13a86b501610bbe177910f14f10bee2d28c3d00bd0bbe17288f50a1e032418e85e3001e2884115880125750b961728a210e3229e403589e901ee29a2172c71914f20bbc1728f2a85df08fc534850d00bd0b9638c8a7904561b14440860e85b706d413d42d7a66a02c216ac5e91e5e3aa474b41ef8bea22942cb81ee854b0c8420040f78b4a03da151c5a50a8d09467958bb083a30bcc2d382930cb6196498887470d5e09440e8429f9592330a0cfc1d9033d0a76795810e84bb3cac49f423b84760494001823f00ba30fc4fc405d84760494001823f00ba21fc79a87590d7a3cac04d8a2c847709745298a7f00ba0a7411f824512ce169417a85c50e8e1d3c35e86e9245e3cac79789f9145a0e6411d429d80ba21fc2b28413053a0a7c48182a30c02391a151c1ff26e21e3a14fca7f0a220974529896705ea4c4214eca7f0b4a0974529896705ea1b742a481f1039a2a4202ec25d14a626dc14e805d1c5e27e44b382410aed017602e8124853b2a444db825d14a6259c17785a704f315247128529013d097600a812500ba26dc12e910f1521097e9b2878e84bb049479a875914fe02b628680ac84af49d48338f4e80bb0174452423b871a0c6c2f783691742464a116c38f0ed908662c785ed1d1d085e6f1853f19ad080e2d390e683ff10342b241ef822a3d8a0f3c38f030e0dcc326410383ce17c418d85d503de2a940818b5083e7364438241ef8be2079c001831b0baa12c486d8b0f185608cc61d87410985040e122810283cf07bc8678003048a08fc79a87590d7a2d442f88c3b03ce17520f7d3991e6a1d6435e8003047e17c45058e7127121664196812926ca2c1c61541e78ba60c2c19584c083af09145a441c580ba000a0e1c2470005017611f82d50e92169c10182931ec6016602c805d0985002600481fe837700247de41b780120eb20d9c0091dc101e600480788357002468f41a9801221da0cfc0090ded066e00486248327)))) (q (q (q (ReplayFast.packedGroup 6 0xda44dd852f136a3e9426b8dbe810b01540424087912a004a042c08507324b92042c08505e60a4c00985ef078e003c1818d77073a021c1c78aa70636225c1c0855f0ac2060c14787d2810b4b941cc8085073a021e2d382f3021e09e449d40858026163c18d80a10b3d01567178013801e02141d88013000608fc79a87590d7a015419385c70111021602a808500263cd43af863501e2171202ac055038a004a02ac0130006015411f8087131601ac61f897e813330ac84f81c91971021e0a5801280ab004c0078003047e0a4c2ec819507621c6479a87590ebe1d5c3b0870d0c6a38cc39c80551c722084511810f26c616942df81f5068220742d585b30b5a0bdc201859b146643f422e800b08de08e420280990a3e191c0c94055802638e449d40138026003c1d88a870b4a25bc51a830f0026003c02a9265221e296c41882f504ea02bc97f405592de28d40098a8705f62a64887812114b5004e4df800f12de027c0e09264801f003c00980871216015478f860f16be28d43168e91017607444df400f801e38bc04d88cd0c3a01540588c530cb61d1c08e904513fd02c6043800f1c5e026c17a892e8137021c1d0805501364b9c1e5409b80aa021c00485e507420c34007861d05ea0be404d918723f646dc2d885130ab207c419b83cd0d7e1b8c0d486cb03b241a204dc08707421dec3c086bd0dd243b41e681a11159021e0438949010e003c0098a5b1c5e276430e811d14b205a44cb810d208e283a02ac00f00aa026c717861d010e047404285a712fe265c36889bc8137004c16f40558026003c02a861d013501568238013001e021c02a8a5b141e38bc4ec811d1292043452c405580aa004c04dc5a5150d015608e85a500aa25b449d80ed11590156007811d1c5e0bd404d89ec802717640098003047e02c42fc87590ebe1af4380832d025241b426189010206002c20184db087e2422009c013000608fc1228055014b144414a405590c60302009c087000608fc79a87590ec61d6c35e86e9065a03c412a81f30e0a33645244011847e0a52007c0550022021c0098a0f11ca003c52740118026015400888d91202042c6b6401183f2143c05280db0172004206dc141146902e62d2839d18422a1a052c1f9014a1694511830f073a03b435f823f1e622a12052c1f90a1e004463e86e105ba24ea02ac0870026043c52b890716be03645414013814a048c009896b00aa48bc93a823f062a26ea02ac08714ae1af43708efb1e5d004e05c850f0246036c04380131292055c4cb84ed0b1e3cc48f3937103f9004e18685e50a1e021c0fc83a1247a01543b9924d00121c7469e83370d7e04b409586e30dca1b7c28e851f00ca089411f86cb1c6641a48fd81bb0b6616f40cf801301ca09a40798093029e0e3415e82bf04fe0c1a0a7cf311379048e05c80a5010e27644fe892f05ba1b8437286bd0c6a02ec712897e81b702e405280870246036c4ec873713fa0b743708f030d7a169c05d897e81b705f409180870172296c54c81f905ba095c37080db137d048e05c80a5010e048c52d817d13b1048e497896f12d60e840fc8c208173021c47280a5119a241c456854d024608fc18a88bc814b029448380b9119e22f4091c08711ca048c47c4143912a002a085c2f5115902e61cc80a5120e021c472814f117a0bcc1e586df1c663cb448040a5810e029418d810b028602e44cb4143814a042c0a189bb029f0c6c05c4143863602e40fc850f02860f4437080f10cb5050e043808482170604043810b0b4e196c3a382990286027c4a441438b4e0154031928c8217296c02a8a98814b021c2fa8623208e02944dd88bd031626d2052cf350ebe18d404380a51c4a2392052c0a51e6a1d642d38c7c814b3cd43af863514ae169c031814e810f050c00a80a5010e3cd43ad8003047e38e40358a2311b2042c4c5414382863b4c0cd4143828600540528f350eb6241c12a8a828337021c00a80a5028647dc887814f82062a5a0a1c08700d60054052814302972c0c71c4143802a029446c8141831628a2052c141014a0e44448808706ca108a0a0ca99028228d4485800f151d05060528c1d010d029678f896f137e169c3168e91010e4cb40358a34810f00540528a011216021c4df896f0516025c5434087802a029454385a51e3e2804186862d1d220c9c11f910f010d029605285d9000608fc79d85a5187e27b2052c0a5221e0602078c5a70b4a26b2052c0a5016305f446640a582fa25fc2d380031c2627b411f8237014a435a04dca2310162a12020c1010081009e140934f057500461ce8eea8017009c00a800b00220864013400b8016290c00880270016026c0418a1f01622adc4d340b1873a0b5a04dc00b11e6026c2888a668137002c05882f51c6216945334011801605040138011002a290a008c011001603c40a08a1f0636009c2f780b10136050c3708f2f07320da4302859e8287002c634865a8137002c2d3809b134d050600880270b1e0a62078c0b101e20bd410040f1804e004442a800b14ee479c7988413081a08fc532825b0b4a29cc28490e522e2043c0948005248500460138253002103261d086c90dc21dec7458141079646dc8fd82d301e214940d94049977a16f47e24011804e005400580c913ce29dc521851b23ea02c2005c0110ace002c2d280b10092) (ReplayFast.packedGroup 6 0x3b20e2c1030a22036a076c60d038a1444076812c838b04942f080e30b5a19220e1c4b5243507066f084cb18a906ee00883a1125906de6b78c9309d235d2055c0ab001503ce187830d01e506ce7d0810e830b061400741a9a09e003a001c003062d030e00180c280cf000c0334125800604920c7c003031d069600188ba8347000c78f41a180063c1a0cfc0031851066e0018d0c832b000c92f41938006494a0c8c00310e1062e00187a48303000c271417d800613920bdc00309c105de00189fa82d3000c517414f80062a4a0a5c0031429051600189f28287000c4d9414180062a02096c003149904ae0018a8a8247000c4594121800623fa08bc0031219045600188c08227000c4b9410d8006270a085c003133904260018a048207000c51340f98006263a079c00313a103c6001898281c7000c47440db8006237206cc00312c502fe00189b88173000c49140b38006253a04cc0031209021600188d080af49740074045895e003a010c3651b75000e0108057000500860228021010a007c0018e2b013102160018f630b3a16ac00180451e6a1d6435e823f04a243543af4045804230dc022406391a6098440786b6808b00841c780450bea0ec403181ef0b2e008c2ce811505d21eba010c0030042015e12281c301090086001823f004238e40598f350ebe18d43ac86ab0eb6015c61f80b9052a095428688bf07ae22d205cc98900d625f2059c021008a3cd43af86350166152c4d882f50b8502ce01080451e6a1d64355875f0c6a229411f805720c2364425792491ec616742d585c1116e0bd42888992814b0bc417a899a808b040c02240639d92000a022d3990089008603180a5032202940318021001e145c82185ab22e50296001823f00c6008429d80a501663c247828704814b0294010853b115e228445485a920c102ce0c380ba814b008405285a70316246a052c0210a1e4182031c003047e008479a87590d7a3cac49b850d052900860108003047e3cd43ac86bd0eb60cb409482550f8212f47528113001e3c143c5402180c6029479a87590d7a000c11f8327065a1724094906d020622ac00580211161018e05c871900c60e546f980a502060aa40018245048e17d42cb82ec80c702940818f050006018c001823f1e6a1d6435e825d016644f2031cf350ebe18d43ad80bb030e018a05dc38f06e63a22031c00f271e24644a2806312c102e605c891f1e6a1d6435e800312be08fc2d4829d065a1c1409481e71e1102e63e78f350eb21af4001823f048a091c196812904bd029605c8003047e02ec0be80a5114502ee0be892a817302e438c80ba817302e486782a9008902ee0be8930817302ec0be89110bb202e205dc17d124d02e6001823f03c902ce79a87571c661d7c31a8b090b5a2d4c48940b1856e045c15e40afa0ea003a056c4fd001d028e826800e814304a404d409f895e140c152879a81373e8475681750d7618dc27f4087897a04a48664083815e4d9a02cc85308ae002a008c011148e01643a3808314a2187408e80868107291c02c87470136238c041823f013e169428682fb22e22834094838f03ce4a3c084409f802216941d88ab7141a05145284083948e020c008409b80b21d1c0088a47010608fc52385110b4a18b406c90e51d221acc50680bb132a02a44a340839e62021a02cc6bd0022026c528809f11c62adc04180591329027e52385a51949026e0568a4680b3283499689468023291c52a8011008a01643af86350206021e5b2823a80b33cd452a401194aa4e6c61b8003148e238400840458006016402780450492433c0604045800608cc019859d1856016400182350bea12bc0228f8f0b2d0216716802d806600b45a440598006027c02c849b0aba002c0428ecb1ebd02160058003013e016424d855d081a004c04380851ebd021e2ae858a810b3a042bf848b0b350166001809f0aba103402c85f5010e026c221836d1d020212043c003013e15742068059010e002c1e3910f0c42087c59a8cdb07ae2d2c91983dd1a72433c24f8b49020e3b3c11883e5066a056c7408b47017e038c21d817b15cd027e02c8003097621a4258809ba19e30ac1198b4880b301640014087800617d400590cf1ae604e424d93650136157c0fd9075011230ac1568f631792021a04dc4130136433c09c825e8137000c09c936504663a9461540899e2e3402043c04f06da3932042c00b008a2c92040d24d11410156310866d098501160018653019e01cc2af808102ca3a9477a8e7e80270b0c3a5400f810a0114009883f00aa021c005800f209635cc09c8a4f14ae001405984d709360b3452c4085802a004a02ece4d00150156009800f25da011400980551c5e295a02ac0870016004c022853b149e4a3c29784d706d236fa024c395209643ac0514045801e04e400992692096011402489f5101222546b980050016126c4fe89ff1d96135c1664049801e004c024904b0ba618746c3821301f247041ee853880930e8400781390026412c024860d10ce00143b58a8880930e8400980090092169411f8f31150a0b544ae404580aa0214044800f00ba2a0c2d2839512d60bd436e85c503e21d1c35e86cf008a0ec4087405d810e002c24d852f013616942868013001e1dc40bb805d0b1e0da4579409b802629f428d83691b71022600981430026)) (q (ReplayFast.packedGroup 6 0xe6402281a320764924319406b831616949cc81fb0281017e0d080130042015e033809b00d6019c02b805f010901ae08680f701e10086035802080bb12c41a987e30de900860509399093600842b281ff082604f41b2805c827b01143e8808d1616028a02ec195042a36e2010c0a12732126c2f880212232397c329807317920d941da872f063e36e40c68195014500860509399093601742ae802080bb02849cc855f06ca126c0508f1700b904965918da7001636b2061c141025605142b981028143028488780c3081e2e1c8678c990d45030e0928597135e126c6fd81d30282053c2d6813c815f02ac2ae80588143030c207814b014216ac9d0859d0b22166c7648f63222e02bc0f782968143030c0c8819b0d2602820cdc0c303224e84764823f02961644207819b1ec6168405c80af025206a405481b50a1a089c0a141b5844e04320d4c1a122e1066e06193a11d92103c88b804f015e02e426e8c7300b106460c88f0e832f12c425d4191818616747b1911720d9052e72a80c38b2e1584764842f0b2e030c0a58055047e06440cd40c3824a165c2d680c3032d066e09280bf0b5a074c0cbce0704ca37ea0c8c1a105e20cb436086af054e024c5e48212829704942cb849b1bf6030c0e980bf0282053c2868aea824703747534085822a0214091409b8286026c0a240b38166052a06cc0130b4a062c0838719025a20c41ce82751f9604b436786e101b23d2a059c2030165021603381b50109062e2d2812a8307148411d40b1871a433c1438323016200b46c1415783ba0eaa0a8cb3d09d22d020a3c19b0321017e32c805f0e1e08fc56f8f21046d048608b82fb024104d62d2812c820f169408140d38022427405f40578212055c0894013802608fc0ff83b1219e15942098057071e034c95b81350175034e009823f219e159420981ff0306015a009c0130b4e041c38c815101a605d402b81950c1e47f4966410780ae004c1c7818b0a1204b42bb81450636041c0a381750e521e040a090770a42178c22e82770c2d051e17986e90d66051a0c5c18b025245c20c5c0570762433c1c79365030e4adc0c1c1830175061e20984c2812302440e141518762079c19c818a80c7018c2ac4147a5f6386a05dc035051e16742d080b9891e035a031c3dd2005004e1d88143076202e40a8810b0b4a0c0c03180f106da004c0c385090011004e17a838f0176004c56b8aef0c62399c6b14063863616941d88151021602e417a8063024a0e3c84084a700ae14243b48e490e3e0e641c1817509e64342031c3b101720544085806301e20c6c0d0838f0b5a20ac86883990a12061c1c140638ace0ec405c8151065e0934031814682a31c641d8815100d60e3c5e4821102720dd40df907b02d5062e1c78187008a0fbc1c7818703160a9442592b682a3188c894410785e60e1c1c18275073249e202bc18700ad034e1d8838f01a6033c108910881a7433c10381511d41015e02b8091018e034406980d50032071438c853480af0e3c3098057032e0a940c581a90ba6041c1c18387006a0b8410441a9871e062c152800f0aa20e241448034832f065c0d44057871e184c1038057034a071424a859a840f0e3c1468c790709015e0c5838f054a081c1c4835f0c6600d41c380570e5e1162103c62302a3081c0a8418b8316068c0e140d9825a0bd406c4201840236d20e2c187038902869d08cdb221e161476481ef0141084e0d0806722e104fe246888681e703cc19440eb81d62fea02acb350252336c25e8055027d08066dc84e9194107f600a8c2483f7074410d41f5881e126a0f9c0450979078e0f1900683df120c06b41e78a0e142409540ad808a02b203bc43500ed01ee21a807a830310d40c0417d886a05f2005c4390015079621d800a83b310f400541d7886e002a0e9c4190015074626b800a8393139c760400f89fe003a0e2c501001d070e281800e834b118c00741a388ca003a0cbc52b001d064e296800e830f061c007418b896a003a083c4b7001d010622a8040805b007c01640ed87ee065a06dc1f9054503263b881248153044c28680d881434e6c007409f815202ca04dc1b501b1019e0d19001095e019c04d8ac5013e070c571409f834612bc25e8067013617c40d19001058d026e04d85110282178c0d184af028a027c0e283a701423a9204fc09b0a22036404d8511028a0c340d181931d4a04a419486bb0d7a38cc370809f0af604b204fcea5026612bc0ed8869200218841c58cdb043e2cd43f5809f0a263aac1cc83e91d5e041c1df840b0486189a04dc193013603b404280c9074e038c1eb80da81db068c80080670be203b44cf409b8132178c0d184af2002019c0c58085158a03b40e2809b025230ec83a418b8132178c0c980c901c6062c3bd8ed30c35062e09180c901c6064c35e9275221e0452076c1a3095e486c03340c9861a02640c581a3095e064c29d80c90d7a317c19440c987421b8406483cc80cf03b403381430326068c2578ec30016069458c81250b5a110c06c859705e2381c72c8d8480cf064c0d184af1d86002c58c81250b5a1784076860d0a22045404c806716ca3a342a087470e92144c29285270e1a1bfc39d90510ae2117416884430392100c220846d0c5219cc17886210606165c6c241c9895e3b0c65f40ed89da04940c981c5221e) (ReplayFast.packedGroup 6 0x47940014141a402000a09ec0151e8504d68e08002825b3ebc001412b9d0e000a090ce6d0005046600a8396822f182c00141158c06000a089c6010005043e30e8002821b17fc001410b8bfa000a084c5ef0005041e2f68002820700543dc40f9802a292a07bc015077903ce00a822081e300541e140eb8b1e000a073c5930005038e00a830281b700544a540d9802a2532069c6090005032630380028187005448a40c186d2000a045c595000501fe352807a803f3af40a44001981e000c00f84c3097a302c0038447180a0da400084cb098e2f8c6518c0c8003000c00a801f097a173c2e984c30822164c03f8001000e0da40458bfb08a62acc3008c0b03021c6c31f8cfd02a60ad45fa408b811642bc80c82b1047901fe03f8bf1003e130c2298ab301ce00dc2238c051816001c0af807717c618fc265871b030101fe001801f0986114c55980e7006e111c60284bd1816001c03b863f0e3605f40c0853f099630345f183691945007e0018007181e1804605801f00fe30140f28ab31c3a446472e816117e2000406580cf17c6132c0f984bd0ab6107c2599007075630345f5853f023101fe00f8ecb00060054607801f00fe2acc00386010afa2fe40f98fb51fa233ec606855517f609ac290851712c901fe72e80cf1f69007e0018007181e302c60181d7180a0764559822317f2030c5fd82c52232000407580650bfe007c0b3807f02c22fc40668be3039603241ff83fd181233ac0698c110aea0302069d02b08f619143ba91a1052617cc5fa40c99816300c0ec8ab300fe033c0eb8e811809007e0618bfb181e302c60181d91566446400081d7180a088c5fc801f009e2fd41f18c1a818700546018c0f1816076455981d7180a1d5400f8cfb1d0102fe44a8002816f005405b4011802a0042003c003000e16546dd40bb992e000a003c0030f7636dc05f800701762c82003c015017e082c00680c31a12001c1978431085e037c4e5803102aa311a061c0bf0862033c3294007a2322ee406180ff000e358a061c0bf19c201fa060c4930b7502fe6db8dab03ca2c8488c8db703ca2c840eb8da5177239a46dd8da52022358c066914f1b7a05cc1ac800d218e008a05dc1d91d96369200cc0150032412c93484b10966104c05d40b982c6004a059c003002a01140ed9371048a163c56882851046453c7c0405f9fa2017a058c00303a2085428a8ce903fa382a056c0030c3a04742cd84dd110e31cc428405d80ba189a054c003002a433c2ce920105fe2b8c568828f072d028626184bb02c6004c0224015802a000a04fc15115a9026e6f384e919510266131826101ba00bc0aa4017847627dc00b8964812f132c11d40938126025c59581d91ba5025e0eb800b165d024e6e78b2903ca372a048cb1b1b3607940ec8d951d96364a043c303052233f40db408597e6078a041c4291e3101d60c1897123ea280a004c0091301019e4cc88e71296292c03a89da80ab000c44a849a80a7059405540499bf2382c0f28b40805b000c30185ed0155004e001861d1552334c0314003802601240098c990006433c154802d018200bc1228ad1050a0d5c2d08611017206940f986730696064c15c87c3269e134c2ad4003a19e004c1548013000602c4311849b00a607cc0f38195042a382c723876500ce196c3a8860f0ef61c9c04180550131019e0018765002602c40c5810703a2048406d814080a7000c3118013016204a409c806700a610343f1861315a2067c2d590d7026a062c5ae810680a7308c009c00300a6004c0964083a306093c275401380a6000c009810b0106038c284806a8027014c001810b0106038c00180130165020e00185a90a221964357809e80a70684041806700a601140428143010e1da4004810315ba33d47198145243618540c74085810a068402980450106019c0488097012502160d0808300ce021408a4093810e002407c80f124360322048c1a100a60114041806720ae441a041c05300d5015e046809080a706840298057010602161ae8658810702fc0a184a90a1214842f1808480a7014c04181690bc612a42908085a576093c721408380060e745ea80d280a714240a1850902061424029814080d70114825405f9ce202b2029c2f300a501565af816880a71b6404185130a4205d4051402186920142001c02107ae014c010805500be0684033800280bf1c6401040578026019a029d10f00430084029805700be024c042814f02ee141c03585b6810b024c02f8057032a008404d808502120e9c5ab8a9f0ef6045c06c81e70cb5026e010809300be015c0ca8085021204345ab877b0d7a49d4089409380be015c029810f02d202160e8850703f6093c82c405780ae017e9cc80a080af021402f80210342015a042c0530042017c0428093013605d405481410256051475b8f4916b102a6029809300421434084810d074e3c7412080a88137011493183932555024e087850d02050216010805f03420114931840300a6030c88380931791017e02f83910042019c0a38613010a0914108813919c641ec0b68fef050a0c22042c04524c61034209803504220614671405f80a6008402f806b8316041c2d28141028a0744690405f80a60084022860f0d8a317c079405380be028405a90430b56433c009805300ce0084870806b0026019c95d8ec7032a))) (q (q (ReplayFast.packedGroup 6 0x1b408b861121e2006c03e80b50466017205ac1170c2206846034081a612034a036c08b003500ce40b80f70316366200dc06d009e043c019801a80db001c0c481a3000e2b6c036804f021e02d47238ae90aba020c57782bf071a03dc04040b58256013a041c1a3009a09844088ad0809b042406980bb009901de0f081eb02e101b6036812480e306a4038407383ae07940038d5d1ca62c32026c08b009d011e006804d008e15ac8a1403d81161dda01bc04f0106357c00390bb18820ecc6d78c731b663204164803d1b5220b43ea8bb501ca04040828c89163e333c01b81cf00ed00f66d890bb1b5e020c0398c4118e636cc1648c8108aa113c6448b1f1b4603bc28f803c8107039c090407380e631046398db3059236c423c83b308aa113c6448b1f1b4603bc2348bb501f600f40e781d5199e32740d880f2807b00f403bc1790c7201da039c95f05ea03e2038c0ff1cbe44640df400380060484073804f8936001a001c0031b7e42ec6db400380060654003400380e2000c11d80b50a26013c03989771d9a4cca039c0030476013c86380b51aca029403982b90612012c0418116809f02d499f8c35009e3704041ce671b6d01c6001823b016a053c8a7807101064cfc6e08455000d02d628d897081074cfc3298c348007030c0018dad0083020c85240039b82030c038814f00064cfc02080068007000c061814f1aca01c4006856901d6035c06681bb016a31c46cd40d7899a146c49880db0e7e1df48c340039b82030c0a78d6500e2000c06b80eb8396146c0fd40d7865e003414982cb1aa20b8c2448006800701c48a7814f267e30d472e80030ca5033607b818f1b35023e008808f0a2e0e8400b40c38b5a370a054c10f0ab102460918858810f04e40c2406d80da2c7c0ec8da280db075c0f28b1c80d700ac0248521031d002632d88c9001100ce07e812b1c3a01b2015cb2d1ba207946ed401d806600ac00e822c805f376c6e881d71b99008e0d38d98803f00bc065801f004607cc03580cf020202440a58537014606340b280cd03461e9a035c06b0047008c0678033003e035c0668165034616ec2cd40238066033c25e802b000a035c2c2401f803e0a3c061802280b303b40a180a9162d007e00e80330056021c398810901860244065802f00b2043c0b6814900c60d8c022801e8047033401140a98016360202cc01d006600ac04387310212033c061842d093601640548cef03e502a601780cf0066030c216849b00b2032c0e49007013a030410040878196033c01980c3085a024401780a901d6055429b816b016604a404340eb893602a606180cf019a16ec019810f159e35cc05440c381d6030a0a1c1d703b22c4a076cb111af207946be40c3819e00cc0618e8111dd030e06780331d0205da048c033019e3a04048810501fa033c06681cd018616ec0838121069a17540b181b68187050c055409181d6087408280fd00b2033c06686db012207cc05187a72019024604e85848103069c048405b9b1207946bf4001800e00040b1814b0002001c05f8165040600b407580bf000e00040b280c30102016c0438203005a04340ad80c1027204cc25c840d0c2633bc01a82150166433c31940b381ee06441488016806b015c01a863301660462061c081017e3b2a040c20b0101021e06180bf000e00040b28203005a020404380070002058c05f81650aba03b457a8cc103ee07947e88d1081db000425c80bf03a20044003810d0102058c060816503f207fc0f2826d01da35fc2be81e883ff2b9458a826707922c145dd8b2c83f3000425c80bf03a2004409c8007021a02040b1815b0182059417582d901da2b045728b0503f2232c87683331f8503b60f28269198e34ec29f80ed1a85030e00380bf00020594101802d021a02040608b3f018637a425c855d1a2609b41348d8905b23502061c0bf000e00040b28203005a020420180868103001c05f800102ca058c0a58203005a043409c815b01820474457820919de0c2c74d83290b4e3a440a586e30efa07fc823891f1222020406141ff926634040a581a701ee081c6278cd503fe186a104c0bf0002080c003816504120162105c0bf000e00040b28203005a021e003810d02ca016409c84bb1a0239c42e980450afa0f7c10a80df03520d44182808703b2027a104c11d1a01081e07b8df703c6376a101c0bf0002001c089810b000e03040b28053168638340f281d91bf637b41fb8fb5250212e40708c6d0ba907fe264853f12c907f6248809b88663e440cb4087813637aa00ac015010d021600a808483f7005495e4067802a019a0ddc0150375029600a80a48007222400141e786f6000a0f1c0150f11076e3bc8002839b0a6400141cb802a33f2097c12f0005047608e8002838b0734001401b8036000a0c4c0150311070e00a9302800b001400141bf802a34120dbce27000506d614d80028353005467d41a7802a33e20d2c0151e89068e3dd800283432bcc001419f802a33720cdc0151be5065600a8e9c832700544e54191802a2daa0c7c015067d062e00a89d4830b00545f94183802a20d201dc015007506060d3800282fb005446141778ece000a0b9c851000505b6363800282d300544c24153802a25e20a8c0152281053e00a882282972aa40014149802a3eda0a3c015260905168b380028287) (ReplayFast.packedGroup 6 0xbe07b80210152009c00e84c309760114258806301a203740178c730fc62b44002403396aa024a017c4c3003a04b40148092804f007424c8197025d0086006854f1de6009c148401b81ee0074010800d005e15540fe821d00464e7400d402f804203dc0068ef3005e103c018cd01004600aa017c00d0976130c0228087042a026c1484021829603dc01780210a423772010c14b014607cc0ba8129004100be10a85130bc6186c3bd86bd022204a40f94021954206ca009c40f0025007605f8009005e00c4308800503360074055800300e244640104031821e126a017c01d017e15849be81b48007014c001402d82b6000a014c1650005008e0b38002803b044c0014019821a000a00ac1630005004e00181630985004669b8abb15721ed2006c00302c606dc25e40098182000a003c32500d5001600180e3000a02fc00680070986059402c80a103f5001e001800d017e001c08980c1081a05dc004800f041a058c0f98011027e400a008c17303de02b2004c003082610340038113021a00240f980450c2604cc09c803519dd002600181f5018200340bb80bf000a0854004801901ee02cc0b0806a8013000c0028f3d018200340bb80670b1a002403a400f82960f74009849f008a015c00f8ae2801b02fc0448007817e001c0f980450976017c006849b00060594060802d00a6042c1ec400d8006001c02281f300ae04ec0b1810f02960f7424f801f1691001e001800701720602003c00501c607ec02a8d8c800b14ec05f8055000a0004063801f0252061c4264005800614ec24d80010252130c00280c11cd2001c36180f302d5001e00180050a76126c0008129000e12f425881f30182037c740800d02d607c404281b70162023c024400d8936000409484bd0962037c74081f30986027407181ed013e0124075805a800f000c25e84b3098607cc060907b02ae0d4404a816a800b49a409c8007000a0e3c7514005800a04e4934904b15f606dc308804303b5001600192692096011429d8215000e0304002815301ee04e4006815f001e059c05f806a801f126408d8014801b2a8421081bc800f000c29d80052096011410a813924d2030483d800702a603dc9b9820502d6394c55040078006023429d904b008a08542588139018205fc003801d00a2017424d81b70a2e34040244007832603c479482e90b45001600185a72096011428385d3094e04e4934853b0182038c10a800505e6001c0068517259a49140ba8399112e063a006c5070a2a363c96681d124e205d420881f100de362a003c2f30b4e141c28b9151259a24b45ea8cf502ea083c49240058a76412c02282150b4e141c09c80e30022145400382f10206231400280d8800f00446c780bf03a1000e003800f0006043c09580c9089e4c22001c00f0116000c00781a3000e045c06986110ba204240068023082a131c0148dc5090e02dc8028091073e07b401e4029801a000c01184c70996034c08481a304c602640918c4a8047008c01b81a3000e009e242809a801b008c00681cb1ad1003e007804e80470034071400f804e003407181a3001e008c01481d3014a248417980d8805300340e5402380e63592007c00d000e038c0d18adb001e072c6af400f800e068c56d8daf1b5a043c06485cf004613242908c4520f6003a013c0070a9e0712006c04d0019008e05d804e803700ac734802e801b020c006801b0052009c83d80330062037c23a81a91fba055408f913b007e069c58d8c9b1ab62ff416280ef007206ac0ea8d9d090e008a018c033004e00a4041800d03460a4c020803b008e06940a78155006210cc0258061034e352c5ed874280c3003446d80bd02d1012e0d180270036011c0d28155006210cc01491dd027a447c0a78041006641ec04182af00fa022c05340478076010401980290036020c0068293007e069c58d8d5b1a960b14077822900fd00ee0208033004e00a400d81a301060b8c025803118de0534219803b008e069c14083db00d1011e00680c5008e05a2025c00d00ca05540e381a503be00fc0d38b1b1b42356c66685b100f203bc31e807a808300cc013907b00360e34952838306420172019c02720f600a40c98147069e03dc0308e84804f00a401980f700ee05c4078816f071a0d1c0134033834600cc02580910082053c2d58029010600340b7817102520204059806d15de031411f818f22fa1dec5a740818cee38840dc818280db05c40b7900d034e2c6c6218d5b193636546ce82c501de049a025c01b011604aa019c1a3009600cc04d403f81164c6a019c04b0052006c06a80cf01be1214213806d007e47740b781af026204dc18c81a10036068c4398447068e00ca036c491090a05ca025c01b0106068c821803c807f03cc8ee40298036068c041806d034a06a40a780ff038615b4014803f007a3b5c2e8808b01a500fe036801b0352068c7c8844d010100f6006803f007a05a201fcc4317b6365404b8d9a8053012c03680ff035206942b681c301060034149815920f605740aa81bd033a00a40be8d4b199a2ff45d980e9007e192a053c777047605a48ef800e809701b407f804b03520544159807d014e42dc00340a7826a029a03ec141024501b600d807d08a601b40cf80830976130c2e785d30962332c5d2407d80da045c30882bf01ea012c0d080a680db)) (q (ReplayFast.packedGroup 4 0xa425c8b450aba069c0128d170d320b64136857d0021002e00c800f0a7603dc25d84c30ba6011401482150026063c0e88515168a37c40058e0b156a37fa009caa1156a024a007c0170322004c0a5801b003a00d400784bb008a018c09d80d106a6079c0a08b870231006e00b81910026052c05f80a9004e007408a85cf020e078c66f81e718ae05f469c8bcd033232ba009c013002e064400d80150301006e00a80170322006c0068d0103c6130c01181e7000a069c57482c10aba062412c401b801a005c0c88d011de6063c00e85551c7a00540f9900301c204f401181a704c602bc0d6401781ee006c05f8017001a3bcc6808021001a00c2010cfad002a07cc26184bd023600cc01b8023004100de6ec8ddf09d2329a019c1dd26e500860bd87171dda00840f28dd5189a1514600402196622afc2a28ab0802f02fc07b8021002e02a401a802700662d540078b331bc207946eb40358152130c25e8ca30cc500860a580178036007408e8016803703dc00e801b004200d401b802d098612f42278144806f00dc22490bb052100de00e81150b9e12ec2228036806b00d400d4039a5ae401201bc1c11bad00d6010849a805f08542908b311bbe07946ea402181ee00840548027005e00d4007c019089e2f9400e800e806b06046eb802d0381) (q (ReplayFast.packedGroup 3 0x540f984c3081e3404017829f0475000e000800d03e2003c0c781690bce16b400a81f309860bf420781d0800302fc00e8001022a173c08384bd000600740008115020e3404007853b01ee00e4003818f03c607447004007842e3782000c00b001e14ec00080f7000e085402a8aa0800f003c29d80f703e6017c014849b005500060058019001e14ec0c781d1000e011402b81f317ca04a4014855d034e1f8c75e801100720002008c00f0a360092003c00f031e002c29d82150a2a00440038e69018e007c0284007801e063c28a853b042a002c008801901ee05ac36180cb01be12740034011801e063c0e88019005a) (ReplayFast.packedGroup 0 0x50002007482340018012000c000800d03e2003c29d80f70046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29375 : (runProg 6 (evenMask 217) (s29375,get4 s29375 0) p29375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h108 h110 h114 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29375 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4334 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u12 12),Z5486,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1703 65),Z7138,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z3115,(R (R Z7828 u52 52) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z194,(R Z4614 u107 107),Z194,Z194⟩,⟨(R u117 Z1053 117),(R (R Z5723 u102 102) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1997 7),(R Z7316 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3455⟩,⟨⟨(R u71 Z367 71),(R Z5021 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1229 u84 84),Z6809,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7518 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3656⟩,⟨⟨Z629,Z5215,Z629,Z629⟩,⟨(R Z1495 u125 125),(R Z6922 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2657,(R Z7714 u108 108),Z2657,Z2657⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4389,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z808,Z5530,Z808,Z808⟩,⟨Z1789,(R Z7184 u108 108),Z1789,Z1789⟩,(R u126 Z3306 126)⟩,⟨⟨Z287,(R Z4904 u84 84),Z287,Z287⟩,⟨(R Z1098 u30 30),Z6714,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z7357 u28 28) u40 40),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3517⟩,⟨⟨(R u65 Z428 65),(R Z5068 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z6843 u28 28) u40 40),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2413 63),(R Z7583 u40 40),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3735⟩,⟨⟨Z665,(R Z5249 u107 107),Z665,Z665⟩,⟨(R u63 Z1560 63),(R Z6966 u40 40),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7740 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4443,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z875 26),Z5591,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1841 u40 40) u52 52),Z7247,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,Z3357⟩,⟨⟨(R u7 Z315 7),Z4935,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R Z6759 u40 40),Z1129,Z1129⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7406 u40 40),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3568⟩,⟨⟨Z512,(R Z5113 u84 84),Z512,Z512⟩,⟨Z1370,(R Z6875 u40 40),Z1370,Z1370⟩,⟨Z2467,(R (R Z7623 u40 40) u108 108),Z2467,Z2467⟩,Z3789⟩,⟨⟨(R Z702 u110 110),Z5293,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1603 u127 127),Z7003,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,(R (R Z4148 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4523 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5654 u102 102) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1897 u53 53),(R Z7278 u40 40),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3415⟩,⟨⟨(R u71 Z332 71),(R Z4980 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z6782,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2265 u12 12) u42 42),(R (R Z7479 u40 40) u108 108),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,Z3615⟩,⟨⟨(R u76 Z580 76),(R (R Z5143 u84 84) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1392,(R Z6896 u40 40),Z1392,Z1392⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7691 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3863⟩,⟨⟨(R u71 Z739 71),(R Z5445 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1650,Z7035,Z1650,Z1650⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7792 u52 52) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4340,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z788,Z5509,Z788,Z788⟩,⟨(R Z1735 u50 50),(R Z7158 u40 40),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7837 u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4631,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R Z5733 u102 102),Z1060,Z1060⟩,⟨(R u71 Z2013 71),Z7325,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3470⟩,⟨⟨Z387,Z5031,Z387,Z387⟩,⟨(R (R Z1234 u84 84) u120 120),Z6815,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),(R (R Z7526 u28 28) u40 40),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3670⟩,⟨⟨Z637,(R Z5224 u102 102),Z637,Z637⟩,⟨(R Z1499 u125 125),(R Z6927 u40 40),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2662 u113 113),(R (R Z7723 u40 40) u108 108),(R Z2662 u113 113),(R Z2662 u113 113)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4396,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5551 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z7202,Z1794,Z1794⟩,Z3319⟩,⟨⟨(R Z296 u102 102),(R (R Z4910 u84 84) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1103,(R Z6726 u40 40),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z7372 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3527⟩,⟨⟨Z440,(R Z5090 u84 84),Z440,Z440⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6848,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2423,(R Z7590 u28 28),Z2423,Z2423⟩,Z3741⟩,⟨⟨(R Z676 u30 30),Z5256,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u63 Z1569 63),Z6975,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2792 62),(R Z7748 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4463,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5600 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,(R (R Z7253 u28 28) u108 108),Z1850,Z1850⟩,Z3375⟩,⟨⟨(R u71 Z319 71),(R Z4955 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z6766,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z7421 u52 52),Z2196,Z2196⟩,Z3574⟩,⟨⟨(R Z518 u12 12),(R Z5119 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1376,Z6884,Z1376,Z1376⟩,⟨(R (R Z2479 u40 40) u64 64),Z7637,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3828⟩,⟨⟨(R u7 Z707 7),(R Z5420 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R Z7017 u40 40),Z1614,Z1614⟩,⟨(R u57 Z2946 57),(R (R Z7768 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4535 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5661 u102 102),Z973,Z973⟩,⟨Z1931,(R Z7287 u108 108),Z1931,Z1931⟩,Z3425⟩,⟨⟨(R u7 Z336 7),Z4989,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z6793,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z7483 u108 108),Z2310,Z2310⟩,Z3619⟩,⟨⟨(R u76 Z593 76),(R (R Z5163 u84 84) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),Z6900,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2629,(R (R Z7695 u28 28) u52 52),Z2629,Z2629⟩,Z3873⟩,⟨⟨(R u71 Z746 71),Z5452,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1656,Z7061,Z1656,Z1656⟩,⟨(R u57 Z3033 57),(R (R Z7808 u40 40) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4362,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),Z5514,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u106 Z1753 106),(R Z7166 u40 40),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z3203 126),(R (R Z7846 u40 40) u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R Z5797 u107 107),Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z7338 u40 40),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3498⟩,⟨⟨(R u1 Z401 1),(R Z5058 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6831,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u62 Z2368 62),(R Z7547 u40 40),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3677⟩,⟨⟨Z649,Z5235,Z649,Z649⟩,⟨(R u126 Z1541 126),Z6931,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u114 Z2695 114),(R Z7729 u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z5559,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R Z7217 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3326⟩,⟨⟨(R u7 Z304 7),(R Z4916 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z6739,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7383 u40 40),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3533⟩,⟨⟨(R u76 Z467 76),(R Z5095 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1355,Z6853,Z1355,Z1355⟩,⟨(R Z2449 u107 107),(R Z7594 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3757⟩,⟨⟨Z680,(R Z5263 u102 102),Z680,Z680⟩,⟨Z1582,(R Z6990 u52 52),Z1582,Z1582⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z7752 u28 28) u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4482,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,(R Z5618 u107 107),Z938,Z938⟩,⟨Z1857,(R Z7261 u108 108),Z1857,Z1857⟩,Z3385⟩,⟨⟨(R u71 Z324 71),Z4964,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z6770,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,(R Z7447 u28 28),Z2207,Z2207⟩,Z3593⟩,⟨⟨(R u76 Z525 76),(R (R Z5127 u84 84) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1381,Z6888,Z1381,Z1381⟩,⟨Z2490,(R (R Z7648 u28 28) u108 108),Z2490,Z2490⟩,Z3833⟩,⟨⟨(R u7 Z716 7),Z5429,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7024,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2957 121),(R Z7777 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4548 u102 102),Z141,Z141⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5678 u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1949,(R Z7297 u28 28),Z1949,Z1949⟩,Z3441⟩,⟨⟨(R u7 Z342 7),Z4995,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1195 56),Z6797,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2320 u61 61),(R Z7491 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3641⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5173 u84 84),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1459,Z6908,Z1459,Z1459⟩,⟨(R Z2638 u52 52),(R Z7700 u40 40),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3877⟩,⟨⟨Z758,(R Z5459 u102 102),Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z7077 u40 40),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z3059 121),(R Z7812 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4375,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,(R Z5523 u107 107),Z800,Z800⟩,⟨Z1773,(R Z7178 u28 28),Z1773,Z1773⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7852 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z268,Z4667,Z268,Z268⟩,⟨Z1080,Z5821,Z1080,Z1080⟩,⟨Z2074,(R Z7351 u52 52),Z2074,Z2074⟩,Z3505⟩,⟨⟨(R u65 Z421 65),(R (R Z5062 u84 84) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),Z6836,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2406,(R Z7568 u28 28),Z2406,Z2406⟩,Z3727⟩,⟨⟨Z654,Z5240,Z654,Z654⟩,⟨Z1553,Z6945,Z1553,Z1553⟩,⟨(R u117 Z2761 117),(R (R Z7736 u28 28) u40 40),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4437,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z5570,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z7241,Z1822,Z1822⟩,Z3351⟩,⟨⟨(R u7 Z308 7),Z4925,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1125 u118 118),Z6750,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u106 Z2171 106),(R Z7392 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3550⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z5106 u84 84) u107 107),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1364 u28 28),Z6866,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7603 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3762⟩,⟨⟨Z689,(R Z5283 u107 107),Z689,Z689⟩,⟨Z1591,(R (R Z6996 u28 28) u40 40),Z1591,Z1591⟩,⟨(R u117 Z2864 117),(R (R Z7760 u28 28) u40 40),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4495,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z5627,Z954,Z954⟩,⟨(R Z1868 u108 108),(R Z7273 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3395⟩,⟨⟨(R u71 Z328 71),Z4971,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z6776,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R Z7463 u40 40),Z2248,Z2248⟩,Z3609⟩,⟨⟨(R u76 Z574 76),(R Z5133 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1388,Z6892,Z1388,Z1388⟩,⟨(R (R Z2503 u108 108) u110 110),Z7657,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3859⟩,⟨⟨(R u7 Z723 7),Z5435,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,(R Z7030 u40 40),Z1643,Z1643⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7783 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4194⟩⟩,⟨⟨⟨Z164,(R Z4595 u107 107),Z164,Z164⟩,⟨(R Z1046 u53 53),Z5691,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),Z7307,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3447⟩,⟨⟨(R u71 Z363 71),(R Z5004 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1202 56),Z6803,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2336,(R Z7512 u28 28),Z2336,Z2336⟩,Z3647⟩,⟨⟨Z620,Z5209,Z620,Z620⟩,⟨(R (R Z1471 u30 30) u61 61),Z6916,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2647,Z7705,Z2647,Z2647⟩,Z3881⟩,⟨⟨Z774,(R Z5476 u107 107),Z774,Z774⟩,⟨(R u65 Z1692 65),(R Z7102 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7824 u40 40),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4335 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z784 u12 12),Z5489,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1712,(R Z7147 u40 40),Z1712,Z1712⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7829 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4615 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z5725 u102 102),Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z7320,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3456⟩,⟨⟨(R u71 Z368 71),(R Z5024 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6811,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7519,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3661⟩,⟨⟨Z631,Z5220,Z631,Z631⟩,⟨(R Z1496 u125 125),Z6923,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2658,Z7715,Z2658,Z2658⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4390,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z5534 u102 102),Z811,Z811⟩,⟨Z1790,Z7193,Z1790,Z1790⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z290,(R Z4906 u84 84),Z290,Z290⟩,⟨(R Z1100 u30 30),Z6717,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2081 u120 120),(R (R Z7358 u28 28) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3519⟩,⟨⟨(R u65 Z430 65),(R Z5071 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z6844 u28 28) u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2415 63),(R Z7584 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3737⟩,⟨⟨Z667,Z5250,Z667,Z667⟩,⟨(R u63 Z1562 63),Z6968,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7741 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4450,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u50 50),Z5593,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z7248 u28 28),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,Z3359⟩,⟨⟨(R u7 Z316 7),Z4952,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z6761,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z7412,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3569⟩,⟨⟨(R Z514 u12 12),(R Z5115 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,(R (R Z6876 u40 40) u52 52),Z1372,Z1372⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7624 u40 40),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3823⟩,⟨⟨(R Z703 u110 110),Z5296,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1604 u127 127),(R Z7004 u40 40),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R Z7765 u28 28) u108 108),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4524 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R Z5655 u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1911 117),(R (R Z7283 u40 40) u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3417⟩,⟨⟨(R u71 Z333 71),(R Z4982 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z6786,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7480 u40 40),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3616⟩,⟨⟨(R u76 Z584 76),(R (R Z5146 u84 84) u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1393,(R Z6897 u108 108),Z1393,Z1393⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z7692 u28 28) u40 40),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3864⟩,⟨⟨(R u71 Z740 71),Z5446,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1652,(R Z7048 u40 40),Z1652,Z1652⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7794 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4342,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z790 76),(R Z5510 u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u106 Z1740 106),(R (R Z7163 u40 40) u108 108),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7843 u40 40) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4641,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5736 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2016 71),(R Z7333 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3471⟩,⟨⟨(R u1 Z389 1),Z5034,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z6818,Z1235,Z1235⟩,⟨(R u62 Z2358 62),(R (R Z7527 u28 28) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3671⟩,⟨⟨Z644,Z5227,Z644,Z644⟩,⟨(R u126 Z1530 126),(R Z6928 u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2663 u113 113),(R Z7724 u40 40),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4402,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R Z5552 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u107 107),Z7203,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3321⟩,⟨⟨(R Z297 u102 102),(R (R Z4912 u84 84) u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1105,(R Z6727 u108 108),Z1105,Z1105⟩,⟨(R u57 Z2097 57),(R Z7378 u40 40),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3528⟩,⟨⟨(R u26 Z446 26),(R (R Z5091 u84 84) u102 102),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6849,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2429,(R Z7591 u28 28),Z2429,Z2429⟩,Z3750⟩,⟨⟨(R Z677 u30 30),(R (R Z5259 u102 102) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1574,Z6976,Z1574,Z1574⟩,⟨Z2825,(R (R Z7749 u28 28) u40 40),Z2825,Z2825⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4470 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z5601 u102 102),Z917,Z917⟩,⟨Z1851,(R Z7254 u28 28),Z1851,Z1851⟩,Z3378⟩,⟨⟨(R u71 Z320 71),(R Z4957 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z6767,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R Z7442 u52 52),Z2198,Z2198⟩,Z3575⟩,⟨⟨Z519,(R Z5120 u84 84),Z519,Z519⟩,⟨Z1377,Z6885,Z1377,Z1377⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7643 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3829⟩,⟨⟨(R u7 Z710 7),(R Z5422 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7019,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2947 57),Z7769,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4536 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z5672 u107 107),Z976,Z976⟩,⟨(R Z1945 u40 40),(R (R Z7288 u52 52) u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R Z4991 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z6794,Z1182,Z1182⟩,⟨(R Z2316 u61 61),(R (R Z7484 u52 52) u108 108),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3620⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5165 u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u76 Z1439 76),Z6903,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2632,(R Z7696 u28 28),Z2632,Z2632⟩,Z3874⟩,⟨⟨(R u71 Z748 71),(R (R Z5455 u102 102) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1657,(R Z7063 u40 40),Z1657,Z1657⟩,⟨(R u57 Z3034 57),(R Z7809 u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4363,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),Z5516,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u114 (R u106 Z1758 106) 114),(R Z7167 u108 108),(R u114 (R u106 Z1758 106) 114),(R u114 (R u106 Z1758 106) 114)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7847 u40 40),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z247,Z4654,Z247,Z247⟩,⟨Z1076,(R Z5800 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z7344,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3500⟩,⟨⟨Z410,(R Z5059 u84 84),Z410,Z410⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6832,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2401,(R (R Z7557 u40 40) u108 108),Z2401,Z2401⟩,Z3716⟩,⟨⟨Z651,(R Z5236 u102 102),Z651,Z651⟩,⟨(R u126 Z1542 126),(R Z6936 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2700,(R Z7733 u28 28),Z2700,Z2700⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4427 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z5561,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z7220,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3333⟩,⟨⟨(R u7 Z305 7),(R Z4919 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1116,(R Z6743 u40 40),Z1116,Z1116⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7388 u40 40) u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3534⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z5102 u84 84),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1358,(R Z6854 u52 52),Z1358,Z1358⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z7595 u28 28) u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3758⟩,⟨⟨Z683,(R Z5266 u102 102),Z683,Z683⟩,⟨Z1584,(R Z6992 u28 28),Z1584,Z1584⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7753 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4486,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R Z5620 u107 107),Z940,Z940⟩,⟨Z1860,Z7262,Z1860,Z1860⟩,Z3386⟩,⟨⟨(R u71 Z325 71),Z4966,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z6772,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,(R (R Z7449 u28 28) u108 108),Z2212,Z2212⟩,Z3594⟩,⟨⟨Z531,(R (R Z5129 u84 84) u107 107),Z531,Z531⟩,⟨Z1384,Z6889,Z1384,Z1384⟩,⟨Z2500,(R Z7649 u28 28),Z2500,Z2500⟩,Z3837⟩,⟨⟨(R u7 Z719 7),Z5431,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,Z7026,Z1633,Z1633⟩,⟨(R u121 Z2963 121),(R Z7778 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4590 u107 107),Z160,Z160⟩,⟨(R (R Z996 u28 28) u52 52),Z5680,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1950 u40 40),Z7298,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3443⟩,⟨⟨(R Z360 u40 40),Z4997,(R Z360 u40 40),(R Z360 u40 40)⟩,⟨(R u56 Z1197 56),Z6799,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2321 u61 61),Z7492,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3642⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5176 u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1461,Z6911,Z1461,Z1461⟩,⟨Z2644,(R Z7701 u108 108),Z2644,Z2644⟩,Z3878⟩,⟨⟨Z761,(R Z5462 u102 102),Z761,Z761⟩,⟨(R u1 Z1672 1),(R Z7078 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7818 u40 40),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4379 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z801 76),Z5524,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1776,Z7179,Z1776,Z1776⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z269,Z4702,Z269,Z269⟩,⟨Z1082,Z5830,Z1082,Z1082⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z7353 u28 28),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3506⟩,⟨⟨(R u65 Z422 65),(R (R Z5064 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R Z6839 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u63 Z2407 63),(R Z7576 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3729⟩,⟨⟨Z656,Z5242,Z656,Z656⟩,⟨Z1554,(R Z6954 u40 40),Z1554,Z1554⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z7737 u28 28) u108 108),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4438,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z5579,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z7244 u108 108),Z1827,Z1827⟩,Z3352⟩,⟨⟨(R u7 Z309 7),(R Z4926 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u118 118),Z6751,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z7393 u52 52) u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3563⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5107 u84 84),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1365 u28 28),(R Z6867 u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,(R Z7613 u40 40),Z2454,Z2454⟩,Z3763⟩,⟨⟨Z692,Z5285,Z692,Z692⟩,⟨Z1600,(R (R Z6997 u28 28) u108 108),Z1600,Z1600⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R (R Z7761 u28 28) u40 40) u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z5630,Z958,Z958⟩,⟨(R Z1869 u108 108),Z7275,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3405⟩,⟨⟨(R u71 Z329 71),Z4972,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z6777 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2250,(R Z7469 u40 40),Z2250,Z2250⟩,Z3611⟩,⟨⟨(R u76 Z575 76),(R Z5136 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1389,Z6893,Z1389,Z1389⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7688 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3860⟩,⟨⟨(R u7 Z725 7),Z5436,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1644,(R Z7031 u108 108),Z1644,Z1644⟩,⟨(R u57 Z3020 57),(R (R Z7787 u40 40) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4195⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4602 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1047 u53 53),Z5700,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1993 7),Z7309,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3451⟩,⟨⟨(R u71 Z364 71),(R Z5005 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1203,Z6806,Z1203,Z1203⟩,⟨Z2339,Z7513,Z2339,Z2339⟩,Z3649⟩,⟨⟨Z621,Z5210,Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),Z6917,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2648,(R Z7707 u40 40),Z2648,Z2648⟩,Z3882⟩,⟨⟨Z778,(R Z5479 u107 107),Z778,Z778⟩,⟨(R u65 Z1694 65),(R Z7123 u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7825 u40 40) u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4337,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z785 76),Z5492,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1725,(R Z7153 u40 40),Z1725,Z1725⟩,⟨(R Z3119 u122 122),(R Z7830 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4623,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5727 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2010 71),Z7321,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3458⟩,⟨⟨(R u71 Z369 71),(R Z5027 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6813 u40 40),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2347 u125 125),(R Z7522 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3663⟩,⟨⟨Z632,Z5222,Z632,Z632⟩,⟨(R Z1497 u125 125),Z6925,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2660 u113 113),(R Z7716 u52 52),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3919⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4391,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z5535 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z7197 u40 40),Z1791,Z1791⟩,Z3317⟩,⟨⟨Z294,(R Z4907 u84 84),Z294,Z294⟩,⟨(R Z1101 u30 30),Z6719,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2082 u102 102) u120 120),Z7363,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3521⟩,⟨⟨(R u65 Z431 65),(R Z5088 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u90 90),(R (R Z6846 u28 28) u52 52),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 Z2418 63),(R Z7588 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3738⟩,⟨⟨Z670,Z5251,Z670,Z670⟩,⟨(R u63 Z1563 63),(R Z6969 u52 52),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7743 u28 28) u40 40),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4113⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4451,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u114 Z897 114),Z5596,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1845,(R Z7250 u28 28),Z1845,Z1845⟩,Z3372⟩,⟨⟨(R u7 Z317 7),Z4953,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z6762 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2191,(R Z7413 u28 28),Z2191,Z2191⟩,Z3570⟩,⟨⟨(R Z515 u12 12),(R (R Z5116 u84 84) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1373,(R Z6878 u108 108),Z1373,Z1373⟩,⟨(R Z2477 u64 64),(R Z7627 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3826⟩,⟨⟨(R Z704 u110 110),Z5305,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1605 u127 127),Z7006,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R Z7766 u28 28) u52 52),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4527 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z5656 u102 102),Z969,Z969⟩,⟨(R u117 Z1914 117),(R Z7284 u40 40),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3422⟩,⟨⟨Z334,Z4983,Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z6788 u40 40),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z7481 u40 40) u52 52),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3617⟩,⟨⟨(R u76 Z586 76),(R (R Z5158 u84 84) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1426 76),Z6898,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z7693 u28 28) u108 108),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3866⟩,⟨⟨(R u71 Z742 71),Z5447,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1653,Z7050,Z1653,Z1653⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7798 u40 40),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4343,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z791 76),(R Z5512 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z7164 u40 40),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u62 Z3191 62),(R (R (R Z7844 u40 40) u52 52) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4642,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5745 u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2018 71),Z7334,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3472⟩,⟨⟨(R u1 Z392 1),Z5040,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6829 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u62 Z2362 62),(R (R Z7529 u28 28) u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3672⟩,⟨⟨Z646,Z5228,Z646,Z646⟩,⟨(R u126 Z1535 126),Z6929,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2665 u113 113),(R (R Z7725 u40 40) u52 52),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4403,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R Z5554 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1814,Z7204,Z1814,Z1814⟩,Z3323⟩,⟨⟨(R Z298 u102 102),(R Z4913 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1108,(R Z6729 u52 52),Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z7380,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3530⟩,⟨⟨(R u26 Z457 26),(R (R Z5093 u84 84) u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6851 u40 40),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2431,(R (R Z7592 u28 28) u40 40),Z2431,Z2431⟩,Z3752⟩,⟨⟨(R Z678 u30 30),(R Z5260 u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1580,Z6979,Z1580,Z1580⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7750 u28 28) u108 108),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4129 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4478 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R Z5606 u102 102),Z926,Z926⟩,⟨Z1854,Z7258,Z1854,Z1854⟩,Z3382⟩,⟨⟨(R u71 Z321 71),Z4958,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z6768,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2200,(R Z7444 u28 28),Z2200,Z2200⟩,Z3589⟩,⟨⟨(R u76 Z520 76),(R Z5122 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1378,Z6886,Z1378,Z1378⟩,⟨Z2488,(R Z7646 u28 28),Z2488,Z2488⟩,Z3830⟩,⟨⟨(R u7 Z713 7),Z5424,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7020 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7771 u40 40),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4546 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R Z5673 u107 107),Z982,Z982⟩,⟨(R Z1947 u40 40),(R Z7289 u108 108),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3428⟩,⟨⟨(R u7 Z339 7),(R Z4993 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1187,Z6795,Z1187,Z1187⟩,⟨(R Z2318 u61 61),Z7489,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3632⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5167 u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6905,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2634 u52 52),Z7698,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3875⟩,⟨⟨(R u71 Z749 71),(R Z5456 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1658,(R Z7064 u108 108),Z1658,Z1658⟩,⟨(R u121 Z3046 121),(R (R Z7810 u40 40) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4371,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,Z5519,Z798,Z798⟩,⟨Z1765,Z7173,Z1765,Z1765⟩,⟨(R u63 Z3231 63),(R (R Z7849 u52 52) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z265,Z4655,Z265,Z265⟩,⟨Z1077,(R Z5809 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z7346,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3501⟩,⟨⟨(R u65 Z415 65),(R Z5060 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z6834 u40 40),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,(R Z7558 u40 40),Z2402,Z2402⟩,Z3718⟩,⟨⟨Z652,(R Z5238 u107 107),Z652,Z652⟩,⟨(R u126 Z1546 126),(R Z6941 u40 40),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u114 Z2706 114),(R Z7734 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4434 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z5564,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z7227,Z1818,Z1818⟩,Z3335⟩,⟨⟨(R u7 Z306 7),Z4923,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1119,Z6748,Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R Z7389 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3545⟩,⟨⟨(R u106 Z473 106),(R Z5103 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1360,(R Z6858 u40 40),Z1360,Z1360⟩,⟨(R Z2451 u127 127),(R Z7596 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3759⟩,⟨⟨Z684,(R Z5277 u107 107),Z684,Z684⟩,⟨Z1585,(R Z6994 u28 28),Z1585,Z1585⟩,⟨(R u63 Z2842 63),(R (R Z7754 u28 28) u40 40),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4488,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,(R Z5623 u107 107),Z942,Z942⟩,⟨Z1863,(R Z7263 u52 52),Z1863,Z1863⟩,Z3388⟩,⟨⟨(R u71 Z326 71),Z4967,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z6774 u40 40),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2215,(R Z7456 u40 40),Z2215,Z2215⟩,Z3595⟩,⟨⟨(R Z545 u107 107),(R Z5130 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1385,Z6890,Z1385,Z1385⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z7650 u28 28) u52 52),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3854⟩,⟨⟨(R u7 Z720 7),(R Z5432 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R Z7027 u40 40) u108 108),Z1637,Z1637⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7779,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4591 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1023,Z5685,Z1023,Z1023⟩,⟨Z1977,(R Z7302 u40 40),Z1977,Z1977⟩,Z3445⟩,⟨⟨(R u71 Z361 71),Z5000,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1200 56),(R Z6801 u40 40),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2332,Z7494,Z2332,Z2332⟩,Z3644⟩,⟨⟨Z599,(R Z5185 u84 84),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6912 u40 40),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2645,Z7702,Z2645,Z2645⟩,Z3879⟩,⟨⟨Z762,(R Z5473 u107 107),Z762,Z762⟩,⟨(R u1 Z1675 1),(R Z7090 u40 40),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z3071,(R Z7821 u52 52),Z3071,Z3071⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4386 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z802 76),Z5525,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1787,Z7181,Z1787,Z1787⟩,(R u126 Z3302 126)⟩,⟨⟨Z270,Z4703,Z270,Z270⟩,⟨Z1083,Z5845,Z1083,Z1083⟩,⟨(R Z2078 u102 102),(R Z7355 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3510⟩,⟨⟨(R u65 Z424 65),(R Z5065 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z6840 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2409 63),(R Z7578 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3732⟩,⟨⟨Z657,Z5245,Z657,Z657⟩,⟨(R u63 Z1557 63),(R Z6961 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7738 u28 28),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4439,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z859 u113 113),(R Z5587 u102 102),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1833,Z7245,Z1833,Z1833⟩,Z3353⟩,⟨⟨(R u7 Z312 7),Z4929,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1127 u118 118),Z6753,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z7398,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3564⟩,⟨⟨(R u106 Z484 106),(R Z5108 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1368,(R Z6869 u40 40),Z1368,Z1368⟩,⟨Z2458,Z7615,Z2458,Z2458⟩,Z3764⟩,⟨⟨(R Z700 u110 110),Z5287,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1601 u127 127),(R (R Z6999 u28 28) u52 52),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u56 Z2882 56),(R (R Z7762 u28 28) u40 40),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),Z5636,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R Z7276 u52 52),Z1871,Z1871⟩,Z3412⟩,⟨⟨(R u71 Z330 71),Z4977,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z6779,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,Z7471,Z2259,Z2259⟩,Z3613⟩,⟨⟨(R u76 Z577 76),(R (R Z5140 u84 84) u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1390,Z6894,Z1390,Z1390⟩,⟨(R u114 Z2602 114),(R Z7689 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3861⟩,⟨⟨(R u71 Z733 71),Z5438,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,(R (R Z7032 u52 52) u108 108),Z1646,Z1646⟩,⟨(R u57 Z3021 57),(R Z7788 u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4603 u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1049 u53 53),(R (R Z5717 u102 102) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1995 7),Z7313,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3452⟩,⟨⟨(R u71 Z365 71),(R Z5007 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,Z6807,Z1210,Z1210⟩,⟨(R (R Z2342 u110 110) u125 125),Z7515,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3651⟩,⟨⟨Z625,(R Z5211 u102 102),Z625,Z625⟩,⟨Z1484,Z6919,Z1484,Z1484⟩,⟨Z2649,(R Z7708 u108 108),Z2649,Z2649⟩,Z3883⟩,⟨⟨(R Z779 u12 12),Z5481,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1698 65),(R Z7128 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z3104,(R Z7826 u40 40),Z3104,Z3104⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4339,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,Z5501,Z787,Z787⟩,⟨(R Z1734 u42 42),Z7155,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7832 u52 52),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4624,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5730 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2012 71),(R Z7322 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3469⟩,⟨⟨(R u71 Z370 71),Z5029,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6814 u108 108),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2351 62),(R Z7524 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3665⟩,⟨⟨Z635,Z5223,Z635,Z635⟩,⟨(R Z1498 u125 125),Z6926,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2661 u113 113),Z7717,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4394,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z5540 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,Z7199,Z1792,Z1792⟩,Z3318⟩,⟨⟨(R Z295 u102 102),(R Z4909 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1102 u30 30),Z6720,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,(R Z7366 u108 108),Z2083,Z2083⟩,Z3524⟩,⟨⟨Z436,(R Z5089 u84 84),Z436,Z436⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6847 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2420 63),(R Z7589 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3739⟩,⟨⟨(R Z675 u30 30),Z5253,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u63 Z1566 63),Z6973,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z7744 u28 28) u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u114 Z909 114),(R (R Z5599 u102 102) u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1847,(R (R Z7252 u28 28) u40 40),Z1847,Z1847⟩,Z3373⟩,⟨⟨(R u71 Z318 71),Z4954,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z6765,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,(R Z7418 u40 40),Z2194,Z2194⟩,Z3572⟩,⟨⟨(R Z517 u12 12),(R (R Z5118 u84 84) u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1375,(R (R Z6879 u52 52) u108 108),Z1375,Z1375⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z7630 u52 52),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3827⟩,⟨⟨Z705,Z5419,Z705,Z705⟩,⟨Z1606,Z7016,Z1606,Z1606⟩,⟨(R u57 Z2941 57),(R Z7767 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4528 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z5658 u102 102),Z971,Z971⟩,⟨(R Z1919 u102 102),(R Z7286 u40 40),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3424⟩,⟨⟨(R u7 Z335 7),Z4984,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z6791 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z7482 u40 40),Z2295,Z2295⟩,Z3618⟩,⟨⟨(R u76 Z589 76),(R (R Z5160 u84 84) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1427,(R Z6899 u52 52),Z1427,Z1427⟩,⟨Z2613,(R Z7694 u28 28),Z2613,Z2613⟩,Z3868⟩,⟨⟨(R u71 Z745 71),Z5449,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1655,(R Z7058 u28 28),Z1655,Z1655⟩,⟨(R u57 Z3032 57),(R Z7803 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z5513,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R (R Z7165 u40 40) u52 52),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z7845 u40 40) u108 108),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4643,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5794 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),Z7337,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3489⟩,⟨⟨(R u1 Z398 1),Z5049,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6830,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u62 Z2364 62),(R Z7530 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3675⟩,⟨⟨Z647,Z5233,Z647,Z647⟩,⟨(R u126 Z1536 126),(R Z6930 u52 52),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u114 Z2694 114),(R Z7727 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R Z5557 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),Z7216,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3324⟩,⟨⟨(R u7 Z302 7),(R Z4914 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1113,Z6732,Z1113,Z1113⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7381 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3531⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5094 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1341,(R Z6852 u108 108),Z1341,Z1341⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7593 u28 28) u108 108),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3756⟩,⟨⟨Z679,(R Z5261 u102 102),Z679,Z679⟩,⟨Z1581,Z6981,Z1581,Z1581⟩,⟨(R u56 Z2832 56),(R Z7751 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4480 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R Z5617 u107 107),Z935,Z935⟩,⟨Z1856,(R Z7260 u40 40),Z1856,Z1856⟩,Z3384⟩,⟨⟨(R u71 Z322 71),Z4959,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z6769 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,(R Z7446 u28 28),Z2204,Z2204⟩,Z3591⟩,⟨⟨(R u76 Z522 76),(R Z5125 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1379,Z6887,Z1379,Z1379⟩,⟨Z2489,(R (R Z7647 u28 28) u40 40),Z2489,Z2489⟩,Z3832⟩,⟨⟨(R u7 Z714 7),Z5426,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7021,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2956 121),(R Z7772 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4547 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5675 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1948 u40 40),(R Z7292 u52 52),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3430⟩,⟨⟨(R u7 Z340 7),Z4994,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,(R Z6796 u28 28),Z1193,Z1193⟩,⟨(R Z2319 u61 61),Z7490,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3633⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5170 u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1447,Z6906,Z1447,Z1447⟩,⟨(R Z2635 u52 52),Z7699,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3876⟩,⟨⟨(R u71 Z751 71),(R Z5457 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z7072 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z3048 121),(R Z7811 u40 40),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4374,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,(R Z5521 u102 102),Z799,Z799⟩,⟨Z1770,Z7176,Z1770,Z1770⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7851 u52 52) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z267,Z4666,Z267,Z267⟩,⟨Z1079,Z5818,Z1079,Z1079⟩,⟨Z2061,(R Z7349 u108 108),Z2061,Z2061⟩,Z3503⟩,⟨⟨(R u65 Z418 65),(R Z5061 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),(R Z6835 u108 108),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u63 Z2404 63),(R Z7561 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3725⟩,⟨⟨Z653,Z5239,Z653,Z653⟩,⟨(R Z1547 u90 90),(R Z6942 u108 108),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7735 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4435 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z5567,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z7239,Z1820,Z1820⟩,Z3341⟩,⟨⟨(R u7 Z307 7),Z4924,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1124 u118 118),Z6749,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2128 121),(R (R Z7390 u40 40) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3547⟩,⟨⟨(R u76 Z477 76),(R (R Z5104 u84 84) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1363 u28 28),(R Z6864 u40 40),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7602,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3760⟩,⟨⟨Z686,(R Z5280 u107 107),Z686,Z686⟩,⟨Z1590,(R Z6995 u28 28),Z1590,Z1590⟩,⟨(R u117 Z2863 117),(R (R (R Z7759 u28 28) u40 40) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4494,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z5625,Z943,Z943⟩,⟨(R Z1866 u108 108),(R Z7267 u40 40),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3390⟩,⟨⟨(R u71 Z327 71),(R Z4968 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z6775 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2247,(R Z7459 u52 52),Z2247,Z2247⟩,Z3596⟩,⟨⟨(R u76 Z573 76),(R Z5131 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,(R Z6891 u28 28),Z1386,Z1386⟩,⟨(R (R Z2502 u108 108) u110 110),Z7654,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3858⟩,⟨⟨(R u7 Z722 7),(R Z5434 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R Z7028 u40 40),Z1638,Z1638⟩,⟨Z3018,(R Z7780 u52 52),Z3018,Z3018⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4594 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1044,Z5688,Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z7303 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3446⟩,⟨⟨(R u71 Z362 71),(R (R Z5003 u102 102) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1201 56),(R Z6802 u108 108),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2334,(R Z7497 u108 108),Z2334,Z2334⟩,Z3645⟩,⟨⟨Z609,Z5208,Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),Z6914,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2646,(R Z7703 u52 52),Z2646,Z2646⟩,Z3880⟩,⟨⟨Z773,(R Z5474 u107 107),Z773,Z773⟩,⟨(R u65 Z1689 65),(R Z7097 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7823 u40 40) u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4387 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z803 76),Z5527,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1788,(R Z7183 u40 40),Z1788,Z1788⟩,(R u126 Z3303 126)⟩,⟨⟨Z271,Z4704,Z271,Z271⟩,⟨Z1088,Z6713,Z1088,Z1088⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7356 u28 28),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3512⟩,⟨⟨(R u65 Z427 65),(R Z5066 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z6841 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2411 63),Z7581,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3733⟩,⟨⟨Z663,(R Z5247 u102 102),Z663,Z663⟩,⟨Z1559,Z6965,Z1559,Z1559⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7739 u28 28) u52 52),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4440,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z5589 u107 107),Z864,Z864⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z7246 u52 52),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,Z3355⟩,⟨⟨(R u7 Z314 7),Z4930,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1128 u118 118),Z6755,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z7400,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3566⟩,⟨⟨Z493,(R Z5110 u84 84),Z493,Z493⟩,⟨Z1369,(R (R Z6874 u40 40) u108 108),Z1369,Z1369⟩,⟨Z2461,(R Z7616 u52 52),Z2461,Z2461⟩,Z3787⟩,⟨⟨(R Z701 u110 110),Z5290,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1602 u127 127),Z7002,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R Z7763 u28 28) u108 108),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z4518 u102 102) u107 107),Z88,Z88⟩,⟨(R Z966 u84 84),Z5645,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1894 u53 53),Z7277,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3413⟩,⟨⟨(R u71 Z331 71),Z4979,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z6780,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z7472 u52 52),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3614⟩,⟨⟨(R u76 Z578 76),(R (R Z5141 u84 84) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1391,Z6895,Z1391,Z1391⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z7690 u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3862⟩,⟨⟨(R u71 Z736 71),(R Z5443 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,(R Z7034 u52 52),Z1649,Z1649⟩,⟨(R u57 Z3022 57),(R Z7791 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4203⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4604 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1051,(R (R Z5720 u102 102) u107 107),Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z7314,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3454⟩,⟨⟨(R u71 Z366 71),(R Z5010 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R Z6808 u28 28),Z1222,Z1222⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7517 u40 40),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3654⟩,⟨⟨Z628,Z5214,Z628,Z628⟩,⟨Z1487,Z6920,Z1487,Z1487⟩,⟨Z2656,(R Z7713 u40 40),Z2656,Z2656⟩,Z3885⟩,⟨⟨(R Z780 u12 12),Z5483,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1700 65),(R (R Z7133 u28 28) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z3106,(R Z7827 u108 108),Z3106,Z3106⟩,(R Z4327 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29375 ok29375)
