import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s38072 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227993) (lf 7969885227341442498568) (lf 155655)) (node (lf 11476983971) (lf 442392) (lf 8191210142822503530532) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 126450682921014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084363) (lf 1144040757645885542) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 352267) (lf 94567328481304) (lf 747674510937079820) (lf 352267)) (node (lf 26941055131685) (lf 774704902915325980) (lf 882809992917844030) (lf 26941055131685)) (node (lf 7449731143) (lf 9371900854828492554298) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 137998776467478) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 981886982408585274) (lf 7305658332095684329492) (lf 14161191059)) (node (lf 3959840787) (lf 1116978477548617756) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 1144024264971223112) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443678942) (lf 111063023444042) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1286173) (lf 14630469643) (lf 972859989864153110) (lf 1286173)) (node (lf 139650863194286) (lf 1144008871808434220) (lf 139650863194286) (lf 139650863194286)) (node (lf 1859683) (lf 139646433312844) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 7010456377123196321800) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3424613) (lf 6272559594774731063308) (lf 1204363)) (node (lf 125905692565637) (lf 1026926274868150296) (lf 8191147093527231856678) (lf 125905692565637)) (node (lf 48933166964745) (lf 139646433148982) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 1130507969201946632) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293082253) (lf 85771235803164) (lf 7453340366678639755276) (lf 95118293082253)) (node (lf 130303739076749) (lf 10469425180) (lf 7969885257028256448574) (lf 130303739076749)) (node (lf 5839167571) (lf 8486529196882861523002) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 1130534358689366042) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 105558888153099) (lf 882786897804951572) (lf 117108525670533)) (node (lf 1573049) (lf 1144000075715657756) (lf 1573049) (lf 1573049)) (node (lf 136354006204616) (lf 981894677043822664) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227913) (lf 1130525565817438282) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 15435874315) (lf 972878684917268506) (lf 103914386186381)) (node (lf 106115288670369) (lf 981879283881033772) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134568226422340206660) (lf 9150611997831264501844) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522871) (lf 828752500516749320) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 6051225687487578062860) (lf 10000343173)) (node (lf 2617548809) (lf 139646433067032) (lf 7453376409769309945894) (lf 2617548809)) (node (lf 13490495625) (lf 136347495776310) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452495) (lf 1130496974353940492) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433739) (lf 11543085063) (lf 8191029990041315360788) (lf 1433739)) (node (lf 7449468967) (lf 105563585773596) (lf 1071978764487688286) (lf 7449468967)) (node (lf 48933972254741) (lf 954868679890862144) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 1130511269615927332) (lf 2056315) (lf 2056315))) (node (node (lf 10134634630) (lf 1117002668079775816) (lf 7010483406417541988374) (lf 10134634630)) (node (lf 105015911276699) (lf 837764093791649836) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 116554004594764) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7969624018563054534664) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 1144040757645852683) (lf 972878685319921696) (lf 2214846487)) (node (lf 15235326147) (lf 864793387331960886) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 125351439925334) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227973) (lf 8191102041038283653128) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 3375485) (lf 7231844329804901122060) (lf 1368199)) (node (lf 58827831894059) (lf 1035947767908483096) (lf 909828291207708714) (lf 58827831894059)) (node (lf 119860593516682) (lf 8043681238323460374586) (lf 119860593516682) (lf 119860593516682)) (node (lf 811059) (lf 138001058529300) (lf 811059) (lf 811059))) (node (node (lf 1187981) (lf 119852807667723) (lf 828750302298767380) (lf 1187981)) (node (lf 3288702993) (lf 85769021128732) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834406036) (lf 139650862661696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941725) (lf 138001058709546) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 14228217940) (lf 7969741119849947774998) (lf 1269787)) (node (lf 69823350956091) (lf 900814488574951468) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832803997) (lf 1026940568519524428) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 6051207670890045292552) (lf 3522845) (lf 3522845))) (node (node (lf 105563922071696) (lf 94561624227864) (lf 7969759141945038684196) (lf 105563922071696)) (node (lf 97926681115941660810297348) (lf 1035933474257109046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846534) (lf 9372063002007264231514) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375437) (lf 891813890416492552) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 8191264170624869285896) (lf 548883)) (node (lf 15235113123) (lf 139646432886808) (lf 8191246171619522560036) (lf 15235113123)) (node (lf 127007083520195) (lf 981901273039798326) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076801067) (lf 1130484879457419272) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1400971) (lf 9328754712) (lf 7453250294686092181516) (lf 1400971)) (node (lf 26941055082509) (lf 8412490002516081475612) (lf 999903583229689918) (lf 26941055082509)) (node (lf 1827023) (lf 1144016568389910586) (lf 1827023) (lf 1827023)) (node (lf 2007269) (lf 1130494776270176282) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 12482723851) (lf 6494019607249497178132) (lf 12013756563)) (node (lf 20669939748) (lf 125354795368476) (lf 20669939748) (lf 20669939748)) (node (lf 66526426882073) (lf 8412670170690432434248) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 138004682702958) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069837) (lf 1035947770391609434) (lf 6272613645666841002010) (lf 51129237069837)) (node (lf 175926223028272) (lf 8486457131592242069548) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024035) (lf 116555346788436) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 6051252706886319079432) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3359079) (lf 7231790286609372577804) (lf 1597587)) (node (lf 125355399856260) (lf 954873077803057176) (lf 891813892429758502) (lf 125355399856260)) (node (lf 57729259970569) (lf 1117012562409111606) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1130522262853320712) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 10470121500) (lf 8191264172823892541452) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 1116978477548355612) (lf 7969885260326791331908) (lf 8707709976289488486540)) (node (lf 6107586579) (lf 9371981919621785370682) (lf 6107586579) (lf 6107586579)) (node (lf 139654621749478) (lf 1130500274231050272) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 116558232961156) (lf 1116998270033264704) (lf 972858890352525332) (lf 116558232961156)) (node (lf 16644571321) (lf 900814488306368556) (lf 16644571321) (lf 16644571321)) (node (lf 51133398212635) (lf 13422641224) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 1130534363252768862) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682645) (lf 16643981319) (lf 6493992592248802672672) (lf 121506840682645)) (node (lf 869299194036617376) (lf 11543593004) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134568226422339960868) (lf 1117009263874359380) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3506491) (lf 7969732104954111623176) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3473779) (lf 7010456379322219577356) (lf 11074117765)) (node (lf 7046750217) (lf 1026937269984591896) (lf 909818391173873702) (lf 7046750217)) (node (lf 1663051) (lf 864793388137316410) (lf 1663051) (lf 1663051)) (node (lf 16040960177) (lf 1130514566540247052) (lf 16040960177) (lf 16040960177))) (node (node (lf 1695919) (lf 1026915279751708683) (lf 6272586620770541846548) (lf 1695919)) (node (lf 12819243183) (lf 9371810766343270563868) (lf 12819243183) (lf 12819243183)) (node (lf 12544200348022960848916) (lf 954868681233039424) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007675) (lf 1130496976098770982) (lf 1007675) (lf 1007675))) (node (node (lf 48929945346069) (lf 119856096297036) (lf 6125057705276382412822) (lf 48929945346069)) (node (lf 9224227824150619963546) (lf 8412553061706957799468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 1035944469373550668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 5682263782215928414216) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 139647305891946) (lf 8191246169420499304480) (lf 4228112411)) (node (lf 14161633475) (lf 981886979388424246) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 1144050653250650198) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 7010528434717234380808) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899086345) (lf 3473789) (lf 6125057699778824273932) (lf 4899086345)) (node (lf 90068884532267570048622602) (lf 15301640216) (lf 855785096081817648) (lf 90068884532267570048622602)) (node (lf 51132458688525) (lf 900822187169611834) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056437) (lf 1130534358286712852) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 125351036895243) (lf 7453205263087864905748) (lf 11879587985)) (node (lf 12953460911) (lf 8043735265026314502172) (lf 12953460911) (lf 12953460911)) (node (lf 52232775721031) (lf 9371981922920320254016) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 1130514568553513002) (lf 2089087) (lf 2089087))) (node (node (lf 85232590831888008332066826) (lf 1144030862041055243) (lf 7969786155846221561878) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 109962706092076) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 15301640268) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277089) (lf 828744803935240200) (lf 3277089) (lf 3277089))) (node (node (lf 12886220944) (lf 954857684640038936) (lf 7453277329477995986980) (lf 12886220944)) (node (lf 125908377215173) (lf 109956934729782) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720617126) (lf 139653278580836) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539277) (lf 1071957875511640072) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 8781623031379431981064) (lf 1138821)) (node (lf 6778298403) (lf 981886979388424216) (lf 972867686445547556) (lf 6778298403)) (node (lf 1035937878814244998) (lf 116555346772022) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133265261609002) (lf 1130491476527284232) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 42333143965709) (lf 196619) (lf 8781415867995595816972) (lf 42333143965709)) (node (lf 97318390292645) (lf 9371720694350722990108) (lf 972886383511928902) (lf 97318390292645)) (node (lf 16040714443) (lf 981886980462428218) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 138001058578458) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677893651) (lf 1035930178205564986) (lf 7969786154746709934100) (lf 1677893651)) (node (lf 34638307680295) (lf 139648446742556) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426767385) (lf 981894675970048072) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 1130525565012131902) (lf 3260675) (lf 3260675))) (node (node (lf 10478164980977407000588) (lf 1144034161180262490) (lf 7305631313796454940698) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 11543429164) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 9150566961834990714964) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 7231844327605877866504) (lf 3473717) (lf 3473717)))) (node (node (node (lf 872488965) (lf 3359083) (lf 8191020978444014092300) (lf 872488965)) (node (lf 6912663591) (lf 109958276907032) (lf 101166210678822) (lf 6912663591)) (node (lf 12101532535098123534344) (lf 868406) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13503516619794991923246) (lf 666609718919331852) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385041) (lf 85771235967004) (lf 5903633724897170210836) (lf 385041)) (node (lf 3288719403) (lf 7822257242551085383708) (lf 999906876395864132) (lf 3288719403)) (node (lf 14698569923) (lf 900825483691229248) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161192) (lf 1130525562998865952) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 30238247673875) (lf 954873081494143048) (lf 828747003898052630) (lf 30238247673875)) (node (lf 34638576050203) (lf 11543167020) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 1026930673317609544) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 5682227753418909384712) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 17046757502) (lf 738678306798600224) (lf 121506572181645)) (node (lf 5033730115) (lf 1026915280154820652) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 119853881704534) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3350935) (lf 6272640657369000624136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 8191048000041778364428) (lf 13221798021)) (node (lf 7046832137) (lf 119852807929880) (lf 8781623047872106397734) (lf 7046832137)) (node (lf 58829979639883) (lf 8412580091001303466042) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007735) (lf 1130485979774369812) (lf 1007735) (lf 1007735))) (node (node (lf 2214731789) (lf 94567328989228) (lf 7231817312605183361044) (lf 2214731789)) (node (lf 16040452267) (lf 8486403079600620503068) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 119859653066816) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007725) (lf 138001058676774) (lf 1007725) (lf 1007725))) (node (node (lf 18143619751945) (lf 125351037075467) (lf 7010501420816051503126) (lf 18143619751945)) (node (lf 12685107373) (lf 864785691555921964) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 119852807929932) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 6493920521460625080328) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 837755296490422296) (lf 999887085186564128) (lf 6375858207)) (node (lf 46734143692867) (lf 102261695397942) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214755541699262988326) (lf 136354072559706) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457353) (lf 7010555456314998652936) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 7453223273088327909388) (lf 900799099506311300)) (node (lf 102815948431523) (lf 17046683672) (lf 855780693203468336) (lf 102815948431523)) (node (lf 12249124504285601153036) (lf 12482871354) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056439) (lf 1130494776001740822) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 9329000502) (lf 6493992585651732906004) (lf 1543675923)) (node (lf 12953460881) (lf 954848890023739420) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 954873077803089992) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826438225983) (lf 138001058758704) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407060603027) (lf 1138774) (lf 101165136936982) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 9371846803936382615596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382577569822) (lf 17046683724) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309863) (lf 7969669054559328321544) (lf 3309863) (lf 3309863))) (node (node (lf 3422855203) (lf 1035922479140667416) (lf 855785095276511268) (lf 3422855203)) (node (lf 1026937276696404162) (lf 109958276907062) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274597) (lf 16643981418) (lf 7047274597) (lf 7047274597)) (node (lf 3473749) (lf 8191210127429340741640) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3342687) (lf 5682263784414951669772) (lf 1138823)) (node (lf 3020201989) (lf 954868679756480536) (lf 828759099599880230) (lf 3020201989)) (node (lf 48933166964805) (lf 125351037157430) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742797) (lf 1130496974085505032) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000833945388945089052676) (lf 85771235541020) (lf 7969786150348663422988) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 85767007682588) (lf 999917876880851032) (lf 103915728511141)) (node (lf 1695945) (lf 126456320278586) (lf 1695945) (lf 1695945)) (node (lf 8523800663) (lf 1103492969715548186) (lf 8523800663) (lf 8523800663))) (node (node (lf 5704491029) (lf 1144016568994218042) (lf 891813891221798932) (lf 5704491029)) (node (lf 65425170161687) (lf 9371972895929856196636) (lf 65425170161687) (lf 65425170161687)) (node (lf 136354006204616) (lf 109958277021768) (lf 136354006204616) (lf 136354006204616)) (node (lf 3547567) (lf 1130534361507938372) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682651) (lf 15301927012) (lf 7969741122048971030554) (lf 121506840682651)) (node (lf 106115691323553) (lf 1116987273641639980) (lf 106115691323553) (lf 106115691323553)) (node (lf 1035953273856082082) (lf 136353669906516) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408183) (lf 720650714149552136) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3539307) (lf 6051207673089068548108) (lf 4630618117)) (node (lf 126455045701766) (lf 622616) (lf 855775195645329446) (lf 126455045701766)) (node (lf 14564270279) (lf 125351439925302) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 1130491476795719692) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 900814492534374444) (lf 6493929535256949604372) (lf 1187979)) (node (lf 3154468903) (lf 9150422815860589019164) (lf 999907975907491910) (lf 3154468903)) (node (lf 48933972369429) (lf 12885524544) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437720) (lf 1130500274499485732) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 84022336846697872777953286) (lf 13422362635) (lf 6051252714582900473878) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 1116987273641377836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350171) (lf 9371981927318366765128) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 6272523563778688778248) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615939724) (lf 1117018061242564708) (lf 8191102054232423186464) (lf 8117414157133615939724)) (node (lf 6644392003) (lf 9150620983040286703660) (lf 6644392003) (lf 6644392003)) (node (lf 1099008066820014244) (lf 868438) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522881) (lf 7231871349203642138632) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 3506553) (lf 6125039685380314759180) (lf 319495)) (node (lf 1400875) (lf 7114244120) (lf 7305703380186586021930) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 9371810782835944980538) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007715) (lf 1130493676355878932) (lf 1007715) (lf 1007715))) (node (node (lf 3288604689) (lf 109960223064118) (lf 6051252713483388846100) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 85767678951452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237781) (lf 125357211287616) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056429) (lf 1130525563401519142) (lf 2056429) (lf 2056429))) (node (node (lf 10330320810210796666888) (lf 981901276328181844) (lf 738672809240461334) (lf 10330320810210796666888)) (node (lf 12684992669) (lf 8412580083304722071596) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 7114244172) (lf 6241820701) (lf 6241820701)) (node (lf 3293467) (lf 8191020976244990836744) (lf 3293467) (lf 3293467))) (node (node (lf 87045020344130017658339344) (lf 10469212184) (lf 7969741127546529169444) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 954868679756480566) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 1035947768177016922) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244363) (lf 8191147077034557440008) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960827576452) (lf 85771235328007) (lf 6494001588452941152268) (lf 109960827576452)) (node (lf 837765199746654346) (lf 136347495776280) (lf 891809490222497840) (lf 837765199746654346)) (node (lf 5302214727) (lf 1116994970222952506) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1130507970141470742) (lf 2056419) (lf 2056419))) (node (node (lf 5570256915) (lf 900822189115768890) (lf 8191093040436098662420) (lf 5570256915)) (node (lf 483379) (lf 10469687324) (lf 483379) (lf 483379)) (node (lf 103367511405016791359471638) (lf 1026930672914759752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310388959) (lf 1130525564072607792) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 981870491076804746) (lf 136348770959446) (lf 855766399552307222) (lf 981870491076804746)) (node (lf 140200551866543) (lf 1026915279751970860) (lf 140200551866543) (lf 140200551866543)) (node (lf 17047478490) (lf 1144039658134208588) (lf 17047478490) (lf 17047478490)) (node (lf 3195179) (lf 5903651732698609958920) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 105557411676184) (lf 972878685588357156) (lf 11208532131)) (node (lf 1026937276696404100) (lf 5771984950) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66527500738633) (lf 9150621013826612281444) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408215) (lf 7969876220142187741192) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155659) (lf 3277145) (lf 8191246156226359771144) (lf 155659)) (node (lf 12013854883) (lf 125351036895256) (lf 8191237164420267802660) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 7114162230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084331) (lf 9372063008604333998182) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 614411) (lf 9328574488) (lf 828755799320117260) (lf 614411)) (node (lf 26941055131661) (lf 7822194192156302082076) (lf 891817192172601406) (lf 26941055131661)) (node (lf 7449862223) (lf 12482953274) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1130534358420930582) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 981886982677020730) (lf 7969741118750436147220) (lf 10403111059)) (node (lf 12550824099) (lf 1144000075715493916) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 954873077937373256) (lf 48934106603545) (lf 48934106603545)) (node (lf 1148555360443678910) (lf 138002266783818) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18143888236565) (lf 14630871130) (lf 999881587628425238) (lf 18143888236565)) (node (lf 139650796044462) (lf 954857684774584364) (lf 139650796044462) (lf 139650796044462)) (node (lf 6913040483) (lf 1144050653250650188) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 7305604282303086018568) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3457381) (lf 6493920523659648335884) (lf 1335435)) (node (lf 94569074278532) (lf 1035933474257109016) (lf 792724800862027814) (lf 94569074278532)) (node (lf 57729259986953) (lf 14630469686) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 1130511267736879112) (lf 1941733) (lf 1941733))) (node (node (lf 95118293049477) (lf 981870490002604060) (lf 7453367388276404027404) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 1026906483658768412) (lf 8191246185913173721150) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 1026922976736215098) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 1130493677161185312) (lf 17114800375) (lf 17114800375))) (node (node (lf 85771907383428) (lf 12886007872) (lf 8191246162823429537812) (lf 85771907383428)) (node (lf 16644571321) (lf 9372062967922403770396) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 9150566955237920948296) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 138002266128458) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 1106026) (lf 8191210137324945391642) (lf 121506572230797)) (node (lf 869299194305118384) (lf 9150566939844758159404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568226422340206628) (lf 1035944469642133588) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3359035) (lf 7010501413119470108680) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 6125012663782550487052) (lf 11074084997)) (node (lf 7046750245) (lf 116554004594712) (lf 7969885243834116915238) (lf 7046750245)) (node (lf 119310502109321) (lf 139646433312822) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773452463) (lf 1130500272888872972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695883) (lf 11543830572) (lf 675621314945531924) (lf 1695883)) (node (lf 7449600047) (lf 8412580074508629049372) (lf 7449600047) (lf 7449600047)) (node (lf 51132995510293) (lf 116561118134336) (lf 51132995510293) (lf 51132995510293)) (node (lf 1040507) (lf 1130512369127571492) (lf 1040507) (lf 1040507))) (node (node (lf 1237126) (lf 1144024265575612488) (lf 7969714098252183502870) (lf 1237126)) (node (lf 105015911211163) (lf 7822257251347178405932) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 981901273039798348) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 8190984947447971807240) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 1144040758518464614) (lf 101165808025632) (lf 4228128799)) (node (lf 13624729795) (lf 900822184887795766) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 1144040757645852758) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 747672311913824264) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3391869) (lf 7305631306099873546252) (lf 1630343)) (node (lf 58827831861283) (lf 119853881704472) (lf 972878685991010346) (lf 58827831861283)) (node (lf 119860392116362) (lf 109963645616186) (lf 119860392116362) (lf 119860392116362)) (node (lf 679987) (lf 1130507970007253012) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 1105974) (lf 7010483405318030360596) (lf 10805715081)) (node (lf 35737416605713) (lf 1116978477548535836) (lf 35737416605713) (lf 35737416605713)) (node (lf 9002984002601856041108) (lf 8486529200181396406336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941693) (lf 1130507971483648042) (lf 1941693) (lf 1941693))) (node (node (lf 50029725442067) (lf 1026937269984591883) (lf 8191102048734865047574) (lf 50029725442067)) (node (lf 35738356211743) (lf 7822320301741961707564) (lf 35738356211743) (lf 35738356211743)) (node (lf 121510666338460) (lf 1035947767908483148) (lf 121510666338460) (lf 121510666338460)) (node (lf 3178785) (lf 6124994647185017716744) (lf 3178785) (lf 3178785))) (node (node (lf 10805805200) (lf 837764092583575576) (lf 765702103586127908) (lf 10805805200)) (node (lf 117111478853827) (lf 105560230330422) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 126459138850916) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440973) (lf 972878683709308936) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 909801898499457032) (lf 548899)) (node (lf 8338730055520019054755) (lf 864793387331960856) (lf 891802893152731172) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 14227767350) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 675614719150833672) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 116557561364504) (lf 7969759128750899150860) (lf 1663115)) (node (lf 11068532859376786292772) (lf 8486276978811053899804) (lf 104465953521726) (lf 11068532859376786292772)) (node (lf 1958095) (lf 119859250413626) (lf 1958095) (lf 1958095)) (node (lf 2007253) (lf 1103475377529241626) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 12483387450) (lf 828755799856988180) (lf 14161240211)) (node (lf 20669939732) (lf 126454307012636) (lf 20669939732) (lf 20669939732)) (node (lf 66526426865737) (lf 8486457146985404858440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 1130511271360757822) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 119853881704455) (lf 828750302701420570) (lf 18143888187405)) (node (lf 175926223028256) (lf 954857686116761644) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181459523) (lf 1117009263874195540) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 6125039683181291503624) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3408231) (lf 7305577262904345001996) (lf 1597603)) (node (lf 1026915284114751620) (lf 109956934729752) (lf 909828290939273254) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 1144034160575987766) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 1130525561388253192) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 774704907479523466) (lf 1026906483658555403) (lf 909804097522712588) (lf 774704907479523466)) (node (lf 8707709974640019669132) (lf 7084387479601361141788) (lf 891820485338775620) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 1116994970223198266) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 138001058627616) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 1144019866924613639) (lf 999880488116797460) (lf 954848892909928580)) (node (lf 16644571321) (lf 94563100704812) (lf 16644571321) (lf 16644571321)) (node (lf 52232909905947) (lf 136352864600136) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 138004682096744) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 16644104312) (lf 828752502127362080) (lf 103914654638221)) (node (lf 869298094524989600) (lf 136350985551916) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 130307497681093) (lf 1144030862041235540) (lf 130307497681093) (lf 130307497681093)) (node (lf 3522875) (lf 8191093033839028895752) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 7231817308207136849932) (lf 13221601413)) (node (lf 3288637449) (lf 1035944469373550616) (lf 8781559997477323096102) (lf 3288637449)) (node (lf 58829174317131) (lf 864793388808405050) (lf 58829174317131) (lf 58829174317131)) (node (lf 1958065) (lf 1130525561656688652) (lf 1958065) (lf 1958065))) (node (node (lf 927837190414745734) (lf 1026915282369413164) (lf 6493947549655459119124) (lf 927837190414745734)) (node (lf 16040468655) (lf 900805692481929244) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429617172) (lf 9371900858127027437632) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2089211) (lf 1130500274633703462) (lf 2089211) (lf 2089211))) (node (node (lf 18143619768329) (lf 1105996) (lf 6272631657866327261206) (lf 18143619768329)) (node (lf 9224218816401005428890) (lf 837764095804915756) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 116555346772044) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 5903624711100845686792) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 1144050654123114616) (lf 891800694129475616) (lf 6375596059)) (node (lf 15235375299) (lf 12482723894) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 125358956118106) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 7305676339897124077576) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899151881) (lf 3506557) (lf 6493992581253686394892) (lf 4899151881)) (node (lf 90068884532267569981440010) (lf 15435874328) (lf 972878686393663536) (lf 90068884532267569981440010)) (node (lf 59928551710733) (lf 9150485882748046737466) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007267) (lf 1130488178931875862) (lf 2007267) (lf 2007267))) (node (node (lf 1319057) (lf 126452897726518) (lf 7969714097152671875092) (lf 1319057)) (node (lf 106114751766673) (lf 116558702215196) (lf 106114751766673) (lf 106114751766673)) (node (lf 65427317923927) (lf 1116998268758081600) (lf 65427317923927) (lf 65427317923927)) (node (lf 69826975227999) (lf 1130525563669954602) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85232590957989897477251082) (lf 119855827861590) (lf 792716004769005590) (lf 85232590957989897477251082)) (node (lf 69823216672815) (lf 8412616112101741101100) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418639) (lf 15435874380) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 7010438362724686807048) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 94563771711512) (lf 7969786163542802956324) (lf 1335331)) (node (lf 117111478853765) (lf 981894675969933366) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870067985174806694) (lf 15435907174) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 7305766411889671651336) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 999873891047030792) (lf 1204357)) (node (lf 368677) (lf 12482723864) (lf 999889284209819684) (lf 368677)) (node (lf 1035941177416278150) (lf 1117009263874179126) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288167125515646877738) (lf 1130493675550572552) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 42333143932933) (lf 1138712) (lf 828759097855049740) (lf 42333143932933)) (node (lf 97318390292621) (lf 837755296490635292) (lf 999907981276201030) (lf 97318390292621)) (node (lf 14966972615) (lf 9150566947541339553850) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 1130507970409906202) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704425491) (lf 102263641948218) (lf 792714905257377812) (lf 5704425491)) (node (lf 34638307680279) (lf 8486529180390187106332) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691760790363645214744) (lf 13422477384) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3318163) (lf 138001460822078) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875768844) (lf 1144034160575987723) (lf 7453205266386399789082) (lf 10478164982626875768844)) (node (lf 106115691421857) (lf 1026915279752052780) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789603) (lf 125358553464916) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 7305631303900850290696) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 666609717644263436) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1117002666804314136) (lf 1071957877524906022) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 16643981366) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538181550126) (lf 1130484879725854732) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647185) (lf 1116978478823964700) (lf 6051207677487115059220) (lf 647185)) (node (lf 3288719399) (lf 8043618171436002656284) (lf 8781560015069509140550) (lf 3288719399)) (node (lf 14698569875) (lf 109964048269376) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 1130534359092019232) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 30238650343447) (lf 981894679258415176) (lf 7010456384819777716246) (lf 30238650343447)) (node (lf 32439015923739) (lf 1026915279751790636) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 9150611991234194735176) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 5903588682303826657288) (lf 3244303) (lf 3244303))) (node (node (lf 6936696433977169445004) (lf 17046683659) (lf 6494001599448057430048) (lf 6936696433977169445004)) (node (lf 5570601027) (lf 9150611975841031946284) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820260004) (lf 1144034160575987798) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375425) (lf 6494001586253917896712) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3424633) (lf 693631315408535564) (lf 1105927)) (node (lf 1333122667527847972) (lf 704536) (lf 999890383721447462) (lf 1333122667527847972)) (node (lf 58829979607107) (lf 8486367067296275890234) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 1130488178797658132) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 7305604288900155785236) (lf 3288473613)) (node (lf 12819226791) (lf 900805694495195164) (lf 12819226791) (lf 12819226791)) (node (lf 121510330785989) (lf 8412697187890150195264) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007709) (lf 1130507971215212582) (lf 1007709) (lf 1007709))) (node (node (lf 48930482233365) (lf 9329000524) (lf 7231862349700968775702) (lf 48930482233365)) (node (lf 12685107357) (lf 7822284272944942678060) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 704588) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 828743704423596040) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 85767007469592) (lf 6494001601647080685604) (lf 1318945)) (node (lf 46734412128323) (lf 1116994970222805046) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118569510) (lf 139652607492186) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490121) (lf 7231916385199915925512) (lf 3490121) (lf 3490121)))) (node (node (node (lf 900799099506311300) (lf 3408255) (lf 7969732107153134878732) (lf 900799099506311300)) (node (lf 102816082649251) (lf 125351439925272) (lf 7305793455477668479024) (lf 102816082649251)) (node (lf 100344827939107644646129676) (lf 1026922976333365306) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 1130496975025029142) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 136348770959414) (lf 828752501322055700) (lf 1812111379)) (node (lf 864788446912544912) (lf 9150539909450900865052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 109956934762568) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529118) (lf 1130507971886301232) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073885339) (lf 126452897726550) (lf 7305766419586253045782) (lf 120409073885339)) (node (lf 106115691405487) (lf 954857684640301100) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658223678075989245982) (lf 1035953265466703948) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408169) (lf 8191029983444245594120) (lf 3408169) (lf 3408169))) (node (node (lf 2886000675) (lf 1116987273641295896) (lf 882806693040783396) (lf 2886000675)) (node (lf 954873085387358340) (lf 1117002666804314166) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500755017) (lf 17046683754) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 855758702970912776) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 5903624713299868942348) (lf 1204359)) (node (lf 6778363941) (lf 105558888153112) (lf 7010555472807673069606) (lf 6778363941)) (node (lf 57729259987013) (lf 126450683002934) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742765) (lf 1130500272620437512) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017446539126980612) (lf 837755301926486044) (lf 792710507210866700) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 954848888547098652) (lf 118759604682840) (lf 97318390243469)) (node (lf 1646737) (lf 12483117114) (lf 1646737) (lf 1646737)) (node (lf 8523800631) (lf 1130514567479771162) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704425477) (lf 1144016568389681163) (lf 972878684514615316) (lf 5704425477)) (node (lf 11437512784544503578662) (lf 1035913683316555804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564360392) (lf 119860189937736) (lf 14564360392) (lf 14564360392)) (node (lf 3383707) (lf 1130514570432561222) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 15301640203) (lf 747682207518474266) (lf 86322065875085)) (node (lf 106115557171377) (lf 1144008871808516140) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 139652204838996) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 6125057697579801018376) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 6272568601973985820684) (lf 2483200005)) (node (lf 126455515504774) (lf 125351037075480) (lf 7305793449980110340134) (lf 126455515504774)) (node (lf 13490512009) (lf 1144039658134208566) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 738667312957390860) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 94567328743468) (lf 828744804740546580) (lf 1187975)) (node (lf 4228243499) (lf 7379562406379015110684) (lf 8781650087062056714310) (lf 4228243499)) (node (lf 46734814781461) (lf 1035933474257207360) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437688) (lf 101166076616740) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84023517438318590189256710) (lf 1035937874518523976) (lf 6125039690877872898070) (lf 84023517438318590189256710)) (node (lf 11585104749883086422042) (lf 1144008871808253996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733439179) (lf 1117002666804592712) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178773) (lf 6493884492663606050824) (lf 3178773) (lf 3178773))) (node (node (lf 8117414155484147122316) (lf 126453166194790) (lf 747685506053357600) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 1116987273641803820) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 16643981398) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7305658325498614562824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3539321) (lf 6272613637970259607564) (lf 581639)) (node (lf 25841543503907) (lf 139646433148952) (lf 7969786166841337839658) (lf 25841543503907)) (node (lf 99740291233317385788735498) (lf 900822185156345914) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007699) (lf 1130494775867523092) (lf 1007699) (lf 1007699))) (node (node (lf 9731940489) (lf 9328754742) (lf 6125039689778361270292) (lf 9731940489)) (node (lf 1450033) (lf 10469605404) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 126456722931776) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056413) (lf 137999850209318) (lf 2056413) (lf 2056413))) (node (node (lf 10330573015638421454868) (lf 14227767303) (lf 6494001593950499291158) (lf 10330573015638421454868)) (node (lf 864795044787617948) (lf 8486367059599694495788) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241755165) (lf 136347495612492) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 666607518621007880) (lf 3391773) (lf 3391773))) (node (node (lf 10625473221738958618640) (lf 1026906483658555416) (lf 747687705076613156) (lf 10625473221738958618640)) (node (lf 46734143692805) (lf 981890277923356726) (lf 46734143692805) (lf 46734143692805)) (node (lf 135805726941351) (lf 9371981937213971415130) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260747) (lf 792708308187611144) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1138699) (lf 1105931) (lf 828753600296828940) (lf 1138699)) (node (lf 837764100167843978) (lf 139646433312792) (lf 8191327243009885143088) (lf 837764100167843978)) (node (lf 6375989323) (lf 1144016568389828666) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1130512368188047382) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 954865384912748602) (lf 738671709728833556) (lf 10134659219)) (node (lf 417827) (lf 1026906483659030556) (lf 417827) (lf 417827)) (node (lf 103367511432038389123694614) (lf 1035937872303718472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310388927) (lf 138000521297968) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 981886983818403978) (lf 139646433148939) (lf 8191246163922941165590) (lf 981886983818403978)) (node (lf 105565935583406) (lf 1035922479140929580) (lf 105565935583406) (lf 105565935583406)) (node (lf 139652943790286) (lf 126450951569484) (lf 139652943790286) (lf 139652943790286)) (node (lf 3260715) (lf 6125012661583527231496) (lf 3260715) (lf 3260715))) (node (node (lf 11476967587) (lf 5100716056) (lf 101166076461092) (lf 11476967587)) (node (lf 1630279) (lf 119852807847990) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 9371981942711529554020) (lf 8121032805) (lf 8121032805)) (node (lf 3424599) (lf 8191237149027105013768) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286731) (lf 3359067) (lf 891787499989942280) (lf 286731)) (node (lf 15235080355) (lf 126450682740760) (lf 882795693897973796) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 136347495530550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930564976683) (lf 1144050653250650218) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155211) (lf 102263909990424) (lf 7010528436916257636364) (lf 1155211)) (node (lf 24741897609229) (lf 774704903586414620) (lf 909831590682116158) (lf 24741897609229)) (node (lf 1695947) (lf 102261695627322) (lf 1695947) (lf 1695947)) (node (lf 9224480056518695862450) (lf 1130491477735243802) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 12482723847) (lf 8191102047635353419796) (lf 12013723795)) (node (lf 12550824083) (lf 119857237147676) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 8043735289215570313288) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555360443547838) (lf 134704671424600) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 18143888236557) (lf 1026940568519524363) (lf 6051252716781923729434) (lf 18143888236557)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 981901273039814740) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 8191047997842755108872) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3506533) (lf 828743704692031500) (lf 1597579)) (node (lf 125355869642914) (lf 1144019866924613656) (lf 855785095410728998) (lf 125355869642914)) (node (lf 57730333745221) (lf 1026940568519524406) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941677) (lf 1130512367248523272) (lf 1941677) (lf 1941677))) (node (node (lf 6346382602072256233604) (lf 10470088732) (lf 7453376395475658784780) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 1035913683047727132) (lf 8191327250706466537534) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 9371972912422530613306) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 1130494776672829472) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 12885426187) (lf 909808495569223700) (lf 954848892909928580)) (node (lf 16644571321) (lf 837764092583657516) (lf 16644571321) (lf 16644571321)) (node (lf 52233044189259) (lf 125357748158536) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326217) (lf 1130534361910591562) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 868363) (lf 882790196339834906) (lf 88521223348365)) (node (lf 869299194305118368) (lf 125355869110316) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134550210374361710628) (lf 9150621005030519259220) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391803) (lf 7231862342004387381256) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 6272586616372495335436) (lf 13221568645)) (node (lf 3288653833) (lf 981901273039798296) (lf 8191246172719034187814) (lf 3288653833)) (node (lf 14564270217) (lf 1144050653250650166) (lf 14564270217) (lf 14564270217)) (node (lf 1144045712428351662) (lf 101164466003980) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433735) (lf 11543085067) (lf 6051225691885624573972) (lf 1433735)) (node (lf 11879702699) (lf 864776897476165660) (lf 11879702699) (lf 11879702699)) (node (lf 12544200349672429731908) (lf 8412670166292385923136) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007723) (lf 1130514568150859812) (lf 1007723) (lf 1007723))) (node (node (lf 18143619768341) (lf 116557561364556) (lf 8191075027137100775446) (lf 18143619768341)) (node (lf 9224227824150620029098) (lf 8043618180232095678508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 14227767372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 630578721601978376) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 136348770959466) (lf 7305793446681575456800) (lf 6375612447)) (node (lf 14161600707) (lf 102259682132022) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 136347495776342) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 8781397851398063046664) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3416479) (lf 7453205258689818394636) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1117012562409111576) (lf 909820590197129258) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 8412616119798322495546) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13651140118577370775602) (lf 1130514567077117972) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11879456905) (lf 442379) (lf 7231844334202947633172) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 1144000075715411996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002017000365523092) (lf 1026926275271098432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 1130511270018580522) (lf 1810621) (lf 1810621))) (node (node (lf 50031738724379) (lf 1026937272601968724) (lf 747680008495218710) (lf 50031738724379)) (node (lf 69823350956087) (lf 900814489246040108) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 119853881704524) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 6272568599774962565128) (lf 3211553) (lf 3211553))) (node (node (lf 12886220956) (lf 900814488306286616) (lf 828759099465662500) (lf 12886220956)) (node (lf 125907571876035) (lf 1116998268757737526) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 15301689444) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457357) (lf 999900281473581064) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 8191327221019652587528) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 900822184887795736) (lf 8191264186018032074788) (lf 1351717)) (node (lf 927851487757353094) (lf 1026937269984591926) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 58830516477995) (lf 1130485978969063432) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 119856096296984) (lf 8191120057635816423436) (lf 1155085)) (node (lf 11068532857727317475340) (lf 774704904928591900) (lf 1071961177267748926) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 8412697184591615311930) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 1130496975293464602) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1026922976333217803) (lf 828759098391920660) (lf 7748434236364146507923)) (node (lf 169328146415636) (lf 10469851164) (lf 169328146415636) (lf 169328146415636)) (node (lf 48933972287513) (lf 954873079279550536) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 1130512370872401982) (lf 3195139) (lf 3195139))) (node (node (lf 51129505521677) (lf 119856096428122) (lf 7010483408616565243930) (lf 51129505521677)) (node (lf 175926222913568) (lf 9150539918246993887276) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459491) (lf 119860995244116) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 6493974564656153624584) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7453151215494289850380) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 13422362648) (lf 972878685722574886) (lf 125355869642884)) (node (lf 12101460469257547055112) (lf 15301640246) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030076833839) (lf 137997836943368) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 774704907278172292) (lf 1026906486276390940) (lf 8781559983183671934988) (lf 774704907278172292)) (node (lf 8707709976289488437388) (lf 7379535384781250838556) (lf 909834883848290372) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 1144016568390074426) (lf 14295916739) (lf 14295916739)) (node (lf 66528440295513) (lf 1130507970812559392) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 116558702747780) (lf 109960491532360) (lf 5903651740395191353366) (lf 116558702747780)) (node (lf 1531963) (lf 954857684640120876) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 139651399532616) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 5460866824533992112136) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682637) (lf 16643981323) (lf 7231862355198526914592) (lf 121506840682637)) (node (lf 1597507) (lf 139649520484396) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 9372062998708729348180) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 738665112659066888) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 7305604284502109274124) (lf 11074183301)) (node (lf 7046832165) (lf 1117009263874179096) (lf 8191327237512327004198) (lf 7046832165)) (node (lf 50032947060803) (lf 8043645209526441345082) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941681) (lf 137998105378828) (lf 1941681) (lf 1941681))) (node (node (lf 1187857) (lf 1035922481624170540) (lf 828747003763834900) (lf 1187857)) (node (lf 11745452199) (lf 109961632350236) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237843) (lf 12885606464) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056411) (lf 134702523793446) (lf 2056411) (lf 2056411))) (node (node (lf 48930482233367) (lf 622603) (lf 6493992586751244533782) (lf 48930482233367)) (node (lf 9224227823600260169882) (lf 9150422824656682041388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1117009263874179148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408153) (lf 6051198663690790535176) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 774704900767711256) (lf 909815092638990368) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 1026922976333217846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 126458467762266) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 8191120055436793167880) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 828752500785184780) (lf 79791760533807327459983364)) (node (lf 96218878664867) (lf 868376) (lf 101166881767472) (lf 96218878664867)) (node (lf 59928551661581) (lf 9371846811632964010042) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007251) (lf 1130491477466808342) (lf 2007251) (lf 2007251))) (node (node (lf 1450129) (lf 126453166161974) (lf 720657311219318804) (lf 1450129)) (node (lf 12953460909) (lf 8412670146501176623132) (lf 12953460909) (lf 12953460909)) (node (lf 52232775720983) (lf 1144019866924957760) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826975227967) (lf 138000118644778) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 85232590957989897410068490) (lf 1106006) (lf 972878684648833046) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 900814490588217388) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418591) (lf 868428) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227943) (lf 7231799291609604079624) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 11543085080) (lf 792723701350400036) (lf 2617548835)) (node (lf 125907571875973) (lf 13422362678) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 136354877866086) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 7453340364479616499720) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1071931485487693832) (lf 1335429)) (node (lf 6778363941) (lf 102261695397912) (lf 1071946878650482724) (lf 6778363941)) (node (lf 1035941177349128326) (lf 1144030862041055286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 747672313188892680) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 125353654517784) (lf 7305703363693911605260) (lf 42334217805837)) (node (lf 95119232770189) (lf 864776894657511452) (lf 108864000032838) (lf 95119232770189)) (node (lf 16040714439) (lf 9371927876426256826426) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 1130511268944838682) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946361877) (lf 102263910383674) (lf 855785094202769428) (lf 1946361877)) (node (lf 34638307581975) (lf 1026906484061798428) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048106303450790821912) (lf 1026930672914841672) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3449251) (lf 1130534361105285182) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 1144034161448697946) (lf 828752501724708890) (lf 88521223397525)) (node (lf 106115691389105) (lf 1035922479141011500) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 126458065109076) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 7969714090555602108424) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 8781316788803793485836) (lf 4630585349)) (node (lf 95668720124038) (lf 116553870311448) (lf 7969849215037097885734) (lf 95668720124038)) (node (lf 119310502125765) (lf 17046683702) (lf 119310502125765) (lf 119310502125765)) (node (lf 110621361574202983892762670) (lf 1103466580496564236) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647199) (lf 837764092583575559) (lf 6124994653782087483412) (lf 647199)) (node (lf 4228259887) (lf 102265050841116) (lf 8191327255104513048646) (lf 4228259887)) (node (lf 981901281160872082) (lf 9371846814931498893376) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307046488) (lf 1130494776941264932) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 47832447000599) (lf 13422362631) (lf 8191048005539336503318) (lf 47832447000599)) (node (lf 11585104751532957909034) (lf 1035922479140749356) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 1035937872572366920) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 6051162634893771505672) (lf 3260687) (lf 3260687))) (node (node (lf 8117288054694580748428) (lf 1035953267949748324) (lf 828753601639006240) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 9371972904725949218860) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 15301640278) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408193) (lf 828753600028393480) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 3449251) (lf 8781343810401557757964) (lf 73735)) (node (lf 1333122666856742920) (lf 125351037157400) (lf 8781650069469870669862) (lf 1333122666856742920)) (node (lf 99739700883462732043010058) (lf 864793390150582330) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 1130491477332590612) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 1144008871808172043) (lf 7453178241490100633620) (lf 2214731785)) (node (lf 16040452263) (lf 9371846795140289593372) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 981890278997311552) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 1130512369261789222) (lf 893021) (lf 893021))) (node (node (lf 48929945329673) (lf 136348770959436) (lf 7453223278585886048278) (lf 48929945329673)) (node (lf 12953559213) (lf 864785692227010604) (lf 12953559213) (lf 12953559213)) (node (lf 6241869853) (lf 125351037157452) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 7010429355525432049672) (lf 3244315) (lf 3244315))) (node (node (lf 35736342732825) (lf 85767678558232) (lf 828753601907441700) (lf 35736342732825)) (node (lf 46734412161093) (lf 1144016568389681206) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 1026940568922259546) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162443) (lf 7305703361494888349704) (lf 3162443) (lf 3162443)))) (node (node (node (lf 109960357789828) (lf 3441023) (lf 8191093036038052151308) (lf 109960357789828)) (node (lf 6862972516324592599178) (lf 1144039658134208536) (lf 7969876242132420296752) (lf 6862972516324592599178)) (node (lf 12249124504285601103884) (lf 1035930175722324026) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2023635) (lf 1130500273559961622) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 139646432886795) (lf 7010501419716539875348) (lf 1812127763)) (node (lf 1466419) (lf 9371900838335818137628) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 981894675969966152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529086) (lf 1130512369932877872) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073868947) (lf 126450683002891) (lf 7969849206241004863510) (lf 120409073868947)) (node (lf 140200686117051) (lf 981879282807177260) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612367) (lf 125351439925324) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457321) (lf 675614717875765256) (lf 3457321) (lf 3457321))) (node (node (lf 3422904355) (lf 1144008871808172056) (lf 891813892295540772) (lf 3422904355)) (node (lf 1026930679425286276) (lf 1144024264971190326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032807) (lf 139654620758136) (lf 8121032807) (lf 8121032807)) (node (lf 3539285) (lf 8781505937789120135176) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 6051198665889813790732) (lf 1335431)) (node (lf 6778298373) (lf 981890277923356696) (lf 7305703377987562766374) (lf 6778298373)) (node (lf 40136939708425) (lf 7114244150) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 138001058430984) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017453136398098442) (lf 85771235721244) (lf 972878683977744396) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 85767678771228) (lf 122058139566174) (lf 130304007577741)) (node (lf 13826064528) (lf 136351925076026) (lf 13826064528) (lf 13826064528)) (node (lf 7986798679) (lf 1130525562596212762) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980732527781374738436) (lf 1144016569262653498) (lf 999900282278887444) (lf 83418980732527781374738436)) (node (lf 11437512784544503578646) (lf 9150620974244193681436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644776148) (lf 8412697192288196706376) (lf 16644776148) (lf 16644776148)) (node (lf 3178761) (lf 1130525565549002822) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 15301959780) (lf 828755800259641370) (lf 103914386186389)) (node (lf 106115557171361) (lf 119858310889516) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971973) (lf 8486529211176512684116) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473719) (lf 6272631650169745866760) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 6493929530858903093260) (lf 4630683653)) (node (lf 1035923583015338118) (lf 126450682920984) (lf 7969876236634862157862) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 126450951569462) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718415) (lf 1130493675819008012) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433745) (lf 954857688331354156) (lf 7010438369321756573716) (lf 1433745)) (node (lf 7449468971) (lf 7822284264148849655836) (lf 999910174930747466) (lf 7449468971)) (node (lf 51133264076869) (lf 105560230428736) (lf 51133264076869) (lf 51133264076869)) (node (lf 1121531563521802424) (lf 138001058660388) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517546408279781031942) (lf 109960223342664) (lf 6493974572352735019030) (lf 84023517546408279781031942)) (node (lf 105016045559963) (lf 7084387488397454164012) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439131) (lf 1144024264971468872) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195157) (lf 7010393326728413020168) (lf 3195157) (lf 3195157))) (node (node (lf 8117414157133615890572) (lf 1117019160754192486) (lf 792721502327144480) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 1144008871808679980) (lf 13624713411) (lf 13624713411)) (node (lf 57731273482311) (lf 17046683734) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178821) (lf 7453232278088559411208) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 3187075) (lf 828750301761896460) (lf 1122439)) (node (lf 58826892337187) (lf 14630469656) (lf 792726999885283370) (lf 58826892337187)) (node (lf 981897982089117834) (lf 7822320309438543102010) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007667) (lf 1130496974890811412) (lf 1007667) (lf 1007667))) (node (node (lf 10805715085) (lf 116557561364534) (lf 6272613642368306118676) (lf 10805715085)) (node (lf 35737416622125) (lf 1026906483658948636) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 12885770304) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056381) (lf 1130534359494672422) (lf 2056381) (lf 2056381))) (node (node (lf 10330573011789929414664) (lf 14228185172) (lf 828753600967917590) (lf 10330573011789929414664)) (node (lf 1564735) (lf 864785693569187884) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 139646433149004) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 5682272789415183171592) (lf 3440925) (lf 3440925))) (node (node (lf 10625612834976808796176) (lf 1035913683047514136) (lf 828755800930730020) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 12885426230) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1117012562409242714) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293515) (lf 8781442887394336833544) (lf 3293515) (lf 3293515)))) (node (node (node (lf 106507) (lf 136348770959367) (lf 7453232280287582666764) (lf 106507)) (node (lf 837765199679471754) (lf 774704901438930972) (lf 972874283515314224) (lf 837765199679471754)) (node (lf 7449731147) (lf 116560715481146) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 1130514567211335702) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 102260353220619) (lf 6494001592850987663380) (lf 10403094675)) (node (lf 417811) (lf 1035913683047989276) (lf 417811) (lf 417811)) (node (lf 1777753) (lf 109958276939848) (lf 1777753) (lf 1777753)) (node (lf 140204310257855) (lf 1130534360165761072) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8043618171440365453450) (lf 14630469639) (lf 891795196571336726) (lf 8043618171440365453450)) (node (lf 139650863194298) (lf 94565114150956) (lf 139650863194298) (lf 139650863194298)) (node (lf 17047478478) (lf 1144040757645852748) (lf 17047478478) (lf 17047478478)) (node (lf 3309867) (lf 6493947543058389352456) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 116553870131224) (lf 1071957877390688292) (lf 12013838499)) (node (lf 47833655337027) (lf 622646) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047258185) (lf 1117018059967381604) (lf 7047258185) (lf 7047258185)) (node (lf 3490135) (lf 882780300735184904) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286739) (lf 3391835) (lf 8781541966586139164680) (lf 286739)) (node (lf 12013887651) (lf 7113981976) (lf 7969885242734605287460) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 139646433067062) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 1130480481410842632) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1269899) (lf 109960223064088) (lf 7305676342096147333132) (lf 1269899)) (node (lf 59926403964941) (lf 94568469331996) (lf 972881985465417790) (lf 59926403964941)) (node (lf 1695943) (lf 1116994970223034426) (lf 1695943) (lf 1695943)) (node (lf 2040053) (lf 1130493676758532122) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 12483354682) (lf 747678908983590932) (lf 14161207443)) (node (lf 102266595197074) (lf 9371927859933582409756) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106505241) (lf 116561655005256) (lf 48934106505241) (lf 48934106505241)) (node (lf 1148555359906676926) (lf 138003608961118) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15944730714125) (lf 1035947770123173978) (lf 6125039693076896153626) (lf 15944730714125)) (node (lf 35738356162593) (lf 8412670155297269645356) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 14227783764) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 693629116385280008) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3539301) (lf 7010429357724455305228) (lf 1335443)) (node (lf 1026915284114751620) (lf 109956263641112) (lf 882806693175001126) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1035947767908483126) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1130514566271811592) (lf 15906676909) (lf 15906676909))) (node (node (lf 702640716170477700) (lf 10469212171) (lf 7969903243938975268876) (lf 702640716170477700)) (node (lf 8707655931444491223180) (lf 85769020948508) (lf 999903577860980798) (lf 8707655931444491223180)) (node (lf 6107586627) (lf 1035930175990972474) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 1130496975696117792) (lf 17114783975) (lf 17114783975))) (node (node (lf 116558702747794) (lf 105562445267008) (lf 8191327227616722354196) (lf 116558702747794)) (node (lf 2031801) (lf 864785690750533676) (lf 2031801) (lf 2031801)) (node (lf 52233044189211) (lf 126457259802696) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 138003608305758) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638229) (lf 1138794) (lf 6125057710773940551712) (lf 103914654638229)) (node (lf 869299194305052832) (lf 126455380754476) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134568224772871192612) (lf 9371981933915436531796) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440955) (lf 7305649318299359805448) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 828747003226963980) (lf 10000375941)) (node (lf 7046832167) (lf 14227767320) (lf 891803992664358950) (lf 7046832167)) (node (lf 972888033719779464) (lf 7379562422871689527354) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958125) (lf 1130507969470382092) (lf 1958125) (lf 1958125))) (node (node (lf 1695879) (lf 11543863340) (lf 6125012668180596998164) (lf 1695879)) (node (lf 11879702695) (lf 9150449837458353291292) (lf 11879702695) (lf 11879702695)) (node (lf 12544200349672429731860) (lf 8486457142587358347328) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007707) (lf 1130534359360454692) (lf 1007707) (lf 1007707))) (node (node (lf 13745439023113) (lf 9328836684) (lf 720658410730946582) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 102266124582956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1026937269984591948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 5534689829625983565832) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 139647037456490) (lf 882793494874718240) (lf 2080595991)) (node (lf 15235342531) (lf 954865381221548086) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 139646433312854) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 6494019600652427411464) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1677860873) (lf 3441021) (lf 720652913172807692) (lf 1677860873)) (node (lf 90068884478223274941366282) (lf 1144034160575987736) (lf 999892582744703018) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 8486403096093294919738) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 972858891627593748) (lf 2023669) (lf 2023669))) (node (node (lf 1187977) (lf 1138742) (lf 7305631310497920057364) (lf 1187977)) (node (lf 11879702701) (lf 954848888681562140) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834291348) (lf 9371972915721065496640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1126034063100707004) (lf 1130512369530224682) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 85231410240267290920763402) (lf 116557561544788) (lf 6494019608349008805910) (lf 85231410240267290920763402)) (node (lf 69823350956063) (lf 8043681230626878980140) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451415) (lf 1117012562409111628) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 6493929528659879837704) (lf 3244321) (lf 3244321))) (node (node (lf 105563922071696) (lf 94563100622872) (lf 7305703376888051138596) (lf 105563922071696)) (node (lf 125908377182403) (lf 109956263641142) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 136354743648356) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490125) (lf 101164197412872) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 972852293282758664) (lf 1106053)) (node (lf 3020202019) (lf 954865381221548056) (lf 8191327236412815376420) (lf 3020202019)) (node (lf 8486430125394151096454) (lf 1035944469373550646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609034) (lf 1130488177992351752) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 24740957921293) (lf 1105944) (lf 765688909446594572) (lf 24740957921293)) (node (lf 11068532859376786243596) (lf 9150359765465805717532) (lf 107764488405060) (lf 11068532859376786243596)) (node (lf 14966972619) (lf 8486484160886587736122) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 1130500273828397082) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 1026922978950807610) (lf 7010555462912068419604) (lf 1220629)) (node (lf 20669825044) (lf 136349911810076) (lf 20669825044) (lf 20669825044)) (node (lf 66526426865689) (lf 9150539933640156676168) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 1130514569895690302) (lf 3227907) (lf 3227907))) (node (node (lf 10478164982626875818004) (lf 1117012563684425818) (lf 7231844337501482516506) (lf 10478164982626875818004)) (node (lf 106115691421881) (lf 9371900847131911159852) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 981901274113589332) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 828750301493461000) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3457383) (lf 7969660049559096819724) (lf 1089541)) (node (lf 1368103) (lf 1026930672914726936) (lf 999900283486847014) (lf 1368103)) (node (lf 99135754527523827993837576) (lf 15435874358) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69826438324303) (lf 1130534357481406472) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253969) (lf 1035913685531148316) (lf 5682272796012252938260) (lf 253969)) (node (lf 1433647) (lf 837755297698627612) (lf 972885278631592004) (lf 1433647)) (node (lf 14295916691) (lf 9372062984415078187066) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264484952) (lf 1130514567882424352) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1237015) (lf 954873077803057159) (lf 6125012669280108625942) (lf 1237015)) (node (lf 34638576115739) (lf 94563771793452) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 8486529204579442917448) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 5534653800828964536328) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 16644137080) (lf 7969732118148251156512) (lf 103914386137229)) (node (lf 4765294659) (lf 8486529189186280128556) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 14630469718) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309887) (lf 8781388844198808289288) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 7453178237092054122508) (lf 13221666949)) (node (lf 7046733833) (lf 1144030862041055256) (lf 972868785957175334) (lf 7046733833)) (node (lf 58829979623499) (lf 105565599039546) (lf 58829979623499) (lf 58829979623499)) (node (lf 15973843120) (lf 1130534357749841932) (lf 15973843120) (lf 15973843120))) (node (node (lf 1140957193) (lf 94565113888779) (lf 7010456383720266088468) (lf 1140957193)) (node (lf 12819226795) (lf 8412616103305648078876) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 1026926274868330560) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 101166210834470) (lf 2056379) (lf 2056379))) (node (node (lf 48929945346057) (lf 1138764) (lf 828752501456273430) (lf 48929945346057)) (node (lf 12953559227) (lf 9371783753541599313964) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 1144030862041055308) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 6124985639985762959368) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 85765531074584) (lf 8191327234213792120864) (lf 6375596055)) (node (lf 1613893) (lf 1035930175722176566) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 14630600794) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424585) (lf 828759097586614280) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79174032212100) (lf 3359103) (lf 7305649320498383061004) (lf 79174032212100)) (node (lf 102816082665643) (lf 16643981336) (lf 7969849220534656024624) (lf 102816082665643)) (node (lf 12249124504285601153092) (lf 981886979388571706) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007219) (lf 1130493676490096662) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 9060565046) (lf 6125057704176870785044) (lf 1204243)) (node (lf 11879686289) (lf 8486457122796149047324) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 9372062987713613070400) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975096895) (lf 1130534359763107882) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 102814874558611) (lf 704523) (lf 999900282413105174) (lf 102814874558611)) (node (lf 96114251527134608856825886) (lf 9150485875051465343020) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913148743045081579550) (lf 16643981388) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260711) (lf 7453160220494521352200) (lf 3260711) (lf 3260711))) (node (node (lf 2885984291) (lf 1026915279751708696) (lf 8781442902787499622436) (lf 2885984291)) (node (lf 125908377182341) (lf 1026930672914726966) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 139653412798566) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 7969849198544423469064) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 5534689831825006821388) (lf 1597573)) (node (lf 827429) (lf 1144016568389681176) (lf 828755801064947750) (lf 827429)) (node (lf 1646665) (lf 704566) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 1130494775062216712) (lf 7315742821) (lf 7315742821))) (node (node (lf 80999653353768227677749252) (lf 126453166161944) (lf 7453277316283856453644) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 900805692213346332) (lf 1071965575314260038) (lf 130303739125901)) (node (lf 16040845519) (lf 125356808634426) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 1130512368456482842) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704458261) (lf 1116994971498381370) (lf 882806691967041556) (lf 5704458261)) (node (lf 65425170161703) (lf 9150611967044938924060) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762026697) (lf 1035937872303800392) (lf 136903762026697) (lf 136903762026697)) (node (lf 3514795) (lf 1103500669115629636) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 15301640199) (lf 828753601236353050) (lf 88521223397517)) (node (lf 106115691389089) (lf 94565114232876) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 14227947604) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 8191075019440519381000) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 5682272791614206427148) (lf 1409392645)) (node (lf 1035923583015338118) (lf 5771984920) (lf 8191210143922015158310) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 1035953265466703926) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 1130488178260787212) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723245044590002182) (lf 864785690750451723) (lf 6272568606372032331796) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 837755299711893532) (lf 972886378143219782) (lf 7449485359)) (node (lf 1744981) (lf 954868679756578880) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 1130496975964553252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832447049751) (lf 13422878792) (lf 693636812966674454) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 94565113970732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350219) (lf 9150620998433449492552) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 6124949611188743929864) (lf 3293455) (lf 3293455))) (node (node (lf 8117414157133615939732) (lf 125351439925259) (lf 7969741125347505913888) (lf 8117414157133615939732)) (node (lf 5570650179) (lf 1035922479409578028) (lf 5570650179) (lf 5570650179)) (node (lf 9003074083391570215076) (lf 15435874390) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 7010510420318724866056) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3473785) (lf 6051252709085342334988) (lf 188423)) (node (lf 1333122667527831560) (lf 126450683002904) (lf 828759099868315690) (lf 1333122667527831560)) (node (lf 99740291179273090748661770) (lf 9150449853951027707962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 738671711003901972) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 102263909990454) (lf 7969687075554907602964) (lf 3288473609)) (node (lf 16040583343) (lf 954848888547278876) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 9371927879724791709760) (lf 121510599237829) (lf 121510599237829)) (node (lf 208915397443676) (lf 1130514568285077542) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 48930482233353) (lf 116557561380948) (lf 7969732112650693017622) (lf 48930482233353)) (node (lf 12953559197) (lf 105564659515436) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 126450683002956) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 7969660047360073564168) (lf 3277083) (lf 3277083))) (node (node (lf 35736342700049) (lf 981870486713761816) (lf 7305658340891777351716) (lf 35736342700049)) (node (lf 55530505183301) (lf 105558217064502) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 9150612001129799385178) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 7969786148149640167432) (lf 3195211) (lf 3195211)))) (node (node (node (lf 109960827576454) (lf 3539327) (lf 738667311682322444) (lf 109960827576454)) (node (lf 783720904639398026) (lf 1144040757645852696) (lf 7969885249331675054128) (lf 783720904639398026)) (node (lf 1695823) (lf 102261695545402) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 138001058545686) (lf 2023603) (lf 2023603))) (node (node (lf 3422773267) (lf 864793387331960843) (lf 7969732111551181389844) (lf 3422773267)) (node (lf 450611) (lf 981870486714236956) (lf 450611) (lf 450611)) (node (lf 103367511432038939215151126) (lf 13422395464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902398014) (lf 1130514568956166192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 837755303000948874) (lf 126453166162006) (lf 8191210135125922136086) (lf 837755303000948874)) (node (lf 140200686117039) (lf 11543347244) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967062734) (lf 1117018059967332428) (lf 14967062734) (lf 14967062734)) (node (lf 3162411) (lf 8781325793804024987656) (lf 3162411) (lf 3162411))) (node (node (lf 6644129827) (lf 102258474139672) (lf 909828290805055524) (lf 6644129827)) (node (lf 1026937276495052932) (lf 116553870311478) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274569) (lf 1035953265735155812) (lf 7047274569) (lf 7047274569)) (node (lf 3359063) (lf 7305793433487435923464) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 6124985642184786214924) (lf 1597575)) (node (lf 125905692565667) (lf 12885426200) (lf 7969786164642314584102) (lf 125905692565667)) (node (lf 57730333745223) (lf 136347495612470) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 855758704245981192) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136196747268) (lf 954848892238331932) (lf 999900281742016524) (lf 81000834017453136196747268)) (node (lf 103915460010125) (lf 981870486713974812) (lf 130854232637544) (lf 103915460010125)) (node (lf 1728595) (lf 139650460008506) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 137999044902938) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 900825487650652224) (lf 101165002719252) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 1116978477548781596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644776136) (lf 8486484168583169130568) (lf 16644776136) (lf 16644776136)) (node (lf 3211529) (lf 1130534361642156102) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 15436144742) (lf 7453250302382673575962) (lf 121506572230805)) (node (lf 106115557105825) (lf 8486484153190006341676) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731139018789) (lf 1026937270387376212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506487) (lf 6493992579054663139336) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 7453160222693544607756) (lf 9463472261)) (node (lf 3288653861) (lf 136347495530520) (lf 882796793409601574) (lf 3288653861)) (node (lf 14564270277) (lf 1144040757645852726) (lf 14564270277) (lf 14564270277)) (node (lf 17114718383) (lf 1130494775330652172) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695889) (lf 981879286095626284) (lf 7969669061156398088212) (lf 1695889)) (node (lf 4228243495) (lf 8043645193033766928412) (lf 999917871512141912) (lf 4228243495)) (node (lf 51133264076821) (lf 1116998268757835840) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905573990584) (lf 1130507971080994852) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10134634630) (lf 1117002667811340360) (lf 828750302432985110) (lf 10134634630)) (node (lf 105015911276715) (lf 7379535393577343860780) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 9372062992111659581512) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 7453115184498247565320) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 1144040758250029158) (lf 855785095008075808) (lf 2214846491)) (node (lf 14161584323) (lf 9372062976718496792620) (lf 14161584323) (lf 14161584323)) (node (lf 65428391796839) (lf 1035953265466703958) (lf 65428391796839) (lf 65428391796839)) (node (lf 3195205) (lf 7969741112153366380552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3219847) (lf 7010483400919983849484) (lf 1237127)) (node (lf 58827831877675) (lf 1026940568519524376) (lf 855785095679164458) (lf 58827831877675)) (node (lf 113263322349706) (lf 900822185827434554) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 1130500273425743892) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 9328836662) (lf 6493974571253223391252) (lf 11879456909)) (node (lf 4362477613) (lf 1035913683047907356) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406084) (lf 136352327729216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007277) (lf 1130500274902138922) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421438472) (lf 14227767307) (lf 7305658333195195957270) (lf 10330573015638421438472)) (node (lf 35738356244535) (lf 9150449846254446313516) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 14630469708) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 5903633718300100444168) (lf 3490077) (lf 3490077))) (node (node (lf 106113677893777) (lf 1144000075715018776) (lf 7305676355290286866468) (lf 106113677893777)) (node (lf 97926090784102505085681668) (lf 1026926274868150326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 1144034160576118874) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342667) (lf 855785093397463048) (lf 3342667) (lf 3342667)))) (node (node (node (lf 221195) (lf 85771235328024) (lf 7969741114352389636108) (lf 221195)) (node (lf 1417261) (lf 7379472334386467536924) (lf 1071953475720249392) (lf 1417261)) (node (lf 6375989319) (lf 9150539925943575281722) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1130525562327777302) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 102263910219834) (lf 828753600833699860) (lf 12013707411)) (node (lf 3959873587) (lf 85769021210652) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 1117002666804346952) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773386943) (lf 138001461477438) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 981886983751221386) (lf 14630838362) (lf 8191327228716233981974) (lf 981886983751221386)) (node (lf 1144019871287689390) (lf 1116987273641558060) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 139652943790286) (lf 136347495776332) (lf 139652943790286) (lf 139652943790286)) (node (lf 3375405) (lf 828747002958528520) (lf 3375405) (lf 3375405))) (node (node (lf 15235063971) (lf 5771804696) (lf 7305766427282834440228) (lf 15235063971)) (node (lf 56630687899719) (lf 125351037075510) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032777) (lf 1144039658134257764) (lf 8121032777) (lf 8121032777)) (node (lf 3178841) (lf 7453376393276635529224) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p38072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf639e885f0e3d5216746860b1d3551ce0219472a5ff4bfc70754838916032aa40c2b105663b22a3fc4970af5515e23f847b28ad51f62b38e7ea8f7092c75a542b81b650aaa3cd3b5276d51de07e939c9cab3954a3b8e33030638daa3bc18b030a394a72ace551d0a061c71c54759cb20514737547380ba039c037547180be04fa9dac2d727694c4e1cb9312a8df0be4a28546185b650fa3bbc85d0eed50f6a30943d1c8151b63668ee926763b9aa35c1f30b9608caa34ce731cba3864a33c1470271519606b80d31c0d518e11f82451c25518614482831d6d517e3b3945d909a1c82a2dc05f028551663668e2726763892a2bced726763b52a2ac057016e500409e54538d9a1b2c279857f1db151461849375066d513e43887a2a89b03ac0f4544b81ae034ca0e8e06a8931b34a23c08b08c1511606c80d71c21510e1849441a70e1ac2054c085015150fe36c864ea87b0a0471e543b9dae172c78d543990be1ca2973c6cd1d123a6c2e5933b1d2d1c6e33286d725ce210a37bc71b0ded50de070943580920292a19c85f0ef150c62499418a85f06fc0c2942d816e0264397885d0e4d50ae042803f014950a636e86db007e01040dd541d890a5072a13c47d09023c6aa12c733016d508e42687c6a843016402d8ed4a83f07ac13e541d810a1b34230541b876a13cc20354198d9a1b2c2bf5417804e09f2a0ad3e91d51504e366847d0902504677b933b1de94f1604393c4a81f4cec78e540d808201baa05c08b28131214065540785a64ed29ffd3ff016d50164268744a807018403754018e8a213439953ff8e6a4c9409c53fd81ae1e2605b873705ca1c4e3898788a7f701fc0408e8ca77f02140d293be8e8321743a053f9807e02a29e1c0b727861c729fbc2d327eb018411a53f390761d5a9f8c2171b694fbe36786cb072a0df29f6c2c907054fae04280a6a7d3065c9ec53e790be1d4a9f2c6dd0db21b3c15482ad01120b3c9f053e3855a4f860fd827ca7bf123c2bf47c390ba1f0a9eec85f0e614f6e36786cb05920e641bf53d98d9e1b349ebc08702f54f069e08185010a393a9eac6dd0d9e1b2c1be838305920eaa385c0b70e5e1c2c3b181daa7a7036c03740fb81f604fa3b7c74710761dba9e8c765279f217c39e422d811208b23b8c7130ee14f3601f806e9067219441953cb8ee202dc3898736a78b1b3c36693c4845b0b3c13c4225844a005411653c9810e4f129e3c57f1e514f16081817ea787217439753c18302060c0c28e691c9e4efe02380a4a77b1b3423f847b27773c7c99d8f24a7731b3c36580c507054ede36c93b50592193a9dac6cf27671b2c1c153b18d9e1b2c9d7c0bd07054eb603082d3275707e411a407580ba01d29d4c6d90cf219a402180450b6d4e9e96b86aea74b018c1dd8410a747005c9d0c02b04454bd602292f48e3721bc38d886190c21b5a9cfc0e300dd4e76367939b8d9a4e66043817ea72f3ca478f9395892615fa96cc68f25b14e4e16b837e8f4318dc38147198e321e829bad3750f45081610182050d094e4634385170d714e3e26387178fe61acc38b8858a71b1a2c373538b8d1e4de29b4d3690f454e26185938790a21e36432878ca70b2144359471590a61c543db8388a70703ac0f353818d3a0ffc27a537f819215f29bed31d00594dee34d86f68f671c6c3d9838a8f2f21c43cb53798d861bda3c7c78f07161c543db537790de4dd6438878aa6e70c2c98fc6d7263e1e3a9b8c13506394dbe118831a908f211c33247ef90aa1fba9b6c6cb0d461c0a9b5c1090d091d3e38b874e8f53203440d87a8900b21c4402536990e2213a9b3c6870d714d9638a879b06394d8e27a87eb0fef21c43fb53618d9e0d1c1a4830304ed4d7e9ac86848ebb1d749aec8550f1d4d6e17882e901954d6601380290b314d5e10482d104ed4d5609a84f6a6a70d5c3735351859e09d29a7c6890b621b8426f534d8d360d9418d534b89fe4d2625084c4a68f004c01483f2a68b07f40fd9334a6870d1c99a808903f60b3c13b534186ea0d1a99fc05d267b0394037533b811612341e18464a67335342fd8d46a66f048c013822886971b3c1a8834aa66b1b3c1a55333817e15da998c4930aed4cbe365932d86aa1b9a995c0bf03c54ca6031840c80e301740718070a64f1f24992c83b0e8d4c8e06180c700594c8636b8821263f2154433531d83fa07fc342531b80c6123420653198d4615e298bc0630d721a9420a531580ba03ac2228070a627038c0f05311892e032a987c10109694c362448576a247449c86084ef22454c2e07181e2a613038c983c05d00dd4c16071805d088601c235fc6870d7d4c0e36586cf19594c0602e80e500e54bfe713852d1c554bf604583bd08b94bee243840f80c610cc1dd840ea5f312242bd52f780ba121c21d840ea5eb0174073844100e11176242845ca5e7121c21d840ca5e31b5c1c4886310ca1ed2977c3590dcd4bb62a986c7089e1864975c53125d31b5c40292e790e22182972c2d104f14b8e35885a325c3214440fc865103d4b7e14592dd8dae1e144208868a5b71b1c2a9844f0a694b6635886f525af213c96ac87110dd4b4e34985090d654b460858178a59f19fc33a85e70bc24b3616a8234a5971a5435952c9895a12bc01652c78d664b1632b8308a5871b2417f835f066908f610082cd0479) (ReplayFast.packedGroup 6 0x53de21c849ca9931bc4a6453c19d663c549e0833104fe05b40038264a9eb1bc42b847398e7202da0fac55506621b0436586cf0c1614bc2298cad04d209ac22b86ed03e953ce73f852d1cf953c6794852d277553ae78394eaa7771b349dd54ef8d9a3c34788933b0a5a3c3aa76d46d0a5a3baaa75cee3057a3c52a74c1470275539e02a80b70e6621343e3841d075e100c2dd823a99131b3436586cf192a322429684f31cf953960bd94851d415316305845a960f1b3436586f10a5a2c1a783c2bb298907de9f78f0683eb07dc0fa86210e35532e36594ca88a70aec1988009001605b4229826a86330c64189871aa9c74cec7905427a84e3c7c23c8f24a9c31cbc05b4b3d870e0cc459e54dfa99a0ad477154dda6763c32a07d40f05820b0c769540f9dba0afc78a4317a81e3c82188c31706221c6aa6dc60b192153663058ee2908b21944228664a9871b3436586cf29860d7c1b28c9497b71b3436586cf17b6335c1b48c4c9897159c62554d7848a3bee1248efaa9ab013409154d385da0e9aa68c6cd0af13b1e77794971d8d533e040808328da13cc4b754cd85760ac477954cb8bba1912a64c60b1e41521e01880331c7e521c72d54c780aa00d4214806ca8af1b34a2b54c585863bba9dec4832779530e36686cb0d9e30ac1b08bc8a983092478954bf9de60c5473a54bd8d964fb636793eca86b03d40e3808106620c540b39435297750143aa53dd801a02dc9ee870ca9731cdc132877d902e1df29f0c08927c1525e0fd94968f8321343e054b783f60aa2a5ac2c51d911f363d887cca9670214367829304f152c6a5094afa70e524aa56c049052a52ae0fd8222a9531cc405b54a79dbe0cc477954a381121e8aa4cca070719525e3678089052209eaa3ac6ab064d514602a80cf012e01b4a2e872aa86b03d409c53d58662099273cc0611cf14ea604082649d4b032c11b86390cf219c4752533da73a03f40de530385be0e32752c4870bc13a8e1b083889d231b7436c86cf055a0aac742c2c504f91e8e36787a28f4b21943d24e8190761dea737c05d00824e7a736c2f92711398602e80412679394e07481e897c7018c24383bb0819285604280df053650d2503c8530f6d23be1268e9e8f470804166827c82f71b7436d86cb0f462854748817b03a623bc72981b717c60da45908115140d2f8e36e87a317c6525c1ae817b03a60e9c4778e910db606dc5538e5501be394c50a8a07275205447074a7b8d9a1b2c2bc48ef8f462854748817b18624f1453d86dd17c6525c1ae81d3074e23bc9ce80271ca239c4a528e6f04863a02728c2c7046938ce3588ced8dae2144432886294f74f1418a86cb06d233b472d814514f533b61b486dd17c6525c1ae81d3074e23bc3658e791c6633b4109947514f538ce5f182ed292d1dd6420877482f71e8c50a88ef17c6525c1ae86dd0d9630c41b4817b074e3a149e28e6d062a3a9473c8ea304260bb45de417b9d221e8c50a88ef17c6525c36e86d902f6394c9e2939d27d239440138e33062a398472d83a1046a0b3472f93d51cb905ee3658a150f460da44e488ef17c6525c36686cf26064f149ce93e902f6009c00981df00de281ca2883a11c3a051ca4c5451a8a2383473a82511d01514636e86d9028e0c547038e1b1c2e08d41668e1927ab0aa41418ceca6071e8c50a8a0711de050c98181351cd54ea647786db0cd219ec503806f008601149d484e51872304410b81171cb14eae009803f037a05f2748d4771d214c0e3658c1d06d2371a778c83b0e69271e4e38e6d02ae38324e3c14f029a3842477c6cb138e0da44774e91942a1e8c5f1949706ba1b7407d8e6b140e3a44707805d008201bc07280e3074d3a460a58e911d0a0e84642ce8f04a23a7a503c6cb140e0da453d40fb80be03ea50aca15190a39ac36789130285321650a93c50d9a1b3c64893030d9632142bc947c9d7b128c2878551271d39e616393aa942b1b3c5e88a15026a32123d1c6cf0f463af473c8e931dfe51dc7318a150642051477883a11d593bc636786dd0db23bcc1d394a727d23afc156821316953af636786cb07060b4c164945127aa3b44778823f1d79514636586cf29460df23d1d4510cd219e436086d905f20cdc3d188710f160c2410682170b6630e2a50c68f0d61514636082ff29420834a2853d5a7aa3a449ed939d27d2009c00993e50445529604386cd0d9e05fc0bd86dd0db6009c00980fd294a088aa53c0870dba1b3436c86cf05b60e9c0bf817b27d2009c00d801303be088c03782a91c4209f412282cd1da5529614d81bc900f219440354a1a9420bfc36083370f461eac43887bb0f1621dc18482170d824dec33486790db216cc3668dd50ace3702a51c6cb0d9e0e541c182d7287d528617f86c1066e1e8c438878b0cd219e436586d90612083410b85b31bfd527e34a86b10636091c1c4549d8c52193a3d9c7b30f45214e42a8852a9371cdc05b4e799d264f1473c54999cee4f1474847ed90ca1fb2a4ac2f906152f8e1c286cf17c6525498154978d9e2f8c62a4ced8d961b3c5a58bbd06d22cda5f1c6cb17c60d7c1b48cec97c71b2c621836117c552561b28bd0a9270be418454919e1e11f478a548f810e1b3c13d948d804e4e72a45c583291317b49715487810e1b3436780fd033605f29dfc0dd277d21be438886f2715)) (q (ReplayFast.packedGroup 6 0x1bc43778f190012001c07c80f725fa0994644861b0c1a4f0422a49138e6a20ec40a809b29ea244a78ed3bb1e1d3aaea51809b0d9a1b2c2bf89898d9a1b3c78e8eeb1e524cec19894db1e411bae398885f0fae0624a5186cd0d9615fc304c09b00fe3ca477585271e4211661da94c4877307240e58f10876f1b2c16486cf06fe0e549ed8eaa83131b2c9f6809b0d9a062407683b708ee192ca48898929b90ede0c486cd0d960edc97c8f10876f06240768ed3013601fc02a86cd0d821b2c36781cb0c12192ca078319016e1cc442f87530ef21f5c4c48f0d00c64cec78793bb01960b1477181f30c1653146488ddf04ce116400483b707720ccc375862102d24f062ad871aa7771b3404494d91319262618c8ed30d9a19e433886cf07f6172c2f589871312376464780cb058a3b8c173825f173d18260c48ed300fe0154242848709163c3c786940f06320ed42e580b70e6621343e3840308463c4a0c4c09b0d9a1b2c0c484770afe18224c8c6cd08ee511ca13460988ee1b3432593bd1e52120423e94e32a45062653d809b0d9a1b2c36786090c96062476c8edd0de203b464a8991132a032c19894b48313072403f80550c12192ca0780b70e6a20ec40a809b0d9a1b2c367818907f64cec9dd93c106623244a648c94a783018c9e085c6a83f03b4a9253c18392026ca7a53bf830a2c1a9ddc1c900fe015405b873110be1f5c3bc875301361b343678913277603b419881f308a61154481816b04ca02540c0827f0156393a0c4d40f01361b3433c86710d961b3c2f595230312172c4c38c8f1bb60cc43b6c6f10b8f547477541898e62217c3bc87530392026c03f86cd0d821b2c3678f29122603b419881f3192232540b5816d04ca323c37793c101e603e407b827f0c36171c38d8e6903124efc72746098916503c30484871d85182604d86cd0cf219c436583fb0bd61db476c8edd0de218246ed476d839201fc02a80b70e6621343b680c90186026c36686cb0d9e54bc2e58c8f1bb60cc41b486f11dd6507c119552f839201fc02a80b70e62217c3eb87790ea6026c36686c10d961b3c7948913090a3224198952d88a63244a95cc9502d605b422a86050c1a1bbc2ad80f901ee1c6aa94c7c52a4f217c3eb552581120b1406555238d9a1b2c3678f1d1e3e1bc464a899106623b9ca8ec2c50d9e022413c950f85de032a76ac0e903c53b0e04d86cd0d961b3c78e8ed51e3e1bc464a83311dce525c1208ec2aa133b240b18e3eaa0f3b742e28f2aaa0b391c0b18ee2a99700a42314f15816e500409d409b81361b343658f150afd52ce36586cf037e0e0c75654498d9a4ee604584649e474ee40654f158912026a763c061058e032a48eceef02c6393a48cc2d52995118604586cd091e1182489ceef01121e8c76e82411d8d1eb61fd84792a023ba2226c2b5057e3b2a188c2d12a0907de36686cb28fd026e293950f06223ca433c86710d9e3c8404d80cd01aa035c0678eb11df2392c9ed80851e22058c775860b0662244c0fb82c70196121c78e85e11e4e170465341f79e523b640fb85c31e4d07de33c86710d9e178c65341f59db23ca433c86710d9e3c742f585cb194d058e16294b281370c44790809b1e22058ca038ed882c70c440fb81628137543c1888f2908fa01fc02a81c9058602dc398885f0ea61de43eb809b29463bac305833103ea09ac00381668137543c1888f2908fa01fc0e48055058602dc398885f0ef23b6404d8eeb0c160cc40f9826a81370c4476c950f1e5211f403f81c900aa0b0c05b809b02c7091477c409b81121cc442f870d0e5e2174393831100fe015436782c5296609e413e8e4b04fe07ac018809b012e11340b1800c8c13170476d452b8116121423043118622149e242944886e31b34045848501da541c2324319a76e3c5204dc03101350c46296891906223c3c16982c92a250c46296891d1dd2246415780c52a1e3c94293852b277a072c03f80550d821b2c36783310de232b4301860906220b1c77b80d7016e1cd441d87ad06e20c64a844311aa1e14b479286f1123a3ba41988919055e4ef40e5807f00aa0c4479180b6aa13050ca794f238d961b3c0338a16862314b476b86cb0de21b3c1988cad0c12180c293852b03961b0439a883b0f5a0c441b8491daa1e4ef403f81cb12320abc02a852d058a3bdc06b80c10f463b5c79282cf1e1e1bc439b85c31e451cde05b8737102e20f43194919aa1e14b479286cb0d9e5474a9295231dd21b2c36783310de2247448c80cb01da5422a92d50f0a5a547477486cb0d9e3224a91c3831e1d32262438f1b018e0cc40a18c88aa433c9433c86710d961b3ca90551d8a5a5472a90c5eb287632a2a8fc6cb0d9e327aa8ec6cf01121e8c13e8ed703f60904762551b89225122a8cc2451db1543ea87864b1df20944793551784a23c4aa8ac0d7019e390aa89cef72a23091476b550f8a5a122ca24950d8c963bdc1288f22aa17094477655058d9e022413e801d2a09542677b8ee906ba1b7436c86cf01d6038475783a71c920aa459ec2831679541636e86d90d9e022413c827d019607eca825507803e032aa82c0e10559540e367808905a209f401586cd09221192a80c48b0cf219c436580890f460b44a7fc5e70c8953f6a65864b1de953ee79484f31d0532267928f210de23222a7cc44b18dd) (q (ReplayFast.packedGroup 6 0x19c04d86cd0d9e021c0bf80fd01de4f1402a8eef1e52265404093bd0e8e20ec39a891d016d1e8e0338e970c1a018ca8e46eb86e21b34365857f0ce2192c33c83fb0bd6503c1b8806700aa1b34365809b0dd61124045846500520eb41de939d1d2a3a8474e92e7083a1204378840313821f1c4268733016e033ca0e8e368dd719c4325867907f617aca07837100ce05ec36594270dd64f1431782c50f4602044df860b28763c8473e86f11b8526fe36686cf010e05fc07793c500ce026c74194fb1dba0c54a2a891d81aa033c48e46eb8ce219e41fd85eb00ce1b2c7508e891d3a183407686f10b96022416289bf019518be36e86db0d9a1b3c317460d80ce53921b8c06702f6032450894a306e2183437543718192031c32594a306e21b3436780c302fe009c11b86790ce20fec2f0437180ce05ec75083712909284603384890192030c0bd86cd0d9e28443758e7f02fe009c13e860d8c1a182c1b884871e3539fe2438e96942303241b88a109b8713cc6e14a1180ce026c325940f0192030c0bd86cd0d9e28449e2817f004e03bc07e827d0312035406787a3123a182c75793e91c911e8e338867907f617ac77587ad0f452846033817b1d423a24a42949704823a1a0c4c47700ce05ec02a8189010202dc399884d0e8a26543058ed71cfa261c732499580aa3a0c73489871db9062623b80c90186015403281891d9239cc0418315016e5004a344991839a3a0c73e898d8c1639ca4c3c31528cd247675993e91c9d1eb677785cb1d911e8e3658eef1d9239cc3788315187d1db627994e88c5f021c9ec817f003603f406580df01d206f22e3c7c30e390ede03386cd0d9e3a4c77180f7810e03da0c4c0670d9a1b3c74d8ee901ef505c0bf409b839a074473f93c51d39019e07b80cd00ce026ca8a8085276e0b5c2458f228137019c07b80d5076d019e07b80d7013618bc2e3806714f6263477c4067813603dc2e3862f03120c643b682c706e23c3c30586cd00ce298a3b6c18929823b4a377ced306321b3433c86710bd63c342e58dd8831306242e3c0f701ae171ca8a8edf010a1e8c76580f701ae3bea2e3c09b01ee033c31786cd0d96247453d95050b8e528c77586f100ce299a2e3c0f7019e542453d862f123a026c06686cd0d961bbc3b6952300c6171c378899501960b141248eec8edb1b3433c86710d960fec2e585eb130e1db46ed46ef813618bc36686790ce21b2c24385eb1d86172c6ed86ef0de2108c79346ef8d9a126468f462f8916192c07b80d70dde062477941f7a7ce1f120c4c33101ee026c36686cf00ce284207bc0f7276e4ed407bc18901361b3436586cf03ee03dc9de89910662324464a862f0f593bd61c38c4c9323062407b86cd29224cec4c840f783ee062423b80f71232546c77a8f0d08f23c3a77ad51b01361b3436783312a1a53e464840f78d9a1b2c97c8ef52a3203da77ac18901ee0914a2b446185062d1207bc0f70312118477a93c108f64eea5edd4c317b511860c480f708f211fc77b84611df107de0c481f7277a3ad4240847d1e320c5e36683169d6b1b3436587ada5f23ca2188d4131df907de0c480f706221eb4a36847b03ee3baa3d6c47f0f5a1184775431188ee0c42377c3111dbd06260c486ef276d393606483828ddf4ed40c4d4070dde01fc02a818901ee3ad4a5194df016e1cc442f87790ea65044a8b82d500c2026c03f86cd0d9e0cc4481816d000e0994141848b019603841288e4ca823528ca854eb59d6a501e07b943e9d6b1bbc0c480f7280e533475a54078916062407b83111e393ad604d807f00aa1b3436780b70e62217c3a98779048a3b4c198890302da05ac003818104ca09fc14182811c7e50dc75a418981ee0624a038efb1d95062607b943f01ee3bcc0e4941129460622a08c0f709163bcc0e4809b00fe015436686c10d961b3c22680b70e62217c3a987790fae50449e0831128323b7ca53952d1df1504607b8ef303920feca80818983123b7a9f6c331062a2f229e0c6cd28214eeea188ef89057211441549018de2172c6ed418980fe015407b94cd016e1cc442f875304b2026c36686cf294e24040b680ef01ea062278ec2451d913aae77c84f31ce9263677989131df906260a08e7481ef026c36686cb05b6062403094a3058e03dc23b8eab29fa3c7418c80ed01962654317898c9e3b4ef404d89891e3350c44c84eab858e0fec1b8864b284d03de0c482c701ee0724a5993db0ddf29ec1dc40f783120b1c36586cf070603dc0c482c72946018416d809b191253f478e8eab0dde3c6278ec31901da0dc478e80ca8ddf1b3436786ee9e331b343658eef1dc61bc4076899501953226244848b0c1a1bac6448913131132262438f0c92271b3436586cf06621bc464a46eb8916121c78f460d890e3b9a07bc189058e1b2c367838303120b1ca51809b00fe015407b864b29d602dc398885f0fae1834375807f00aa0624a5182c701ee192ca7580b700c2026c36686cf12261bbe19889030c1303b406540f78312528c03f805501ee122ca7580b70e62217c3eb848b0312528c244860881ef062416394a3013601fc02a848b29d602dc398885f0fae03dc306cee306320dc422c8f0e81ef01fc02a80b70e62217c3eb87790ea615940c482c700c2026c36686c10d961b3c489833119223254a73816d02d6) (ReplayFast.packedGroup 6 0x1b7436d8e2f25fe38ac70889131c32058c0dc86eba77e381a22ec6cd0d9e2f443758bc883eb07d4033845d1c4107d636781f501120b1413e801d0dda1db60768487019511760fa80890d9e0b1422e827c8ea7129497646ed8d9e07d404482c504fa007432586ed01ca114a376c6ed0e8f03b4377c48901951176072845c8ddb19c433c85eb00ce1b343658e171c5e389497f89011c55117600e8453802a01ba0fac6cd0d96516c32594e50dda07d422e8f0f0632182c229857f0c1b0feca77860c881b10340f0445d8d9a1b2c367833108ba3b5c73e8f25062a2f5437893951e41117619883fb0d9a1b3c22e84530dde32444c6860b062a3b72377c3fb08ba1b34365857f0ddd114e24984528ddf14b4a7983151db1117619886cd0d961b3c5e48bd10a5a182c9cb41f58dda192ca72867100ce19e436785eb03ea38847878ed31e1a0c6402e80e50b96182c22e86ee83eb19c432586790bd61bb4a72945b0d9e0cc40fa8ed71cfa3c94a1d8315179d07d6376864b29ca29ec0fa46ed8c965394a2d86cd0d963b8c7748ec91ce63bbc18a86ed07f64e5436686cb1dd653b43a2c6f118551bb677786cd0cf219c436086cb0d9e3b9c2f587ad179e309c61f8c3d065f0cbc29785290dda181c300871a8dd7113c5e2462f80ce1b343678e171c1a388497f93ec8c1b1b346e74465830a393a22ecca702ca2c6c206d42900dd07d619886cb0d9e10343058cad0de207d2206c6710cf217ac78f8f290a5a1032229c48708a63c3c7908f2506621bc4a90445388a63c4479483310c1607d2229c6710cf217ac2968c89081a1bbc3058318881b1b3436783311226541c64743b78fae1de43a9852d00ce1b3436086cb0d9e385c71081f30662114ca95826a862f113c4a74079808a01e20a0c03f27a5019e033814105ae4eda0a0c6cf2766019e03386cd0d9e0504749808702fe00a41db806702823a4c36686cf010e05fc00d802702f626fc76994a31dc6182c9668318831311dc23c89191e19050618b80670d9a1b2c0c4845d00c2528c1b8951b08ca1b3499d808b00ce1b3c0a0840d1d2d0506366808b0d9e0504206806700aa1b343658e8f1cd64fec75080d7090202dc399884d0f8e1214a2483ad077a3a5420e840109e615fc74e4141890a5124014814088cb4f7c04d445d862e0624366808b0d9e1194206d4cb02fd0626033817b08ba0624a51860d278a264422e81892946183436686cf010e05fc07e8029004e0c5c37593c51e0e18bc02a86cb0e8a3c6c73e8e651dd200cc0a38081081a02dc23b93bd0afe3c82206c06100aa1cbc42e871d08191d1622e81892946183436686cf010e05fc07e8029004e0c5c37593c500ce05ec3d18f070c5e015436580830e8a02dc23b847b08fa4f1a3a2c06702f6528c4c6806100aa1cbc42e871d0e8a182c7738e5d0066051c206c06d082e08d4064840c8e8b094479541898c5e0c5c03386cd0d9611949e28189039a026c9ca8e7a83130c5c31781892a224f020c4c45d281e0c5c2328087278a1bac36686cf02fe009c07780fd03121d1c3a2847b08fa3ad23a2d48f04fe020c36686cf010e05fc07e80ef27b2060437593c500aa02dc397873310ba213439387450eda0914a4380971c7e0a54a3d476d80aa39d472f89871d951d1e3a39419123918be22e831700ce05ec31794a30c1a4f1437589911e0e29ec3b64975870e07623b6c60d0d9a1b3c043817f01fa03bc9e283fb284e019c0bd805512ea020c05b8733109a1d144c6876d0c1653eca748e688edb015472e876d1dd526364c68e8292eb01547748e7d1cca3c84040814709e63c523d1cef71dbe182c77e462f80ce18bc04d8489132918be18b845d281e119436686cf010e05fc07e80ef004e4f1437586cb031215fc22e940f062e119404393c50dd61b34367817f004e03bc07e818907f6509c02a8975016e1ccc42687450f46117418b940f08ca4f1436686cf010e05fc07786eb07f6509c122862e92eb19c41fd86790bd6020c7928e7d1e4250ec27989748c5f3bdca5f8e751d56020ca2a41898d9e032413e818888bb019c36686cf091611744e0806105aa246474b808727b205fc06580fd0c5d270618b89bf1d96094476d49bf862e535a317c6dd0db618ba232c0671d12019c1228e8e88bb122c36e86db0d9a1b3c232808727b205fc00d80fd08ba0b54065862f81d603840de445d891611944ca83170dd61174168862f2a25265603386cd0d9615fc04d46eb81aa035ca0a95148c5f0ed423c8083089a1b34367808702fe03f407793c500aa02dc398873310be213438687450c5e1bac3d1ce711cb6514ca7446eb8d9a1b3c043817f01fa03bc02a81f3001a00cc1228e5e8c5f3c7476f4465862e019c642445d87f619e433886cb29fd0dc6a6694df1dbd0c5e033817b0d9a1b3c32583171d260c64043817f00520dc430583b788ba3c3a1b8c317076e0b1477143178c961b341b8831729460b1c31794470c190c5e1b880670d9a1b3c375831701164cec2328e97005205fa18bc6eb0c96503c1b886cd0d961e8c317857f058a1b3c9e2806702f61b2c04d891d0e8e51b418b8ed71cfa1bc418a8bd504be0b9c59d47478d9a1b3c043817f01fa03bc9e2806702f60154041847d0c163b2472e8e73028e0c5409c874710761cd405b80d5019e3a9c9f48e40923b)))) (q (q (ReplayFast.packedGroup 6 0x50609f8141267e010404386dd0db61b3436793aa85c3113c73b831105c10c6622782e086230c5476842e185c22f5a0c4c21725c5058e02b80591ce105060b0817b010e019c3678e270c9638bc3058e19058a523413e413f828204fc0338e0f28e63a3c4778e86827f050409f94a30c9653920a0c141027e058c0c48ef300ce388407194a31dc63c3c03086dd0db21eb40378ebf054a010401f9429008a0a047318e4706323c2a0c4c067031238820a0c163027e01840a0831101c61032188c1630282038c09f831100c21b741d1807700de00541b880610cd219e4338832704721ae421e85e086e3050409f806102c6038c0378015259905061b883310622058c09f94a3076e0502230c1f908a50ede09f94a3076e037404280671c36018436e86cd0db21b3c16a845303f2384c1528281168a4c4497f445385aa4fd21dbc0671c36389c36e86cd0db21b3c1548e07050626245a5437182c604fca51831100c2019c70c80e31dd23b7c36e86d90f5a01bc1528041007e50a40228e5d1c8250f47728319830e119c540431182c604fc32581892946050603386cd0d9638bc97c8140831303a41638061031200540088ea4831303a4a014163827e528c9fd816306323c3ca1f8ef31d5a03640df80671c42528c1b886cb05aa0c440c48f0d00b60ed405b8733109a1f1c24586450b763c4c201841b25ea3c2a18cc6dd02c60e9c09f94a306323bdc7578ee9070e0cc453d83b6877302fc2bf4319827e058c36e83a7063229ec07386dd074e528c23089908633528c03386cd0d9e386470d89bf1c21058e36594d1027e528c9fd806100ce1b341dc81631c423c3c7718ead1e22039423d852d0c960c64a75860b1316183478684590fae217c39880b701a24f347234163827e528c0b18ee906623c8436686cf2a3e322c2b38c8282c704fc325816301ca0b1ca5180610dba1b6c33c86710a5206e423283fb0bc2114c11b452981ca118603093cc8623125448c41f581124b9209fc1f5027e3a2474782471d3d04fe09f81f50621117634d871a86230c44769444d85a21912197c05d008601ca188cef3048e3c4a09fc6cd0d964be409f42e18d960b8422e42658a5e14a438d41dd892617aa0a1c0dd03d105060338e1925fe244c715413f83ba07d4033813f1c4e3b5c77b87ad0ad104fe0fa81dd04ca019c09f83111c2e01740a0814286230c440a18987295a518a0a1c0890dba1b64367862f018a02f40a187ad055a114c13d414382861bb2188c08900ce1b3c70d80e30f5a0c4400a803f1d2209ea188c067260e386a09fc1f5027e0772170c361180d077636e81f5074e099422686cd0d960b8476b8ef71d5e01641c380d908c23abc79281c900fe1b3436586cf277a1bc405b8cd718b21cbc0b2885d0ec60772170c1f504ca0b841888a7b0dba07d41d38265065e247403386cd0d9638bc70892ff1c560e1c3788cd6865f1b741d386db0d9606e431780c5017a15c41c3832f0ef2016449586f11db115c636e86db03721bac7598eb1160e503472a432f8d9a1b0436586cf070e1de423e85711c96061455f8aab15920cbc56247798d9a3ca4727852d030a2afa375c0671c5e38443758e2a86231b741d386cd0d963b2c75483111dfa01642b892f91df118be04486dd0db21b3c9f182788ae311340e4807f0d9a1b2c29686f119ae299c0eb8571016e3bc440a42e194f62632132c6d90dba07d4132808905a21b3c13c827d03f60ab417080dd003a520a170c2650d9e0b44044827d03f607d41708ed71dee15a611f8ec485c307d413286d90dba022416886cf04f209f40fd82ad003a005403382e1092e032c06d84511c350b8636e83a705c24f4c228c06728c6385a170c6cd0d961b3c77c852d19a2322c1b08dd284cb07d422681c900fe019c1708e271dae3ba402c81f3066211444c38ee91dee1b7436686cb0db21b3c1548e490506034c5a28265169e1de442f8731016e15a4230d2f91e41114677483311dee1b7436686cb074e3abc1c3947f076f1b343678c4d0d9631646258f2085c307d436686cb132a4be409fc9c1120611444c386cd0d964be40fa844d039201fc0338e170c5e4bfc715805903e611ec1db885f0e6202dc02f8331039201fc09f80ef02da1d5c41d877b05c20992228c33103ea11340e4807f0dba1b3436c86cf05521184480828301a62d1445a8b4b0a5a114476c80b703e652e2230c0670d9a1b3c97f84611c0d240e19880eb0d9a1b2c97c80670dba1b643678e1b1df214b448187ad054a3ae45a2828527f2390a4e0c0671c3203ac0f19429261126fe198838718aa31342278c48932b122c36686cb0afe263239ac735016d263636e81f5074e263448e89918dba1b6c36c86cf055206e44c88331132a26fc2968eb1167a392a4dfc6cd0d9e31345a28387050638e24cac6cd0d9e3aa47218ef9030a14b455949918d9a3b7c7208ea71dd606141c3852d157d263603386cd0d9e386470d8e1125fe0cc477a4989968a113c5a04987807e4c2248ec03f00ba4f4a480c6dd0db20aa436686cf1c86392c2968b45287a1eb602193088f47010c99f474580b250d2376c0670d9a1b2c70b8e0d1c5e4bfc71583150e89119636686cf0dda0cc43d1898912262acc2328eb28f471b3c29694f11d62392c3058185156d1bb67778e411d4e4efc775416380ce) (q (ReplayFast.packedGroup 6 0x397e06f80491cbd39a619881c902cd39961ac86250555398e16487469cbf0a6c0544e5d875e1002728c3530691393e02883f29c97017c35c4e47a8e200a49944e4383b6026471fd4390ec938e6291930c9c6f124c1704e2f85ae4c42716c49308251cae39f872a9c570eec714c4932651389e07181e89c4b0be419a4e23a9264dd419a4e218942315270ec02b0451386e24393289c330c243c687b507110a86243849c835f06bc373429f85420a7c3734e1781c206c49f54e13a89e2182708c3bb07e5383e01583f49c1b1a1c3734e0989e604f2703c4c10239312e625837a9b87156c59e4cd7865a0dea647c3330e35322637f857e990b01249f54c59a63a08aa62ac7110f153136021930698970b5c3804c49890e0b8261ec03f27d50a9e3dc86d685470a9c37182a298571bfc2be4c278dfe0b5c1c04bdba642169a5ebc0dd01512f564028530978b01245a7c0e127d52d1607080a8967b1b5c3dc838a960f06ac0d686e695930f041df8684956f0c6c559c7970f152aae020930694f703ac24e4a1189460f5426249c18aa626fe424935d2925029e02381a5014d26560c081e48def1b0c37b487181a250ba135c2bb04d521b604093d488b3020c22c486b80b651aa434c47b2835219603e945090c71b0c96c485f8d0e4c5a42ec56103c521560269336909b1b3c9a1440d838210323b6c0630ed9211e364946e80cf019c97f4841809a088a41fc6c326f520f6367934080db015403646138d8a184a308c6c50c21183e362860e8a631b1c298416780fe059a04fc07d013d099e040826682d301fc0b4416d80fe05b2201c05b0805025e03e809688af020c22b440180b61002203c05b080d101602d840482d701fc0b5423380b208ca09ec057027904ee02b813a8273015c09c44558106115204cc07d0131027603e809c88b7020c22d46f38d861bca19ac6c9066914d636385348a671b1c299433b8d920cea19cc6c906710cde36483368deb1b0c37a4269810209a241dc855108d20b642a882c8ff721543fd47cf90aa1f3a3cdc8550f35208642a882090372194431478190ca1e023adc8650eb51c3e426870e90032134400473f909a1cfa3eac85d29c11c2642e87088f7721743ea47b98f761ee23d5c7bb0f551e563dd87948f0f1eec3c347618f761d82406c81b10191ff640d87fc8fe7206c3f947e790361f9a3e9c81b0fa51d7e40d875e906f210441b482f908220ba3f2c8410fc91f4642087d090472104411471190e21c42418c871106120a643888288f631ec441f48198f62206240bc8171079205641d8814900720ec401476990761da2386c85f0e191efe42f87be8daf21b436b486790d61b5a431c8630dad212e43486d69093219c36b466590961992421c8490cc91c464218664801b1c44006470f8e1e0032386c70d00191c26384800c93230cc40e482bb06d92636167837504f918be0df862e9317018472849898d4a4e423d0c6cb0f41261e0449356925702249a8491980c64bca056c085015916ce34485b288bf022c22f44638116118a11cc061047108de03082368477018411d427d811209f213ac08904e909de044827684f3022413c427b811209ea383c6cb0e0d1c0e3658702868f1b3c1a347018d961c02382c6cb0e09138634584e08a8f1b342a345498d9a15222a5c6cd0a951516366854480ef017403b40a5810a0292055c085015516c634485b08b731a242dc45b58d1216d22dbc6890b6d139e34584e689c71a2c27144df8d16137a272c68b09c901ce02e80728d771a1c35d46bd8d0e1af21a6c6cf06990d263678348868b1b3c1a24913810e4b420bcc08702f105de043817682fb021c0be454d8d9a1532208c0630821104e031841282ff11240bf41418112050204dc1c90135240e033945892031a949b348ef87864c6a45ac04326011f7e0229304847b018411e47d780ce38ba3e3c0671c551ebe0338e288f0b019c713477b80ce38923bcc0671c451d5e0338e1a8ea3019c70c473380ce384a398c0671c211cbe0338e0c8e53019c704472180ce381a376c0671c1d1bae0338e208d83019c71646b985ae520a334c15703b518be03f80f30306059a306c28d0ae31e442b4c8410f0906d61aa82a4836706d437281b28a5313044fe446588ca06140c1902c88cb41940c390e884d702040e4833104d6059a172c38705c9029e04280dd014d1056390884d0ece076a170c063082909ae170826a86234cac2be42e19d021d5a11ac8170f5d05fea5e806e82f71ec43ef413f86e24fbc03740b790ba1d42037c0b71e0601bc05b8efe80df04fc05b816102f601bca5186cd0d9e021c0bf801b004e08d416a831080df04fc0b093c5016e05ec03786dd07460b8205bc06f027e021c03386cd0d9e11940bf801b00264e7c7138e2101064f640ca818127d24f1403386cd0d96386c70694651c0e382415a8057039a00dc29480970e52217c39880b708f64be4715452980ce09fc141948f1c31119636e806f074e0c82206c0f1028a04e2037c13f00de0184a468e50876f00a41fb4319810e1d1a0a0c6cf1d0901be36686cf027e021c0a0817f0026006c0748067063201bc71043198d9a1b3c043817f0026006c074816102f64f1418c806f06e3019c70e431981d20e840378bdb00ce385c7138e0d062a0c62170c2e117b50c46770860b1e11) (ReplayFast.packedGroup 6 0x61c86e48bda192021404490210306416a442c0c101161b2c1c1806e9103186c4a94159a8da030401193f5110a239c04583571d3e0e5c03783a10d0e021404381590ac223ec37381bb021e185417b830b0f2a260c36386d70aa6253a0acce9f03a6021401080110112008c043812903761b842a7855f0552088c0ac8959111a22fc08b8213216643bc18a90f482b3242c17b80b900224c1c44087930e9e1fcc4498961118e045c251821302b2131c0a790b29103525418488bd022e084c44048bd842622f244dc44f0a61226625184c6910b030401193f528da235c44c88a9110a0454441488591f60084008812301724c1c08a8885111a059447f889b11be078ca3548ff817200449838087225e3d74124913691bf0c541208846913702140438f7b1e620c540c58f81072e3de244cc0210022048ca368089010e237c44c889b10fe0bfc185878b0f2e228417f94b491bf235c47d80210022048c060802327ea51b447388df295a221247dc08b010e1574a3d48df91ce008400881230182008c9fa80b9260e51b4042808711be23fc09a90b51e8e42bc12283a12171237e47380210022048ca3680850112021c4ab813512e1235e44588fb11ae220c44c88dd05f20c2c3c987f30ab2525c46f4957a16e42bc1cb90bc9117255c08a81191115255e43f8117113d23ee47d8f550ab2155c44e48fb80420044091946d0112021c44588fb05fe0c2c3c5879712ae52d63508135216e0c72a53c0b903c53d56a53890a82b305647aa83151e9d42be8579017030a42c285bd0b7066242baa59c6a126e152b617f8087111a0c2c0b2878b215e431ca278315066d529e17f889306161e4c3f98971292f128428184c6a923161412f948f889e184aa43c4c7290b0c2ca3fc7950fe93a7e04280210022021c74f81b2a8f712ac2a554738022008c111546fa8d60c54857912d031640daa36c02128e151ae0428087230e431c0c590429c271b24709833aa8d3189415451899096208c2d050c9810a022404390452312062c8645463906e1842a1bc011004608a2787cf0f0c2150c6a3186b0a1c71b2440d50cf8d9250c282fc085010e433ca1b90e3030e417aa33c7a50f314d969b28874a19f433c8c654638e32216aa2cc2f926e5515e1858ab30639514e41d8874a8a33ca4424543da60a1312a1dc6e50755433e867818b209150de0c18185204d427688d91a1030e4272a1ac2c7283950c630d825f10c2513c19a4207840e0824342542f8d0a082499a542781020ac4a4d541d83f208daa0dcb4506b24faa22dc479076a101ca94845aa83303a41d082f2a82f0944918541581be0a4c05454138d2e1bd2a08c0e90195503e24a8412a81b0b1413b4275858a0a440fd8274a80f0b241cc837a90df21bc42752e1a5c21ac2a01c5850b4d50069e980cb010e4cd29fdcced25954fe6817814f202d4fb62968454a7d3013409453e3838e03d40b353df85920dea9eac2c905e5381e01e8e06a7a7022416780caa79b1304289473d884e1304036873d02394f1e31280a8a78304249cc4f1580ae3c529dfc0f1030e4ef60e38167297604ea9ddc05100594ede0f7828527514ed615881ef0502099a9d9c4810b82100a9d5c10328e14e7e1a182cf06f524ae1a1892aa72f18441ae825906894e5614e80df01514e3e9ae87b69df30d7477c537b8b06168a9abc829103904b607e8176824f04b40098126a6a312ac26f53438ec206429a0c82110694cde31186e68fc31a1c1ac86250dcd0fe63f0847287e30fc400b83f8a6374d9c33985b2a62f0bdc3ca8308a6231b0c982c7f310cd4c063f28472a5ff157425584e0a5f3185c78352f38956139219cc36106714b9e1068308a5cb0fa427352d985ee0d9418e52d1909620dc30952cd8cfe16cc2d88051077e0fca3bfc8310efd49de331830aa4eb14049c7527380fe020478451a38abe43a23f0c8310fc144d61e784dea1d305cc2a34f2b87d24d3a794c7ef098d3c9e34786b29e4b0b3c1bf4f238b2616440164f218956151278fc2e72a1d3c761a886e69deb154477a4f1b8c7e032a503ca0707153c6608c81909e271e1c1464f118a023bf2787c83710953c3636b86510d653c2e67686ae9e130be419d4f078106020477b4efd99da1aca77dc6fd068d3be60e983a49def16143094ef5894614d2779c2cf06860e0a778c08308fa1f52777c08501ba032a776c01304453b9e1dd8435265120ae41585ce9c7f076471f80969dcb012c9f54ee39dca071c7714ee59dca44cc0e791a29dcb07340e481d122693b8e0e581c922ed3b86a1c87c49dbf03ac3774edd80ae13cc43493270279103601b805701a23b6c20687410e4d3b6e0c580969db31a241144ed7856a0e1ca4d823506d93b4e01a841d0806171c0364ecb9d9649dc21392729d97107421092749d9342b42e590a49d87040c0bb4ebf8a82244a75cc1cd062a04e275ac04b01513ace22280769d6319243734eaf8a4615da756c4890af93aae2cc86849d53158437343c7878e0f143424ea7835a4faa752cac907e50e7e1cf86e69d3f04a42b081b89d3b20ec40485309d2b18f43804e938ae20a2a748d31f06193a3e01381229d0b0e6c3734e83808e02a2740c013260d39fe02f80ca882b10540364e7d81d20e640f44e7b8c9a1b9a73bc2bd284939d61798e7181921272735c04727d5))) (q (ReplayFast.packedGroup 6 0x56262a884a30989561e37992d70d651f4e01b87d2ab0b088c2db5583806e38fe0c580d11c7d55c631983952ae156063f684c4aaff12d4342557d86e21b9aabdc1cf09e604eaabcd56f25f955de0e78138aaeb09048f355738316034404c55718dd20e02ab7d2ff07e5390e39f87548fa7062c721472b806e0344395442f8d5e1f4c217496b8aca031c02f805d003e006c366872f28924e74279806712d555b631194ccaad7215c35a5569832e4faaab3c25f258555963ca830eaa331a4c3595389a7121ac27fbc41f084a3fda955c4172a314aa6ab292a908564aaaab2c42708524ada957c41d0846108495745a9a0b616a2ab1c86f29413ff680284191ff95586a2089589133154444c50c9a1925252aafc8510f1a2562aaec5850c2e168aaadc58f0b653f6e7ed8fc28fa71f4c42c487180fe21c28c8d5270ed517a63c6830e8bcb17a433985e4a0c7108494a472b83161caa826d04d2322061c831504d8316060c82655598d124cdaaabc68f0de5547e353951eaa5354a422a5555876a1152aa9c8511ef31e341844f49842e524a736ce6d0d693cce7988f4b1e5a06147a44f319e623ccc0c38f789e63062c0c18f308e570264395811caaa31e3ca4a554f80d617dc1ff9004aa770d4ca9d554d8c4616c2aa5c4a1270104ce1aa82ed075504c6099813127b95526313932eaa8f189c3735545822e132a70cc2f71c31452627791489da70ebc76951d7a3ae092c90e554398aa0c22aa0c23f04823f5aa9fd05b0611545e8ab8fa9029646ba95dc24502aa43c28b1cf6702923d428a2d161029646da475d163228a23ac9b35255911e25b42838936a28b031c8a2516391d601844b6925522c6493412492bea2c7018402f92bb22c623ac48092c191c608c44cf52bb92da13bc475925500c2018c922824925714956031805f00ba40347b984ef20054516351857ca2573f8c0a68f689f2f05147b44e139c26052c0a890ba9c2743840a3913e827b08cc3b7813c91d723aca8c497383d20d5c0f148eb911e545c06380bb0a2e15f492a88eb1f2e25cc0f483a11c26017480982471fb13e5e063857d0036003c094805f00ba3e5c7b981451eb13e5e02f912b02a24302709d25500be44ac124918292e7017c02e8f9722564512475c88f0a2e545c063857d24aa442c475823111c523ae063857d00be23ac7098972a25749540a3801b001e04a4124912aa4ab018402f805d0036003c7e09163028e04a48825253a576494c92285c124a94aee96092b90b864aea960c5c50b964b02a9ec7b910ed3f6e11f8fdaaa77157c0b981b6aa731e341855517aa2e5462a9bc6e70ac20fcaa9ac2471f3d545e8ce85172a2d54c67c582471f1947461248251236546e68dc8f9704924742a8bc3212a2e54c2a99c375069e0e9aa98c01b001e04a402f805d12da2574471888f022e04d485c8f4704a2430aa97c55f0dcd54b68898f51049243f2a95d47f2929548e122824123c9548631385b8aa3f018c03086370bd1547603180612a37163c2f35519818e02ec24e50af822a42baa8bc64b2a2b4db435183950d75544e1a88346aa23157c0de550f875e1064200550d8ac2137aa78c03f29e1542e00b801f004a00ac96484e2a37b46f412291baaa1302fc0f45507817e02f437f8644aa0b0ef49dc55018a824e62a7fc20527e953f6296816ca9f7071c07a813ca9f30f2c34254f58a864ceaa79c2b90465041e0839470a9e3036c03954ef87de01342db54ed8d0a53ae24883cb08bd53a642588370c1d539e418878a949329244ed811715d9292608a811914915396428881f0b41538e3519366a9c31b3c1a786e6a9bf18dca6ec6a70e0131266248446a9b7010403a54d98b0a1682a6bc6550cae521aa68c68f0d5d12ee32f84bb0b4d3a0e37186e103723a0c0db54cd8b1e16c223ac621012a212c3f28474a9970f941f6802c876f004c1db54c98c3e085416f828ea98b0d941c554c3809602b2a60cfb5244e107491454bfa42e48ac3059232a97b08c491854bba06e0a1aa5cc849296b4d741844287850e242aa48c6c5122951ee3f587f709ed51a634f85870e354d0e1ae87a18d4e1e82841c2892105498630c9490a33b1a8c35d510b8d4a1aea709c13522dd239e01193f4911b030c04580870cea1a8c2be854c850f239ca368159118e4d0c709910b050e220447d89490d921b5c3ca888d29290a1e06080850112008c043855502ca0bfc364919d208e44c414386d70f560cdc18a93f5232d442e47d88a302b2022c044889d24c222c2709c8c702b24d0c45489a712c2097c30d82ff010a008400880890ab2384c8418187024a442a9a1d46901160224a3d855f2685498612f844f24c152b63f984c4a8f70d5c04280210022021ca37c129037551ae2ab8efca8d3022c04488fb2687260c4d3825f062e498289bc21b292544be2bb87069103188444050cda1c243340c2902491a3234445d50dd861643263ca885b0d65234630c88d0a17b18a438149498ab615544a4505f810a0044044802304520aaa46bc8bd20be0cc446b50b78b46416e4118790a06f0d54042808905da51a27aac2f7022a0c2a4acc2f70615223644588fb022a22324abd0d9030a40724a9c36910c523fe81b9043062a412246fd3430dad235e042808728de417a45fc5850b4505660ac8326917b022486488bd030a) (q (ReplayFast.packedGroup 6 0x53b2794cd7f15c2046493b4dc584b211246e2968f1b25371612c96050892371479484fd1202586cae78c1d9ada0f7430e8b0d02324c446e386c30dae1e544ac8c1ca623128426493111be5586e6b48de31bca581e30c961a9e53096479495cf2c0e2bfc5908ae109421b0cb4a5607ab9e04646b683dd0c3a132c3f887f31046219c36186592c3e169a794cde504b22c2436281191ad218647944dc584b2581422496072b9e5a2cb468e05163e35fc6e286c302320f7430e84a12c515a2eae79693023249dc7028d7f0d860f7430e9305a60a132a93bd4d70d6621443c692772d155a4e58f8aff16422b8434986c32d25581eb0284492c0d5a5e2509450ac0f370412c96972d1a379a6e0cdfd1b82581c58a56979612379c362811929ae3bf430c8d68ad2b0f7430e943cad27187477e56918786123422f568fab9e365ab46c5011b72573c6da568b8fda131c26281192d162c541ee8ae0ad1720cc3628ef71036186456e56058abe05ccb0255c9ab921c12b44c2f7094a1c6ab43c50115f15a163448f1cad071b14b40c5850c2e4c842d1567f85ee554ab3ec6c50b0a185ca74567b83aa29a2b3cc5e90d6559de04592c909be13841de811f00593c763678f1caceb159c29846f78d32159c37b5671802e0ef4b38567386aa383289ac4fd226959c62728a0781fa048a4a1d2ab128524fe955893e923f4aac48f493d86ca281a3d4d2ab12790cee3d4833aac6f1b1442492d126ba1fbc2c09636acdf009c014827d01924ee2b36c0292cd7005c0945669a7d2599e9cc81baaccb043c185566386ba0c6ab30c2f70619597e08b830aa9335264359565d8a0236d275ec1171d793bde30b8ef6acb7198c18456598d360d9437a565781d606e29bad3751c4959563649458aca70d84a5093691c4959463d48ef4ac9f1fcc412564789220b44b2355d790c24b4440295d6ac9b0f2cb25c3bd0b61592610481fb0b65591e13e802b277157f6afe8874ac8b142c69456438a0236e2b20d3770de958fe359963d90a21e343f695e2ac77198c263548789fa521ab1cd47f098d58de330830d099208341e785b6ac6b554c35a478f8f1e2562afbc6c32bed3ca69688f29109158ce2808afe9e53197c794563190a21ac2ae2c68f2b8a20d2b17c119163558b62c79624ac57159c6dc5629a60a1322b13d3f50bc9589635285e0ac474d7418756218f160c22b0fc2171bfd587608c811713bd586e2c392d08bd317a442856198d463a52b0bc6671d2958562b38db6ac271b3c342833f0e0906262fd8188ac0f1284b035611802e08a2b07c7050ccf199c373560d85d60ab2a34c2f728d13c267849375292521be43786b2ac1720ec41a8612ac1307ec2db5607823249d2b02c5470cda1b3478e52758d2649d2b01c7950615580608c95f8aabf557c9654a07940e4b2aaffc2210b6d57f642994a0abf74d7418555f990924d744ac55f790362144a5055a5ab4a28b427f8a52abeb045c08c89d8a5a31b1496854d18d86206c42894d0abe70464af8c4cb2bdf51fc18755ed85a2193aaf5c201059a09f2af4c4390bc9579e3518704abcb32643158c9eab9f1b1430b95ceabc749dc26355cf8b0a4b4246fc11911bd56d6361868f1df956a667686b4ab4f1a4c77e44758ab611d2a72c5ed29c91f4e06887d2a3a3038c03b51bda3a246f2a5ec5f5297919a606a86689dbb073c76e55a18d0256d2ab9c6172b5153f634995a6a55f0214ad052a9a55e4aa2a0dc1cb29f94f1e07093c6a8070b24a0853bd81ea4ef276dc0371db521b615d886c88b311e422c486b857a21aa434c05b10d1219601888649e2715747894ea7840608e2750c0372ae53a6e30b94029d2f0d9441f4e8d81c2506a744c0dd1d4d20f61a7883c8bd701fc36680831d364cec74b80811d1a528c74495031d4219e433885ea92d70174031877b0d9a031c365896b0afe1f1aa48c6c92921385e0238e16910b1b3c442477fab9e01f404088c513361dfc4d255e18c4a5734af080bf015602a4aea801708c5578631295cd288e117caea801701595736ae695dd0151577ea23845f09560ef427250e9a88e117c01583c921d209eaaeec015002e576e13b80c908bd576637087010e0e19d41a1854690732694312861500fa020431188c51072266aaebc65f0a69575637186e12ba705ccae8c5470d064cd2ae7c21704262322ae6c0bd017e09dc015845eab97125c16880ca8bd7172c2f589a08ebb1d7418555c98cee0d12ae3c21b0519571642986b09e2705ccacd4f0783f24fd241ccf0704363c4c41c477f851a1dfc7835497822e525aae1c6990de5570633a9366ab7f17c410a861f26f556f6163823aab7717c410a861f2b7309549bd881f0ee556de0138013045156d61a3834d06a2261aad9c1f9047156c634085e6ab5f0e8472955ad81c202aa644c497191153ce0f994f2ab57013409555a987ba500aad3c501094213e2ad2ce131ed2384c0a68f8eab474cd4148884c959f342408c8aceaa03042ca8055a180ba036c717559f888a53c261ec0db187956765408a8907ba2a0aacdc4ab0a8d56663428ac92b2f165c01653a78d1e4e9c379557587060e041a79334a3af475c1229574ab2b084c10b8a88ab27330c2808cdeab23140c2848d988b4318742d054e58d22160ca7286b0ab1f14044b6558d85ee1c6aac5c61d25c5) (ReplayFast.packedGroup 6 0x1b0c310821b0a770f7429d8b1f10ce21243f988210b4e197c2c184c5163613f4480453b8d86219c42487f31042169c32f96330989117646f96b711be5a3c74887e90892578cad286c52d221b3c224959d109620dcaee834f08ba574c58c8b172d4a1a1c7068b130a7614fc352933506921a041b994ff0bcd117636295a51092208456e8ae52d5e2a642c2821b09760bdc22e55dd8d8a56944258837103621ccb4884492bba574c58c8ac3162e5a942428b1308be1a941e585e1154618a4b2c55dd8d8a569442588372d2211245718add15ca1214b3e96a508be18a456f83cb2c495676ad2844915025674aee55e39d22578cb5056c795ba2a64b62c21b2d870bdc18455e38d8a578cae98b08abc71b14ad2884910421b5c3ca8add04365ab4af184c11d355a867488a8115122a4434796a110a21acc2808a84ad43207cb5055d387ba186443388492b9e1f9c4108473050a55ca748c55f06a6574a3f4c8df2d6e237c3f4969d02321124b5d8e91012a5af46ff96c18d865afe43387e708e15af610d83dd29da11cc18687e50cba212a748d69d1d2235d2a7cc3c929f15aeeb4e8b7d17622ef41ee86c310ce1fcc26484a1172d5ae63619565aaca1b5a3f4c8df0fd25adeac2958aad6b212c41b96a4ad630834aad47e991be5ac23b0c11908e61f8c3f487ef0ec2132478c849f02c2151ab57c6c52d26212c41b88670fe61b5c3ca84492d5e5a94b568d771b8235cab57c6c52d261b5c3ca96aead675a34b1256b18d8a5a4c36b8795023211244ac96a72d5a30b2b53d6932d4d5aae36b87952d555abe6bc96ad84360c3ab55c1192d530c3c10d8d68ad4f2cccb4f8b2aad27185cb4955858056005cac256a58b0e18ac307569f87ba5776362969eabb703b4179546fabb65774ae6946e8cdb0d4c0b985470cda1b9ab51c21b012a0a3298bd3170dad5a86aca9572ad3f219c3f3846e9d232df46c08c0304361b0c17b8e90ad3b5a7430f861d16f95a765d886211ae95a6e10d9572ad27186c30c8b78a8df0d4c0b9946ead1f237c242845f005657b613b82c52bd9581696e828cabb7009c01495daab0b0f2c1de958491bf581446f9593963a564a55eccb70ab62af2b25cd4b0ab62bc2ac9caeb198f156c6a24b1d8aae156456d48df86a21b3c0459605163a5a4c46f8e0d0a7e0d24663961908be007c78f80cb199703841544cc7ad265a3c1c048df91be0d4458e8ccb29be5724b00835d1b2e3664b2586c5196e331c30c86912b263bf2b25c6c506a2351430c86d725e21e5416d8c0b054a4b9e17b92e69997237c6cb960511be0d4458e968f1b321b14b258cb70c32206c4288ccb0d1e1accac9d59319815a6616d864eac971b146a286190dae206c3dc871910a2366c60582f706ca527a60ed05b06192b1641288270f2a1fccb17830c91bf0d44b028b1d183a5724b00835d11be592c08c8b1f158a2a9cb2192cb05ee214442d878d0f720c241c4820d05b60a92b25d63f1be1237e1a89605183a580446f8ac106a22c74b028c1d2b92237c1ae964b0d8a569436b87b90f2a0e2416d82a5041a0c2417b8aa091bf307458e835111be592e3448f1d0a7e4cd433b86811d2a592c22f4c1dac0a30745868df1023258feb219274983b581460e86c5161e2c4456d868f0c325a1c77e5275a9ae58fa60ec6c50892307408c92751ade37d430c86d710961e5441b830b061e1984106860f2ab618ac6f6527582321b1493a868f2c7e14046a98c170c3257e293ac1190d8a35c430c86d70f2a0c2c33192751b795a4e05e80c905ce117c154801727d55a3e176968b854a2f141545311847e0e223c7c3650f1d307658e960508924c4460e8de4ac5f198c264531186a21b14b17968b1bce4c446b7568bac5e1b1446f96872bc5237eb1786c506a21b5c08c8795061e0c2c10682f505560d2c046816111bd58be30c86171ad1584e30c86171aed4c46433884b07ba1f9c411847326223a6aaf1c6d710ce206c77e87950fe6214432a868f0d6a4b1c262859f1631569630c861715b94c46106808d05553716315967c9b83240427e95e2963b0964b028351089237043448dc529be4c44b008f1d0a7614fc58e8d971a8a581c6ca4b1d963a2c3408c95a4963b537c12c84492c2658bc58e8ae2ac5f58bc30c8d6eac27537c11e82590892584c19194df2d16581c585568ba9be2a64a5e8adeac27537c12c84492c5e1864b09561fa70e1abab09c1191ad62ff434885f52ac15696344827104de0d44242845f003e00a400b83cb2d1604acb0986772a261464191940128e203ac07395a5223537166e082712c3e371414885b32d1b0f2cac5568b8116532c2d885b907960884016561fac3e00a4ac55637ac9a117a58ed607163958be08c92d10cbe58dab0fc58f0b6616c411083bd2646117ab0dc21726f5583e25d84c4ac031b3c1ba960f0e0a14fc33b883cab17121422f52778bda1ac26e2c64f090a11326e0c2592c0a0d442248dc526223702794c3dd29c93706a6f8dc12b9e3ca46d48d4b1b46160c34885ed042e562a794d5cf1e520f7430e9277163e310408c895929db1e4c3ca87f30dae196c2645277a9be5a34ae7927729ca58ba794cd7f2d1a3ca26e0d4df29da37046cf54eda9da3674b038d46a9db1b146b496070c322c4cb008c36a6231b3c34386a32bce3834380833f0a76))))) (q (q (q (ReplayFast.packedGroup 6 0x573cb3e8dc50f32096431496250bca1a041178b2d068a0bdc34d96628a771b146a3855b10924d746068a4912b111c60c7812b0c46185423884490973331caee44718c2a189431184710d8a2e3c5b9855b1036214458c44718892351c5c3855b2bb9063e09586230c4a1b8436f8615089211c4a6f83c915ae063c25c8b1515c22c7c7948b1a897349dc6bf8dfd0ec22eea0c7c12b0c4a11c456b86e10dbe0f240c789d30c46112425c8b171c422b8a25cd4df2bc2185422484b90b0a086c710853a95af1b84aea90e90922576229dcadf29122a6225cd4df0c461b8c37086150a7612e24e9d4df0c4a11244e98b7f151e2ee42ab95d504b2581a4e9d5e113a6537c312861508922b5c2ab83dd2b9e539412c8e9115152b5e3128b7693a7188c31286e30dc22a2429dc1730376043cb2e8ae487931b3c35195e72c321c0422f94eb0792151c1a08684831f1564362812b08e2188c31286e30dc21854224811910ce21243af935d031e2b74b54418f82321564a6f91ff2b9e59f412c86292ba25724380816106ea1a8c0c78b5512b207544f044718256188c312861508922d6c23889d316422c545468ae10d86086c2ab853a93a7188c312861513a51d862ac876093a715646f2811913a6086c56b96b91b012b5e08c855916f9274e08c85592d7511c622486c508e2274c2ab95d315ad2ebea4284ca95af04ac311862516b62ebc4e985570c2a2b5a5d7c9d308e204ac30a8add812a155c36284492d7d274e238812b0c4a2d6c5d7862315ba086c362861513a60c3c3ca8b1d0dad274e08b89d2975f11c409586230c2a2eba6e0c4a10e212ebe2ac86c52d5511c62388baf025618542248e30975f04ac3128b5b0c2a2a0408c85590d8a21249ae8959165511c6095862516b62ebc36286230c2a2a245bc855710924d7443387f3023211c46e08bb2975f11245d7946f0c2a155c362884b1046085cab9546f8c4a2dec5c08a810c561564b3e4baf8d8a188c312861516f22ed45d785572d6938862ab86c52ba52d6e370946f2ba92d5608c86c516be2d6c5938b5512b21a542c382f71c4158ce27e94e2ac2f0bdc34f87109b8b2e1c6e28b88ac03416c18755e3841a16caaafc4a12c72256272bc51b26cd3676280850b1a25350661996c517552b5eaca822514922b5a65bc21b16a759fc965466d8d9e19b259bc6b310a2207c3c68e9b09860c3a572d55f18592b5e18787950dae049c72b4abda90a525a46fc30f0616198c32b84c90b3e1ac2238c1190ab2597493a433d8d0e5382095c8df08920cf4a6f8b372d6e04ac2388ad715062bc45778a9b15da186410d85872d861e4441188370b46183c2f6862915e61fa6351870088e3237c19e8b372d6e04ac22487e91716352cb258c112d3a11c46cf47e9966e350422496930fd22af46628b53196e2f64238c21b012a0bdc238879106111fa6b4984492bc62b943f487e58ab63672238c7e508e13676362967d109218a49ae87010d46304cb628b8c8fd316145b98bf70fd23532572d6930d8a537c2248d471b3a36842ad8ae4a9d318a4a7455e3ad261b14a6f959d0b0a578c2ad967d0c521c1c1ae969925e1578e5b98d4917ee086ca44c69f29115676b4986c51a8e2e1c8a8c55b012a5afa6bac69f0bda38ca095c8df067a2cdca6f812b1aea2b845468b1b154e5a7458a83dd0436160c17b953f0b4d35d62248b3729be35d4b4994df22a238c42c28a8115322b8c3f4c21b05ee1a8c3f48308a2a31b1456e8b13162e155c5724e318aae5a7a6bad69309722c74b4986c510925a7c9ae96c7150112e63628add16262a8c2ab85870d3e0bdc424958d1dfa4d7425c830a966f1b3c2af83531d22585c874412b91be4544b4e81190ab211246ba812b07ba53b44ac8b3716fb0254b5e412b9aea5a740c08c0316fa256410d84850f2a117c36b802b0052005c115812b1cad35d6b4e8181176235d461c809512b212143ca845f0dae00a400b80ad025638c293bc1190ab258fa3b0c3dd012a1d828a8c8df067a11248a89276a673086c59747e98fd21e4293bd6930d8a04642ac86d70f2a49dcb4f967d0c521c043518959180949de08c8959185947fe4ac8b32a2a35a4c36281190ab21b5c3ca89592d4e5ab493a8501183135061a7960095cb161c42586a30fd320dc38086290c1d11763489276867b5a3c748845d0fd22bac46f96b708ba237cb4787e90ab6353c5b98e912c96153cb4886cf1a8e086c5728d4d0d0e3834a708abd090a117c0158017079208ac2a38d41067a2fdc9d5836522a2480427991fe95cb351c10d85850daa1aac347933925c51fa67488b1c88bb5a3c74888df08ba1fa457a8a8315ca5adc5764ae588922bc430d86c3109620dcb528aef10922084b488585043659f42d186290bf65acc57947e991be11743f48b8b1a9602546d584490c425b023f4c8df2d6e117446f84492d225674b4986c515ca1b5c433884b0f0e1f9c41b96a52bc61fa410d967d0c52193c24282db08be0a3c0158095131617946a447e988921fa46a355e3ad2211245c38b8d171259f435286292d1a1782aced69315ca5674aeec6c510ce1f9c3f486ab1a8e086c99c9682ab3b5a4c362881b10a22e1c58cc68f0bf61ac2572c6c52d26219c3f38d4f171e1fa604a847088bb5a3c74888df0fd211745708b21151a2b94b5b8b1495cb) (q (ReplayFast.packedGroup 6 0x590cb5d493590924d745bb967117f91f9e311955a8e1358ac29944a98cee1c0a253c6c710924d74b61803b05ee219c406958d0b1a162a239d6b71a961b1c23884170302166c196895f12b62e146cb8d45089e219c42487e7101a4d7460582f70d2a0c2c1848219041e162c32f84a709524b4438482850f7a0f84239458b8d8e4bb441d92db0396162c07996b088e311c4b8e4853865a0604b5b8853126a5b3249cc20f0e1d24d6b8b8471126a35bcb7f8dd11be251a4976856529bd24d6b9084712e2e1b5c3ca8867101a5cac28596452df233dc68d8b69126a24e422782f70d2a128c77a937306124bb438d80f30236083c0e5858b2d615b36b5b96ccae1f0f3cb7dc6230b715b366a5971d2e1e35146cc8c0b1a0e36346cb8695089e3bf4433881b0fce2144b9486b090a75adcb8a81812e2e11c46ef832d10ce1f9c3f9880d10a630cc6b78d2b1bea26b44d496ff1ba237c4b9382f707aa1a6c976871b089e11ccb7d81cb0b1a162c01b81132d63059c9f9800c90a711c46ef86d70f2a5b34b95850b2c8a5be467b8d1b089e0bdc42983091a4e188cb58572b88e2219c3f993fb17fa2fb461183d52b11352e6a586210c322e2a6a5cd4b0c362dcab8ad71d1bbe35146cc8c0b1b36341c6c68d972e2a113c34a8efd10ce57dc3f39729884a11ba426d705109a57142db80150dc22f5ab93cd6f2dfe374496d8df097af06dc5eb81baae4b128c96d5723802a00ac1f957218d8e1b146e7571f8c7a15da69cc3d51a715c766a285531b195c6e77e865528795c4eb82884d0b65377e3628ddead9b11c46968dd32e26142c3f24f0d9e1a1e54b668308ad675acc30c861b16e95c5eb8b86192e33186c5bb57179ada18845d457118bea5c42b8acd450c32365ab89cd7107aa34b2b88c5ff1a155c3e36386c51b1d5c3634a8691181d5c2e2c98222a8d35b3c6198ded2dfe51a46f85709842652e2b83c2f70d2a0c6ab82c6810b265712b81c1292dc15c0616f8388adff3744b7ec4a31b315bee6e88d990aa21322b7ccc0b0a162fb2b7bc08700325b7ab7ad6d506895bceb798d9d2ddd5bce6c38d990a0a341ab78d3290bc95bbe69584ff1b755bb69168fe3048a49aab75c6a306ea5afcb6dd6db26d95ba6a2396e7891e12443f456e58a3e137ab71c48f0af95b861a98142adbf0d1c1a480892da95b76043808906915b6e24b8576adb302e40f48e9eadaf5b5c28485111a255b5e516850514a55b56181830500595b4e043808503754d861a99361069202f4ae681e903715b261a48347011219dcb6456d194b2113c51b4143836e050c0dd56cf8d8e1b146ee4f0d90b63c32b66c65d0cae3bf2b65c55316ed5b261ba936106920b4438156c78d261a5460b56c1819215da4c3c345130e1a129e8c11d27a2076ab5fc3750e095af6430880525b55aee6b68dcf18621b1c2a993fa977b0ef422f4b81977a186430d8b80977b2ef43108d80a72f161c315939728255ae6b5c86190c362dfab5ccbbb0c4235fab5bc561266f0d4c34486cf266d5ad60ef83a6ad672e843108d64accb127c3319664ad5f188c70656ab8cea133c9b356a984260c22ae1c5672b851bce2f994a12bee213c96a85258a4a1bcab53c5e70bc65a8624a932890a71a3c36196a5106a20dc429884b0d62154c2f98cf6ad3f043c86e5665acca1392b4ccc230aa62ff2b47d31d044559d62529674ad1b588c3c14ddf8d861b1c6ef567f988259c610996c28fcb1b1c3f256638b1e16d2b25c78d0ff11fee3fd880898871a3c34a8c42a58b4b14328865d21b958fea508f79a5c621443308f78ac73195ca9f45e98bd21ad2b1bc553262e30c2b04d69d1b9e2ea46f28d6d18621b1c10d8553262d57ee3128f1cabc3188c2429636825704ac29550e9843643a2095c12b095615742a38f132ce2562a3c7c11503aa1e3aaeec2c70c9d57666e885531add575610d9316aba3159c6dd55c99ba2155458755c5a66a0d1c1678276ab3b043c9b955859ae2154c6e954ad9972154c668548b9ad2154c6e554898692096496850e990921d769ae8821061a43a42d3419185ee04543ae8190a8df013c1fa53858be65714b5252e1821e256293bc68f24ed4b1677e88490cae57ea93bc6911bdd35f634786911af947feb008e9aa2a3086c5d650e9879e043c2724f29961e156c6b74e919ad2156c5844e319ae2156c5884e218aba12ac70cc0511b8b01342724d758c4656126a3c2df25e12c6e58d827696fb19dc2f34ae58c2e2b9238ac7150d612d6e1b28e1896ab185c97094d8904b52b44124b21a64253623e5c8170f952c7e08b84c69637164cb044b198f2a4b1258bd3f50bcd2c5641087b695cb161410b85a295bb058412c933493a71a4477e46f38c561a5c37947e5894650f23b0c2f7108a4e1229dc5671b6912e610a92e288e315442ab8d5e8793045c93a418f81ba0292095c52b089204ac30a86df0dc21894311818f08e2537c1e48ad70a7612e45418aed15de2a6c579821b0b0a522229dcb8b1b3e368c6088da904361a7ca4544b9897235343f28da089731b14a6f959d0972156caee8b891aea2cb225cc4b916e511c60c78d97025618945ad818f15d611c4362812b0c4a2d6c0c786230c2a112429d876122a2086c30a8bf705ee331c36294b88ec31b14b4886230c4a1b8c30a8449171e2dcc5c6855b1036) (ReplayFast.packedGroup 6 0x25845c28d8726e21b142c2821b0d264b8c2f685f91b2a341c3d094df06f23c442ba849b01954dc630f861717154d8636293169b83143c2808a5297ab1a8409a8bd498ab18fc9ad96b501952b5e1ee8ad697ab5b242994ad787b233da275cbd510390b8e02c82e31bca2e94362861b09d630b417b8d6918aa372c2a99708933b11ccb8e44eb85c601646b48ba51bca186c4cd899703020cb461684eb1b9636d4253c6c50aa60bdc9b984a50d42129a275c2e300b230b456b8d930ac226740b984eb09563c4c6da854b0aea1a849b095df14d20bdc1ae810f026a515a56bc2e300b22e946f28ad71b82372a56bc05905c637943628ba50c3635a42ab88610fee1a1c1a986cf0abe13ac35186e715ae15946da84a10d4229a4b5b93549b83186c3628551109b21249ae967089ef0c2cb2584f685c70b8c5d4861f0436213461882f71ada3154b908dcf0aa652e262ac35302e63702426c2e31752086c42697210c3e373cb1b8d6c909b0b8c5d4821b134e05cc2af8db918620bdcb6186a10f161e5c42684ab0a964d84536835d26e12136b3584ea902b1cd440a856e85c70b8c2c286170d8a2134b758c5526ee550c5c88c171aa6086c34d82f70aa6113c424871b2ba6127c6c385610eb9550e2c286c50d3212942b392ed16ee2ff410d939785ee550a9bbc5850c2e1b145ce8daf1846086c34c82f726ee4e5c23883090f221e2c41187111d36127c1e7973f0a2e137a9bbc54f0ac24ddc38d44c38b0a1b142508711103a1e2c74d84c306194e5e17b88490e365ce49bbc4a11b1931566e98c5517592b7630b86c51ba636f4ac28d71094a2184227880515b921362c682e30b0a185c36296892e8621345ce8b7717222cc42a99744909b185c17186c50b0a1634b44974306a6086c9cb96b32d32154c4269376ad671b144309317100a2ff460b95d5889e59d29cbc61704361b1461195d52d8611c4b5987910f164e444c4883725aa19dc9cb8dccae8b0d9437b57439ba65d0c5d65689a95a5a2256ec53515ba573aba1c5850d8a315661a8c551b795a266708cd1199a2f7434c9688abab5754611574198460d946e956b38b0a1b14b4c821b05ee5b0c3c8878b10463a6cb9f85532d66354ab9fcd5f07ae346a62ac21b05ee12943508c552d855b6eb6d95e6ae7b146ca714f119b1a361c6058f11094a5cee35082f718a95ade27e9366ad67129435087109e232e14b628c0a85c705cc1a982e31b8311cc78842e385c612ac2c6971c85c713ac2c286c50abe05cc1a982e305ea0c14b5b96e12d660d2408781d306ba0c2c3c5878d0f6a0e2c6618bdd199a1a846e0565f85ee597ab9cc2f72e665cde24f875cae6b1294b99c2f70d4220ea788c35302e6157cb8e868309563c44ae2573182c206dab97c3052b8958ee42493730fde58eab96c14722d15cae1e785a6a6ef3a5c9bb96c2ae5316143085727842e5c52275c4eb2e3950be367942f2b895c762af81730e12468a590c6c5164113ae25584eaae2b5b0c82d88beae2754fc45f57058d8e1b146ea570381c606f2b5bc303067e5adaa31c84b0b0a518ab67c2310b9d5b369b684972bcd0b8e1a982e32b895b263fd84f6ad7753e49dc569d8bde4deab35c35302e6157c2758f112346152cae28575060a117cb358142ad275a4cb4e5573878e0b82990c6c5264255cab5bd36d05a209da788c015004e3c42a42c11729094c06980880aad6706dc0dc804702515ac616a94feacff16c40288222930f1b3c4c3547b894251ea286c50d1a26140c5164ad78abe05cc56b8548a5af1acc96b86f4a8d318a42b287e8a70b123ca2346f38de64e129ded3cf0f894e8640285328a1b13fc2868a52a66f146c35f4f1182522f5a55ec6632d5113ae0b9855f06a613aa4adcbd7009606ea49cc5650c1e18a43f44935a99616c2429c05127420fca384d6e30a950b8e00a80272e05016602c835305c61c2423981732dd5203608b8abc8e130b8c02c858d86424672275c6830966571400a970285c70d4c27580592e2e0b8c6f986c50b190b8eb8b84eb00b20d4c361858c85bb0b8c16e87348b1b5c1436786232d5e5c4c2d9854f05ea0834a5c44ebad6e05840b997212e2e11c4275858d02c2219c406870910a6308c17b9373022e2972429c867101a214a2c6c47110ce20342c644ebae4213aa429c4a325b614cc426c5671aa51c266b897251ba516366c68d4525b612946c344eb90ce20346cb8dcf1be6128c384411b817e15f202cc11b00b111ce1ba96c887a71b0c3628e048237157c99b4113891e117a02cc0591ba25adc23896cf08e6044c6f884a32d7221249ae8867101a06041968d6f135a26a45d592ed18665b0c17b8219041e4dcc6dd84eb0b15044e23984a32d6e11c4b6796b910ce1fcc3f284c7021e044c08d884d079e128cb5c96b708e25b3c424935d10ce20340c0832d1ade26b44d48bab2e4e0f4c9768161039616340b382f5061224e43aa484dad6e11c4b6796b910924d74b3f8bba88e75adc6cc405980b25adc23896b32e425adc6c6895f1b5d0f2628783c880b3214c02c84728b1b0d4c426405992b65c5c36396b708e224d44af96c717221b1c4af8867101a128c96d807f10924d74430879703020cb475e93bd182e0bdc38d830926e60c7c2c6821900b2162a4afc6931e2124d6b8b96b708e21b1c49a495bae2e))) (q (ReplayFast.packedGroup 6 0x48e6a9b829b0142188cb954ff3a4e23fcc1229238ae773f542798f66a4433dd42799004a2d745ac27992789fb33f6491082511f813f6612382491fb15ce616a8236ae571274245864ea5af1a3c96b55878d1e561ab90cc5706d22f92a9bc04b2a6d5c7619596efa45a47e41208fe2adc317d449d4cdd99ba18ac66d53a7a74e558cb64c3612bc95af66b8844f1ba55796af28c9aad6f1314ac484a11b5d5ace125823f1f6954de1ac86230d1216cc33c85912a6d5a7e19086bea58f4ad42e2924c9c073f9c93682452461376e2b092c9005a047c2704d3f9bb634fc2fb8e029bb75c4496395890bea376a963c7f50fe61e5442c92c6acef37d4b3b8d9aad13337c661850b196559de2858d2c942f0d7c50b566b9b0e159c6c6564b94ba59162b38a52ac874864a918fceac7f0c1c5645639809e04a2b04c36506c22f4aafec79b10e923e61b088f8aba703fc080868489871a3c26155a7a6aa48641248fceab3b4e640d955578abe15129bad49306c24dd2a5ec2f905ee2f2aa35c1e90365515e2fa899ea7f726ac47194bd133d4e861188deca6ef154c37b5355848e09447da52e38a0251aa8cad5fd2aad44d61ac81a301960b2c1544a1b86e6032a175c35901420bac1544a199432140450c850f14353306b218d96943333042848a189b175bbc6c550e98a1614445214f138d2a574a6f2cde50a02143c4f54de5970614244f44dab9b56142c2808b649b572e0c2828b629b13591468685051b11362e6c58a4d0a0e343a6b4c6a1094a113c2a98567117e1fec29848b9a55622e260ec0bd07012f568ee91fd0c1647da4cec5850c1d22fe2b388be932f1b0c3628daa917f12949aa42e387ba0b8a324c375074e1924381477f8cee1d8619086ba8ebb004409496d28bf31e54b2d458ba7422182261c6990d36307a1d9d53d0de90c0e2528bd485c70f6467f40f986f218fc381405980b203e44cc81890a9e0b8c27e84c31ad2154c6e584ab02e63c4c97f854b06060484b3b42e381f201640c48d690aa6372c2c586830312153c02c80f905c6379c616869505ea4374087817307665b822c5c05901f206242618f132915130e07c805903120c969bb8d9283130c9427e80f900b237943628ba50c360b8c6f381890d060bd49b9810f2cba364c25ec56109c1086653485091b69062607c8059097a3c4c6e58de5174a0b8c6f3832d185a1b1430d86d70f2a218440288490ac2266c4cb81810d2a0bdc0c493730612127c10782190b1635a225ec32501f201641718de7094f59746c9432581f201646f286c5174a186c1718de72b4e36d20c4c2f7117e4fea07cc2e303121a0c17a8303060a03e46f88ba91862086c184879510b612f42b08695134e268c5a986b109fa17e427084df0eba34a207cc189060a0c0c17a86832c96158407c832509fa138426f810f02420f3c4ce88c3118e27b4016851107c62da2192c0f92c9615842c286c503120bd43418325094e2cc45ce8761094a2e42253c5850c2e1b1410d90e916a65a62192cc1d064a03e4b2585850c2e1b140c482f50d060164196877f09862cc45ce84a71721130e2b091352d3243a2192c0f92c9615840c482f50d0605cc8d1854b0aea5b1cb4f832481f30b8c0c486832c96158430b8bab05ea161436290e92bb20624341971d05c6161436280f90986374207cc2e3175630ccb25835302e611cc6dd86a101f13076a2b8188933b086c60e8e9a917f13f4ace84e08ebb04841f1802c87670d4c0b9899c81f3062434185610c2e0bd42c2821b0eba20d4182830305c6016419681730a961124a388ef70c1e097407c43258ac2577a07cc5610c2e16143ae883525f21b140c083090f221e2c4118711117e3a6c1d983cf09ca137c090851f064a08ac20b9195229e03e402b93e30eaa508c38793b3006a47d421e8fa08313062425e8f1300b2582256ec5531ad9257e36285532d792306b1c85a28313185c4af85852cd6257c30b858515ba2e443498188894f23040c084a716ed2b764af85850d8a12f478983532c7e2b7410d895f0b0a185c36284bd0ac25b1c97195d30bda305c61784a529be15949768bfcac7f12f42b08daf0d26574c61155978b2a565a4afc2e3097a3c4c6e885850d8a130e6dd84a5098512f6b258ba90436187c4af84bd1be61a3c2fd963eacd71a3c0c4564b92be5b1c2c28617031158de2b38b90a973187ca5c44b98b0a185c25c486f8d1e21ba59bcb370b45574e10d861f272e127c89ac21b0d2a0bdc18487910f2a208c42d85a7226a1acaab5d53f1d3552e610d8849285f20849ae830f0612043c330972b09c93c4e0b98353068e1a2c2558f132e3a1bf4a1744b98bf612e24afc2e300b2379c171895f2972550e2ab8d6ea9730b8c5d5821b1be23c444af93211add515e341971c9e23187c30b8bba92bf0b8c6cc44bd9e2212f402c8d93174a379430d86c51b6a257c9bbc5571ad13c4625e82e300b2379a6a0c21b1e191eee31b94df1cc6193a393c7bb0e4d2cde411956a8ec31a543b044c398665cec6a044bd85c63c442618b370d8a185c25e9376966f2ea46dc8c31043614045a944bd8da65b1c2c284bd04362e44598850109421d8225ecb37097a12fc8ff53779092257c9ae8b912d8a305a261c2e31be22eac6dd821b186612842c286170d8a0bdc35084c32b193c466cb8d9912ba) (q (ReplayFast.packedGroup 6 0x6ca6d2c5212cee5c7269cc52106865bbc6d28d392d1133bebad8cee9b4b47848f84d919b4a35346c88da9089e581a8f0d22504823f7a8eed44700dd36ae3118daaa1071a5c31196849b57270449dc5930ea11ea69558dab12761ea26bed6d5005a05bcad14d3f805a05bcb6f4d3986ca5be2508d6771422214435986b51afa1a4469f8d392e213e5e1548e939ce209f26ced6892e9a3c9a64dc62305560ab42db82e70b2609f25cfd211201e090492749c185560ab4173827c8d2f3674ab693db0c46556c1068697031221d45cf80591bbe5b5cb5c8cdf1936420c4e04e1386c25904a494cdd8aa6340265ec4690c250a2e12f828a995b384c7c78f971ea527065bf8b4d13822e8a64dccef177e32bc70282df04263a4cba34c9584be5d1c645d4e70c2131de17c97609777214c2d946978d2e4f6ca10862318ee37d45c08bad177612ac27285b10b720484b854c778d2e4f6c5d68df517022eec43a8b9e988f1b243628cac977756141098f0c97731b244df46f38d8e1b2464a4697a7b6062431186972ada556c10688750de62e7e75697488de701643798cdf21062eaa379c0590d863c9c34788510f1a1bcca4988b91dfa322c2a98c709173188430d8c768de73c9c428878d29262d1a34bc05903121a5c45c805927b60624a1086232ea63c9c428878d173e2ee4379974b0b720834a494bb9a95a2ee25cfcb9f16ad22e602c818911721a5e34b8cdf2eca420a45cd3db07de0f9c02c81892842188c793884f10b64b543dc88b910ea2eec47d84ab2e92152c2b281712b0e4e2c01685932d923c9c428878d00b2337462395e329252eee793885b0f7221443d2878d00b22eec5cf86f32e960d841c4949305023892379cf2710a21e3437983612bca524a379d7171936322c64c86f318c52e7e5a3836125ae2e7cb659762977752b45ab8bb9ab6a188430d8cbc90eb12145de482d84b2389237ac08701124cd234bd743169a2d7c5dc8bbb06c21a5c2c3862b0dea21cc43a88770f1a20b43dc94932622173a841cc9d26ea37c248fd5431b3123e692b908323b922e648f92ab11f222e284ccd9b0aae35c26cecd9d2117188c9b75073a0e6496c84c828523d541ce83982810512422a839d07305064782af2d2d72ca65792bb0c361066d51e6a3c806eacff3ab42a45669808601d2a81c57d0a9151966ba845e8e8b03243a254218ac24f6e6ce862326de55b4429955a9b3b06246ce539b808a01d29b7d72b267b590c32748878a42017c95596f3110d39d62fa8d269b57250c48f893f2556218c1b288d89b3b03b473a47518c4616ca3a2c0bf05e506261ab83852472188c34481890ac2538437386cd0e8a09fc176977327ca0aa4110821f00de528c13e95032cde01d4224933b090a508415787d727321d5c37589030af612042f5946501361e223a2c6890c460d5c2b086e70d9a51e403784850e4335d49dc4279a7b6149c037418986ae48e4311868904f20624a7086e70d9a1c8417693e5055201bcb3796688e431d142908d9d0f5a1ebc3ab87211b560a0c3a8926383f609ea6cec8b52ec11d161ab81b9037a4e6c4204189a67a077c0c4862326dd062699e81df0c465cac0c4933d04f21eb40cc81a90abe153c0c083a10732377c3a28dab1b163674bbe8c7c8e8b3bb413a85210e8907f634081fd2cfd1d1673c94711fc64684916926322364a1c8b681470e89062699e81df0c464dbc0c4533d84f20d5c91c8623267a5de4176821f2ed20aa2bbec20d05b636246a5825f25bd39c605e8e70aef309e477693e904f23bb499e855f24725672bb7c25f1e113bb60138eeca67b5dbc0c44887a286221a0c4c54f03111cce02885b084f30d5c91c86230d125dccbbc94e10dce4cf40ef852100ee1ebc39087331b560a2414287570ea20ba413c533da67a06e2bbcd77903be153c311923906ae5dccaad977d2cee362c6d58d890c3657dcbbfcd9d2e215df6bbe80770a424a6c8fc824f1fc55df631183a12e555dee631850b18f95de691c97790abe188c2d985b90b224d1c1f9804f2b395de62a7862324720d5cbb98188a287450c8758f57029642fabbbc2311b295dd6078813aaee70bb41565143aee23dc40a89142aee305140a38f94aedf0c9c099576d87e616442d9576b85da0a94bb4c3a72ecf0b3c13e576584262eaabb1d7172b69099e3058266aec35bcc3d7536f85da5caa63dc2f926dd28463c687ed2926320464a8c6d142231ea9cdc02727355d7ea24806eadcb4b24b72575389565b925d0d5d11ba122e645c9701123d24ee315893a973f2e843158b9eaca7528442d87b907120a04b29572185a608da91cd7212472188cba980490446164c2d8575d85ae1912623cc530be6311a702ce05177d4b6634d92d8aeb732bc1af8c44aeb30d841c55721814248e431197210b715d5e20d9000aeab0cac94d5753a4725bea991c55f096605c499197518226152a991c55f2aae151c22f817126455d3eb618ab325b15d36428878d2926313ab90c29b2e554dd612f9374ac135824b90574b8bfe17d4633553784263c22a91d5371f42548c8ea57498956555aba3c21329254e9e05e837e99bb46549d38cdc9c0b381412f8caeae8b0d8438a5239a4725acaba1cb6f0bee2ee2b9fd2771df95ace0258b44ac8702f405f86449b5736ac6c55537ad66590a938c4890939) (ReplayFast.packedGroup 6 0x407a86bce1b21a7005c039502fa05e435c0c290eaa18f439c0c290d2a0bb431c0c290daa08f41740c19046a317061c8c55677842e084c599566580865a3a473c8e7019545b61229080a25744ac0ab814b22d945a6b328157029645a2b32d6771ecd252eb328157129559de0a68fd6accb3ea40a68f60aca700c404b564981ea04eab20c357037158fe28286930bfe1abc9c396a8a187052c86156318a4605e2b06c42b084245f2899c1c3226557969ec86ecabc710cc5f155a3876a11e4201559d806201b2ac3c06b1eb523660099586866f0bfc19b47118e2223647a8559b80a200b41f39452a08b020403f9044ab1f16b4a29558780520fd2ac2c02b005258faabec14520493ace0738eb2aa87189c2d85539954208c4585420184020b349fa551d9e0e010c05e9306aa1f010409454d9802601caa69cce11622075453854ad877a044a318c7cb0c6106d631281b49ef30b5411d48c1822e54e2329cf790ca623027bccf790d61521616a941ca8af18dc2f0545380a208aaa04cab32d850f2e33f85470a960f2c089495da8a64de2408c6cd12b915be2b7816927ce20429fed2c909bd4fee37284e0a7530d3c91c83a6a6cb0d54a6952c18c4a5382062c501018a3c9a955c69b2e9d468e2e585c32529465634d9365107d45ae6fe915f8c3a35fa85cc26f00b13bee04380eb281102761da847900b6020c0e38739295205eca19943908aa4ea40b2809c9db3081411c4887806603cc0c180d502d2221c0364e0985c200ac11c49b1839e13b4bba49ab88fe543a4d1c0e700ba1bba4cfc479076a10024ccc4331c5525fe07981bf02d119a60e286688e7b00cc39e496d839e3822388c151029642e22eac5d50e220c7a4b5c55d2b35174e11885d292bb157c706494b8296455a49bc2172ad5248e31394cc8e2313c438849078cee19d40b991a306a63bea475d29b2522171491648e386be0a7a461c173114b0d4c1a3488fabf60162265c11912b10a7e17c8336818f15849a940bb87d25532031c5590995018691484f3245d017e0a381451f31007e3c686c905f21c4440d854f2cc9003e471801f13564aac49b896d11d6018c030805f111e04d4007898927224b0405d84e922bd003e4b688e3111e04d4030805f00ba006c007895d0252045c86190b504923d1a05dc01f1356018402f86a52582457435b916080a70bfc1af831a803f014c4cf869128ae58c4029899f12d602ec007801d1066241c00f862505da0d5443d86291296268c2c386190c22183c12c844f054a0aa44bf8ed9053e157c9f5401f920e207c0299457133e25ac06380bb00c2007c00788c32b7e26643448623129602a49609081012a22941ab86e70abe25fc9dc9249089e268a483c0530d56018419193fa90f71894176864e86d704d48b24053a556014c49b85fb290a547c4cc895d1362163caa6958f12da0f3c4a58f270aae031642887ed2691014e43d80c500c6018402f805d00a600742f2951f0c5226c44d194a1232a218c428835d03a220cc471895306ca0dac4838923069e52b433b834512da09dc2b5922104fe0bb49fe916aa95b018403185e50c52179ca8e868113320d1412c93fea90b17ec4cc946b8c4650861f494cca6230514988499d8c2e26729ffc6172e514f6e3659558998f1564663538b8c2e536276dc0d11db5250e31389428de71b0c3794c478d86311a9a8c55d26a104c602b8130a6df015c9ff4ed783863b5a95dc24125754c460e09774a5df525c17c9484824b013c9a38124a57f165499452b58d461c0416b95e68c871a9c3218702a4b7188c92bc7bb0f41495602783f2a47303aca414f1b8c7a3c6a8f0c63d019544d61659410a1070ddc0654f97a2363f8c0a3916c9ca70284b064dab810e022c2a54da9a5523fe4bab900e9b4b4afc95a8423201936760438085017251aa6c8c6750cee04326bec35301820e04b7b40db81b602a269cc59107ce16c249fd76d0b711f962a887e491b305440a28f66910f4f9c38f45db8bb61a123d4c36113ed1a5e683855719ed062634b86230f52556c10f820d110e55b41f783e70ac20d640c492392db234e426d8ddb127e4aac92a8b5311b134e61ac81bd2a1229ea64dc4ab095e4e623d4c1890f521a5c91c83591a7235f464d821f0312221cb6c82210ac25b926c5c46300dd35f60c4888706464e6c1b885610d12188c97786969287164c10f85b28f53250c49f92ab2dc21ea269cc8870ac2420a508d64904f9221e34b8623110e556c10f82210b1e55b41ac818924721a24195807506e21b9c1ac807506564d1cb1c83f30776007c012855f14223e5c69c8f1e94230d64290801f004a2844154826f27ea5bccb764a1186b20bbc1488e790bce179433b8639226a568a443c18906561a5c1ac92390c461a244438a111b56088403a957c9423420c443c18906561a5c1ac92390c46153c2af8521110e35f41068221043e01d47cb82db286a36446c58a110d1e3674bbf97452ef535f61ac8daa9a735424ace48878c464dbc34b8da5044201d410f8d3906b20624b6c86230b621a042c895a31afa067c0cc88869b4b5bec69cc6970a42062419592390c4634e4110807526de50d4b798d91a45a3f8c124929a9a734d1cb1c855f0a42153c195835905560ab412c823d05de01dc6d28d391b1629bc6c88117223534e611e8d391ca6)))) (q (q (ReplayFast.packedGroup 6 0x556a4b8d19d122a0c824a3c2232635245604280892f2a0a1c3138355055123b631288db86a20aa246bc0c1050e0dea44bc6772b6122262f28089010e0d34ad08b7c876723cc4e5869b01820214043838328da245c7d189290766074c0d988d7116521a60088021024651c4042808711b6251c44e8889026a42ba047c08f102702e400893068c6b54d47cd408f811e5e4c0108011004618d43e585c511da225ca388229122a04d41218f608f97030406186450182008c11b808b1f7a02243e546358182008c11b808b0112204c31a8fbd0f9721a47e285c1137518d6374808b004202242e289b511da2454a3885fd112e04d47b28f6f1eee0ae423c83b50c1618d43e593b2922b17144bb4813902617144bb85c511da0084a388897026a091c3258f66902700840608023046e204ca388f6290270304011823701163ef423c80851e6e021c7bd80891f621ba402d80c300f603d40e388131f821bfc7db82bb066215dc291816d27e61cd4069864b1f65204e0438f7b038e022c7de83b508f2009400884f30a5a15cc40994230802105c20d83f51f711f760608023046e00843ee86a3137a51c44bc85c50b823d8c7e284f30df23f023eec6770182008c11b8089010e55d41a687db11e226ec4e489150b8a0da47db47dba8da030401182370186022432287db0fba21a42e288ed13860da448848699f62182c7e247dd9f92182c7fa47db8182008c11b808b1fda3dbc7de9061062a23b2047c0c10112021c7ce808f0fb619dcaba47db811e3e740608089010e1f6c34095748fb703040118b1688b70ed423c841b08ce54a42014455a7220fda047cf9d2f26016c045808500f600940088089010e26e4a36845b02623b8c4348f5d1e5e3d947b98f6f0a5a11fc1da808f08b211547bb84672f223db421f83f4811f0aec29683310fba1f6c0bd877d27e61ce4a0d816b011e001c4364869a8da116c2dd80850042022404388691e863e147e68331057625c43e2943327ce4edc9f18fab0302061ca6a8f5892e3022c80483b508f200940088403082e106c1fa8ffa90d313cc4b8445b8b76022c042807b0112021c79e8fed1f023f240988f6b01223fc2098c0c30af902460e380f5076a11e4279852d1dba21a422d87c50f924f9ca939325283605a422a813b04c2098c0488093026126e64dc83231f475e54a5d49b99f3a272c4dc8011004623ccbcb89292f2a245c1148369042e3e8abcbc3651fbd5e5604480871f8d589e044808706a20d227e3c34f069107de43481f728353e7631b80c10046589a79ccf391f3a0a247e34feb86623faabc9c0c100464fd47dd80112f25401e80385c31f755e4e12182291f4d5e4606180c129c624043224fff81123f2c0458fff200e182c4e2962d13755e3e0158029060d5cce3128e0c8c1f186436284a5089e5ccc41a860eaf1b15841ab93daae4f1b1430c855b1035580e30b972696ab4e2c5aa88270cae580ab88c5fb2e212b06560855519a15e2e1a8978b04e25bd2bc5c02d02ea5b7a56ecadd1b9d57fe31383ef2bfd5e26155978781be4faa1d9c36107665d62a15c293285527f64fe8119139d5e161ba94baaf07150c2bb57818d2a5104b61577f842e084c5d2577d8cc20c22bbcc7c30ffd12e625c8a6a8b8f171c4cf4ced99da1172714c61f1c512b9e08a8ae6aedb50e47505769888e5d960708ee4aec3160cb0b575b839a5dd28c4c58323112c8630b8b20aeaf2c3c08c8d98aea7143c535574f8bf636d2ba6c63b24715d2e31d864eae93275408c8a42ae8b36ac2bb5743ac9629c2a58c21729615b3e34f96ceae53188cb72864e90533de4ade864e8b9f0bdc34f82312d52173c414878aae171b2497850478d160d647544e298436194a707c271069532de00a8e0e89735c2c5348893001e12e433f8e2914de411c1e78a0124ae1b843128a3913da0f7452384df09fa32da823ce2914de29b4b858a690bf64e2c41188570d621a545004e2989721654335867f0c6e1e84a6f86a70d96411cb8e8e290bc95c7616994fea08f003c44992570c4a27b451c94e309fa29b4b858a690d4e4e445238a530aae0f749a487f11046085474d44b98f42537c2b286372e1629a435384b914de538cb1285e309fa0fec2498a53140228e4350971d26524e44523855707ba411ab8ec2d300564fd225cca6d2e3a27b4b858a6914a61a4c25c571d801e224c3129256ae23085c329570b9126496e007925aadf3189c2d95135892e44d27edd2231fb63eb2911d223048a09048f65223a3b6092c91156f78dc21b8c0dc401d8056008c00e801506a65bd2b77c68b0d9a157437356e58fd2398c9b653d181e207049e856e18dc21b9415453fd8ac24ff206dc03f01b55b2e0248b44ad93085c5a45363aebe0ef403744eb8aa2128c2c283dd0b42113c275518b809e137a823d34909424d8a19ac36905fe0cd244dc4a51135410e821918b208d5a2607e81010a8d5a162b084e4aa7b02241689238a087062c8234ce98316060c8214c53a50617149124be199d2314c1b48be0a98b0b4413e40538d3e08c402952b3890e104a936d24b23f649b411f9230a497492c12682432431492e8f2824723a949068418704a31f0f5c2d050ebaa7a5312830d0612482170492550618b8a170c959504ba096061c0c19060a097412c0c5918ea18f431c815505da0ba) (q (ReplayFast.packedGroup 6 0x253c14282812079253e81c828322992526b0e8a4e928b251408a8117150525164f481191399245e36386c9192124561d793b292233c14343868b0a39243e02883f691e3125417048df8012100246ec8d123f648c41208fe691a3234412482431f4123468ea824f1f6923364ee811715dd232e46588cd1e76091c79b48cd8492094483c48cba13645b47a248c7ab4e380a3d4c7a913f122f68de95311f3122ce0fe822491633acc31a48af81c249c2456c8ad234e09247c448ad849e090c7c5488986c20d945e5457b8af62224065485faa5a217c7ad8245220d228e084817690bf217c1238f4e8c6b3f6c45187cb0c69228e7ed824d049e090c7d948a18c3a5a8a44fc61d16c1227630e881a912f039403b488d823258bc9b948858022008c46848818c32257a1a5c01100460d2c409487f8b1e18dca6f86a7111a1782433c4330b611d7634a93968c0b1a4c97144658cfe19d4a2b43b3894214042634349811602240438349069a1b94341854a862f4b2c9b492c284c3113cae74019876600644738085010e23ec44b81b31109006600c8605002200840c081230766098447d8983062e269a130c08b010a021c23288cd2326062c827401980320ecc3ae88671d3e0d4ca488085010e06cc08782611216231c17c888126e5219e43f850911411d7630288fb0766006404280870eba219c0d988a31162227436386191e1a274c10687e7115d219e1d9801900420044087812304c2219a3aec3b3010a021c3ae81b304c2043c00c886791664b123aec0190bf622b2302c3b3003202140108011010e04a40d9888b0c0a21fc44f850f24e9181600880210252232c1d98085010e06cc4458019117a2334478875d134e1b14302881b10ce4dcc42488510fe60bdc9ae88df11b923c604383b3010a004401081290366222c81780190d561472465c8cb00320ecc00880210252021404381b31116269c478887f0a1e227a478c8cd117a188c362860510ce4dcc42487f30cc60bdc9ae830f041a16e41e784c911b923360458085010e119486a48cb876602140438011004204a40d9888b0032232c4b389450c324b12465d2750031225608a92c48ebb22542878964876702e40f481e3076623343ae88cb11cf253c2a98982919b02e40f490371165232e05c81e9206e008c00882231196524400c88cd042617ec4df890e919b52443f380190bea084c4df8910919700642fd85f511961f9c46648db810a022473248d184461f9a459c88111a11d763ae94a6915343ac74b475d8abe008447d80b90eba07a200cc019135d1d761ab875c912f23ec0108011025122364cc956c9113030c04580872a05217e124825121f90066061802500324ca400c80c3004a10e442f4885998e2c7444f487d8d4a1d82409c34f0de91f7633b86810bc1023e1aa834f050d00660478019135d1f6e4ab90c48c8b415c8c2818721b115fe061809191f615da00cc0190fb60c8200cc019018602e406088e70116021403d80210112021c8ce910b0d762234a38857f0c8a092490b922f22ba48ac83d9197245248cc2e080908fb752ec00c80c30172030447380110112008c043979506ea55d433b86bb072a14cc11187cb8492094412791d28a670214008808900460a8c3ed8228876740dc02c4263894a14ca130c3591d3d024e0c39058811f023c0498263110a1a2406180c1003202e4473951b0bca098435286a70c52222447989c5122e0f4c4aa83b30c463e8c3f382ff0c32043c17982990dce153c9b942638126023c13180c1017200440448023010e0bcc3118fa329760e4499a834b84461a042d942638126204c044808704c652ecb13837506960e544da86770d7626f2131c08f0c4e204c06180c104c61d8435187dd0c8a26d47ff4263810a022447989bd06461a7c118826305ee589c1a8835d05560c6c106940884c703041bd8023046e23cc4948917137a0d7c62940939026024a07ad04d218d024e04780930f961f6c131837501e91f6e04280890c4e236a07ac0110046088c07a858d11a51f2e06094bb06f5098e1318093011e030c06080850112021c1c095752eba26d41a786771ffe26f43e586bb072e3a7c12388af1e763df40c28f8c84c7024c04780c100464fd4130c0c10112021ca8d88970d4e55d207ac0850112027679c809d1e6a0a0479d409d85060a147cf4093811e022c042807b0112021c48a88130fb621f447989c5125222a4459946d122e270c1af8f811f923cf47f68fd11ed6098412f826301a611e41da81c701ea027439a93dd089e4fcc04981689167030404480870692222437189769153023c4e286c5125223cc06080890046021c4de82371152245c1a683492c4e1a0c34086e30dca0d4c4698dab0b6622cc30d898f041a155498b48a993860d7c2e28fb68fb7023c40980c100461f6c4b886a31152163c58b48a9a8da24540608023046e23c404480871152394448548f191e206049c18949134e186c4859627118d23c63628e0b1c2a387c18a88f0929302140438f310112021c485834d06921a0c17a86e526e636ac4a44971811e030c06089710c8a26e6311864e936b03040618645004608dc4dc900692e303044da47db811e204c060832d12e2270c3ed89b58c4626d23edc7db137226ea4e1c089010e3f2c7f58f82937317143e549b58b1e1a942f389779e0e) (ReplayFast.packedGroup 6 0x1ce43d889e9139a408c57783950c6640d2119d45b202e05ec80f8315046605ec80f80032062002c80c801b139a0c64811416782ce40b2119c233204602f40bd901f00262f3a119c17b203e1df4815945b202e015c15982cb058a40d481085cb01024f2ca79417b800640c42ed82cd20420b5481a808105660b1c8118c3f28b6405c02b82d3204e073439c817b2d8207de00590190efa40ac291854308b240b20f9c48f2f0507860019031001640640148083205a05b624781678a864ee2002c01b004203343774003804e000c80f93f7204e000c80f886d204630fca2d9017039e009c11c800527e9000ea2d901700060c540f0902680072734811877d2056059c81a85cb02da516c80b81cf09e60acc0778995000651520f0c9cd20461df48158167206a172c0b68565204a0e541c087e9065105b63be902b28b6405c07782c50592408481383150ede25b20b3c9cd2046516c80b81cf0efa40ac279800b20320acc07782cb0bbe059ca2a816d062a406c813839901d20dec0b781e082cf002c80c8029004e0204041902102ce40b20b6c9cd20460b2c2ef945b202e073c3be902b09e60acc0778f1528aa052cabe83151e5a293c8134167892209f40ba93b880171df4815945b202e015c159807f038e0db480f8573204607dc61f85bb001640c4279847f0e721f346138407082e0ebc814824527363cb2005c57303ee0db4a2d81611b221df4815800b08f240b44e485e68017002c81a8167204e1bfc0108573204607cc00d8c3f0466032ca2d9017038e01fc02b82b301de52a49f38383065a05b429183b882cf15cc811836d203e516c80b831502cd15ce00590350036008416586090467002c245903483ef002c81a848b0efa40aca2d9017001640d481181f303ee0db480f8315204e1d6481884f30042006c0658c3f038e0acc03f805704661ce440c80292c861ba42b985230a5a33ba3acc0210036541c0654233a8b6405c1b6901f03ee0c54813902303e6002c81a877d2056006c010847708fe032ca83903083ef408c0f9836d203e1df481581f7134639920fbd02302ce409c61f800b206a516c80b81c700fe1df481582b301de006c010945509e640c4a838e2e82cf07cc61f836d203e009c0fb8e1f02ce339c81041f78036008423b80cb01ce39920f9cc3f001640d41b6901f28b6405c0e3877d205603bc01480c905ae0b448139021062a0cc43ac8dab1c3d002e1b6901f03da002c064877d20560db480f945b202e071c07782c50592408481381f306620c5458b886b20621dac9f38eaf02d9002e3be902b06da407c2e5945b202e03bc00d80210016033461f89950196408c18a8489090a409c8129031205a0e5466b81f680170db480f800b03db2734811400ba8b6405c1b6901f0016409418a90270efa40ac24081c7056601fc02b949b102e172cab8400b8efa40ac240945b202e071c159807f00ae1ce43e6949b0ee20db480f85cb01de4dbc11989cd001607b48118403203a105c03588b51e5926563be902b28b6405c077801b004203340658489090a40c476e902c86db382c013823882cf516c80b807f038e03bc1598057293608d4a5493e71dae0db40b3901b070a265270fd45b202e01fc0e380ef0566015ca4d823529524f9c73483311322060476b838503ca406a705d45b0efa058470582d50bb5382e6c887dd0bc219fc08645d98212042c2ec477d8efa407c010945b202e382c18a90271c3e3cb47288e9f0eda408a74fce1f1ccb09147964e5185920914811477d9c3e3cb4013898b0ef9387e01489189c2b516c80b801b0042398c07690271d8e0c5480f4e0b890e00a4994843b1e5a382c3bec77d2045382ea2d901701de00a470582cb058e0b241629035203e409c8109329087240cc2e194f30ee210ec3a48f2d27f23ae23b7c76f29e5382e010876c90db0b1c2ed477d84a240ca3acc759046a1df40f9831510da0b7c4c84bcf848a2f3a701c523277136ae0b684790a4633be9dc902c8bbf006c01080cd290517662ec85df0d09339e196827c85670acc15785db804e4fd22ebc5d70bb50ace80f801b058240d424582b28c670e043748632962f0b0427985cb162d293e16b805d01ca0e5452791e10701331e1659482995303540ab806c84cf0af41334ca581ce01da628c20704f9313e21c92b2987f036406b901b13a63cb2615c43911dd309e279840497c312647634bcfa60e3cb25bece792039274e81987ad13a6407258ec43b21a64bda09ec43b054100162dd82cd20420b1c81182d5206a015c1579427102e18cc06486e90de215f481840038006001409e4b1784661dbca7d4aef872a309a527c01920650ae604082bb28490ace15982b92046507c8104a25891630aa50bc3c31231282656493ba93d3171481949e7a03a093481149a388fe268c8184071802601c24e9c24d204656bc81249cd848e40ca4d1c479205a022c4d149c9890253ac81a4243a066090c3d1901c938b5c049c796a89387032c4dfc4891d29245e3628916937b27bc4ddc621147526d630e89e6934f410c866498f97c232a41af8c3e930730ec673835f194925de4bb8bdf06d231424bbc36506c22f324b8cbe106ca0d845e749678f52285c51247a98f5228224b2d1c11f1e053c89f495fac1233ba444c88917ba0da46274957829e05540ab90b0929f))) (q (ReplayFast.packedGroup 6 0xf5c6af46b981d61ae2237c56108dd221e0df8886939b00d44e64fb186ae5ad2145c61b0515226e2a9889a9f3f17eca5847cb8f96488a7b7c0271edd394e1ab8e528f771eec3d04f198ab23c627cec245282d3d0e23c95548ff710e47a1466b8cd61fea7cdc1ff2b1d3e5e067959c836b0bb40da49b1829226c24d5c4e9135525fe0c1897e9afb00946be4f5d8c4a3d72790c55d1e413e1622294da9f0701f48224f818c4a5daa749c1fb1d253df636395d69a7f0d4c69f4f7b8c4a27027bbc6172e253dce30e93209edf004c99148bf8d3222fa7b6c6172e293dae30f95c68f77547c3dd4f6582925dc26bec0111af93d761aa977288e70d3c239466d8abe19b27a2c3bb078a13927a1c48714f53cf61a796de9e77089411481fb2dc13ce606e8ee49e6f10cc1504f3581ba55a2797c04d26f93cb60918127009e4d4278ac1c72c913c161419652922b0e443734737883624520e8c1d10de21cda3fdc6730d0219e43fd4ee38242047cacb4edd85a608ea400c8010f4117b62f68d349daf2bbc156488f8abe223a763c625208d20f61af8e648ba717dc2e945418d0619d4b5f8541107931ee34f8c7a9d7308dca1a85930b653abe3278e791d53578c2f24e958aea3a5274fc62505da2bbcbb94e838d4a58b4a8d84612ab52c56adf8b152605174e35083ff0ba5399617f94b29ca315540b2858a9c3f043cb984e158b065b3a705c6892a8d370e32583a69b8318949964dab8bee08c49234c598d9a12ac7108c588ddf0d543774d71ae4208f41a240638232018a22ed4e5079e1174428801f109d359e04a855b25ba0a3a2cbc59704f928ae15682a306a25312505ca0b145314148744a0b941614242878d02941728a42808a2a8a1b14346838a470a0e361a4a7ca0b129e40ea6b2ceed2b550f1ebc783c699df04d418f4ce78402335e11d82d30689331eb00937a98970df49434c3fa36a45740a58fb4984f485c19892249497292c3824be1840a5ce25e7c6951c652e861ba8a4b2d7d2df610b8b1d90961b5c411879516392d3e30f821b103e1e3458ed77d0b452c5e9ad81ec95df08941148625296d2ba637f84972eb9299e0a98e06910f05444434a4f8bda1a44a214a4b874a0e8c89a8702941702344a7914b0512459a4f4c08d050623e2466c3c726512006169837a8fff233408c81151495144e2ac95f28167144c3ff88010f861d9c20080b50166076a4f3c47f09d21004bbc851293a7312c38249cd884e19a4a2f8ca88e7b03cc39e49c988f64fb244ac04d009206ea3fcc0b903cd1f8e226975d06891f3e30e86191bfd0b361aa82cc8ea7419c23391c68ccb011c5a744f981fa05e2237cdbd1ae21d4c2378df50a2e34b2237cdf3162215742a786e509fa11bc3f18dd30c32377c22784a51bde161c1ff869d0f9e14d40b08165193e30d409a84f90ff21ff4419861304b24cd417a86648ff70f1c20847cf87fe20243e7806b0bee10c23f1c4fd14ce5d0c53b84a511361fec9c0446f9be6135c2ae854f0dc21864a6696bd1bd20f5c23785850fc620842fe918e8ea737cc2ae8b11112a35c4ba18a670ea6296a44acd710c32153c27e88949347534c0f291c0932b359c3108ba292db1244a824967974237d24b2c96512ce3e3412091b292cf092c11f8f8a92cb46a47c48245234d24de3128e8291df0d0ca8048b58c3a185c6b2486d8c2e518a435c3752d9920661ee89368b430f742d0481783aa370a3d8c029002e048a3d4c117022a2ba23b5d5910ed6143c6c3477daea636523b8c08b091e032a0f0c1e1213641dc140908e8edf1b8c1d1476bab2236ea39cc73914dd1d667cb8759217605547b44759829e05247a947399b82291a377c2ed074518ce80690110de23fba304d12b12c9177e31080950ab658122edc3e909c619fcaa645cb8c5221ea2b9c25f0669150e280836c88b31584270843f2d09100e2fd8c2c8773083474d436d89420f742ab84c486330bdc460885125a50b3631296ee857317ec6f442b386a61b3c3458ea884870b5c0654233824e32b20b8c0d902e107de3d4896706ca0da450541ed86ae0e9a0f0c1e124ba0a148f641e185120a0c8f14167882e23ba09ec5bb2565000e819813d00060944796413da04640cc0018f2d0492093c5be901e80bb081411b400380ba40cc00c8003206a059c073813d20460b2c31c80ca827b039c00190352066006402e848b0279059e8198167000640d400c805d03c2001481141e1939a407a0bdc045260d059e0018f79206904f606582d5048e407a001d033000616ec2e0902b01ce2c72001c003203e273412190228007000c81995bd2b66279a001c13d2056120481992f52052106c1d784032846016c31489d32036000c2f2816728e2405c73c8201275a07048119021204e30fc15c41678c5204f40b385e482e30adca124167a0663294073801917c2279a09ec0e70279006e21f849c8017108c9d9400581da331a001c0290efa40ac0059019000611dc23f847902ce40c2001c17b203e000c818877d2056006c61f80052046032470a82cb058a15dc81a90210b9653cc8c881f68037516c80b80032062002c80c801b004207840e081cd2036409c76f80bd019215f42bb837702e2079a0f0c17b203e08cc81381e1059207b20f0c1e128b6405c0bd901f204a08cc813877d2056000c81880570566) (q (ReplayFast.packedGroup 6 0x344600793a89a1f003c69f4a1b801e286a685c00f1bb531560078c549a13003cb6a4d05801e5662681c00f299533fe007952499eb003ca084cf3801e4f4a678c00f280133b60079402991f003c78f4c6b801e3bba632c00f1dbd31760078e2e96c7003c7314747801e1d1a590c00f26b5032e00780ca805b003c0164b1f801e4b2256bc00f259d1956b7986971a4a2b5c679861d07ba195256bc4a119ee1a5cb7991852d29267631287ba92835c7c38149398c3234c2421c61f108524c6af79496913f07541c647eb99e634643f58d109087086c81c483b9a261284694861710750cceb9e833290772b5c8c296332879202e6a08b648fb7546468943339a0e0ccc69287db2de62b5c3f88655a30a50f432a8efd1a551fc630e861719f90cce69283330d2e5bcc56b87f086670ccc692855f0d9618941ac86e707e25bcc28c8ad71e2d1fc65b4861f230a2124a1e93051042086c25d47e583aa0454aa847db8ab22b3238dc7971cc91ab610b858305ee585cb104551a0b656fa251c5510946045c7e58b1e8bdb09f4a6282cf0e0516fe3dd8d1e8a87187c44f44eb8b0e16fa199c33319ea316c6788cf919fa185c2a8918510924d747a443338666150c6828d091a1a13ac808844f0aa61f6c3f445bf85fe1a7c41d8e9d106a24e22a1c00f0666155c2a183dd0b7e17b44998d210d5a347c48092570f4213f4312835d16ce1c6c2628663219d1c6e3f888232d351ab62f68d2107ba155c2f88b208bdb0f7430e91a48b7f31843f58c688a873474251854329be15949768d308a87347425185571a5e34c42c3854320221fa22a1c44f0c324614a744333866633c467a855119f233fc67e8617232617ec7854531a7c20aa2275c4a51a050cce8c283331a3a3414691861d0aae21243f785431a210cce4ce855318ba18741998d0d1262343c227858525a2097c5b18c650c4a1eec68543338666537c2b284a307ba18742a9918509d6113c35685311282202c3dd88370c4a49845b744eb9a7636243f243338946461427585ed1a7634dc2c2844f0c3a154c968967d11020ccc2df871a8fb718a4b3e45ed8c3a461435685ec89d7128c1ee861d0aa64614635844f0b0a13ac9c587db0aca207441186290e022014418868d2e4a184c199884298d746148c48d348fb7113c3ed4c65a30a33b262ec553133a46146848d33094634c430c844f11024bb42b294df1a5e1a442c38c8f2c0d26766328c6b18c231741ee861d22ee1f923f5c44f0aa60f7425194e309fa56243f887eb106e20144ce94690a61464e3498cf28d5b161422784a307ba155ca1e8b211102573c3568c8e9e1746148c98f0aa34f0d541d551a5ac661f928c9c50119e5464695892ad0a5a46928c7c3532a5d0b8e68782e31a651686182812286db1684b27836ca31b0dd43d040e381c618d28c2c6c51a5145de62f850118b945d636392eaa2e751fcb3050c9822e43228b6d20f201a09049264649869e1924a705169822a4e2287ed0fd1ea20904878516787061dba27bc13505ee13da8a5c55d25e54446b969110a28f3d8c11f8f6092cb25948b48157029a252c11f8f62a28309048ad48ad915a46c47cc8241237544fe45e818b119544ce2918168901b0bdc406512d86b20a92895c6c525e143b630c8e32a0c341848bb50eb815e01b2874c4db2c7143561258fbe9bf341848ba4ba1869e0dd4b6e8ba095f32be46fc85fd1a6d2be62fb85f11a651f762b3816515f119f634086770cfa1a0c2f396b10fb93f261678fc8861753b4185865d0cc658a2869d367219b19cc2da50c78ac2139a795c6730cea145c7954ab395660c7a862c59303f216ca3edd38b26822672322c6450fb542c65828af90ace2c42820c08701951916322818b03064102857c0b900e5426e0d980592731423e140906ca0f31c041c1504f80fa020c827506786a20d123a9c75323993f063498fc08ed74b2427247398ed61ce2830d06109e613b49505061a54613bc95243e1898200f41f05059abd60aa2259c6cd0d0a12c625984b100593fd633f8ff4a0af1354987504d809208a2823c6c30d9232ba822d2212025410e0a791b6a07b40f40e381c1039a463281ed03d037e07248a0503da26644b281cc5590232559281ac17509660432819c0892b9540c65f68c2f07fe305a2d2c583042e169229dc53b1bd140bea5786aea05b0dd4815c34f068940a60958f20a04f1b0c98b5025a53e468c91850238e0644d43825021836654449e4501fadae34aa80ed4ed0615406e10d8a4ea033020403e9086a00f189c80389432995405e27484ed22e53c46247939d005251226fecf111766186c6fe50118aca4bb22d2c5f10b49238e1ac8b0e80a7238ca3380528f670d7c3d988e2a0131a442fa86b0955b0cac8e04a0d955a04545064a2baeca28aa7a3c14d1e8d401e80385b0929358744a4811515e9401e79182210b7124d64a1893495272a4c08c8bc68f531ea408c8a449fff54ac44c4ff5821a565a7f6d2d528253fae876805f228d3f6e451935f02ed360617c8f769563143c6a24a0f8c2e360215fc2bf1562045c4e842bf8232045450742bb857e0aec90b4fcd83065d627e5d47f0619260e19188c692ef25dc4c14fc98cee19bc33e868318a1041608294709f8b05dc2a544f5894a159c27a4fc18d2a1a3c6104fbd89861a846224fb39b96) (ReplayFast.packedGroup 6 0x4c1f791351a721a2400c85b10cfe19e43398a32a36f1b1440d97272e3128ae4a18a2b0b7146ce08f9684a3532e0477e4f039e06155c2fa8d6aa34b17d46f75193846e5ce4aee518b817a4faa38bc6b310a21e34b2d87169e0717d46ca4c818d9232020bfc17f1e051c5e38b84c4a31314048c48d531b72186481c5189ad0e2baa8bbcf272b6a2144ac08d4a95bf2c2c0ea8a6a95172a2c3108adea2ab133c3424e758bfe39d289cc113025544de64282a8a26b00642dc85b3219f0fbc76f41fd8d0207f2864d669273616e20fec1fd0b65420e099801920b721ec35c86eea09b4d64ae9504186c21bda671c3e31a15328669a85fb0bea338cb858ca0844f00ac00b82269bf717ec6fd50238bf617d46f14337866e364a29dc53b1b95406e4b5848f1f8937ee2fa8dfa9ae717d46b9477d8bea1df27f4c4e1087e1392405c5fb0bfe202a7e2c4ab0aba3a8e7e280fd0a953a7e00c8b212e96032a6e7cdcf0de23fa412791fc9b9f3f7c12791f09af30d5474f4d678d56147a69ac5fb1d2134be34586cd09561a1268cd62b1b9d345e00b845e88b319fc771845899ef126467b459d8f9e16746bc4cf999f217ec6c94cfb9b3633e62fd965c99ef126c0654c678dc6193a62cc63b01952fa62f285e309264afa5b2c2a5209a0aa2556d18b09c129fe2fd8d2494673c8c272433794d20cdc64b4a278c42359a4f2d493271e3a8a3f8c11f001d1ece36186c51bfd192637084de8c8329fc2ad8b608c1f0c9c94d45bf828a4f42275c6e10c9d117622e80e31a5911766318f9f1a490cee68d85671a250cde28790c882cb0da496a944f107e15940b28336866722a43d9856502cb05844b540e38666117455686a30d161b2c0b2834f06ea5e5443580f926da1e8411d96eb0aba0b3462c86491d62038c06541658666117455685bf02ca13ac11294bb0d463a5459084ab0d161b2ca71833b0f425c74458433b8aba12ac3458ed91fb618d42a594db2bbd059622e919d08ba538c2df84eb02ca1174b748333155a1a8c69282250d16516c4f296c505ee1e443c588230f2e56fc19d85850c824db43d086291a3e345c3078cfa8c831b2c1bb839511625c7411d94df266211920b2cbc316522a5c8118beb17d22f9c5f882f904be0592275c33308ba2ab43128a33059a349451387f109d516fe19986cb1d8e0164199868b155a1b2c22e86a31d8e52ec11285bf09563a543208b2129b618d4b8e87a11db1279659489e516ce2d945b68b61042e04d422791548b7f1b2c1998ec70ac234948c28c6316d2346c6898bed1a525dfc67b82f90d4216fa62fc8d9001d2ab62c6845c949f1e34ba344eba30a33dc6938d1b17da344c6948553089e12942754a33a9be15fc3dd4a27944e2f0a518c57713a5289e8c28c5f18c2319c3edc4a50d5916fe12f85850c3e498422788352e6e582a22ecd2b0fb611741ba87a11a4a2fb469382f7042e293a22ecd250fe228c469287db066611746318b691a362fb4513821b095615740b0942f0a9620d42248ef71a511176a5d8333059a1894630845d0b7d289e17f8b690436289c9a18846946328c42a98cf694632fb434a9185203e3bf2513cb692036349a19dca311a3234d49a194b2818f1a2c0634165889e12940b2833b0a691f6e3ed8a27146528be763805892731fc449c8cf888bb160c348845c944f1f6c51797110c3a289a405c5f51a5d1f6e3ed8cb303aa06040f2901f0a3e2ab23edc80b200e0ccc3658ec71a4a016469586cb1d8e407c5b48c63208221443ed50418f1a44da789c5851e25202e56686cb06663b1c40585438a8641045b5480ba03e0ccc69286cb1d8e461440d88511a564b4c40550418c4233e24a7c94f029e0272635cc6b054540ce40e883127fd3cb6b448f2c9def097c77b5023952e15545f55007959a156c67b4f89a98a0aa278fc1df0aee3d240b98fc69d57252c75591af029e44e2755c94b1f113a761cc8f1e89ef129427b46418d461b2c1ab85610d165a14320902303791906b4288d9196e0d5c2b096d30d16077c81981bb0c821a8c36593990aea3cf469d86432b0a0c1c75546418d461a2c36587e91d3a5b9c320900726b24daa819c6a30d96408e0258ff4a023235c69d494192821c12803cf2127313fd6ac283f489ef1a8427b4fcba756050a466d78f119934562ba8706930f0dd4bca8fb1130e241c567cd310e05261e1ba97951f6234c4897892d89121c1a41dc37512825afa3b5c7030cee40b234bcebf02f20c144c346558d2638ca199cd070caa58cc34b8655066620ec3b547eb8be2586a3b5c697230a345467c8acf094224e4a2843338caa1a1c199888f0caa349434b833300b2461431287f10fd61284b4a892d0f762df42f88d26801f003c3b54f49801e40ca79ec00f208112ce00784b28963003c2584f2f801e3fd25d0c00f17413c8e0078f2e9e3f003c8114f1b801e401a78bc00f1e7924d600789349dc7003c77146b9801e1ae2525c00f14951dc600787709e17003cacb4b17801e2c5a77dc00f281528260078a08800b003c0024243801e090a4e1c00f13853bbe007978a9dbf003c791457b801e15ea74ec00f2481399600796e49cc7003cb944e2f801e566a6edc00f27f93626007974c9a83003ca9e4d3f801e5bd269dc00f210534de00792389a67003c77d4d31801e3c6a68ec00f2269)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59422e82b9062f2a4481142b988ba059405586ab0572102431180bb07d2176c41485932df613f419481e51002165426c84451dda51c46568a2323764d54a4c42b988ba059415c80ab2046006405d83e90936126433985932df634ec381891903c61b946e140ab82ca02ac7818aa30efa165402c85f5062d02ae22e849b15460594ac980ab0efa05942ca86b310a2117420484990d56519419185f515163bf440d86c51e0239142338d7a862f300418b8efc812741746748093230d2a8e2048add00b20ae43658cfb0abe153c0b285950efa17d448b8aa295bb0ae400c845d0812188c24c849b1a761a2456e847329c2158c29c8d310e0d2b760b2877d0bea564c2ca8c0115472a2c77e45958d222eda15cc45d05721024548859502ca4692548c6230032158405d83e9146619fc8d98ede95172dec5bb861b1af516560b2877d0b29178eb0a8dcc8b2b059478197628813059481142b9881211742f185db09fa0ae40b28e310b29178e15c81651bf50ae6204816508ba0ae427e90230bb702ec1f485db0b262104b7d42b98bc6117420483e92df602ec2c9816524ee24642a782b89233188c400ca330445178e0b28d3524ee0ae222cc6c51be51026204816508b2564c2ca45df82ea5cba2cacb812e7e17d4700445982ca49dcac982b9ab6a17d415c431796f60c5a204c1650ef9100e33c837125ea553215cca8b16f646dc6bd416588ba177c204816500b2328c31b86a70032200422c85e282cb1174204946b02ca177c02c8c470ac22a8cba78509140229a47898a6c82cb177c02c845d081251acb498c470ac230942ca82b908061a5435988510f4a213c0b2833515ba097c551459588061a5435988510f1a2a4464b8f1317a110262ca801924b633e42ca87a10bbe016431b845d19460dec40082c90bca102448c843915fd165661c87e7041a177c02c85950a9e42642388cbb0d9a2d4c17b8de519f622244e28a1899f7188c3449352987333e461c4b59ace22d6265dcbfd0aae302a5e8c21b16a6524c5e84c398bbe016422e8c3906fa25dc15c86ab044a0c8c96b886f250e18a42228dce987300642ef805918ea1654238854f08ba12641ab86ab00322c840658cbb0afa18ecb4885450cea19fc61c85e299770d5c35580191642032c31d85e518730b4c553c3270745165661c85df00b2117400c8aa724b61a9c31b87a110020dec2f185e50592165467c95e912322bfe35583232dd92a9e61c85df00b2311c65d9717154e1f9c1068a191bca0b7c36b92f10f2a5b0c57f4aa7954e33ea61cc45d194630e431180190bbe016463a84991d3d32ee61c87e70bbe0164ab68fc1041a0f3c6238f272351328e00c89970f4131d605e80bf03be0e0c58b4c39ad26177c02c8c4719f230925d8caa10ab62ff259dc6230b1e219c2f24aff911230d20e8c48303a12a9e67c95b492ef17ec4bb4aa38bf62e92548c5fb1691102e2058576932f0ddc67b4605a6e22e1c30d8d9e8bbf117400c85df28d6496cab687e7079e530c1068d652b261812440c88117ee156c54d48818ab2155c54c46058c0a22045bb89971a964d845c54997932e2a440628a84932f0bdc2658119175e1404a768619172d220659d8b2d165e140479346058c0a0bdcb388b530f2a4d744cb85011546220457f49979a96265c36b4aa382321404001901d012a186c6ac460595462a6c5538a99153a1b1430d860495472a8c608923917ed2a8e08c8003061e0254a76861b18052206362861b1091177e69a96930bbe2a8c5bb88810bf62a245d88b592e4e0bdc3cc87b510a2527c1ae83650f422ed2440c5df154617ec544888105ee4dcc08a89ee954717ec59945df8d56177c19182252b5a2a8cb3882130f2a3aec36b4aa3844a17ecb3b8bff154602548364c259dfa1a5465d45df8bbe17ec42688818d921b143d9918d1945177e61c8cbb0d8a21249ae84fd1b4631d42fd967717fe2a8c2ef8309061e524c12c866305ea043c5e692ff069e309499a81611101368e36285fb2cee40e45514cbbacee3c32653c5fb18751ece2fd87b298eb17ec6064c398bf630e2600c6c90d8a329a5dbc6930d2a306a5bdc6210c322eda18bcd7b062e300240dc7ed103645dc3628da2862f2dec65d831718e946de35991b710a149761768986a26f44dc1524baf8ab204645d74e759a765d7253fd3db0311117673a845d14fe17fc2c796f90d5608345f6901f16a5495e06e82a896d7332cb954a7f8bfe29fa23acfc525fd1176355801908ba496c0c485ff17de1f9c106956d079e401c5b5847497df2fbc5b0861916d92fbe30d862119f92dae8c2931688eb46145948a9708ea2f9a2a1cad50ab6340222ec5ff08ba01642a1900717de461498f85fb2ce22daa5f7c5ff0bf62fba920d29108463f8a5fdc55b0aaa2fea91cc6c508e9488e8628222a2ef45dcb8d52218f161e5c9a64c1596a630528bbc65b09893c9e793866322ed30866108559162130867e086b310a21fb49a48b5318413c9eaa98f26a3fb0c9c84151e387060e9a8f0d47521050c5e12f8316a3a700644ce50dd8d2a0bdc08b850f21b9455634485ad22a938de4788e370e01473606f8e6aa3833bb49d18223096a4c728dec58f2a360eecb534a238bea288a8ddc5f515bd380636186c51c0119262da85b90cfe192249ac627126944d61c786e69467) (ReplayFast.packedGroup 6 0x7e35a884f10a2083410988010fce2cd45928b290d22161c035801f165e0f3c1ff842e94432c9c00786b510a21e34ba3805917810f261e486b510a2215c42d881f0f1a1dd43dc96772aba2ccc16f9303061e263e0a88256879324f45ef432983ae263c1e4800f0d560ca40f291c303aa2a820afc24b02bd263e0eb8bdc879328841ac81d70d565b643f88cbb131e18641e48bf6931f1aac0eb8a21001e0d64b6c87f11976263a510c00f03ae24f4510861917fd2886b888c2c927b161430b8217166d1c5634a96c30e2a08fcb8346b380ee53c4a6d97028b7f51c465641d7801e24f4355832903ae1aca08fc121023e3b7a0ebc1d710021aac3f38329144247e42df922d158739c411d4a2183ae20046b346b3801e1aac35947f186b2158453f88011e360fa44a182210fe124f610697808b7f090411f8fe3112e49aa204c43f2df50c66122926883af1aac194800f16b2075c0f289712385075e0eb8b590812364a0ebc31916b2003c0eb800f0d2a1abc428878d2efe5b0a0ebc6950d5e21443c696c312b200ec25b8181109e1e5c5a58de925b224f42df81d714d10c6600786950d5e21443c6831916b22b0c5104b59801e1a543578851103e2b924c7c6c52b510c6600786950d5e214440f878d06322b945ac431986b2003c35583291842288466783190ac2263c60a4c21801e580a18cc319199d305609a91709803045c7364bd1883a3f9a561cf5515852ede30d861916550c6618c8cc496971b2c7634a818c322a02584c8b9169525c6584967b19b10086010897096f70dd48084af98d9e463a405c80b15f12d963498fbc89eb1a6427a4b3b819e3c121dfc3bf20ad2bfe0148f6e95df01fc8274add867e3f2256bc88d2851050636e86d9055a0504155488d80264f6436e86db0d9e1b3401f80412ccd15662ac888c95471b247284a918d8a3c3a4aec6c312b92a2ebca8d1094670d5c62a456f839615ba517c3551f01288e1638eb890db1b1443649e985b627a239ec1550e7928662ab8f7293cb589c77749a3adba34fa4c7c0fb1f9525de1af8b4a9233185c9c5845d079e153c2734895a5624ae420e9012825b3f1422f812d2035219e3428ac909aa495240dc00f1c651df60a391808d67147494d467d86f233c222ed6c71c65102686e8a68878b00ac1e28ad68807206c60543178912122c83c416585ee2eba055c6930d2a3062007c16508ba100c18b80ab0d5647f422e849b02ca100c05586250d560064191800f1052408c78d80bb002619cc98388c70c9605fe3818b630e01003e355832308ba12640b284030d1602ac3128867001e102416d82992dde14ac0bf8e7b0cfa1e8c22e840307d202ac3128d3902ca312427e86b308dd19f633e88948813003c355832310ce0594ad98408801f117424c80ab0032323c055835108ba126c4338165041a49dc24c84030c4a006489b844d04e213ac3be8f1b07d228cc257800f09be043c27e9678912b25dc650486788ba100c3be880187d25bea3bec165204516763678a2e82cb02ac8e984030d561df40b283590ac21674366852b064e01bc841837c8b3b18949c641658efa117424d840301561894a10816506aa0bb443d859d002a4fac6bc416588ba12640558019191e1df405591d306fa100c312845d284225dc35583231a6a126c934880110ce1b94633862902ca13f444a822903f2091c912489587d601342734867990a189489b8aef0402010c46348018efa02ac8e9837d0806189422e942112ee1aac1919269049a47c23bec4030d9e28bc055845d0932006464783510936189400c913704de33da38bc123005a0f8c007467d8bf635cc30c85f51bed10261be85f5081248942ebc24724d1100e05586ab23fa02ac38b894308ba006478d86ab0646100c11c801309361df4983851d1fc6092491644038806250c34486250b1e55b43f3886725ea19f456b88010c96175c46348018c4a3aba38bc0ab0d5647f438b90228f671894327471788ba12640558019191e117424d8499003202ac38b8c5910011676a628b6482cb0df44bb87b30d560c8c22e816525ae10fc65392810d2a1672400ccf90c4a0d643558323123220048e9889512ee0df493482511fbd225640084eb0932126c3128895045207e4af4926b04a23f8a44ac359002a22545b290b91e7924661528201249521be34a8691186d206e2808c16900310eca8e85e48e2f117424d845d09321c5a2cec59d1df91c5e0558801015611743558019131e3c6c40d801306524c1c093871712e20c141ae945b206a1aac28e873913461d64ba1886e8e2f02ac4c7845d1036006478d801312324fac38b498f931e1aac1948cf90a3a17ec0938a492235263e8f080aa92e30d4401480131a7e09bc06549198efa4694359cfc108ba02ac359884f25aa1aac191837d00323c6c01482e1128608e4009891925ae4de462986290aca178c258897109d6562c2a249718032323a48cc5f508111c5e3f3820d2ada0f3c623891905b61c5c4b891891b3525c66108c149233189448c863b1676319c82c49198d560c8cab6894327ea4bd44634717988e564c38b8a192312279463e47179f821c5c5a98c0a9037006478d80130c4a0d54176887b27d60aa474f844c8a9304ac2a448018c4a006464785db9a62193a204c971131d0ae6337867c82cb25dc62540ab8156)) (q (ReplayFast.packedGroup 6 0x2548344b3190022cc2072c0e505592cc6598801f0d563d740da82ed29e208045d8c3272a452dde34a961f2ce12cc600787e72e2e2ddc27e8b31175219443488695176236e25d4c6b110a21e34b3896a9176219747194b779bca003c35a8851150e2ddcb938ba89bcb5c5c00786b5270e37326f0d671270e40226e7d4412ce12cc65438b3116ee156c34a9561179e043c36392ff17393736109967117623c326e1c7b1025936e65e78c2e9b531b941564a83950659c454d4da384265e02595cb812b512c2630e861f165522e6639862116910f2658488b907913686124921e9b3f0284b2b4d3f9a7e2eaa205c637081524b6245892c9a2b1b2c5908eb11a2935ee8eb8fbb047e3f526bbd0332ab935ceade81ec88171a9ca6e840b0bc135b6b09916a840f1b2c10385ec8c870ddc32145958b2a38ca6b3c625017a0b9c16791369acb1a047974d59973202546ad4d3f93da14245c84d35a36245640a58fac9a2303b424e4cf987fe36aa678cd31164213aa674cdb90a1229b21ead39912b50b8e1ea82e299cb03d42118f32845b0d7c5a641f583ea08b438147118e22437c7c68147227933860a3800299b32b24abf4ccf8aae31f2664c1d5150d328630e86d6911322246504cc5ae82334263bcc77161d329eb09915e89f31b0c3638de08413329c10484f92b89329e27c933498430e041a2405f9842017c7ad45cd81920e022d1c5830b9a4d5c2d143cd8cea19cc1e64ca38d9a54ba25dc84b260a50f441184ba9943327c670835f18690f66bc482a487ab32846d083d507b235da650c3d707b235324ddc61f1375324eac5854c98ef075466f4c598d8e1b2464944598d861162384c7090a8d178e2f18dee98ab14246a94c5198a20a8a625c6cd23b91bb60df81c10dda4f14397477da2521df4807412589b60492163c2c729fd30e621080f493a327441b489de8127024c7994c37aa2e09048a24c258a5a402a610cfeb02a2430a60acda925523fdc4fb4c01a27e217a5fdc23113b9061607a8f33083a412c0018bfb030a43425fdd0e5083a439a5efcf4d047e3d3a35cc56107e1191627583ab0d720e8a02fc05f1ee9024e32282410125263e4c7929a964b2c940994bc9a65629ea4bbc977203d0ea64fc83a892ef5b5c4bb4bc1a45a053c8ae4b5d9f7610647dc4b5996b2170c2e2929696b348a42e09232966f5a84754427785d20e5413b902a966b262c9fb83a6965f2cbcaa08fa9048a47aa597d21f21aa4762593cb27048a4442593d103028e4582592d03720b52b6e8ea907b050a485a54fc377138528865108fbe95334a248b78315245d2a567658245144348f420e924293f302f40f1433b867634b24fbd2a91ff9263e8318fe692ef29bc2838dba92a738b4a0787e88ee74a5c91985c5253d095e3b98256927b1b342af8e0a924f249c2a9855b1609249e56d85551abd2466541855b16e5063636a930305be0632473c4ab03ae0ef42a548db8aaa154c56d44b9897229c2441cc771f9a525242dcbfb1532154c54f4859a9262f223f8cd970aae35b238ac65f0991180e2af8173079517a6044808505551446a788fb4866b254c30183348a1f161c31596ce897f189482f442f9e3629fa1e4c61916810e3647d88e686c7155c5bb413786c604dc18e41d789565d444b5401f83ae29b400f85091b72075e0eb8a01003e075c2848c168653016463e41d78652075c34a801f001e1ac4428878d071a27642658a46871b1b141c6854f179e186451c4329803e143c0eb8695001e0ca42178aea8653007c0eb86950d8a003c35888510f1a0ca41e4854f179e18647aa8ada885f0bdc8b441d7801e007c0eb842f0d2a1ac4428878d0d8a256451c8619179e12fc523442f801e15841c6c6950d6221443c6881f0d8a13f44ac810f09ce5b5c48c83e90431075e007801f03ae1a54358885b0f72213c3cb88510f1a0bdcb6189590292054c18f823f07190f2628885091a2613f497092e48653142434a86b110a21e3440f86c509fa36d44ac810f1231075e50f801f0a12333200fc01f1862007c53681d7003e003c34a86af10a21e347aa8b0c83af0ca40eb800f0d2a1abc427879710a21e3400f83c9001e1c54b38897687930164194c00f0d2a1abc428878d003e1aacb61965f041a0ca446d87f11b2d0ca600786950d5e21443c681d72cbe007c194815f1b3d0ca600786950d5e21443c6884f0f2e2d2c38a815f06ca37fa0ebc00f0d2a1abc428878d003e075cb388b5c83af007c493800f0d2a1abc428878d0d56075c67287f12cbe33220ebc00f0d2a1abc428878d02bf085cb61401f801e1b140eb801f13f21ad4428885b0f021ee40af89e10c360b7c98195a90652273c0c6c18d04260a3a194c1d7003e003c0af89e10d6a21443c680592e8e27da0afc00f03ae007c35a885102be273cb9389fa82bf075c00f88830d8a1aac007893d14061fc465d95a90c3227ea00fc00f085e075c194801f0d6a216c3dc88590e9e21443c683c914fa075444f811502be0c3a217c01f0652075c0078a95164e045410985e8803f0ca40eb8bb7003d0f2635a885b0f72215c3ba842e803f28840078059003e1ad442d87b910ae1dd41e4842f85be4c0c109825702a217a21e4cb2d18022c9200fc00f0792016451086b510b61ee442b877510a21e3400f85e929262c9416f898f2605) (q (ReplayFast.packedGroup 6 0x37166e2841b08523e4a2acc3dd0ab137961099564919b23349944ca380923a345e293c719450dee05e837a9af70d049e048df8e821f0c279847f11be55ea640cc811bca37a411f8d7b09de3d8a6f4cfa709de3d826f2d1d7049609148a4495782aa4aec0a790b482a7450c4ab8de51eca054c7af4de592ae3d1c7a54ddb94e228041b28a1e9b9f483c93d823f2499320664084ef229a45047b34dcda02e41824b2c965165d371ea388107002600a45a44dc5a38a108c7c84db9840218d26d9c64b1cc9369ea7c958a9a974ccc9384bfb97f6273a072c62501c934569008ff1048248da687c85f0efa343c0a481551ece091c7b14d0f964e3efc1238fd68efb1df40a481551ee9340610095bd0545338e91b8ff104924a9a65ad5c109c5039648e80e500ed329e0bc95c4990335ec8f348bd9dba3de49b647118e22017c42f88bd04a2091c0a28f6290bb2174a1d41dd892e0772635d22908fe48ba61dc5f7256d300e1f4811f0b612ffeb90973926d92e3e5c783a4963f19fcaff8b1e873f495c89b42798c461a2413c839e9523161c5484bf789561b343458e212d1d2f3e142925897631b0c3638db28cd719ac9d285b0975f433c08f4ba98456514c6e24b91889e48325c7ced507452e2e0718cb496ef1ec47a249f3951e04544f94b4987ea138a412c58317b519663618c80897712ec32c865b104a169a1b1c36317092cce2ab8cc29663338c6ed4ae18f1a1e945704b0996f61c0a24ac493092a1c1a57acae51e45199e338866695cb00acb084ae1a92a387c14f41b781f64eac0db4abd844a0372557c3270ddd2a969bd8fed1039194e0078aa71502083432986172f02300a264c3dd09912a260718d0095070254a6445fb8d2a17eca20815e9503037400f4a3399e631aa515c21b012a41da498c1171261283e2f88e1491cf166c65348b98aba239a0ebc55d03ad223636580c68cf73cac9c84141a60e2b5c48e8043002a050402086db0cf601142728e59128a1b3c13d8eb71d821b3400b84631d8a38f4233888d1d0e061c570825f155d22769ec8fda90c7125c78f47cf8c4e28aa0e8c2c303a11ea631e8a328edf06043d4450b8aba3cb497f44c5928a187c5244133837a03f49cc40dd8266003c06e84c50c4a40dc7298d3110f513160318abd00c6003c06e80ab00b2325c10c977f205d0cde28584c481bb037419b806315790cde03181330ede018c74883370d2a2ffc5999677179a18845dc433780c61f3c7488e3317520cda3e7c8b90d620be4428878d2d522a944da476f86ea3a4435587a12d2621bc431876f0f9d218e43797051c651dbe34583752f2a0d3c2ae96ef1a2a0c9c3b747cf894e1abc428878d1b9a2a2219bc6c9169104ce007813300c637a4b8887cf141d04ce0998a810c4a0bb419b8ec7059a14ac037835d293a218a19bca83066e5284428881f0d862b9444e8f9f18e122762ab889c95070cdc54081330c4a5284428868f0d862a0c2ce8471103e2b9444e8a391d7a357a572cae51b2d0cde540813315ea2c24031868f066d2c260998a810c4a018c541859d0d1e364c6e58ebd14d104ce54080dd8d5606d47ae832702661bbc99580dd19e52bd617681b51eba3b1c2ce95eb123a11462288756959f02f48f14abdad265c42553c61d2e212a060078063154e2a047148bac9503018c5408aa7954e5284428878d2efe5b0c6164aa79876368c5da4a89970e2a242658b32954b2a247aa8b3295035284428878d15025c42546c64d074d2a1e1ab8aa6950705cc3368a0b0aca19bcab1835d11492a060af8b0894fb39ec31a4a2f88be26f6bc794f89377005c62449b5937a26ec4da4a0b86ae328a49ec3591279246676f8d2e910315740ba88e68caf1b0c3628dc6823f19fc08f96848b9f1aac39c447588ea4bfc9a883bd0259165687d911304963d6a1d5cf39075511661f683e51a1d018e2e78063003e1654313868908b24cbc7ae893b035a28ba2e7c0630b2a007c92e84598fce11640da459580c6007c2ca83570d56173a2cac7e70cae11c40318059122e003cb8b85948caf018c2af801f0d9a33ea2e7c561100229fa22cc87b0807122c22640639662003c3f380632e1a100c4408bf718221b1487644038fce007c2018f5d187a1162201c7e71662018cb86800f0806373c48c440396621f9c49d823900c6352c00795f70b9e100c00f8751093612643398ace8807100c5988a0a8b9f56b46a78af5171e36e46d34403803e100c7ae8c3d0fce116649d82ed04721aac5d84403801e1f9c59880632e1a1abc428878d1506003c20186af10a21e34b3897271715100e5bb8b7280c7018c59884590805018e3f3893b0472007c355806305da3d7461e8bb0898b046426240639662116444087e7001e5c3c03144c5a9ae58f4357406380c6214435786570d222ebc55240638f1a1fb403184c5157a29f222cc7e7127608e400f8459001e1a5435888510f1a0bdc9c481192ce2173c1768f5d187a18d22e7ca811519116659887e7127608e400f84590b9e2e4400786ab150e0bb47ae94f10a322cba543cb770d2a1abc428878d09962a1a5c8c75109365bec24c86731dca3d74567cb7b1f462b3a2e7cb31003e003c35585012de61f9c3a8849b2df612642c086731dca3d745bd87030c522e442e78db688b32cc4ac98459001e2f3a6dcc2310426) (ReplayFast.packedGroup 6 0x11c499d922888e306fc03f805b090205c216bc03105960b5c90c81bb244911b61de8045088255e21d7c03921fe0354334873d245e489c4cc92fd2452148c21088868603148c97e4227942e48a20ddc0d912e906be4d593bd1c0d06a60078a4c834f10949184035806a32a20cdd2f51f6905ae90b8b3b243104ee97a9226808f531c9184039926e00e48da81a9034e39bc7688ecd1cf6231a01cd2310336011c83d8937030211c491385c7082e089c0878031007248a41d7813b245a3e147da8f9710ca1c7413f87c3276648cc32581bb243100e683d80d10072060420b832500623b3c21c843b267648b47da85231f2e273438e871f245e02dca1c94f50132465c23681bf02d605a41809372808f011c49b419b81f6066a023c047278e385c7668ed1035d066e8ae922b033604ec916419b8b8e105c0188f8508723ed49148a79028e267c83d87c9118e2374992819b142929e62e384392452089c279922f091233ac2be4a658faa0abc065413b89fa089c09d4a3f9f6a00c47cb88c711ba285483d44718b8e089c21f8a3e8337066c2384a3fa45a04ee35f873880131f0c3a08401001204ea49bc227024d1af649b8e0c8c8b0bdc91089588b8f171c113850d2459171e28d82278f52089c91385c70c8a0a8424e9271091648bc79086bd1f0a530419d87e90a3d1af69179229245a10642748d128c8b089c2e3922b244e00c4322907b08ce28e2322c2270d7a4d4432287a9008e39ac5a58b4492e75b4452846bd844e489c2e38f850a2e3ed4918824f23aa48ac0188ecd001e28fc53c8467089e41ec6518a648b8f562c2e3922d1f0a3ed41139231049e47540268e3d1c39191601885792e8648ba2e3c22709fa4d4429542278f523cdc322844109b6089a28ad7790a29089e11385c68c8b1ea479b84db093a122c2e3d2310d7e17945ac800f1bd911c678a919688a7108427781478b8e3e5a018c1471f6a114c23891b50f5200c40f141d18c9648620a1d5e3245100c60188471236a19143fd9233246200640a1907b028e3ed4067805500fa11c48da8b59118e39f491281d1245e51341748c648c8b11c48da848b14f500c60a38439087e00c4113c64b118d06ee1418289242e37a48ea4031a44e48a49188181028641ec0a38fb50062033c91987370f8a50e404c809708ce09fc468922b1c7a089cac541479d6611c48da81471cde43fa080c1270246040426f4147a45a4bd49138471236a1ea408784c12616389c4b990c7028e157c0cc9197037648ac0458485164219120ddd22d028641ec2338d43156214b46b7922f26321af20a3c10f08e246d4916814922ba4c2c3d4897302864eac0dd414388e246d46fc81a521fe051c23891b51bf2065c0d281ab035a036c5928142828f3ed40a38bc095eb50dc57a4df988e246d43d481e288e31ea42388fb51bf245740a28aab21fd37e62388fb51b031ea4740947088e301940e9847099d7467428e4bc1a8b64572229d22d178205542294ccfa8e2457265dcfb5245230fe2119230966710a4918491f885648c23f8c1c5038648bc51292248f5303b490c80e71f3a3ed236fc1bf0382465c9d5915c88e330fc0a8845381f643fa1b1d0c508a50c961b18325166609fcac980590fe23a4466743258dbe11c436695930a9e33ec32983248dbf153cac984710d9a33ec192854f2b260d5c23886cd0dbe383448f46df88e2564c36f8ceb0032247c65d82f7111e333c6c0835d06d242643d4936c9b031fc41b1821b04be388a675c363043609fcac980590fe23604667436386c6153c23886cd2b261f84675891e9b9b0374a494ceb8ca632ec1928063197308347464b33966632e2667cccf18e12e3e1938b8e995743ec7ad8241220d13fe27f954a8ddb1bb4398435f803e33ac620835f19551b2636486d70f562ee410692f11c4a0b6c12c8e8e99030d5489b4ac586ea21ec245975c939309bc15447158042032c0bc826f1f8d0c361868ac50f26169c3f987148e6b1884424472d95520464609446b99022cba234cdcd1bf10b761098b7e84b7380c0b441d98e5a11a4235847b0106034476d873503b2083c12d82dd25bd1c9e1d8846713921c9c04c4ebd8912032a086c67f0d02043275cc1351d713aee20b92b29d73105c959945b22f93a3e312912c9cef00547474e33810239da5d9c5230af1149e58b81df0195090e10b8213176504fe00b80250d9e1b2c719852700de04fc9d88e4d048650fa719c6cb0d9e01cc05f93af18952c6636b8b191c653adea598d12907f1a6c18d95fd107d2ace17b8231156659c2758d3a31d5f163c35296a71e0e032416a93292c593a7e09a8d12992b186c64a40dd841a0372645c61b04be322ca4a4e9185be15c2746c00f2f0115c6109828b0ae25d1a743c011215d220e3dc87950f56220a4f2c22113c9087e110821f005939b607895769ccb3f7c91282492515396672c8e65200a091c7dd4e6584a209149234e59a4f23f54124921c93a327444e74e519fe639441288249243539467e882471f6d3916311964d08be044c24887069c7b55342c8958a9c63016c0418479284938a60de81b901fa543a70fcadf19b538569379235048a3fba5c3c213170d2706028804b13810f562b092ff097a431c25783d49c030894bbf91fa9bff3b8cb424dfb9fca14b47bf4df7882230526f4c05924c5)))) (q (q (ReplayFast.packedGroup 6 0x25e20f9230800348bc3d48001082e49c2000c00b244a0b0c0e180b3245a006c9158083007243fc0008fb500aa00cc06a8007a78632a2000c001244e48bc3d4848908821272000c00b244a0b0c0e180b3245a006c9158083007243fc01883cf098200d47da80070002016c91480d120f6025c61e90c7087624ba068c4670e55001e00d922b010602cc916800b244a070c16180351f6a00e487f8007012e41ec06884672eda52a204bc41729e1001e00d922b010602cc916800b244a070c16180351f6a48bc00380d101b241ec90c9231012e1ef43e18737245210ec4574097803648ac1d8803921fe0f842cf8e5f23a9001e00d922b0106070c16180351f6a0ec401c90ff098200f4018942529523bc439f87c128661d8c1ef846720f600fc61e80db030209fc0dd8e072432001ca0a8267242d00d602a842701aa4f0c01a400b816648b4917801b245600e487f87a9091233cc90b800b244e00f426083b1012e3ed402a842701aa00d438f945d0f7e0f7c233907b010a317491986df1c65025e01c90ff016648b40059227098248bc00d922b00621ea404b9233255e317483d808708ce1cac08ec0f3232d025e01c90ff0016489c01e922f0f52122467992170166074c00d922b057a025c5b18087010a465c0d989a720f621e42338870812f485c15e801b2456182c314803921fe48b491384c12462109404b9229087613ac2738d0c812f1cdc2e086308017066c059922d001610840a1400b81aa00e487f8033245e1ea42448cf3016648b4654871f2872047483d818b012e2b6c0059230823b1c743bb945d01aa01543d4848919e6485c1ae801b010a5acc62e8ebd16c609fc91994bf055e48647198269276a06fc42340b3a45e02cc3d49270816f034406a851120f502ce21f801b245602cc914847900b6020c01887a9244e12242228fb52462035476994c700322d6438e87f114c902ce3d4849329ed02be6c0915c8037006c8da80b31856171a00dc01b244e02cc01887a91d9a3b4408e907b090a1fec53d9229088a016c7da9231016e0abc0b492332bd22d6439b848113423b4c057816682d312143238b070ea9059e7da9423284a035c90c8e5f11a102de059848514f6105c3fd92290036489c045803921fe00c43d487711a6639fc9178c6b232e457427980f3016e55ea08ec0b300360474759808b03b1047600d9227007243fc01893ab22ba03c40f9922f023a48a4635957b09e61d2c3e68e5d083648c208ecc2b0165033eabd84f3016f1d2c3e68e5c8037006c059c039019e41ec0b3803f02d202cc913843707e502ce0b6818102d20f0c24680b3232e047491781cb007243fc079922d0062381c39d80b704b505b6067907b02ce00fc3d493ea82d3033c83d8167007e1ea49f5811d245e48b491484e918d600e487f80b3232e03cc0188181035e489c2b78523246225b45ac85e514ad059e08e922f019e41ec91684491d9a3b447da862f01ae035490c91b52d22397c914842102ce06b40d58e7a82cf13a401c90ff00625d945409227098214544d5411d823a005c089411da95a489c247803921fe02cc8cb80f3019e41ec91680310f524fac0c08e070e7602dca238aff0a4605a40e38cce8167033c83d87a9090a02cc0c087548167047429f803925fe3b443d480cf20f648b487f80b327d656b4bb28c850026489c540817709822bcc1a897328167033c83d81f3245e12149168197236a117c01c90ff00620eb41de83c3244e48a4260841909d202ca08ec1f3245e1214916803921fe00c4a82933b2772489c91483ad098210644f340cf819e46d40ed922f023a07cc8cb411d819e46d401c90ff031648b407981bf023a1cfc53383af244e1d9497e93e7226504763b38470819f48b4045803921fe00c40d48fb5019e059c91484211f2e05b48cb81870e7a0474180922682db11240d4866903e648ba0b3c449035219a49178fb50786059c0b641a9a45a00e487f803108da489c91884c126161afc86381a8844f26c499389aa83b71124334803921fe48b401880d1038a062c0ed846d0ece489ca1189ab044d19a67da80cf0c5f48ac01c90ff1f6a00cc01887a9090a127420b806d0e3a1f0c43a922d244e26acb4892288017066c0188f9710ca1c743e1862f2432192c91988752456002c91484330776121cb7892fa80170ed4005462f84fe014414194ab242d0fce1de956f267505b604580311f2e4cec0b68523232e047601c90ff030e03cc38e871f016e50e408e816883b300e487f9197030e3ed406780f30062489c39e922d185653047cb871d0e3e02dca1c811d02d205ae291852a823b00e487f81870f52072c0e4922f244a123c6798ced02d501863d482a124e20182022c1c1007243fc0788057031600dc04180310f523b3c9888743280a4c94a1c93cf0ece3a8408e8467096e489c022844107e649c41d6922f03b200322e3c4850f5218bc2e38fb48c5f48a4242803921fe1ea4317871d0e461f0c3b486690302062c83d87559a2e4faa334c7a90036489c918873724661fc416b8efa803712143d4801a8c5f035401c90ff006648a40188c3f00d9171e222849c875f00e487f818301e600c491683af1c0e3ed4236922688e31ea477d8485007243fc3aa862f08e2486467f82c9184d11c601c90ff01e606fc3aa81690a461ea477d82d72466) (q (ReplayFast.packedGroup 6 0x148c01d922f0a5a465c01f8181032e41ec01b809901a6027c386921904fe07ac12e940d242d00fe00091b5082e01c40bc403ba452006c91583b508f245740048045080e00d43a1952708ae161c7a185230e9208d4a1c93e70b76002c3d4803b1e92485c030806d15d2489401f919702f24f5c0098029069e268a01fc3850c5200048da801b245600e487f80311d9e14bc1988991277e1a7c189907b105600fc841818e80c31ea47a49217007243fc078818100c2465c7348c89244901860c08001236a00e487f8087032e347483d9219006e034c04c403ba452006c91583b508f245740048045080e00d43a1952708ae161c7a18749046a267c20b800b007243fc078805b01061ea47679233297e18b42e486010c560cbc8ea803b0e1a07c40308265232d01b600091b50f52079a030c05b003648ac041803921fe03c41da803b0e1a07ac00091b52a4e3d0c29184170f52015491281cd00c2079c01c90ff007650e400091b50302065c83d820f013d01861c2836f065a53649cc405586865d9a01ac01b245648a48ae8009008a267c20b83b508f2002c01c90ff01e2016c00091b5010600c43d48ecd1da255ec78a975b245e465c912832f23aa00ec01a84570fb21c3c0f581ef242e23bc9cf8cf3059e3bcc1a1892b073215d437e93d718a20a5c58340358f52021c62e801b1d9a00d2022c03921fe03c400d922b076a11e401887a91d9a1f143e49527264a115cabd8f152eb648bc8cb9225010e317401ad4bf11de3bcc1a186fd040d002e8ae9229003648ac01c90ff00623ed4019800b197600d44cf400b9f6a00248ae922909e648bc61f9229003648ac3d4930d1d5a148c9188f4300321f64698942316b2568a004c03921fe4574078801b245648a423c80311d9a002c913846720f60024a6080cf245e12242bb8ca311b900d63e487cd264a1c948759774801300e487f80f1003648ac23c8001236a00c401f8c3d1e6a4c540c09197245a071c20c84ef1c0e002439d400ba2ba48a43d4800b20f600d47da844124e248bc0e78001236a00d47da87df245a13bc01c90ff003648ac01897750e961f3404b899e806b006c9158031006a114c9164035803648ac018843f00c230fc0a3400ba2ba006c915922908f200048da803921fe00c47668ed12eca5acc0cb81ad0356465c0e3800b24324bd47da803301ae00d4916843f14f6122c3f085e5246229fc4054035884213bc03680090e39002ebb2804b000f4e5458340018002071400d922b007243fc0188007244e00f4022800b006a105c22284391f6a48a406a806d28ba38c201ac007244e00040e2801b245600e487f803100aa00d483d40558016001c023922900aa567ca604055808a00e487f8007244e00f400081c5003648ac01880b71c62508ca2e806d133e02947da40478f520a8201ac4670fa5002e9168007244e006c915803921fe0004023919700aa020c23d81c5008a00d47da93ab0015015600d922b0106001c913800108f6071402280351f6a00e487f84c1076200c420b843b13ce48a2023c0f3030614b45338e4312fd011600087a9008a011c7da8055014a435c91440a5800213cc05740558876111491484e92459011e05882af007243fc0039227007a006c915800108f600c402a841700da1c740528047245102963d48487246200640654055800e489c5998007244e00043d48055054248a202ac031007243fc01e80b100da1c7400d922b08f60fec023ced311be457402392190c962d6491840458162001c91380451f6a01545998d1280ab00e487f8007244e00f400d922b000211ec018841700da1c7439187c3100639749148439279a48b2022c04522ba0154077947080ab01148ae80472432015490b82bd0c9648ca02ac04522ba011c90c82af000e489c000801b245600e487f80310112192c919876d245201540d7922d2b3e41ec23392311d423b8439b4055807243fc0c0818b285641ea023c7a9056a0ac415b9225242e48cc0448e4a808b006c9158007244e00e487f80012622011c7da804520f653c401c90ff01e2006c915847b0062105c21d80cf2451011e99287230162001c9138031008d001e00392f51f6a48c42118142800f001c0cd8001038a00e487f80310066035420a4007807243fc0c0818b2eca41ea000c01b245648bc00084792452001c4cc9226800f48bc059801b2456000423c922908fa48cc003922d007243fc02a8fb5006632a439187690e3e1efc38e8777016a11dc3d484c107620f7c233844b20f602147a480cb000a485c16b921903024ed464291d480ab48bc059801b2456000423c9229087638ac913800b1c3600a4a38400b807243fc91684c1003648ac018915d01e253c4068907a800f48b420b8e2b034e489a000c0b3245a000448f8fb5027602cc91681a700030004919800b244a070c059922d245e006c9158083007243fc3d480551f6a00cc06a8167000d015600092330016489491787a9014a036c02a81679e920aea06dc0b3245e016c914922d007243fc4cc843b1c36489ca8584c1125d029606c81d080ab48bc0009233092e002c91281c3003648ac04187a929361f54389876301b641ec042803f00aa0604052827f01960b2c172921880ab070c00d922b01061f543b1803100a9036e0e1803921fe00c40c5805583760742003c055000d) (ReplayFast.packedGroup 6 0x284a078ca1303de085c64b40c5818a320a034c1f1193a076cbbd8c6304ce32642f986910d5e213c3fb8857105e1f443ba88510fda0994192803b120a242464183b307fe13fc9a594fd07a20f6c07881cf00d210c40788905121201ac73687430e1a0becb1a406987fe08c42e9825504a6174415b848300d216249ee426783b607c464e977b04ca00ec12e890b24b655b40c483cf0a262ad20f8c25d03e2083c64c41f18b7607c412e426584ca0834133825d0c46076c1ac893b0b7224fc0258f7a84cb0a5c106826904c90a5e311825c84d30974631955b0bee3262132c1db00762ad408c825d18c609941348a132192561a134c25d0c4e099e1098b4684cb049c0edc1db193a318c2ff826504ba2f2c34a86af10a21e34973806284cb099464e81db84ba083c0ed426598c614146414257842e0b7c5a7825684bb2f2c6318c9718e2096e1eb861d0bfa085c2d4815e846b08d400f8c9c846b32742fa8bcb046a368c5a34235993a2f2c11886950bea50c4b83835d155d08b65e582310d3e16eca5e8c83026a0c7c3cc88c10076076e5098bcb193208d464b8c83026a08c42f8825b045a076c43d945b1ef2459212dcc8319322f2c63183ff1d7108d664c8bcb0c4619ec631866b19060ffc4148daa845b19ec64b851712024e4464c86a30be222241be945b22f1083e48086232ada3a0c21a83bb1d5e556a0f8cc991426320c3118c6321924accaa741ef80760c9449841eb822e45ccaa241e786aa0bb45b541db968e15440af41d9967208b45af41d19ab22c020e6d1cb238e10747cc41cb84362ee20dfc517037e16745a589af1756070c6f3821b2bb22ee464e41bf8a2e374428b81bf2b921b1c424935d161e3d5461941c7822a2c3a0dfc517037e29ba0e1c623180506fe0df8a691126188c6018a530d2613f400786af10a227645369727147106fe529869309fa003c3578851103e29b4aae81bb841a2a020d5d78d035506be1ab805907a906ae0d584fd29c60fa44bb41ab89fa139c26f81010cfe188ca7741a982d247020d3c8830dad066e25592cc832f286c00f418f95260c3a0b6cc8f0c9d05a639985b282cf303cb388b88828f161c64a4143a08a583421084ed257104ee1ad9558823b16442db40ef86323f7a06dcb4d177e0d845af40d7804e177a004c323001103565ac902481a307ecaf640cfa2a2084c5da40b789520d3201cc217007102d650d902a801300040048dec816705cc2af95fb120e19bc74a88c31b3e19f2058c357075102bea3d9496814b08c4000409fa1f244141208f58812f19fc2d684e480e333046f8403b80762e14605809706aa027c6ca9777014a364c2f8821705da1894038882923b5029601d8b850c4e365c5238d87013e36542c386c518160bdc34f977700762e1404b8355008e04d418f87990f1a21147aa84a515d620446c6409f812e011c01d8b8506aa302c4b082ed0c4a24043dd84fd1d66291c6cd8d97013e126c6c3945b1a8a04d46b4872f1b1a5ccc2af8aeb024e44dc08a820110bd027e01d8b850c4a011c6cb8d07013e364ca66955b1d060144708409f981617f4b014097808e21f404b8d93181636542f882171eda365a04bc09f012e21f4023409f808e1d4404cc6730ec1025e60595b32eee0c8400040719b2a01c41d3835d148e302c34f977705ee0c6c3cc878d2cc2524c7aa810f18fa2bac1ba953b1b3659ac41f407198165ddcad98a470f5a361ca2d813522ca456c1288f62808f011c6c98d99154e3512023cd99001e3664031820d2f02302a01fd4a110a21e346e6403b8076364c30f80471b361b0c192884d181500ee038827f007e302c01d8d94807f1a943f3803f1d6101c66cc8c0b00e232e43f340719b32302c6f08d94808f365c4b080471b32003c109807105f215c47bb82db1b26188c92d8d950b0e527464a4071808e36640078d970d8a01c46618c7d06ea1e846ca8587181636640388cc306ea1e846ca8691042659c4bbb8ab30eba1e446c3882f09e21742023c0472e7901c66cb8e9104fe0ca4575861b0d8a0c9416f8a47054e227a036c00f0ca9011e35189611b0e011c6ca899d0f42265c6058cc3170a291c6cb896100da31f407c8cf680db20f4a339566808f011c6c989611cc6018631f8cf6808f16ec5238d871816516c45e85f12eee0daa022d0431f1500fe9b386230fce55b42c783ed086a488c2f3403b9b0e1a845598135148d00e610989ee806f337c6f88bab1d22327201ac23b0d4e53fa019c8f12f1e55ca018c63517c2006e00d8031202a092c90a403184a209347d7401ba4fe3f7412791ee801737b44af80068013468c3b9400798a64a2a000c035001200042199226800300d420b800b1f6a00048da80311d9a3b44918824f23aa006c38f8f97147e41ec4638049000d006e01c90ff006e48b4260803100163ed400d922b076200d401984172462093c8ea8001236a1ea43df93cf07be119c83d8c850302065c08e8e06806f00d421c8008806b011c004400b9d664bd4004843b090e002c723915c801700e487f922d244e130400d922b076200f4004843b0f5248c421294f120f6119c1ef87bd0e8226c4938922e8013516c914915d001600242778eb3245900260058009007243fc8ae80f1003648ac91483b508f2016c00091b5010601144cf80350e86549ca1c8f4308ae))) (q (ReplayFast.packedGroup 6 0x10d4bb2843995860fb221bc9d5021e04642198a42886b043c61c8f3088674bfc0bc8913004e004c01484e116921b841658946886302f411d83ed2eca03ac0768c00882b344c6db85f7003601ac20a84190462329408784250472009ca38877c884b3efc0a4945b1ec5106608a8a9c882b344c0358db70bee006c65284151cee08e41e18fc2882b01ac2fb8f5a878708c460b43c18b5e089200dc901003636da186c557042e18741ee830c875f053c0aa90b285cb0ebc5974227842e0f0a0d8cedd1ae5056631a8edd03d904f6b6e815881532b944878c48803716ec1ab813d26ce19cc351801b0dc220a424d80a905da40dca2d887b0c52089c31a820d05ca068c0d881ad1b22343c0f68935146e295452d835d0c3a17c455242e585da16ec370882906ae089c31a828b2dc1089e48e8c4d055902a609e93670d46126c00d855f263219cc054945b0b7631340bd930715561d4400b92f7044e36d42f882172425089e29d85f1042e0b9490890fb22b2089c90240a980361584370813d0b760f0417884151d6a26ec05444158b7604f400d86e10ac20f0435f839507424d9c351855f176220a42a786730cee0d5c20a8751115a10c421293ab114a1062218ca55007226d42f88b1c884b4fc44a5441981f6408220aceed27d2426a1e0c82926ce1a8c33b945b0c9e18d4245849b1dda37a49f480b51a1e5d744ff8a5b00d20da4728401b827a4d9c33886a30cea16ec1ab8cfb28b6199c3f0822500b20a5c1e0864d0c8e12642be8415088e18d400d8eb5047a106483981e1129e17c452a4419973618ac5cb4415923a4c1c5558013002e599c22f955687834d9c3388cfb0fc208941ab86670d460a5c1e0802b002e08e498384078c9a18d21e0c49905c104f62dd8415027a005c03a802b0472101c68983570d0e0f0467d8ae514f90f0600b80750ac230541f883c105964e8c3a84415994a16ec6898407082210542b086e108324c6c7278df6883316ec68984070822105435c8c14882b0d5c67d86b30fc230541f8946f035d101e1ab86bf0d9a1b6c09f8291080e118c359945b072e1e144e38972881b1afc1cb8395165e56dc9f4947102a5101e36d86b30f5d02c61f08edd047656f40584403ab6e4fa21f9c3552e650fb65108b5d084e108491d43e19dba56f41d143df8232045c4ea43db923a010c6bc422d92020bb47ae822d123a2cba1ead5b308220bb454a8f71201a13cc80043d196ee4ca21e1c2131725086667486c50ca6173c1e1800f0432018c1068b192dae0fa427e80630d56185430d94211a7e02ec11085911892126c98343c3864a13f400783c325fe4d4408783cf2dae33a41f48b5504310f0e1e185091b5e154c62a43c394ba154c51c43bda92a01a21dac927001e0ed41de94d10c3634621ded63717390ed66ef800f16550ebe1d98957075e05248a343b3a1fa2f7c125824521dd0ebe4ab916287533f648c14045808a44ea0e0cfbf1ff23d5c7b88f41007a07042068e3f04622b7a1ccc9ed19922d5a1c6c62506b70b9c31f864e869b2ff41c68c2d069a2fb410b835a871b280433d8bed26ce19d433986a5182e40c49a78c2f0a0e4e9461d435b87ae18741c68c312ad647fca5e835b0b3a2a821c6c32500760e3427e84ba871b538c61a86c306df1b5c5ed836b8f2a5df2185c11706150d6e08a8a00869b28043298c331312085c61785f1069a2a8408a830f0f22208c5fe861d26f50d36618955d104e1e54a49859d00d10a7e14f818329290cde36787e10256157c9c2432d85ee2adc4ac4329a60e4ebca71832686335b9c22f431795fe0d6a189c00f0d610c062c1815f042e17c485b41018202139a172c59b042e089490542d7a5e22ee436b82db041a1eac41682a48597250c3118264839b37140e64099813216c205ac81301690b0ead98d00857b155c26442bb81d649c215bc38d06490ac634b93d6855f019461b42098d020822153c0c9062d0a8627e89f6826f1a8409b4297817231d2148c6cd027e362a0b6d5b702f1001e12a862702da001c134d56d0fce3a0c1dd8eae82db01a433d8761064a19cc34686a30d4a1d44444820d04d20a440b68bdc8523524c3c5879718f509a66178d6b1bde37ac30c902682db30c461a862b1c25001e12a8321128608e43138001003e099c35f919d0d7619dc33987510b620834134816d000e2224833828b8522100c327416d86fa17341a887e30dea05b2003c0012516001c6178def19b6091c5ad4269886a19aa133d3a11865095612a887b0916250c81b83550c4e099424d8f1b04ce09a49b180211c1509a6313894304aa099424d903710f6122c73a426790f6122c4a18b25206e189caa683270cf259cc73a80218026122c176835526ca00847448f8884cb21ec2458e7114f6079c9b2898d158a0e0a12acb250c4e55b419395e31d05094e8178068846b0c9419b803a81cb59a4072422dab6608f40da41f189ae0fc20edc619291d07263118c03031103c61a882e71391034e10d85850c360be412f94931e1255ac3c8878b007a15a441b944f1ed60a2c30886131c4a034c0c38467058611f40e4942c818b1a24aa4406980d2076c0788c9d03e2325c062946b007503160ed80f1193a07c464b956d079e242c92d8c9f096e0c9406241f18bf62f2a078c1db00d2083c4c480f11905076e64c8235045a) (q (ReplayFast.packedGroup 6 0x2ab404f891d273605ec7308e6f07c602e47d896f70362342c19483430415027e00d804301264d9c33986a50ea25aac25e810f0ac20d5c33386150d1a538ca2d92fb013e18d40ac822f0402108476e8195014e0a8c3848ead0de611a406780ff2d32559207fc2f72cc21e2c3cb831f026a5d0c90784ef2411033e1099677019e0da4b64409f808615841ab93670ce21a1c73d4093808615841ab80932b82137c2d7866726cd024e021822526ce19c476340438126027c48e966900861e8c33d8f3b10aa0404b5584e0813f024c04f84410a164d9cb55867101fe13840a195e30d7e006c9b386a52b6656dca38814d29c60414ba18051045207ec57283f5044a19dcbb491231e760e841ca864b2372419c9298183031605f447f8a048287027cb55809326ce19c407f84e10dc21a94ad994e30882142c00d867b0cd605547769471029a5d0c5168da5028617dc5354155a6ce1a944a18264829b10dc35f40ff9cee215426e88410b5e59ca04fc09326ce32d433a8673269e2152049c4410a16006ca718093013e5d0c65a87b1029a055432482172e8603fc2528a5e82ab483c9018fab084e28b44808c4881ff10cc10b8a5f25da29ca04fc093196a05340498649013e03ec75580ff12ca0bb4bbf40ff920210c204fc6bf1cee1ec400d80fb074227e499593f512020b842354093a9c61afc220850b00361a1c97a844b07360e841ca845312020abc1f59787013e0b44049810f09ba048c74280ff01fa18541a386f3124e51640344093a5ea1afc225845307420abc1f597870036110428594e3120219ec1cd8395013e0b94082809302c25d0c1e78927076620241a681550f22208c1318a5f0b4a29821d9d35d1042055450185a514090556b38815f05da27ba082c9db13be275c4ee89cf0d861f6a04fd3ab01f604141a38093216234544e8916d013e0554a9c8424855f2404225845325ea538c220850b274a0ecc15781071b8e1384370931a87671afc225839505221a1c3d884dd28de3a142d58750855f006c35f82e507665d0c51682af14d60ffc118924488a72404ade444b88964d9cb5586a51dba08ec11c89f91cee4fec1d3441592021052225d2f50c691106220855d0895013e02791568883570422084df1172112e98c936688833afc5568a0709c110de0a983a11a1d10c60d88e770471106662690d2882b08ec0648e0887b7449c8bf8145239d0ece00d916d2e86178c19d83ff00d63aec80043af8a0600ea168c7c70f5e13b439742c3977201a2157cbed0a0e28020c3c325101a00ea0abd5c12a19013e09a812f2cee545c8d78aab028a00a2022cd3126d900a611290bf21ee04d4b3b401b9202061c35f801b05a2011410681570462064cadb94712b662154157802902a610941d0841480530abc1688045044a006c42a8029009e275408c8d7914860fac65a42af830e006c1688045041a055c11881932b6e51c411295b310aa59847a79103216a1e440a7882f14aa172c507415793fe10645fc8c190c3a055a0c9c3db0449061e1688045044a0f6c35f801b05a2011442a8a5715fa0454adb94712b66054c1d0885e808b0b44014804f0036516c2188187021e011457e8c1b1aae36fc4ac855b042e1e4c3af8f5d09362e5455580951296064a022c187021e0b440228bf91832187410b81578be2331a022c187008a05360738aaa808b08c435f801b030e39dc11c802905a210c4a2d814d076601120a6c94b02ae3efc0a68f6282af01941258157165e0e841574157829e055c89d83a122b5061e35f801b00520b44a2d8431030e0e5c21b839d07420ebc57d8c191aaa04541188003012a2e4c16182ad1cb61b841f943af842e17c42208a9d15b208c430e8439075e4842220c5f1042e045487d443795fa306c6ab8dbf022a085c00190b321ea025418a8b95058643ba0c3c01b00520b44218945b086e2bf46df8115042e061a21cc5f12b7110de00d802905a210c4a2d815300ca10dc20c811504622becadd8f5d150910de0c38227042e0b0c60c823121b6440c0a690b48863275452b8a3714aa17c47ae8a2b13d50b469b386730ea21afc1688eed28e256cc106804f26ce19cc00d867b024e538c014954d25ea10c416d83a102a6275451b89eb0cae289a218c12710be232c687894513aa025451b42d1809e00a41aa862705da40dc43d82a905a233da014c01b005208e4218823a8053006c5e2802885cb054c1d082e48053006cbb286bf123a013c00d802907670e8431a40298cca312401480172a1651c4bc381532e920eca21ac21704262de2219c217147510c600a918a884308f47538edd205510560aa8b2687db35e4112432d93fa045408b8a9a83571a7c5594187a1b243dc0a690b2809f4acc20a89ff1b6e1a7c1188187065a06ac689804f194a0fb20d5c35d13fe22f411e8ea714b640ac1b48068809f105400d89ff030e25643c8882f104636dc34f8231065a344c2fb83cf0b4a295402788bd14b6143c52c404fa73627fc689924f009e3d3c2109100809f0d743d8812709ba013c0d5812314b603f41b48f1700d1061e6db841513fe08c400d89d51a26043c08c8a43194a10d421884392eca10dc83f81870866466221bc23d2b6656f4161907313d510d620893a52a1510c600d8d13082a27540878ca51b6e27fc118843103c6344c4ea8ca5086e) (ReplayFast.packedGroup 6 0x3dc03f808100d2066419c83610f4a1ed41c482df1189066603f80812a6e23520bdc0f7116e23dc03f80812a6d05663d29272829b1a1c36586a3029a5b9c517414d81ee1a8c03f8083010205340fa919e829b03dc0a686cb0d0e06840d188390dcd0536351808300fa02040fa908881ef020c03e808102b205340cc81b102f64224577819f256a03da0cfc1fb02b205ec03e8083010242240cc819f21424e9c679419f810605ec03e8159033e42b40d881bd2151067e0ac807d010605ec0cc8aef272642840fd814d279240fc0d890a9038213cc27690a5214e3b9c851819f0416248c29d419f95de01f40418e4906b2503cb99843d033e5d0c6708f3e841701f404180812112177483e90ab0b3e41c413a8247212d07ee0a6819902b205ec577808300fa020484480c901ed05ee0cc814d03f60324b73849106fe05ec10541fb836206640a681590d0e01f404081fb1c823e0c105822d0d46579c6bd96ba845b01f40409393210a020403e8f83279240ec846933b203213cc0e0420b836206643f4837d00fa0564040909103621fa484681bd210907ee0d88199029a591c3f48f2502f705ec0d887e902b201fc03e905120aa41240dec6f1136506c60a6819902b24e1498c8687010601f47248aef27324f04a8080270d0a15dc03e80830102422406484970926165c11689a0833306640fd814d288e056403e800306b254240de85610076045c448419982b207ec0a68359033254240de854f00fe020c040894d130206c44d2419982b201f40418aef010242241a190a10d9e0d6403d9733191e066484b9065070e24920fdc6cf02b207ec1058aee845b3b2411b907c83f71b3c0a6815906b207ec231820b03721584b36420b833e1f820fdd509288d0706490897b06c223f20acc1590d46028403d838d138505660ac85eb06b2189476388110382082c4a681fb0c3218744db41fb83f6266a105c5eb1d8e1894051807f0106020419b919f052a4c6c49f843f2a4107ee192807f010601f44c0803b1dea0f7498041c186b2189440881590bd63b1c03f80830382246c4c989691dea203c3d5927283830d64312881102b217ac763807f01060204492898100d200ecb288338836318647be4159834605620c9d685229612b4231415982b21f820bdd66f273105662f5948d0d9a1b3c0ac805504fa01bc064944682b317ac9e28083010239cc77494cf1e223baa0aac155135a22444c0817b06ae05642aa88a682f726044b7889111ca04d40bd896f13021b3c36585eb136615e49e4947c82f705ec41c8e0c82f725bc252801b09fa01fc041854f0a6a203c3d5927300d2064c47286a32d7e15940bd4193936623944b7854f003613f403f856702f70c0c448415980fe01f44728191114d055603f807d135a055445388e502af25342ad8191112105560a688c500fe020402c953700d105362af86cd0fc1050ea5b82ac82770294479402d805a342470741058dc208a42f441019502079419580cf000246ac1208f8e81ff5d5c87040cf98ee29ba04fc6cb0ac604ea049c58f0815012e36b93730f2a0be418782131699010e1938a4a8053130c5b28dc8803724040258ca5019e027c35f804b123a064c7ae801b0086024c1d7945b09362aac9838029002a03fc37086e3020217c43ff81bd00b20e8413d9073174d040607f86e30dc2012c35f80cf09364c1c00a801b0086024c1d7891d03263d74a2d8aab005229240de8059074209ec8398ba481ff012c067809f29c6126c98380150472006c0218093075e24740c98f5d28b62aac0148687087603fc2f88a49141615e429d92c681ff1afc0259307002a08e400d804301260ebc48e80cf03263d74a2d8aab0052538c34387ff141615e42f183db0742373a067c04b0c46033a04fc01b0086024c1d7945b013e04d48c040cfa636432424d8c4c813f012c0c9801b0086024c1d7804b123a3d74b3b92108127012c48e806500860c9404994e309362aac0bd8c4d013e3d744da80390152033c2f884392422481487d82310a51033e5028a77014e27c2054ca0314ea27bc053c6c31099027e0bd841881273294025404fa56e490c12490008097010c025862326ce4c6c33981692a9a013cb9182cb0445013e02593670ce655341e7862302d24c6c106867729c6010c192801b093612640278093295602d403494930f261fcc9a4803a81270954025404fa8b60ebc24c954d25f6126c31181691052024c17694ab016a013a049ce5909d213bc75683a8809f01a416d8a6d0ae227b2025c043009e0fc4054804b0056009411c863505d233da025c6bf0086013c1f880a926ce19dc1db963928e20fdc00a804b04723d7431a814d04ee00ec5368a69147252f440c404f8086006ca2d80930a1a39c495987af0476027c02795b7044a50dc9f483f305da029c0a9840d164e0aec69b8e1526da18cc7b88fbf07aa0c545fa40a7844a09fc02195b727d239c411d801b2566143451683d5152a0aec2448577115e3e542af81c0809f1afc00d945b01264acc738823b013e010c286822d08d60e84178977f1bee013c516409f8d7e010cb368ae5182a0b9451640938d7e516c021832526ce19dc0548c49088e00acb3684150c6a05341cd839505da50344da8039068a0b0a021c04302ae024c021856106ae1afc9b396ab0cee19cc3528667097a))))) (q (q (q (ReplayFast.packedGroup 6 0x67409140318122188cb9580e70c9e18dc314831f0d961a2409687510cfe00c2096c62301225cac073831f137e29ec19c86cb0d1222cc1a683ef0b5a4554433812d06250d36311809111663bb4017831f1a965cac05c85b10cfe164c08f8edf1c3205e437295c513a5024618f89bf0c9603b438187010592024475e406d9a2646145f7806d1a55037e72f80df1d6a16e219cc02f0b190cde211841b1ff50ca6191810c863f00bc00f86730c4616cc18bc6a70d460c5619195b3021b099c00040cd91020c5a017c623111a00bc1f483e7019a19dc33985b301a240b40cd810d0597075c11bceed02ed066e31182ca821b188c06686730b661a9c168941d111a00bc33b80d1205a0fa435183ef015a088c776888d02fa51c473b888d0a3e0c9c4bb80010eb242745fd40cd805e188c44683e70d120c5492d810d0aba075c74a94e102ee2c840668475004e193c2d6863f046e22c2086c94106ea1a24311802f07de066c18a925b05a2250418f8329111a4f5c18987511dbe516c086432985e2039c36584dd226a08ec1899522863f0a9c0654315810e11cca5d43039d3a193c31f8d3683370fa431196ab0336134c1df84cf27b64bd40968393128104b60838977064e4a6c0078284819b0f9c0eb88a31a5d00be311888d0d1200bc2ae84ab229653847518d75025900ce0268312805f0c0c31e87210c460b4458d8315111a0c7c9eb956d0d961a24a5d832915d22dec0198b21019a126cad68d3701ce16e42d894850cfe164c4208eed062651c40178339030a0cdca9c8895247e49248cd872721010ce63888a2c866f55b40c287110bee2772194c31f0e0a5c7c181431f8c4619cc2d84315a05a19dc41d43038c460b4458d830306ea1daa189c6cb2d1d0c0eaa686730e020a1c16882e5a6663af2170c917205e0f24ad442d181920ddc31f912e859759a49cd85b6858734dc43d42bd9632194432e944280f701ec385417180f605c215dc07b1029003603d800c856301eca1242af80f61c3a146c07b0f110a266bf8b7f04be31e2142ccad14dd09f69478bd1252909ee1ee82170c3a0c3433086630b4e593c15e40ff81fe37b213ac61d1ab50996109976e84c70d3c4598344848b17342be422d8be2168a0d4c1a90b1901165bd8fa3008906a637481a92db5075652e81d519a1082e24e92712c3107ee20b81bd8a3630520d4cdd306ea008410b81bd03524c34a6f41a9916a5a740d483d71ac506f64138795037906a674d969d1bb100866e981fb0042038c0d48dd0836336c46c78a6325de32420d4c6a32722024e1928daf007606c452e40218042346c0498623105216346f68323014a30a20c3c9430c462844a6282e70c9d00861058021045a52ec24c849b030e1b2c6788cfa830f061c33d8dd0830f091431180930d121b2c2b181a90b2637448ce936717fe3a140938445030e217a0d4c6230d121b2c0d48750848b1a8c6e8422d8c461a24a7080590ac620ec33980ba84171a244998d2324b61a8c7318d1f0c520b2c6908b67028e31841ba834f00b211cc15896be83f707ec0e08063041a3a345f541fb803e070410c862300422a04068820d001e22cc81686b510a21e340aa40218c46126424d80c5206e21ec4a18d3b00423c6a0e0c6531b9506f6b6188588363203461141878ede0c94196818715ee20344eb4187948a30240c38d8483470a0c14491de833f23e44f4828523c905660ac824504a2493a0accda124f90556a5e830881ef1a8c19380e99f4619d41d283a301d203dc0aa82e91c8a0564383854d0c7a3cf20acc57519e9055635383e100021a8c13386a70ca6378c1188c2c81ef03dc1d185650e0e0e940748fa31a6103de35383e100021a8c13386a707c21bbc351815502b200041188653185a188c07b41598d461a9c6f68653185e1a9c3518ded0ce60bdc5d396712c7e1e4c69387f31bc64f6c05d954d0a9e00ec1e785012d6d05561f081551bda2e5460d82131d1905561e1800081ff029460f40f780021a9c33985b101fe125406a86f901ed03fe2bb840f01ef4a742e2929281a718944089136819f5b7438a408380f6034a040d49329ce498203fc32b024e079406780fe80fb370c093407b81ee01ec1c2801e80f703dc03e86950d1e01ea03ec07d062603da03dc07d01ee01ec32988f511d2496c80489a080fb2494428815503461e0403e808100fe0b3404188c92d26084c146408390661e0403e808125f2056203fc7a50eb601fc32980f680ff03dc03d807f010601f4040819f12c63c64455855f02e620e4a708e350cda19bc74c8e8b091e230cae68197052a394a0d1c851100e20cc07b865300fe02044c289b712a24b6c32f81da833f49cc48641599ed6233a0aac15502b2067c0d181b101ee018c31181bd052a079a0dec6890c4653840e081bd15dd070629b812a837b188c07b800f0d125384041807d0a7e42aa0d8c0f7001e018c03d807f00fa126c78d8c8502ea414a0d1c0f705da1aac03d8987150e06240d0c37319ed067e42886890c4653842a780f700c60834403878d00fe020cb6188e12cb614d20acc0f70c46055c0ac80d100c5056607b800f0106020493241579aea44e20aac06902b2214207bc8e501ee01fc03e815681ef229c07b89ac829b2bfc21740f782aa03dc02c814c8333045c01d417bac461cd20a6c17b029a) (q (ReplayFast.packedGroup 6 0x21d492f928d250a182c6f8400b81fa088412a80090646007c02289430c4e1a24081837d12be4a249458967003201fc258800b00ba1264af085450dca323c0c3849b226d01762c782550646017403c8e6480bb0c8c945800105de175a005c37d12be3bfc00586a9078e0172081c2550646000400f804529be099a07ec2550646007c4a187e70472043202ec0011bda0df44af800b251623c42e1928c808b3ab443f8009030e017431380452df217a41528673137e323a02ec0090c4e1b941ac818700ba5be42dc867f0ce63ab4bb282a305de26fcba2804880bb189c14c84890afa193c51287a1008b09542c6801f0629002600480d50c4e046c2bc804502623c6c0098aff27d603c475e40458012035408d9270801309540049543008a017407e91bd0cee1a945f1832306a21bd42f28639191e329446340fd8012011402e86270b6603541a882550cd6007c07e81031a7204ec145877f068905369228249200504ee19185192de623ac6f6410386a2189c0b485b30516268a07ec255008a035460e85cd093901764a182390c4e05a4aa1835112864fdc100834513460eec15c40458012550c1f286270b6603541a88255008a01744f28d67070101760228009017604ea022c0090c4e0d44aa183e502d2095406a8d7d1a123c6c0b7933504de250c22c82550701002606a86270d02163c0049067051619cc004814d0d9e1a242c7867f0d02419c137815900ba05fca8983510dea3c6c0ba80fd0206035412a8801008a259c1918a990e5a44720bfc255003d05662c8858f08221a04004906704de19cc33f86cf04aa1a2402e801f0ec237b46958dbb19f230ca0a6c6810012544c1a886f50ce603540b78f1b175e395c0c4400981aa09542e686810b1e19cc36786892ae6163c06a83510d021f8c37a867304aa189c32782ef1446065c3b0800881ab0d444a18255003e0354340858f1ae2163419440d581aa095400f814d02b21bf44df857682b3095400f80d5029a189c0b495430b661a241ad83510d9e250c18b87010c9614cc4e18cf701c20aa456e8685163e3a920a6c6270b660d6c12a814d062e1c120a6c3512dba0b9206ac0d50d1257ec3408673029a544c29c8704829b189c33983510d021bd40a68e950b1e164433f893d15d2323c6498175043e1f3a0a6c17f0c9d0356313835b12864fd4aa180d50c6e3aa206ac62706b6250c34495fb127a4fd41a896ef0a9e09542c6801f064637b406a80a5029a3014609872d0d8a1864b1d414d814a310209dc6890ac657ea096d137298a00549f58142823b0c9c42e40ff801e117203fc55f06b20532030cb4b0061013e1b282f70f721e5438c83892d8608fc9a6404586a21b3c2b197328067011400f811d00fe03540968061009e0d740228033079e0474018832502761fb49a4815917b22cb407f8c10827704b4027835d008a007c08e87b502760566118800102af1634191413b8b1a2ce4b808be4825b011400f807f0b1a37b2030c04500fe047400f858d00c103fe16f861b2255018619180fe809f0114019813b0c4607f408e807f00621b2c344804f025a055c1a480612e464d1c0ac86a3141236cc31a4159803e0ca2030c04500fe1264030412d80fe0474022813b0b1a007c1918ded1cca00041af81d904622f947488bd281ab13f4a718328809f011409d811d009e1d4433987030e0a18fc99982f30c69013e022801f0066188c0fe80310d961a2477685ad062e3362022c031009e1a8cb9e89bf0936011204fc7f50f2a0ef2027c0d5013e1264019807f081e04ec08e8031025a003c6f68739009e17042e292511f7e192c0ac412d8e72183a04fc031013e04ec08e807f0c4619ac68996f30a32013c0969185001e37b45b78bf30b8a16f42e08213033904b6019813b023a00c4096409f80fe00c420b973d2de61464193809f253504b64298b9e813f003c2fb8dec809326fc0658d310c9e0b24381403380fe188c2dc93a30b6219cc71b813b006207ec31185b10ce600c40968303137e1a242dc867f006651cc7768edf00920c4c04f80f90b02083409d811d00fe33dc0e1431380b228c2181c12d0c4616e4a3985b11dda3b7c02486890cfe19cc019830321360c4c31185b928e616c4339807f1dda3b7c02486890cfe00cc4df8581041a04ec08e81c2862704b416886230b7251cc67b412d80fe188c2dc93a30b6219cc71b94731dda3b7c02486890cfe00cc4df8581041a04ec08e8031025a282c0fd81c3093634c458441c39a2229ec689864f180218a40e1412d8c4616c433989bf28ca01fc030858d0259070e8c28a9715a208c40cec69d05ee5b0c3c8878b105e1e5c2ea413b8c464bd42d886730d961a242dc85b10cfe599203cc32f00f216d208ec623218a01fc8c940d58062147203fc88524b501862c68323003e00c431188291bda018433a86732a9a103c06a86f9023901862c6801f0c4620a41918ded027601fc030870280ff188c414801f00620c8c6f6813b033a0dec02c807e833b188c9ea85da825b00c428c96f3025a003cbaa412d8c4600c4344807f15f200da08ed55700fd03361f3811c806300c44009473063e00c440080bb0cfe0ce401786cb0d12070c0f28eed00665994048c32b003e51c41424031867200bc3118d392b1600c42ae84ab2dde152c28f84ab0aba4d4455684e1019a) (ReplayFast.packedGroup 6 0x1b400380e281d303dc0748bf50066038a07bc0f70daa01b407e80071a4a043408287eb042e207441392d510621e541878a0d00da153c36a87e10d9a31a463085252d49041603680071a4a0be436a8104821b01b40038d250daa2cfc17c8105842e54fc3f540fd81ee1b3c2a780df00da1a1cafd8e0d06a6190207bc0e900da001c69295bf104e1e54ba38bc300da001c69295bf104e1e5410a830f0f0e1ee42f8854f01be1b3c19e8e0d06a603dc55d8257162a054451640f78a9e037c036833d0ab6063465840e980da03a40038d2481d31b5418040df8dc61b8436c806d01be03a42cd80e301fa45445b880f717162a2469e8e9118da28b402c8ad515060454b4640fd81ee03f465880fd01d22d8410d8cfd0c2a46149ba8c5b00b22b2c8039565022a28b207ec0fd01d2085c2cd82250c2a4614425884916fa55945dc856926ba17c408783090cc20bd45ed83dd021a1934082410d87ba0f3c128803b01d2085c2cd822501c61b84273914b0af20cec7598faa820b1854036810523d2119c835828f2b5a016459f41058dc21b643438da7090a577c352816681fb03a410b80f716d234a4659900726ea016463140f78dc601b436c86e12e661b8c37086d900da037c07b8b6d01fa166c07180f717e234f4b6282f70d361e2c3cb831d1d3e28b207ec59b01c603dc1ae8bf11a7a33f4b6283690f2231a42b4805915a6401c51680951142064412c81611f8d03de37086d90c2a01b407b800707e6349410b8a2d1a4a16148c282f9292655aca5a878b0f061e9c41a879701fa2ca45f3825f1ed632f439a40fd9a4a161407180fd04be15cc7b5861308ce2a2207ec2f916e20da475b40f780da1b8436c83f318c6016403686e10db20fcc30a8b6917da401c8c2884c81d31b8c03686d90dc25cca06fd6af1a4901b606f8d2500da34ac0678189200d01b603680df0016349206fc6531a5503768f688971f5901c603880cf805e007a038c0710d46031a038c0710d46379a038c0710d461a9c6f680c5019e1284180861d1a99033e35186a71bda09d418040c58d5a1b4418040718d461a9c6f6858300e2304c60f85f106da3012038c2190d4601c435180c5018f002c01940c58d8a1a8c3538ded064a379c10b85f12d0102d634188a32f1e5d42055c03506ea0d3c05a96bf01560dd41a78035171d02d601a8375069e02d44318703015702ac54340b586ea0d3c5c74035816a1a1c36586a32d7e20ec2a08ba106ea4db443189f9006a4c2c1d0834f027a001c16182250c6902d605a94bb233a0e5c9b6863f18c902d6af383972339017e363858a808723e40cf908f212500be0178255008501765a9885a808700cc017cabd00ba00bc062804312820ddc153805f03be501c69d94371465017e153837700be032c05080990dc202d47294043818a01741ab86ab06ea5e5402140c580ba497410c800f0d1a037412940b586ee0a9c9f082eb1a7502ae1d080e881330d5c099964080bf0d5c04380230022021408281b880bb017404c865310de06ec00782190d5e21443c6805e81332af404c802f06ea0d3c496849b019d026655e83550c4a0bb443d835b00fe2a04749968a80ff0dd4545405d8f420dd4a5d86430d4e2a0455e93e106aa18941768ccb153d00be10c807f001e00bc32980ab059a0174bbf825280ff01740178a81001e083432980ab094e094a02fd49316a62f3202ec37506920d3c355832701ee292a017c00f005e1aac39c851d0d56183a017c55d018a00ba022d3a30595001e00380331d5a001c04c80450036017402f840928e62c8202fc499008b026402e807f0736188c02f8045000e00cc5f68a2d03fa432400d82e90d12083c28d8d1310525bbc09a813106763a140638ce309b2135c2378b1b06d2516c8158a0d218101fe02e8099008a2fb4174910b04760294693405f80360e441ca86bb266e19cc33384d70b61011602f80990c46432400d805d05e20ba400380450d76442c99b83710476237433980c701be57840008eed0b6212740928f2117f605e499589a6808b188c003804500fe083c208407f8132017434486232192017c0988e850736001c00d80331d0620a428d96ef09ae5d0c07e889480bf026402e807f072a017a03fc6230132043402e90c9003604c406382f1000e1aec339849d0ea216c49958eed00fd017e08680990036578479080070c4601748648131018e037c10792b303fa0ba4019868928323a1426c84d71636516c815805f27ae33948588337016904c61b893ef0521043604c81038a36006a07ec33702990266311809900ba001c3a283210d7e10fc68840b5a00645ec0a591c880ff43a42df405d80ba01e600d969e80bb001c01986230c9e122c3448eb303fa017424d843f0b7255b42d8947327463bb4b65844d0cfe19e433981ff2eba3c8ca3886bb23260c8405a807f06ae0e7460080791ca101fe003862303fa193c245803300ba10fcab6844d093616e42d881ff232619ccbae8eed0d760c8405a867f28e61a249d186791e4616041068eb30c520e9c0f188110a2e394442f807f0076045c4f089e306d227d203fc517064a13f403482f9192a06c453684a3007501e638889d080bb083c00380332115011600b93a31a7224fa003c009000d002e022800912860954313801f0646002caf5823906c64fdcab694df12be))) (q (ReplayFast.packedGroup 6 0x149c74480f0803b080411c8edd003900beb619493031d007e19391a6801f007c04982550126003c03186ab005e51cc030402f8126003c03180ff019e00bc022892704ad00be07f8093001e00bc03183e9003e033c355834f0342035c47d914b1c421aa42d089188343007c1a78093001e00bc03183e90c4655340fe8209012d03fe049800f28d600ba007c093003e095404980ff019e310c0318219041a0c94007902f057a06841e440ff83421b14192800f01fe5284afb88510f4a0f2419a8bb681ff033c5c0832501fd095e62392772e2e206a0d0c01f0126188c0178063069603440d08262812f3bb43398593012e2fdc3728ca684a7452c010423f9bfe04ea11ac0991d8d08862a7810c8387070c010421f8a8a008210ec96b004108561938000836f0f9c59b41b38836108c7dc82471fa5058e3518007117a16340d981632bce5afc95a8701071e0e54a5d80cb0c8e22c40708531044906ce2c68163117a001c2bf8db311620894166857682c71a8c43582a72d99026e0038de280ab0aa402a81b28133026436c835705da0ab448e80990db20d5c17682a52946114204cc09b0db61b3436787ad123a026204dc371070a058c375806f01361b6c1ab83a1053652940dc409b8892240c02d86cd04fe1d5c15a944b288e4e1423b809b0519058e36d86cd0d9e09fc1ab8385072e02641ca93ad036e1bb414a875702c65204a309445144a1f1c295828d08f61e12108c3751f8d083e0138c5e840f217c128824d275a3d32102c007044907263708da880c301840e440df81be26f20ffc0df209907ee06f8ff483c7037c1e341d981be23320eac0df1b81071606f8af48387037c50541c181be081a0ddc0df058d06c606f91348353037c447419f81be12ca0cec0df1139065e06f85d88323037c504418d81be56120c3c0df2e3905fe06f92c082eb037c76c417181be3c720b7c0df1a09059e06f8e8482bb037ca70415981be08120aac0df29fd054e06f8e7a82a3037c564414d81be1b9a09dc0df0d0904deab295f92ced04963508cee82234ce460c40838106322a082c217170d038e036827d00bb121c1e8403f9cf2431410093f5044602f4640402f81261aac036802f019e062401f858f019e28a400786b510ae20bc11a8b0d16222c2c2878aa0807f007c049802f01c6024c355802f019e0624036862300ba16dc1068a29001e033c93b86af10a21e3401f405d812600bc355800b0c462eea01fd6c3046a2a82017c0930d5600fc01881890c4607f4017858f0fce55b40b4801f001e0834a398eed1c5e52ac0fc8fc104323aa431d8639177a127408d8f2100ba05e4aba826305c100be04986231a721aac01f8031031201b4031801f001e104407b802f065e19cc2d68bf7054249c41da8894805f024c311803f00621aac031801f01ee034469c8411001e06242d8819b0d825cac16d802f04c6011449380692e2e57dc5d685711be500be06f8395122a00bc26b929a81ef0bc499e403f82fe024a017c09300da13f401f802e815f204c14340938ca62a041068e8d185900feb348062805f263c920841f08563f82010c0211abe01b4611803f04b6372a010c03f184600bc049801b0a2e372c20b8021015e29446c2811704f63542057c2f7015e592cb358117061a357a057c69b064a00bc00d84fd0076297409a80ae8127024c66840d98d8603da049c09309fa00fc08286e914ba0e140178dcb1b5e25f46118cc505ee036409a94b30a2e4aac8ca87990f3a1c643cd806d042208742b5856d0f1a1f4443b87b712b259641c58389022205c47d98151055e0ff421640939b5e024c08286e914ba0e146118cc505ee0364a5985610f321e6ca2d878d0f6e25641c5810f03a6139c97a8152820b00fc01781251ba503f61b082d681b30d94192897d00762974406965f022e1e2c3c6864525aa1ed4b2c8e9707120e2c16081c50906036415d403f800e00be0828dd10ca637440178dd3001e00fc07e8255012604ce02c806881fb374455e80df04fe04cc6468dd1005e374c960854f01fa3752099cdd1005e374c6e8800f1baa52844288d612916186487141318c3a1b0c5ed836b1941043606f95fa812704340038093024b06a46e54093960a308c04981d51ba604943c79743115104960498a1d012604340038cd30352374c3618ac119aa185c55f8115042e5592086c093020b007c6e84093820a070408280931852375cae48ddd02be4d7436286171091041608280df0126572412a8ba30c4630a44ca810d0ac6538462c884c821b09545d18995006213e44264105950208347468c228127024c036801b09fa36bc5828c2314ba04547aa81350f261d3c035815c8127006c28b8092802f005c99f40fd801e57dc30c8b7518de00246b040e3aada1f9c12a885281bf037c07140e9abea00ea071c9110d0e1a2c39c40df8d0e0c9a036c06d01d2037c07182691a49038e03680fd042e166c516801b1a26146c08280e31a5a2fb40aa825d0f160da438d41059a2601b407e801b09fa038c06f833d0566157419d8bed159a346c08a84f680f70d943cc87b510e64d34a59813707123a5cb2c82c101b215ac03d40fd80da21f407440f7809e1b5a074cd2700da001c69285f101d2461449c8b7c81d303dc07480e301fa337401040fd81c6153c06f806d0d9a38341ac854281c7) (q (ReplayFast.packedGroup 6 0x6c00181630d7500d61128cab2efe3d3412490ee8007014c0018102804b4d6409d400380060b44a5d8cf68007014c3518e950166030c9c8800315fe009403e8035162e126c69d407d8b1a014a012c011050e04a46ce400380a6030c3519391016a02cc003807d018e0044012808500320a1c3fc888b07ee4494434800308ce4482063c0530d46030c74a849b1a624db469d858c8187014c35193670092014c35180b31d2a001c061936d11ae031c45e82251161031e59093de8187012402986a30a3612ac05a8f210dfe18fc74a88fb000e15742a5819d0a4e163205ac6a30d96037c18c40b380a61a8c02486cb016602d40f184108167014c05982ed0b1902ce029849b0166034c1aa858c816b02d4029800700da082c1f880e7037902e60d98e58816b014c351800700922d2c255855d033a0f2c2a380b51a5d02ce02986a3038207d42f684ab04da02243518cf71cad01ee17c82f704c5014e024837700f6099c1668053014a0c8c06582cb2ce21e443c588230f2e56fc63d838106ba00c40498071217a051a029c07b059a099c02483772b7a3de411d82391dba009c01587030e0e024cb60807103ae05840bb826500a62d2c5438b5080f7031c1c0821707021874024837700f61e4441185f126f501ee1c0815f2926098a024c6370f420124bc2864319ee0dd435394df0d9612245f481d908ca061a024c637009226e43d9807b004600441158019018602e404580850112021c02486370d9612742758c6703c222ec14d8901289a1af421f83990ea502868ef906f0506479a048d5f904b501ee02487a1044a055c03d8cf705a649b203dc15700da442c1218381044a17f48fd40498d4e18dc02495150ec1012616d87a106ba012415b831501261b1430c978525e20c02024c7a116c6537a016c11506f500a607280cb0c4a0d440168029012600240248b4b058601ec15282ab07b230f48e6801301210236a38828480f70d4431296ef021a153c3678b4b0702185c106807b0d0619dc182808d079e0f5c03681bf038a138a03dc35100f501260e980298092032c1a88625005a02cc15282e7005230841228683068204ac2a640298092024c00483810b0a1b1406780cb06a2189401680b3054a0b9c1ae8c2106d60c9417a80a104ea00a4ac6404986a2189401680b3054a0bbc2f4804881670834049800907020b0c50c803a814300841ad83350052257203dc16d266900b6072802d05260d0c050800906a206e4065835d0126153c06782db0d8a01ea024c0710091028600480cf005a0b6c049835d01961b1418b807ba5e20b82016c0930686096403d86e900120e040508021005a0c5c43695cf0c521124275967e805b0284010812d06860d44072855f005a06e2050c0090702024c12c8523063e0984161407b84420b0c096806d00120e041eb807b01260b3c04483510c4a053413e96ef00e203844e1402d80120cfc1388343059e02241a886030166157c57f80a10146003c2a4802d033e0fc42bd848f09260f320a6c625055a0834046c5850c2e1b145ed407b812604b400483810b0a01b412c83510c4a008418f82c303b60f5c0a68835011a208403d414d8b0a185c22781db07ae0fe2096c2cf011233da02ac2950452013402a411d8c4a3b5a072d44d0197007c065806d06aa0dec29096f301ca04741a4812700d63d5a08ec3550c4a007c06596f30a4203943d7814d06f601b412a86b905c601ac7fc401f85da0474075801e823b0bb40658aaf025a06b408e817e835b39349d7849c825b032c176862506ea079cb958e9301c23d72065c87b019601fe1aa903705da189424c849b1cea4d9404c839f025a09bc03f844c81330d5404c814d035a3504b7040cb893621ec31d90370932032a0e9c00f062e024c00583810c2e1b14424833305d2074c255855d042e50ba199c56520520d6a0e9c0210712024a03dc3b90559003e11a809300160e0430b859d05c20ba411a82c306b209f419c937700420a6419c856103020bdc00780690666074c570807a871703f40344389894a4bb4161400f801e26a21c0c00f1bcd071e00781c68513003c144437f801e3272142c00f05090dee0078a6e8053003c014404b801e012a0e8c00f03a106fe00781be806f003c01b40db801e036a1bbc00f1bd9090e007824285bb003c16e4373801e27ca171c00f05c50dae00796fe86bf003c473435b801e259a1a6c00f208d0d2e0078dfc8693003cbab433b801e238a19cc00f12bd0cde0078e04866b003cb7e432f801e0f4a195c00f2d710ca600795d0863f003caec4317801e3ca218ac00f12a90c4e00788f2861b003c4d74303801e25e2180c00f12510bce00789ca85e3003c60f42eb801e321a174c00f1b750b960078c5685c3003c66f42cd801e3012165c00f16fd0b260078d5a858f003c65f42c3801e35ba160c00f15c50af60078b0e8577003c54742b3801e2e32157c00f17550aa60078b5e8543003c5df429b801e234a14cc00f18650a360078d828517003c657427f801e372213ec00f1be909d60078c4484d3003c6d64267801e31e2131c00f17a509760078c7e84b7003c59c4257801e2b1a10cc00f157108260078b228343003c5cc418f801e2c0207fc00f155103c60078af2819f003c6b64093801e37c2031c4ab00410116312809906aa053481b8a1b074e) (ReplayFast.packedGroup 6 0x43401b807904b900de01b811706f5012e165884d059900de0018047021a0d341928025019600da023c12706920c94085851d0e72399c023969705d100de085804a804b042c012832500760c2c1bd402585c2000c06c810d004a097413482f906c200dc4e282b2806f000c134836102160c94364402580060364086810b006e18941ac832501e20f74012838081e30d3414680fd04cd00de06c810d006d03661e780d90076000c13e86c3057a0abc085884320720e0410696fa81b30c5c001810b00120d3406c826904ba069c07840d9800600241a68625062e042c034810101b204641b0833b05ad042e09e82c28183042c060409f813e131a03cc0791771044eba382130c1903fe0bb80b481bf084c5138317109a03fa014c0df222d008605a81130041002600483810126185c1978029062e21243f781d3057a00ec2ac82c281b303641344147a50201b494141438d8e0d34047815c804f009cb189344827b1864049412da5da024a094c44f0511049636386d70bf2017a045c08b016904568d68fa50296454a062c0c505310436014805881570b34b9a82c88053000c00483810126161408680a101560d4c1af8029068e003c3418325016a1124a44410d858609f404980090702187407586c325d2113cb3a82e882030c5cb2a40df9ea601b488c40d98232082204eca4901aa1b0203cc213056501468098c251f0d010e352951b2c5a163c15c83630db25aac09d402b8086001c021810100f21a94af1802b0192122cb1285e50cf20552015c0d900a204042b08079003200ac7858ee31fd2083a015c043020201e435285e10bce0b5401593f48083027406f8040805700ac0ac944928f10406b55804281b3010c03c86a52722036424480030af90366af192f501b20874080887500cd0406021805100f21a941fa82b902a10366021805100f21a9400c93d901b2006c26782b911b205ba06cc04300065aac43a80d91d5a024206cc0d911b258c206cc04300f21a940018bb325ea21d4033805103f6010c03c86a500062ecc9b392f510ea019caf181e509b613f4b55976500a20064a2d8d650276179c182822f01b1014602180790d4a0fac9b395e31ce2014400a93f50bca192c45840d9ac6203d44ec88db02022b646668b03153a036457d410182022a8207acf3301be03d2080c2f7024a1e643cf878d0ffa3d5445f8b10812b0c5cab24091811e087a021c3cf021a04541f5838125ea000c08097650092010c1a5822501221b0c71d828d041202541504091862e0dba021c01f0085012610b838080870c5c0018323009208a446e898b04020a8c02180cf065e0dcc0484049864607940244101821a045421f83eb09364bd400c8b31004e0404191837b28e207a430441018ac2126421f92f50006032c112824310ea06bc26a80fb06f60c9c2be8eab23ee040410f4115821a03541c0410d80f251ac73887e725ea043478381b70bca192c4c1410d80f251ac03897650fce0fbc97a80030196088c77681f9042a091c12481b71d523ab4a38864b1fb2232cb9d81d08213000c13e407980f20ddc08483e90be20e02084c07901ae0dda06cc61d01b101e603c809b81ae035404d41038be2306203cc43f00f104060ca80fb1c7204046fd814f253214b48d04101a26214b48b740f9865209f2075c5530585039e20b840081cb105c202406d883a01b206fc42300d901ae035806c81af17dc03640d58bfa01b2069c41b00d9031e214806c81870ffc03640c18a4612d205dc52308c502e62919398816f148c0be40218a8e008205ac54b004102ce29e8020815705cc01040a18abe0082047c55d004102363668020811300544e04023800e008a042c003052d01f6047813c80c3001c030400f8006003a038c003031101561b087e506f501260138e77011901060508041210e0a0484a404183462f3a019d5bd18ce339a008c0111d66006a008cca5088a5a7a006d3250019000e0088002806307340364025800e002a011c02b002a115465b40118022012401180f90475008e0088049047a19dc01186e319ad008e00880491051004600880c1019218fc07c837926da19d433980710e0e15dc2ce80930aba39c4018810d01763fa40128c6705b2008c06b827300821c5a012c63f06f21c1c9b682c5016e0894121832303e62f52011c0f90ce601c405d859d0aba043433a863f06f24db416c827317520402008c049002233dc03680310046189406a810d00665cac32780eb01c2039c31488ed039209641068055004a0ddc04983810bde35da012c20d0a9e01b402486cb0d464d9caf38e2d011207c4042807d0a720092044c1a92db5015608686252e5603840e4820d11da09641a881430c9e18a407380eb0a9e035403680490d961bec014939f067e4d9c4a9807d01120154042cb0d2b4a0212044c8d9032102160428a911625021605c8d7680fb01b40c0807d07e206140ff94d480fb136426b818480671d1c3258db300521c1a018c375015654cc4968b2080471634011402582f2244c0848024804701640088cf700da01241bb809300660c5c1c085ef04865a0a008c02300220c343519367088a3a1a011c0d506a212fa008c089010e0844aed8011004618d4106822b000e00c4049829b06260c94362861b262d014e18385990275000e02986a30d760c8402986a30092)))) (q (q (ReplayFast.packedGroup 6 0x4f6409f8bb30176019a013c1591669007e004801b0a2e15841ab86b3005a167400f813f0d821de470d80d30ef5007e0048003003e15841ab801b0a2e39c40a9838303d9007e0018009004e0e5c03e801b0a2e1adc016801f007e0ae40238291047d011e004867f1b12589201fc0090ff6006a00fc01f1766009c1d0803f0012158401684e50036145c1ab86b3000e167411a803d044a064c64d8bd71ce2014400a93f50f9500fe00480270742006c28b856106ae1acc35b812109a2069400383ed007a1b040ba8634807b026c004401f805a007c1294027801215841ab86bb0cce00f48ce801b0a2e009a01ec0090ac20d5c00d85170d660dc2016c0090ac20d5c0168e0d0036145c359802b0d8100b6004801b09b6133c2b083570a2e1b6401686b7007a00fc313858f237a010c4ad8059027605640cb8306807f002436c856106ae006c26d85172e661674042895b11b202e443a9271008d00f600480070012006c28b8cb711b200b435b86d9099e167401bc18d00a500b6004801b0a2e46742b083570db2009e0a9859d1ce2459a012c0090d4204d417b801b09fa045c460874d0f32056c77c831c8043442c0044019ac8a29c2007cfdf23e2092c934400da41601b4902400b800e0026006800b0011003600c82e1000609f4157800d0c420b0a006c6c3055e003418b86d70f72212c2b480212aca0b7c981828f03160af2006c00d004a023c031800f00c20022007c08701150036195800d001e043418b400f80061b1c36b800f04fe013c178400f800603e425286c710c2201496a8849000645d400795c3025a0a32007c6c70126226c30380aa801b00340048025001e000c179827f01f201842528aa30411003e001828a801b03ac1bf86c7001200941b090410606012c030818e801301340848037001200b4086800d0aa60b2c01f8266801b042401b80270ace129434c8019001200b408680cf009a1b0c007800307021b5c43086f722ea017c3ca87f706ca0d9c06d8213061e13d427d80f30019009e004802d021a033c01b83810592068417585530395003602b86d70f2a086cb56836f0612052401e83b105f6003409c40098006002402a8317019e00dc08480490dee009c17540498006002402a80cf02121b0c026831710c2201401b804900e2159c44d809280ab0d640018009019e00dc02681090d861894075838a806f000c01b800900b6013408482bd00aa01a202dc02500b600de1578037021a0134084803f00d100de157810907021b0c18b8037004901c60268003051a0d84133405b811a3b1a013c31700060d340268381004e0824146861d0095009e18b8003069a01341c08055004e0b04312833b0c3a0b5a026c01905c1012613f836105d5003e0168049001e0092024c02d021a01a40248003051a0e04157821b29261e4441b856905f200b4086805b01260cdc2c2956b1eee020c77b80811ed6170422d4049855e0064170803f85f20d844e2402d807e00640018009069a0c5c1c0804904ae0b1c172861d05f200b49b94049807e000c3128009069a0c5c1c0804904120b0419d82190c3a03f2024c3170092000c1c08055051a187410b8bb8809300fc0018009069a0c5c1c0802505160bac133861d109221844028049009a5754049404b8dae1eac424935d053e2cf201fc2af02121b0c01f834b062e0e04012804b031e0b04425884910c215a49ae88050436013418480712cea159caea82fd05f6119c092826b1ed501c610d813080970b0c1c0831702121b0c1a5884b0ad2006454182e0807f000c13e8027804e006417086c3062e0d2c6a34037811e018ca5c40278d860d2c00c82a905960aec40b837a8033000c00c401f80c6023c0ca81df043a02d49bf87708033009400f80190122009c01b803f062e090c11280710d9e024c1978333009601cc03d937f1766018c2be80790cee1a040aa81dc80f72e44023407990264dfc67b4073adc604aa038c03f062e0244039834d00f65c2201fc2c3004a007c01382430702024c086809100e601a4ba382f904be1e44ab58113106e119c77b4037804e0e0406a8027004a007c11282430a3e25dc90840278032188c012801f0fce51ac0688071062e55b42c7819b1a72050c0b4809100e600fc7768223237a3aa401386750c722ef401b80f9176601e47ec82db01be012a048c025003e0caa039c025003e0aba026c08f00c650ba01bc08f01fd00660658037004a006403994731dda0134030812280e700dc012880100e20c5c31180cd08220064087800302860ddc03981a10592084c0bd4073818625dc03982dd0a3e481a039c2af0c420c5c6f2402184260aba00cc01928e6025200cc037000600943118143003202441f483ef03fa1d442c980f72bda464c039972b11ba09dc0104095806e009400186230286006404883e900e20fbc7768e2f1f3652ac0cd8027004300dc01280030c46050c00c809107d201c407b80212e55009e1a7815d004e023a010c6c1004a188c69c8079011e018c010827902ce3b0c1424091804a188c0fe8d392df65534129947301a2047c04b8079812602ec07c8bb3257a04a4933401986ee009400c806100f25bec106832b06f6071c04a4079804a0fa406b404780c6024201bc38106ee17c4012801f04860ddc1c080931eee198c0624025804a042c0658325008e) (q (ReplayFast.packedGroup 6 0x217a015c0090022006c27e9677005a0594aca40118012001c01c8011000a0c9401f811700565a4c09b403f8012001401c8011000e18140168003064a01646238bb9168621345e340118012001c012800510f600441768041080656dc230803f072e51c4388403f85da189443d809926c900e6002803b0012001c001803f0036003427e80430f221e4c41187f300720754050958907ba29a201cc009000a0c9400d84fd007226d4054827b07ba583a021c009000e010c01c94930265010e004800706ae006c00284bf008633dc28d404390f618ec03f8e708083002417680111b7206d201fca3900060014192803f17fa010c0e1861500b2311c02081172caa21345a0404380122ff40038435003613f43638041022e45cc44c40418012001c00283250c0a21345b9403f8012001c00d800d09fa21ec0ea862505da122c050803f022e3ffc020820d042e3d747298c7301460112020c009003613f408b88990fea1e54b308bfc805b0014082402b80121b4c32e865b290e006a012c021004a001401587ff065a0124052402b809600240128005024e011c88c801b008600b40208003025e13cc88e811b062208cc2218c4d164a00acbbf90f280970094002812728b642ea024c0210161011e004801b004200940028127008600b421e8f53223e0944124910d2b7a0002021c009008200fc2508021004a006c27e8005064a131c3fa8795077a0d3c1f0800117f6132c5004041964a00240208005008600940938b83042608148794043808200940028ae71485010601283df001200940028127000e2c94112822721e500b6759802c806f313c01b403d93de2e4c97796c8806f47d48f9806d1f4100b60358f528057002486686ba804b0024885800700060d5c00286bb064a516c592868d005600944da802d007a00fc01b8a6a807f001401d403d8012001c53440378012006c27e85830be20db2016c005064a27ac5218a5b1b6e2954361821b07ba2092012c009164a442c00383e1044a00946db80a50222040c8fd40258012442c1f08001164a001c1128005004a59dc8fd89310c0a303c60685c50b8608b2012c225000a009409a8105229d00ae0018005005635745208c07004a353a015c009000a0c9488580070d8600ac51a8a3d136a28dc51d89fb09425d84430402b8012442c5fe8d53000a009409a8d4903562dca011c0650b2a081c12790f0802f1b8c3728016803f005c30a8005064a0cb400186251292029c4a2401780120034002801b0362059c19e96730a3601a400b807d000a049c42f801f00461654128824d1e99008ead982251dda07e468194cc803f217c10091131ea2443c884824f066243c411b90ca802f001419682bf128a0bfc00189490d360da4728822f0636293c3cc400d800a1b3c365808d1766007c093800d0f8e579439482bf0fba2522006c009003e4f6433886bb0db20014093801b001a19e4221891d0b62008c72a801727de4ec49f295950281005e04686dd00de0e9c00b80ba80474c4c9958c4a803f1b6c36e8005003e247456b93091c51007e004800d0ce21aeca2d808d0d962ecc00286c10f8e1cbc00c801f0e620514394966d004651dc03340238176023200fc08d0d962ecc3e381cf00ae0e5c1d086eb00de1d5c15a84492896240c23f84f30562508c07380e5075a1704baf84910fad003636e86cb0d9e008c360801f001a1dec069877910ea51e200fc009000a049c003801e8047225c03b91d1159d007e002809d0e51003636d83fb0dba1acc481844928f10016002800d003e00da002c0090036145c7388009005a006c28b800d0046578c0218225057202bc9cd802b0d821adc26781550bca001431a4023801a007c0118037aeca00f2011c009001a006c28b939b09ae008c19e84210782101a011c009001a006c28b802d27361adc267802b00161b0401188d9006d00b6006801f005a530c004802d0036003426b801f06aa00fc706829d075500b601e802c807f0024006801b0a2e4e6c1b8403d8012006c00684d706aa001c31282ed023a05fc044402d8012003401580071c010036004801b1d66002400d8517003e003433986a50d6e2c9400a86e10dca16c41f0822511b9005601e80e2801b002400d85170d7600341ce801f0dca0d3c025805d00620e3c1cd8355005a0e14001800718ce0894bbf803f1162080416a815527ea12bc03184d1002a02dc5d98019015a40f487c907524260104ac1403f808e34d2006c0090036145c00f8bc90012006c01f84cd0a2e007c01680270016003470d848715ca3444458400d8012006c01f8517099a007c01680270016023c0068d11009258c4adb88b0801b002400d851700161b8405f848b2e56179443d82db040a00f4bbf800d01b90126004803f011e006c2668517003e00b4013816b1c72516c0058d11093a03840248051232201b472c40498012006c26c801f0a2e03d406a871113b500fe004801b0a2e007c0168e0d007e0134004801b0a2e007c1e8800b1ce234440bf8647044a012431a404d8012006c28b801f005a0324243848b00921794005817f007a0894bbf800d1f5900fe004801b0a2e007c0168e0d007e4cac1538a8c809703ec08384e48093002411d81550cfe589201fc003007d011e08a80c701a63e9a01fc0090036145c7388a7b1a22478a016c6cb011a) (ReplayFast.packedGroup 4 0x1401c85f1223d010e616955f1b6901060a38fde807f3da47f28fcf1fc20e1c2798016800b001470f403d800a376a004c8bd001100e60028970806b4cdc004402f800a07da016c005183900ae28b8008804f001466d4025800a0df2011c00503c9007e0028a1e803700145ee4017800a3332008c6bf001100369cd94db04a5001e19080058012006c00284fd001a007c00385130075001e002801100462bc400480050022008c0038aed003e005c17b800d2ad5008e004801f002e003400283250022006c27e81eb13b1005e00b801f801208340068007008200aa00bc00900220014196800d064a006c27e95f100750036004801b1d660f3c0028035005a00ec004801f004a004400b800d093e0014192801b09fa03a404f401f804a004400b800d0d0608040028421266a40ac1e280c1004602cc00f4023800a004409393ad004616541038f50801b0024008801b004a003435b802713f20552016c009004a080400880170036003435b83951cf206ecade849f0d06598c1a2802d001200141928011003613f41768039005e1e4c3f980e9098d00e60028325042e084c01e402d800a0c94008800305da19640168605263e00ba01ac005007200ec0048005064a00440938003000e0bb401a84c5128a0cb4053961c80730014008812701d2))) (q (ReplayFast.packedGroup 3 0xe00880050056008c010800329e2536c03b8075001a02f400996310476269ca9c800080070014010800f017a08ec00080230006002c08d802d002a32b4019822505de00f40774015802200ac05f84130046136c42a8031006e01040768241007d003e0108011000a00ac00784db09b20052007c00b0006008400280110056008c656800f00022fec019820d15ca08942088625004a05c404784d7190a00645d980290062062c84f402580d200bc0128847222a060c8df403391ba003e0118cad0006008476e95bd1ef256cc11c800f040600cc01740058016001201ccedd2b7a56cc00740058042008c09380e921c2) (q (ReplayFast.packedGroup 2 0xc9427e803b002600040048a01033207bc10b800b0085002640680150972002453840019b6e305c000800e802b00044068a6a8027005c013801f00364bbc052801d00d1003e6de8db7182e002600480a4800308c41b2803900010036001800500160dc400682251d8e00d2006c00515862372002ceb30021) (ReplayFast.packedGroup 0 0x1ca2d80210006001400680110056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38072 : (runProg 6 (evenMask 217) (s38072,get4 s38072 0) p38072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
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
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h48 h64 h76 h79 h84 h90 h91 h102 h104 h107 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s38072 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3727,Z6865,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4806 u48 48) u76 76) u91 91) u112 112),Z7536,(R u65 Z849 65)⟩,⟨Z1787,(R (R Z5459 u91 91) u102 102),Z1787,Z1787⟩,⟨Z2722,(R Z5865 u117 117),Z2722,Z2722⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3984 u76 76),(R Z6969 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z4926 u102 102),(R Z7733 u28 28),Z1077⟩,⟨(R u7 Z1996 7),Z5550,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6228 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4390,Z7100,(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R Z5027 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,(R Z5662 u102 102),Z2245,Z2245⟩,⟨(R Z3258 u128 128),(R Z6547 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z652,(R (R Z4623 u48 48) u112 112),(R Z7288 u116 116),Z652⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5267 u102 102),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2507,(R (R Z5749 u102 102) u117 117),Z2507,Z2507⟩,⟨Z3528,Z6770,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z6889,(R u65 Z28 65)⟩,⟨Z909,(R Z4832 u76 76),Z7585,Z909⟩,⟨Z1827,(R (R Z5480 u91 91) u107 107),Z1827,Z1827⟩,⟨(R u62 Z2792 62),Z5996,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z287,(R Z4088 u107 107),Z7003,Z287⟩,⟨Z1121,(R (R (R Z4959 u48 48) u91 91) u112 112),Z7778,Z1121⟩,⟨(R u57 Z2086 57),Z5572,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6292,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z484,(R Z4435 u107 107),(R Z7150 u116 116),Z484⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5053 u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5683 u117 117),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3353,Z6664,Z3353,Z3353⟩⟩,⟨⟨Z686,(R (R Z4655 u48 48) u112 112),(R Z7358 u28 28),Z686⟩,⟨Z1649,(R Z5288 u117 117),Z1649,Z1649⟩,⟨(R Z2581 u58 58),Z5777,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3579,(R Z6796 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z6918,(R u65 Z63 65)⟩,⟨(R u20 Z973 20),(R (R Z4858 u76 76) u102 102),Z7612,(R u20 Z973 20)⟩,⟨(R u104 Z1857 104),(R (R Z5504 u91 91) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2868,Z6056,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4225 u48 48) u112 112),Z7050,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R Z4984 u48 48) u112 112),(R Z7852 u116 116),(R u7 Z1148 7)⟩,⟨Z2151,(R Z5608 u107 107),Z2151,Z2151⟩,⟨Z3124,Z6372,Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4508,Z7193,(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1485,(R Z5224 u102 102),Z1485,Z1485⟩,⟨Z2334,(R (R Z5708 u102 102) u107 107),Z2334,Z2334⟩,⟨Z3422,Z6727,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4707,(R Z7449 u28 28),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5418 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,(R (R Z5803 u107 107) u117 117),Z2619,Z2619⟩,⟨Z3635,Z6815,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,Z6938,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R Z4878 u76 76),(R Z7646 u28 28),Z1038⟩,⟨(R (R Z1921 u102 102) u117 117),Z5524,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2946 57),(R Z6132 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4339 u91 91),(R Z7072 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u20 Z1194 20),(R (R Z5008 u102 102) u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2185,(R (R Z5637 u48 48) u112 112),Z2185,Z2185⟩,⟨(R u126 Z3207 126),(R Z6456 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,(R (R Z4564 u48 48) u112 112),Z7223,Z599⟩,⟨Z1557,(R Z5247 u102 102),Z1557,Z1557⟩,⟨(R u126 Z2393 126),(R Z5726 u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,Z6750,Z3458,Z3458⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4769 u76 76) u91 91),Z7508,(R (R Z805 u76 76) u79 79)⟩,⟨Z1736,(R Z5438 u91 91),Z1736,Z1736⟩,⟨(R Z2660 u116 116),Z5837,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3671,(R Z6841 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z6871,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z4812 u76 76) u91 91),Z7549,(R u65 Z856 65)⟩,⟨Z1794,(R Z5465 u91 91),Z1794,Z1794⟩,⟨Z2732,Z5960,Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4008 u76 76) u102 102),Z6976,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z4931,(R Z7738 u28 28),Z1088⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5558 u107 107),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6244,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4395 u48 48) u112 112),Z7107,(R u65 Z430 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5036 u48 48) u112 112),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2252,Z5666,Z2252,Z2252⟩,⟨Z3317,(R Z6568 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z661,Z4632,Z7295,Z661⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5272,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R (R Z5757 u107 107) u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,Z6779,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z6893,(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4839 u76 76),(R Z7590 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1834,(R Z5486 u91 91),Z1834,Z1834⟩,⟨Z2825,Z6016,Z2825,Z2825⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4096 u48 48) u112 112),Z7024,(R Z296 u102 102)⟩,⟨Z1126,(R Z4964 u91 91),Z7799,Z1126⟩,⟨(R u57 Z2102 57),Z5580,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6308,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4464,(R Z7168 u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5210 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2304,(R (R (R Z5689 u48 48) u112 112) u117 117),Z2304,Z2304⟩,⟨Z3373,Z6708,Z3373,Z3373⟩⟩,⟨⟨Z691,(R (R Z4665 u48 48) u112 112),Z7400,Z691⟩,⟨(R Z1657 u128 128),(R (R (R Z5294 u48 48) u112 112) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2586 u58 58),(R Z5784 u117 117),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3595,Z6802,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,Z6923,(R u65 Z67 65)⟩,⟨(R u20 Z980 20),(R Z4862 u76 76),(R Z7621 u116 116),(R u20 Z980 20)⟩,⟨Z1871,(R Z5510 u102 102),Z1871,Z1871⟩,⟨(R u120 Z2908 120),Z6080,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4231,Z7056,(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z4990,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u58 58),(R Z5613 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6404,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z550,(R Z4524 u102 102),Z7202,Z550⟩,⟨Z1497,Z5229,Z1497,Z1497⟩,⟨Z2345,(R Z5712 u102 102),Z2345,Z2345⟩,⟨Z3428,Z6732,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R Z4720 u117 117),Z7471,(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5423 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,(R Z5816 u107 107),Z2630,Z2630⟩,⟨Z3647,Z6820,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3877,Z6946,(R u20 Z160 20)⟩,⟨Z1047,(R (R (R Z4883 u48 48) u76 76) u112 112),(R Z7688 u28 28),Z1047⟩,⟨Z1933,(R Z5528 u117 117),Z1933,Z1933⟩,⟨(R u121 Z2950 121),Z6168,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4347 u91 91),Z7076,(R u71 Z368 71)⟩,⟨(R u120 Z1217 120),Z5013,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2194,Z5646,Z2194,Z2194⟩,⟨Z3211,Z6472,Z3211,Z3211⟩⟩,⟨⟨Z621,Z4587,Z7244,Z621⟩,⟨Z1566,(R (R Z5251 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2415,(R (R (R Z5732 u48 48) u102 102) u112 112),Z2415,Z2415⟩,⟨Z3472,(R Z6754 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R Z4774 u76 76),Z7516,(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨Z1752,(R (R Z5445 u91 91) u107 107),Z1752,Z1752⟩,⟨(R Z2664 u116 116),(R (R Z5842 u48 48) u112 112),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3679,(R Z6847 u28 28),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,Z6880,(R u65 Z20 65)⟩,⟨(R u26 Z873 26),(R Z4818 u76 76),(R Z7562 u116 116),(R u26 Z873 26)⟩,⟨(R Z1815 u107 107),(R (R Z5469 u91 91) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2741,Z5972,Z2741,Z2741⟩⟩,⟨⟨Z262,(R (R (R Z4023 u48 48) u76 76) u112 112),Z6981,Z262⟩,⟨Z1103,Z4936,(R Z7750 u28 28),Z1103⟩,⟨(R u71 Z2019 71),(R Z5562 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6256 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 Z443 26),Z4404,Z7124,(R u26 Z443 26)⟩,⟨Z1352,(R (R Z5041 u48 48) u112 112),Z1352,Z1352⟩,⟨Z2262,(R Z5672 u107 107),Z2262,Z2262⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩,⟨⟨(R Z677 u30 30),Z4646,Z7300,(R Z677 u30 30)⟩,⟨Z1634,(R (R (R Z5278 u48 48) u107 107) u112 112),Z1634,Z1634⟩,⟨(R u121 Z2541 121),Z5766,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z6785,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,Z6898,(R u1 Z36 1)⟩,⟨(R u20 Z926 20),(R (R Z4845 u76 76) u117 117),(R (R Z7595 u28 28) u116 116),(R u20 Z926 20)⟩,⟨(R Z1843 u40 40),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u117 117),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2848 u56 56),Z6031,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4108 u117 117),Z7038,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z4969,(R Z7815 u116 116),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z5587 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6340,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z496,Z4476,(R Z7178 u28 28),Z496⟩,⟨Z1461,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1461,Z1461⟩,⟨Z2316,(R Z5694 u117 117),Z2316,Z2316⟩,⟨Z3384,Z6715,Z3384,Z3384⟩⟩,⟨⟨Z696,(R (R Z4670 u48 48) u112 112),(R Z7409 u116 116),Z696⟩,⟨(R u1 Z1666 1),(R Z5299 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),(R (R Z5792 u107 107) u117 117),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3613,Z6806,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z6929,(R u65 Z71 65)⟩,⟨(R u20 Z989 20),(R (R Z4868 u76 76) u107 107),Z7629,(R u20 Z989 20)⟩,⟨Z1885,Z5515,Z1885,Z1885⟩,⟨(R u57 Z2938 57),Z6104,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4240 u117 117),Z7060,(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z4997,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,(R (R Z5625 u48 48) u112 112),Z2166,Z2166⟩,⟨(R u62 Z3181 62),(R Z6412 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z557,(R Z4531 u102 102),Z7206,Z557⟩,⟨(R u126 Z1535 126),(R Z5236 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2354 62),(R (R Z5717 u102 102) u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,Z6737,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),(R Z4737 u76 76),(R Z7486 u116 116),(R u7 Z725 7)⟩,⟨Z1714,(R (R Z5427 u91 91) u117 117),Z1714,Z1714⟩,⟨Z2637,(R (R Z5821 u48 48) u112 112),Z2637,Z2637⟩,⟨Z3656,Z6830,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3881,Z6953,(R Z189 u76 76)⟩,⟨Z1054,(R (R (R Z4888 u48 48) u76 76) u112 112),(R Z7703 u116 116),Z1054⟩,⟨(R Z1948 u40 40),(R (R (R Z5535 u48 48) u102 102) u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2954 121),Z6184,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4356 u91 91) u117 117),Z7084,(R u1 Z389 1)⟩,⟨(R u120 Z1228 120),(R Z5017 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2204,(R Z5653 u102 102),Z2204,Z2204⟩,⟨Z3231,(R Z6496 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z632,(R (R (R Z4596 u48 48) u107 107) u112 112),(R (R Z7255 u28 28) u116 116),Z632⟩,⟨Z1579,Z5257,Z1579,Z1579⟩,⟨(R Z2425 u48 48),(R (R (R Z5737 u48 48) u102 102) u112 112),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3505,Z6760,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z819 1),(R Z4779 u76 76),(R Z7522 u28 28),(R u1 Z819 1)⟩,⟨(R Z1759 u102 102),(R (R Z5450 u91 91) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u20 Z2670 20),(R (R (R Z5848 u48 48) u112 112) u117 117),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3712,Z6853,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3757,Z6885,(R u65 Z24 65)⟩,⟨(R u26 Z881 26),(R Z4828 u76 76),(R Z7578 u28 28),(R u26 Z881 26)⟩,⟨Z1820,(R (R Z5475 u91 91) u107 107),Z1820,Z1820⟩,⟨(R u62 Z2780 62),Z5984,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z269,(R Z4064 u91 91),Z6988,Z269⟩,⟨Z1113,(R (R Z4955 u91 91) u102 102),(R Z7763 u28 28),Z1113⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5567 u48 48) u112 112),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z3030 57),Z6270,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4418,(R Z7130 u28 28),(R u26 Z459 26)⟩,⟨Z1360,Z5046,Z1360,Z1360⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z5676 u107 107) u117 117),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3339,Z6628,Z3339,Z3339⟩⟩,⟨⟨Z682,(R (R Z4650 u48 48) u112 112),Z7328,Z682⟩,⟨Z1640,(R Z5283 u107 107),Z1640,Z1640⟩,⟨(R Z2556 u117 117),(R (R Z5772 u48 48) u112 112),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3574,(R Z6791 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,Z6903,(R u1 Z42 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R (R Z4852 u48 48) u76 76) u102 102) u112 112),(R Z7603 u116 116),(R (R Z967 u84 84) u91 91)⟩,⟨(R u104 Z1849 104),(R (R Z5495 u91 91) u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u120 Z2857 120),Z6044,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4206,Z7042,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z4977,(R Z7830 u116 116),(R u7 Z1141 7)⟩,⟨Z2140,(R (R (R Z5601 u48 48) u102 102) u112 112),Z2140,Z2140⟩,⟨(R (R Z3118 u116 116) u128 128),Z6360,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z514,(R (R Z4487 u48 48) u112 112),Z7188,Z514⟩,⟨(R Z1471 u30 30),(R Z5220 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2325,Z5701,Z2325,Z2325⟩,⟨Z3390,Z6719,Z3390,Z3390⟩⟩,⟨⟨Z702,Z4688,Z7420,Z702⟩,⟨(R u1 Z1678 1),Z5305,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2612 u116 116),(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3619,Z6810,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,Z6933,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R (R Z4872 u76 76) u107 107) u117 117),Z7636,Z1023⟩,⟨Z1895,Z5520,Z1895,Z1895⟩,⟨(R u57 Z2942 57),Z6116,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4322 u91 91),Z7068,(R u7 Z342 7)⟩,⟨Z1177,(R (R Z5003 u102 102) u107 107),Z1177,Z1177⟩,⟨Z2175,(R (R Z5632 u48 48) u112 112),Z2175,Z2175⟩,⟨(R u126 Z3197 126),Z6440,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z567 u28 28),Z4560,(R Z7213 u116 116),(R Z567 u28 28)⟩,⟨(R u126 Z1546 126),Z5241,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2367 62),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3447,Z6745,Z3447,Z3447⟩⟩,⟨⟨Z779,(R (R (R Z4744 u48 48) u76 76) u112 112),Z7497,Z779⟩,⟨Z1726,(R Z5433 u91 91),Z1726,Z1726⟩,⟨Z2655,(R Z5828 u117 117),Z2655,Z2655⟩,⟨Z3665,Z6836,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3898,Z6960,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1073 u117 117),(R (R Z4899 u76 76) u117 117),(R Z7716 u116 116),(R Z1073 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5540 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z6200,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4374,Z7092,(R u1 Z405 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2213,(R Z5657 u102 102),Z2213,Z2213⟩,⟨Z3254,Z6524,Z3254,Z3254⟩⟩,⟨⟨(R Z647 u79 79),(R Z4616 u107 107),(R Z7263 u116 116),(R Z647 u79 79)⟩,⟨Z1594,(R Z5262 u102 102),Z1594,Z1594⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),(R Z5742 u102 102),(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3519,Z6764,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4800 u76 76) u91 91),(R Z7527 u28 28),(R u65 Z840 65)⟩,⟨(R Z1764 u102 102),(R (R (R Z5455 u91 91) u102 102) u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2680,Z5855,Z2680,Z2680⟩,⟨Z3718,Z6859,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z6866,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4807 u76 76) u91 91),Z7543,(R u65 Z851 65)⟩,⟨Z1788,(R (R (R Z5460 u91 91) u102 102) u117 117),Z1788,Z1788⟩,⟨Z2723,Z5868,Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3992 u76 76) u91 91),(R Z6972 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z4927,(R Z7734 u28 28),Z1079⟩,⟨(R u7 Z1997 7),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6232,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4392,Z7103,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5028 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,(R Z5663 u107 107),Z2246,Z2246⟩,⟨(R Z3259 u128 128),(R Z6548 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z653,(R (R Z4624 u48 48) u112 112),(R Z7290 u116 116),Z653⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5268 u107 107),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u57 Z2509 57),(R Z5752 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z6772,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z6890,(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4833 u76 76),(R Z7586 u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1828,Z1828⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6000,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z290,Z4092,Z7010,Z290⟩,⟨Z1123,(R Z4960 u91 91),Z7779,Z1123⟩,⟨(R u57 Z2089 57),(R Z5573 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z6296,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4442 u48 48) u112 112),Z7155,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5056,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2295,Z5685,Z2295,Z2295⟩,⟨Z3355,(R Z6668 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z687,(R (R (R Z4658 u48 48) u112 112) u117 117),Z7367,Z687⟩,⟨(R Z1654 u128 128),Z5290,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2582 u58 58),(R Z5779 u117 117),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3589,Z6797,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,Z6919,(R u65 Z64 65)⟩,⟨(R u20 Z974 20),(R (R Z4859 u76 76) u107 107),Z7614,(R u20 Z974 20)⟩,⟨Z1859,(R (R Z5505 u91 91) u117 117),Z1859,Z1859⟩,⟨Z2869,Z6060,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4226 u48 48) u112 112),(R Z7051 u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z4985,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2154,(R (R Z5610 u48 48) u112 112),Z2154,Z2154⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6376,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),Z4510,Z7198,(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨Z1487,Z5225,Z1487,Z1487⟩,⟨Z2336,(R Z5709 u102 102),Z2336,Z2336⟩,⟨Z3424,Z6728,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z4708,(R (R Z7451 u28 28) u116 116),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5419 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,(R Z5810 u107 107),Z2620,Z2620⟩,⟨Z3642,(R Z6816 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,Z6939,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R (R Z4879 u76 76) u117 117),(R Z7648 u28 28),Z1041⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5525 u48 48) u112 112),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2947 57),Z6136,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4342 u48 48) u91 91) u112 112),Z7073,(R u71 Z365 71)⟩,⟨Z1196,(R Z5010 u102 102),Z1196,Z1196⟩,⟨Z2186,Z5638,Z2186,Z2186⟩,⟨(R u126 Z3208 126),Z6460,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z606,Z4567,Z7224,Z606⟩,⟨Z1559,Z5248,Z1559,Z1559⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5727 u102 102),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3469,Z6751,Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z4770 u76 76),(R Z7510 u116 116),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1740,(R (R Z5439 u91 91) u117 117),Z1740,Z1740⟩,⟨(R Z2661 u116 116),(R (R Z5838 u48 48) u112 112),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3674,(R Z6844 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z6872 u116 116),(R u1 Z17 1)⟩,⟨Z859,(R Z4813 u76 76),(R Z7550 u116 116),Z859⟩,⟨Z1797,(R (R (R Z5466 u48 48) u91 91) u112 112),Z1797,Z1797⟩,⟨Z2735,Z5963,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4012 u76 76),Z6978,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u30 30),Z4932,(R (R Z7739 u28 28) u116 116),(R Z1098 u30 30)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5559 u48 48) u112 112),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6246,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4396 u48 48) u112 112),(R Z7108 u28 28),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5037 u48 48) u112 112),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,Z5667,Z2256,Z2256⟩,⟨Z3318,Z6572,Z3318,Z3318⟩⟩,⟨⟨Z663,(R Z4633 u117 117),(R Z7297 u28 28),Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5273 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),(R Z5759 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,Z6780,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,Z6894,(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R (R Z4840 u76 76) u107 107),(R Z7591 u28 28),(R Z915 u90 90)⟩,⟨Z1838,(R Z5487 u91 91),Z1838,Z1838⟩,⟨Z2836,Z6020,Z2836,Z2836⟩⟩,⟨⟨(R Z297 u102 102),Z4099,(R Z7025 u116 116),(R Z297 u102 102)⟩,⟨Z1127,Z4966,(R Z7801 u116 116),Z1127⟩,⟨(R u121 Z2115 121),(R Z5582 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z6312 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z491 u90 90),Z4465,(R Z7170 u116 116),(R Z491 u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5211 u91 91) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2308,(R (R Z5691 u48 48) u112 112),Z2308,Z2308⟩,⟨Z3375,(R Z6712 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z692,(R (R Z4666 u48 48) u112 112),(R Z7401 u28 28),Z692⟩,⟨(R Z1658 u128 128),(R (R Z5296 u48 48) u112 112),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2592,(R Z5785 u117 117),Z2592,Z2592⟩,⟨Z3596,Z6803,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,Z6924,(R u65 Z68 65)⟩,⟨(R u20 Z982 20),(R Z4863 u76 76),Z7622,(R u20 Z982 20)⟩,⟨Z1874,(R Z5512 u107 107),Z1874,Z1874⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6092,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4232,Z7057,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1165 71),(R Z4991 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u58 58),Z5616,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6408,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z551,(R (R (R Z4526 u48 48) u102 102) u112 112),Z7203,Z551⟩,⟨Z1498,(R Z5231 u117 117),Z1498,Z1498⟩,⟨Z2346,(R (R Z5713 u102 102) u117 117),Z2346,Z2346⟩,⟨Z3430,Z6733,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),Z4732,(R Z7472 u116 116),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R (R Z5817 u48 48) u112 112),Z2632,Z2632⟩,⟨Z3649,Z6822,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3878,Z6948,(R u20 Z161 20)⟩,⟨Z1049,(R (R (R Z4884 u48 48) u76 76) u112 112),(R Z7693 u28 28),Z1049⟩,⟨Z1934,Z5530,Z1934,Z1934⟩,⟨(R u121 Z2951 121),Z6172,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4350 u91 91),Z7078,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1222,(R (R Z5014 u48 48) u112 112),Z1222,Z1222⟩,⟨Z2195,(R Z5648 u117 117),Z2195,Z2195⟩,⟨Z3228,Z6484,Z3228,Z3228⟩⟩,⟨⟨Z623,(R Z4590 u107 107),(R Z7246 u116 116),Z623⟩,⟨Z1571,Z5252,Z1571,Z1571⟩,⟨Z2418,(R (R (R Z5733 u48 48) u102 102) u112 112),Z2418,Z2418⟩,⟨Z3500,Z6755,Z3500,Z3500⟩⟩,⟨⟨Z811,(R (R Z4775 u76 76) u107 107),Z7518,Z811⟩,⟨Z1753,(R Z5446 u91 91),Z1753,Z1753⟩,⟨Z2665,(R (R (R Z5843 u48 48) u112 112) u117 117),Z2665,Z2665⟩,⟨Z3707,Z6849,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R Z6881 u116 116),(R u65 Z21 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R (R Z4819 u48 48) u76 76) u112 112),(R Z7564 u116 116),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1816 u107 107),(R Z5471 u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2744,Z5976,Z2744,Z2744⟩⟩,⟨⟨Z265,(R (R (R Z4024 u48 48) u76 76) u112 112),(R Z6982 u28 28),Z265⟩,⟨Z1105,(R Z4952 u91 91),(R Z7751 u28 28),Z1105⟩,⟨(R u71 Z2021 71),Z5564,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6260,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4406 u117 117),(R Z7126 u116 116),(R u26 Z450 26)⟩,⟨Z1353,Z5042,Z1353,Z1353⟩,⟨(R Z2264 u48 48),(R (R (R Z5673 u48 48) u107 107) u112 112),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3326,(R Z6596 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z678 u30 30),Z4647,Z7301,(R Z678 u30 30)⟩,⟨Z1635,(R Z5279 u107 107),Z1635,Z1635⟩,⟨(R u121 Z2542 121),(R (R Z5768 u48 48) u112 112),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,Z6786,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,(R Z6899 u116 116),(R u1 Z37 1)⟩,⟨Z943,(R Z4847 u76 76),(R Z7596 u28 28),Z943⟩,⟨(R u104 Z1845 104),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2850 u56 56),Z6032,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4116,Z7039,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z4971,Z7822,(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R (R Z5591 u48 48) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6348,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z499,Z4484,Z7179,Z499⟩,⟨Z1464,(R Z5216 u91 91),Z1464,Z1464⟩,⟨Z2318,Z5696,Z2318,Z2318⟩,⟨Z3385,Z6716,Z3385,Z3385⟩⟩,⟨⟨Z699,(R (R Z4671 u48 48) u112 112),Z7412,Z699⟩,⟨(R u1 Z1668 1),Z5301,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2608 u116 116),(R Z5795 u107 107),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3614,Z6807,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R Z6930 u116 116),Z88⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R Z7630 u116 116),(R (R u20 Z992 20) u28 28)⟩,⟨Z1888,Z5516,Z1888,Z1888⟩,⟨(R u57 Z2939 57),Z6108,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,Z7061,(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z4998 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2167,Z5626,Z2167,Z2167⟩,⟨(R u62 Z3182 62),Z6416,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z559,(R (R Z4540 u102 102) u117 117),Z7207,Z559⟩,⟨(R u126 Z1536 126),Z5237,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2356 62),(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R Z6738 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z758,(R (R Z4740 u76 76) u102 102),Z7490,Z758⟩,⟨Z1717,(R Z5429 u91 91),Z1717,Z1717⟩,⟨Z2638,(R (R Z5822 u48 48) u112 112),Z2638,Z2638⟩,⟨Z3658,Z6831,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3882,Z6955,(R Z190 u84 84)⟩,⟨Z1060,(R (R Z4890 u76 76) u117 117),Z7705,Z1060⟩,⟨Z1949,(R Z5536 u102 102),Z1949,Z1949⟩,⟨(R u121 Z2955 121),Z6188,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4364 u91 91),(R Z7085 u28 28),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z5019,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,(R (R Z5654 u102 102) u107 107),Z2207,Z2207⟩,⟨(R Z3232 u64 64),Z6500,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z635,(R Z4602 u107 107),Z7258,Z635⟩,⟨Z1581,(R Z5258 u102 102),Z1581,Z1581⟩,⟨Z2427,(R Z5738 u102 102),Z2427,Z2427⟩,⟨Z3509,Z6761,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z823 1),(R Z4782 u76 76),(R Z7523 u28 28),(R u1 Z823 1)⟩,⟨(R Z1760 u102 102),(R Z5452 u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2674,(R (R (R Z5849 u48 48) u112 112) u117 117),Z2674,Z2674⟩,⟨Z3713,(R Z6854 u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z6886,(R u65 Z25 65)⟩,⟨(R u26 Z882 26),(R (R Z4829 u76 76) u107 107),Z7579,(R u26 Z882 26)⟩,⟨Z1821,(R (R Z5476 u91 91) u107 107),Z1821,Z1821⟩,⟨(R u62 Z2781 62),Z5988,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z270,Z4068,(R Z6990 u116 116),Z270⟩,⟨Z1114,(R Z4956 u91 91),(R (R Z7764 u28 28) u116 116),Z1114⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R (R Z5568 u48 48) u112 112) u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z3031 57),Z6272,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u26 Z460 26),Z4419,(R Z7133 u28 28),(R u26 Z460 26)⟩,⟨(R Z1363 u28 28),(R Z5047 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z5680 u48 48) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3341,Z6632,Z3341,Z3341⟩⟩,⟨⟨Z683,(R (R Z4651 u48 48) u112 112),(R Z7330 u116 116),Z683⟩,⟨Z1643,(R Z5284 u107 107),Z1643,Z1643⟩,⟨Z2560,(R (R Z5773 u48 48) u112 112),Z2560,Z2560⟩,⟨Z3575,Z6793,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z6905,(R u1 Z43 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4853 u76 76) u102 102),Z7605,(R (R Z968 u84 84) u91 91)⟩,⟨(R u104 Z1851 104),(R Z5498 u91 91),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2858 120),Z6047,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4212 u102 102),(R Z7043 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z4979,Z7831,(R u7 Z1143 7)⟩,⟨Z2145,(R Z5603 u102 102),Z2145,Z2145⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6363 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z515,Z4494,Z7189,Z515⟩,⟨(R Z1472 u30 30),(R Z5221 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2326,(R Z5703 u117 117),Z2326,Z2326⟩,⟨Z3412,Z6720,Z3412,Z3412⟩⟩,⟨⟨Z703,(R Z4696 u117 117),(R Z7421 u116 116),Z703⟩,⟨(R u65 Z1689 65),(R Z5308 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R (R Z5800 u48 48) u107 107) u112 112),Z2613,Z2613⟩,⟨Z3620,Z6811,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,Z6934,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1024,(R (R Z4875 u76 76) u107 107),Z7639,Z1024⟩,⟨Z1897,(R Z5521 u102 102),Z1897,Z1897⟩,⟨(R u57 Z2943 57),Z6120,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4328 u91 91) u102 102),Z7069,(R u71 Z361 71)⟩,⟨Z1182,(R (R (R Z5005 u48 48) u102 102) u112 112),Z1182,Z1182⟩,⟨Z2177,(R (R Z5633 u48 48) u112 112),Z2177,Z2177⟩,⟨(R u126 Z3198 126),(R Z6444 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4561 u48 48) u112 112),Z7216,(R Z569 u28 28)⟩,⟨(R Z1547 u90 90),Z5242,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2368 62),(R (R Z5723 u102 102) u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,(R Z6746 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z780 u48 48),(R Z4745 u76 76),(R Z7499 u116 116),(R Z780 u48 48)⟩,⟨Z1727,(R Z5435 u91 91),Z1727,Z1727⟩,⟨Z2657,Z5831,Z2657,Z2657⟩,⟨Z3666,(R Z6837 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3947 u48 48) u112 112),(R Z6961 u28 28),Z194⟩,⟨(R Z1074 u117 117),(R (R Z4900 u76 76) u117 117),Z7727,(R Z1074 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5541 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6208,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4384,(R Z7093 u116 116),(R u65 Z415 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5023 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2215,(R Z5658 u102 102),Z2215,Z2215⟩,⟨Z3255,(R Z6528 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R Z649 u79 79),(R Z4619 u107 107),Z7275,(R Z649 u79 79)⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5263 u102 102),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R (R Z2451 u79 79) u112 112),(R (R Z5743 u102 102) u117 117),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3522,Z6766,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4802 u76 76) u91 91) u102 102),(R (R Z7529 u28 28) u116 116),(R u65 Z843 65)⟩,⟨Z1765,(R (R Z5456 u91 91) u102 102),Z1765,Z1765⟩,⟨(R u20 Z2681 20),Z5856,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3719,Z6860,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R Z6867 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z4808 u76 76) u91 91),(R Z7544 u116 116),(R u65 Z853 65)⟩,⟨Z1790,(R (R Z5462 u91 91) u102 102),Z1790,Z1790⟩,⟨Z2729,(R Z5871 u117 117),Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3996 u76 76),Z6973,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z4928 u107 107),(R Z7735 u28 28),Z1082⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5555 u107 107) u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2964 121),Z6236,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4393 u48 48) u112 112),Z7104,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5029 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,Z5664,Z2250,Z2250⟩,⟨(R Z3260 u128 128),(R Z6554 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z654,Z4627,Z7293,Z654⟩,⟨Z1606,(R (R Z5270 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R Z5753 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z6776,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R Z6891 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4837 u76 76),(R Z7588 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1832,(R Z5482 u91 91),Z1832,Z1832⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6004,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z294,(R (R Z4094 u48 48) u112 112),Z7016,Z294⟩,⟨Z1124,(R Z4961 u91 91),Z7791,Z1124⟩,⟨(R u57 Z2095 57),Z5576,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6300,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4443 u48 48) u112 112),(R Z7161 u116 116),(R Z488 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5208 u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2297,(R (R Z5687 u48 48) u112 112),Z2297,Z2297⟩,⟨Z3359,Z6672,Z3359,Z3359⟩⟩,⟨⟨Z689,(R (R (R Z4659 u48 48) u112 112) u117 117),(R Z7375 u116 116),Z689⟩,⟨(R Z1655 u128 128),(R (R Z5292 u48 48) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2584 u58 58),Z5781,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3591,Z6798,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,Z6920,(R u65 Z65 65)⟩,⟨(R u20 Z976 20),(R Z4860 u76 76),Z7615,(R u20 Z976 20)⟩,⟨(R u104 Z1862 104),(R Z5508 u91 91),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2877 u117 117),(R Z6063 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4227 u48 48) u112 112),Z7054,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z4987 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u58 58),Z5611,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6380,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z547,(R Z4516 u102 102),Z7199,Z547⟩,⟨Z1495,Z5227,Z1495,Z1495⟩,⟨Z2342,(R (R (R Z5710 u48 48) u102 102) u112 112),Z2342,Z2342⟩,⟨Z3425,(R Z6729 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R Z4716 u117 117),Z7461,(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R Z5420 u91 91) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R (R Z5812 u107 107) u117 117),Z2623,Z2623⟩,⟨Z3644,Z6817,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z6940,Z141⟩,⟨Z1044,(R Z4881 u76 76),(R Z7676 u116 116),Z1044⟩,⟨(R Z1923 u117 117),Z5526,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6148,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4343 u48 48) u91 91) u112 112),Z7074,(R u71 Z366 71)⟩,⟨(R Z1206 u56 56),(R Z5011 u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2187,(R Z5639 u117 117),Z2187,Z2187⟩,⟨(R u126 Z3209 126),Z6464,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z609,Z4568,(R Z7225 u116 116),Z609⟩,⟨Z1560,(R Z5249 u107 107),Z1560,Z1560⟩,⟨Z2401,(R (R Z5728 u102 102) u117 117),Z2401,Z2401⟩,⟨Z3470,Z6752,Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R Z4772 u76 76),(R Z7512 u28 28),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1741,(R Z5441 u91 91),Z1741,Z1741⟩,⟨(R Z2662 u116 116),(R (R (R Z5839 u48 48) u112 112) u117 117),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3675,(R Z6845 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z6878,(R u1 Z18 1)⟩,⟨Z864,(R Z4814 u76 76),Z7554,Z864⟩,⟨(R Z1813 u107 107),(R Z5467 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2738,Z5964,Z2738,Z2738⟩⟩,⟨⟨Z247,(R Z4020 u76 76),Z6979,Z247⟩,⟨(R Z1101 u30 30),(R Z4933 u117 117),(R Z7740 u28 28),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),Z5560,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z6248,Z3018,Z3018⟩⟩,⟨⟨Z436,Z4399,(R Z7118 u28 28),Z436⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5038 u48 48) u112 112) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2257,(R Z5668 u117 117),Z2257,Z2257⟩,⟨Z3319,Z6576,Z3319,Z3319⟩⟩,⟨⟨Z667,(R Z4636 u117 117),Z7298,Z667⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5275,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2525 57),(R (R Z5761 u48 48) u112 112),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,Z6782,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z6895,(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4842 u48 48) u76 76) u112 112),(R Z7593 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1840 u40 40),(R (R (R Z5488 u48 48) u91 91) u112 112),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2838,(R Z6024 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R Z298 u102 102),Z4100,Z7026,(R Z298 u102 102)⟩,⟨Z1128,Z4967,(R Z7806 u116 116),Z1128⟩,⟨(R u121 Z2117 121),(R Z5583 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3079,Z6316,Z3079,Z3079⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4472 u102 102),Z7173,(R (R Z492 u76 76) u90 90)⟩,⟨Z1447,(R Z5212 u91 91),Z1447,Z1447⟩,⟨Z2310,(R (R Z5692 u48 48) u112 112),Z2310,Z2310⟩,⟨Z3376,Z6713,Z3376,Z3376⟩⟩,⟨⟨Z693,(R (R Z4667 u48 48) u112 112),Z7403,Z693⟩,⟨Z1659,(R (R Z5297 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2596,Z5788,Z2596,Z2596⟩,⟨Z3610,(R Z6804 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z6925,(R u65 Z69 65)⟩,⟨(R u20 Z983 20),(R Z4866 u76 76),Z7627,(R u20 Z983 20)⟩,⟨Z1876,Z5513,Z1876,Z1876⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6096 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z334,Z4236,(R Z7058 u28 28),Z334⟩,⟨(R u71 Z1167 71),(R (R Z4995 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2163,(R (R (R Z5618 u48 48) u107 107) u112 112),Z2163,Z2163⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z553,(R (R (R Z4527 u48 48) u102 102) u112 112),Z7204,Z553⟩,⟨Z1499,Z5233,Z1499,Z1499⟩,⟨Z2347,(R Z5715 u102 102),Z2347,Z2347⟩,⟨Z3433,Z6734,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z722 7),(R Z4734 u76 76),(R Z7477 u116 116),(R u7 Z722 7)⟩,⟨Z1706,(R Z5425 u91 91),Z1706,Z1706⟩,⟨Z2634,(R (R Z5818 u48 48) u112 112),Z2634,Z2634⟩,⟨Z3651,Z6826,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z163,Z3879,(R Z6949 u28 28),Z163⟩,⟨Z1050,(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R (R Z7695 u28 28) u116 116),Z1050⟩,⟨Z1943,Z5531,Z1943,Z1943⟩,⟨(R u121 Z2952 121),Z6176,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4352 u91 91),(R Z7080 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u120 Z1223 120),Z5015,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2196,(R Z5649 u117 117),Z2196,Z2196⟩,⟨Z3229,(R Z6488 u116 116),Z3229,Z3229⟩⟩,⟨⟨Z625,(R (R (R Z4594 u48 48) u107 107) u112 112),(R Z7253 u28 28),Z625⟩,⟨Z1574,(R Z5254 u117 117),Z1574,Z1574⟩,⟨Z2420,(R (R (R (R Z5734 u48 48) u102 102) u112 112) u117 117),Z2420,Z2420⟩,⟨Z3501,Z6756,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z7520 u116 116),(R u1 Z814 1)⟩,⟨Z1754,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1754,Z1754⟩,⟨Z2668,(R (R Z5845 u48 48) u112 112),Z2668,Z2668⟩,⟨Z3708,Z6850,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R Z6883 u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z877 20),(R (R Z4822 u76 76) u117 117),(R Z7566 u116 116),(R u20 Z877 20)⟩,⟨(R Z1817 u107 107),(R Z5472 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2772,Z5979,Z2772,Z2772⟩⟩,⟨⟨Z267,(R Z4028 u76 76),Z6985,Z267⟩,⟨Z1108,(R Z4953 u91 91),(R (R Z7752 u28 28) u116 116),Z1108⟩,⟨(R u71 Z2022 71),Z5565,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z6264,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4408 u117 117),(R Z7128 u28 28),(R u26 Z452 26)⟩,⟨Z1358,(R Z5043 u117 117),Z1358,Z1358⟩,⟨Z2266,(R Z5674 u107 107),Z2266,Z2266⟩,⟨Z3333,Z6600,Z3333,Z3333⟩⟩,⟨⟨Z679,Z4648,(R Z7310 u28 28),Z679⟩,⟨Z1637,(R Z5280 u107 107),Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R (R Z5769 u48 48) u112 112),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z6789,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,Z6900,(R u1 Z39 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4849 u76 76) u102 102),Z7601,(R (R Z964 u84 84) u91 91)⟩,⟨Z1846,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1846,Z1846⟩,⟨Z2851,Z6038,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z315 7),Z4197,Z7040,(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z4972 u48 48) u112 112),Z7827,(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),Z5597,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6352,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4485 u48 48) u112 112),Z7185,Z503⟩,⟨(R Z1469 u30 30),(R Z5217 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,(R Z5698 u117 117),Z2320,Z2320⟩,⟨Z3386,Z6717,Z3386,Z3386⟩⟩,⟨⟨Z700,Z4676,(R Z7413 u28 28),Z700⟩,⟨(R u1 Z1672 1),Z5302,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2610 u116 116),(R (R (R Z5796 u48 48) u107 107) u112 112),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3615,(R Z6808 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,Z6931,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4870 u76 76) u107 107),Z7631,(R (R u20 Z994 20) u28 28)⟩,⟨Z1893,(R Z5517 u117 117),Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6112,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4251,Z7062,(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5001,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z5628 u117 117),Z2171,Z2171⟩,⟨(R u62 Z3191 62),Z6424,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z561,(R Z4548 u102 102),Z7209,Z561⟩,⟨(R u126 Z1541 126),(R Z5238 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2358 62),(R (R Z5719 u102 102) u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,Z6739,Z3445,Z3445⟩⟩,⟨⟨Z770,(R (R Z4742 u76 76) u107 107),(R Z7491 u28 28),Z770⟩,⟨Z1723,(R Z5430 u91 91),Z1723,Z1723⟩,⟨Z2639,(R Z5824 u117 117),Z2639,Z2639⟩,⟨Z3661,Z6832,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3883,Z6956,(R (R Z191 u76 76) u84 84)⟩,⟨Z1070,(R Z4893 u76 76),Z7708,Z1070⟩,⟨(R Z1950 u40 40),(R Z5537 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2956 121),Z6192,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4367 u91 91),Z7086,(R u1 Z398 1)⟩,⟨Z1235,Z5020,Z1235,Z1235⟩,⟨Z2210,(R Z5655 u102 102),Z2210,Z2210⟩,⟨(R Z3233 u64 64),Z6508,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z644,(R Z4603 u107 107),Z7261,Z644⟩,⟨Z1583,(R Z5260 u102 102),Z1583,Z1583⟩,⟨Z2441,(R (R Z5739 u102 102) u117 117),Z2441,Z2441⟩,⟨Z3512,(R Z6762 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z828 1),(R Z4783 u76 76),(R Z7524 u28 28),(R u1 Z828 1)⟩,⟨(R Z1761 u102 102),(R Z5453 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u20 Z2675 20),(R (R Z5852 u48 48) u112 112),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3715,Z6855,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,Z6887,(R u65 Z26 65)⟩,⟨(R u26 Z884 26),(R Z4830 u76 76),Z7581,(R u26 Z884 26)⟩,⟨Z1822,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1822,Z1822⟩,⟨(R u62 Z2789 62),(R Z5992 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z271,(R Z4080 u102 102),(R Z6997 u28 28),Z271⟩,⟨Z1118,(R (R Z4957 u91 91) u107 107),(R (R Z7766 u28 28) u116 116),Z1118⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R Z5570 u48 48) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u57 Z3032 57),Z6284,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z462,Z4420,(R Z7134 u28 28),Z462⟩,⟨(R Z1364 u28 28),Z5049,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z5681,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3351,Z6644,Z3351,Z3351⟩⟩,⟨⟨Z684,(R (R Z4652 u48 48) u112 112),(R Z7333 u28 28),Z684⟩,⟨Z1644,(R (R Z5285 u48 48) u112 112),Z1644,Z1644⟩,⟨Z2572,Z5774,Z2572,Z2572⟩,⟨Z3577,Z6794,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,Z6906,(R u1 Z44 1)⟩,⟨(R Z969 u91 91),(R (R Z4854 u76 76) u102 102),Z7608,(R Z969 u91 91)⟩,⟨Z1853,(R (R Z5499 u91 91) u117 117),Z1853,Z1853⟩,⟨(R u120 Z2859 120),Z6048,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4216,Z7044,(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z4981,(R Z7840 u116 116),(R u7 Z1145 7)⟩,⟨Z2147,(R (R Z5604 u102 102) u117 117),Z2147,Z2147⟩,⟨(R Z3120 u128 128),(R Z6364 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z519,(R Z4498 u117 117),Z7191,Z519⟩,⟨Z1476,Z5222,Z1476,Z1476⟩,⟨Z2328,(R Z5704 u117 117),Z2328,Z2328⟩,⟨Z3413,Z6722,Z3413,Z3413⟩⟩,⟨⟨Z704,Z4704,(R Z7442 u116 116),Z704⟩,⟨(R u65 Z1692 65),(R Z5309 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2616,(R (R (R Z5801 u48 48) u107 107) u112 112),Z2616,Z2616⟩,⟨Z3632,Z6812,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R Z6936 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,(R (R (R Z4876 u48 48) u76 76) u112 112),(R Z7641 u116 116),Z1030⟩,⟨(R Z1919 u102 102),Z5522,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2944 57),Z6124,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4332 u91 91),Z7070,(R u71 Z362 71)⟩,⟨Z1184,(R Z5006 u102 102),Z1184,Z1184⟩,⟨Z2180,(R (R (R Z5634 u48 48) u112 112) u117 117),Z2180,Z2180⟩,⟨(R u126 Z3199 126),Z6448,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4562 u48 48) u112 112),(R Z7217 u28 28),(R Z570 u28 28)⟩,⟨Z1553,(R Z5243 u117 117),Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R (R Z5724 u102 102) u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z6748,Z3454,Z3454⟩⟩,⟨⟨(R Z782 u48 48),(R Z4746 u76 76),(R Z7502 u28 28),(R Z782 u48 48)⟩,⟨Z1729,(R (R (R Z5436 u48 48) u91 91) u112 112),Z1729,Z1729⟩,⟨Z2658,(R Z5833 u117 117),Z2658,Z2658⟩,⟨Z3668,Z6838,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3966,Z6965,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u117 117),(R Z4922 u91 91),(R Z7728 u116 116),(R Z1075 u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5544 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z6212,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4387 u107 107),Z7096,(R u65 Z418 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5024 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2242,(R (R Z5659 u102 102) u117 117),Z2242,Z2242⟩,⟨Z3256,Z6532,Z3256,Z3256⟩⟩,⟨⟨Z650,(R (R Z4621 u48 48) u112 112),(R Z7276 u116 116),Z650⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z5264 u102 102) u117 117),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),(R Z5746 u102 102),(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3524,Z6768,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4803 u76 76) u91 91),(R Z7530 u28 28),(R u65 Z845 65)⟩,⟨Z1767,(R (R (R (R Z5457 u48 48) u91 91) u102 102) u112 112),Z1767,Z1767⟩,⟨(R u20 Z2682 20),(R Z5858 u117 117),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3722,(R Z6861 u116 116),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z6868,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4809 u76 76) u91 91) u117 117),Z7548,(R u65 Z854 65)⟩,⟨Z1791,(R (R Z5463 u91 91) u102 102),Z1791,Z1791⟩,⟨Z2731,Z5956,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4002 u76 76),Z6975,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1086,(R (R Z4930 u48 48) u112 112),(R Z7737 u28 28),Z1086⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5557 u107 107),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6240,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4394 u48 48) u112 112),(R Z7105 u116 116),(R u65 Z428 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5035,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2251,(R (R Z5665 u48 48) u112 112),Z2251,Z2251⟩,⟨(R Z3261 u128 128),(R Z6560 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z657,Z4630,Z7294,Z657⟩,⟨Z1614,Z5271,Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R Z6777 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z6892,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z4838 u76 76) u102 102),(R Z7589 u28 28),(R Z913 u84 84)⟩,⟨Z1833,(R Z5483 u91 91),Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z6008,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4095 u48 48) u112 112),Z7023,(R Z295 u102 102)⟩,⟨Z1125,(R (R Z4962 u91 91) u117 117),(R Z7794 u116 116),Z1125⟩,⟨(R u57 Z2100 57),(R Z5577 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3055 121),Z6304,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4456 u117 117),Z7167,(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5209 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2299,(R (R Z5688 u48 48) u112 112),Z2299,Z2299⟩,⟨Z3372,(R Z6704 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z690,(R (R (R Z4660 u48 48) u112 112) u117 117),Z7398,Z690⟩,⟨(R Z1656 u128 128),(R (R Z5293 u48 48) u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2585 u58 58),Z5782,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3593,Z6799,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R Z6922 u28 28),(R u65 Z66 65)⟩,⟨(R u20 Z977 20),(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z7616 u116 116),(R u20 Z977 20)⟩,⟨(R Z1868 u116 116),Z5509,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6068,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4228 u48 48) u112 112),Z7055,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z4989,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u58 58),Z5612,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6400,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z548,(R (R Z4520 u102 102) u107 107),(R Z7200 u116 116),Z548⟩,⟨Z1496,(R (R Z5228 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2344,(R Z5711 u102 102),Z2344,Z2344⟩,⟨Z3427,Z6731,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z4718 u117 117),(R Z7466 u116 116),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z5421 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,(R (R Z5813 u107 107) u117 117),Z2629,Z2629⟩,⟨Z3645,Z6818,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3876,(R Z6944 u116 116),(R u20 Z158 20)⟩,⟨Z1046,(R Z4882 u76 76),(R Z7685 u116 116),Z1046⟩,⟨Z1931,Z5527,Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6155,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4344 u48 48) u91 91) u112 112),Z7075,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u120 Z1212 120),(R Z5012 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2188,Z5642,Z2188,Z2188⟩,⟨(R (R u126 Z3210 126) u128 128),Z6468,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z620,(R Z4576 u117 117),Z7227,Z620⟩,⟨Z1563,Z5250,Z1563,Z1563⟩,⟨Z2413,(R Z5730 u102 102),Z2413,Z2413⟩,⟨Z3471,Z6753,Z3471,Z3471⟩⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R (R Z4773 u76 76) u102 102),Z7515,(R (R Z808 u79 79) u112 112)⟩,⟨Z1746,(R (R Z5443 u91 91) u102 102),Z1746,Z1746⟩,⟨(R Z2663 u116 116),(R (R Z5841 u48 48) u112 112),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3677,(R (R Z6846 u28 28) u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z6879 u116 116),(R u65 Z19 65)⟩,⟨(R u26 Z869 26),(R Z4816 u76 76),Z7561,(R u26 Z869 26)⟩,⟨Z1814,(R Z5468 u91 91),Z1814,Z1814⟩,⟨Z2740,Z5968,Z2740,Z2740⟩⟩,⟨⟨Z261,(R (R (R Z4022 u48 48) u76 76) u112 112),(R Z6980 u116 116),Z261⟩,⟨(R Z1102 u30 30),Z4935,(R (R Z7746 u28 28) u116 116),(R Z1102 u30 30)⟩,⟨(R u71 Z2018 71),Z5561,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z6252,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z440,Z4400,Z7119,Z440⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5040 u48 48) u112 112),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,Z5670,Z2258,Z2258⟩,⟨Z3321,Z6580,Z3321,Z3321⟩⟩,⟨⟨(R Z675 u30 30),Z4644,Z7299,(R Z675 u30 30)⟩,⟨Z1633,Z5276,Z1633,Z1633⟩,⟨(R u121 Z2535 121),(R Z5764 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,(R Z6783 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z6897,Z35⟩,⟨Z917,(R Z4843 u76 76),(R Z7594 u28 28),Z917⟩,⟨Z1842,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1842,Z1842⟩,⟨Z2839,Z6028,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z304 7),Z4104,Z7037,(R u7 Z304 7)⟩,⟨Z1129,(R Z4968 u102 102),(R Z7813 u116 116),Z1129⟩,⟨(R u121 Z2119 121),Z5586,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6328,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4473,Z7175,Z493⟩,⟨Z1459,(R (R Z5213 u91 91) u107 107),Z1459,Z1459⟩,⟨Z2313,Z5693,Z2313,Z2313⟩,⟨Z3382,Z6714,Z3382,Z3382⟩⟩,⟨⟨Z695,(R (R Z4668 u48 48) u112 112),Z7407,Z695⟩,⟨(R u1 Z1663 1),Z5298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R (R (R Z5789 u48 48) u107 107) u112 112),Z2605,Z2605⟩,⟨Z3611,Z6805,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z6926,(R u65 Z70 65)⟩,⟨(R u20 Z986 20),(R Z4867 u76 76),(R Z7628 u116 116),(R u20 Z986 20)⟩,⟨Z1879,(R (R Z5514 u48 48) u112 112),Z1879,Z1879⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6100,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4239 u117 117),Z7059,(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z4996,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,(R Z5619 u107 107),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6411 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z555,(R (R (R Z4528 u48 48) u102 102) u112 112),(R Z7205 u28 28),Z555⟩,⟨(R u126 Z1530 126),Z5234,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2348,(R Z5716 u102 102),Z2348,Z2348⟩,⟨Z3437,Z6735,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4736 u76 76) u91 91),Z7483,(R u7 Z723 7)⟩,⟨Z1712,(R Z5426 u91 91),Z1712,Z1712⟩,⟨Z2635,(R (R (R Z5819 u48 48) u112 112) u117 117),Z2635,Z2635⟩,⟨Z3654,(R Z6829 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3880,Z6952,(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R (R (R Z4887 u48 48) u76 76) u112 112),Z7701,Z1051⟩,⟨(R Z1945 u40 40),(R Z5534 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2953 121),Z6180,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R (R Z4354 u91 91) u117 117),Z7082,Z387⟩,⟨(R u120 Z1224 120),Z5016,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2198,Z5652,Z2198,Z2198⟩,⟨Z3230,Z6492,Z3230,Z3230⟩⟩,⟨⟨Z631,(R (R (R Z4595 u48 48) u107 107) u112 112),(R Z7254 u28 28),Z631⟩,⟨Z1577,Z5256,Z1577,Z1577⟩,⟨(R Z2423 u48 48),(R (R (R Z5736 u48 48) u102 102) u112 112),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3503,Z6758,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z817 1),(R Z4778 u76 76),Z7521,(R u1 Z817 1)⟩,⟨Z1758,(R Z5448 u91 91),Z1758,Z1758⟩,⟨Z2669,(R (R Z5846 u48 48) u112 112),Z2669,Z2669⟩,⟨Z3710,Z6852,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z6884,(R u65 Z23 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4825 u76 76),(R Z7568 u28 28),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1818,(R (R (R (R Z5474 u48 48) u91 91) u107 107) u112 112),Z1818,Z1818⟩,⟨(R u62 Z2777 62),Z5980,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z268,(R Z4032 u76 76),Z6986,Z268⟩,⟨Z1112,(R Z4954 u91 91),(R Z7753 u28 28),Z1112⟩,⟨(R u71 Z2023 71),(R (R Z5566 u48 48) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),Z6268,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u26 Z456 26),Z4416,(R Z7129 u28 28),(R u26 Z456 26)⟩,⟨Z1359,Z5045,Z1359,Z1359⟩,⟨Z2282,(R Z5675 u107 107),Z2282,Z2282⟩,⟨Z3337,Z6614,Z3337,Z3337⟩⟩,⟨⟨Z680,(R (R Z4649 u48 48) u112 112),(R Z7322 u28 28),Z680⟩,⟨Z1638,(R (R Z5281 u107 107) u117 117),Z1638,Z1638⟩,⟨(R u121 Z2548 121),(R (R (R Z5770 u48 48) u112 112) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z6790,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,Z6901,(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4850 u76 76) u102 102) u107 107),Z7602,(R Z966 u84 84)⟩,⟨Z1848,(R Z5494 u91 91),Z1848,Z1848⟩,⟨(R u120 Z2856 120),Z6040,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4203,Z7041,(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z4975 u117 117),(R Z7828 u116 116),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5598 u102 102),Z2136,Z2136⟩,⟨Z3107,Z6356,Z3107,Z3107⟩⟩,⟨⟨Z512,(R (R Z4486 u48 48) u112 112),(R Z7186 u116 116),Z512⟩,⟨(R Z1470 u30 30),(R (R Z5218 u91 91) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2323,Z5700,Z2323,Z2323⟩,⟨Z3388,Z6718,Z3388,Z3388⟩⟩,⟨⟨Z701,(R Z4679 u117 117),Z7419,Z701⟩,⟨(R u1 Z1677 1),(R Z5303 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2611,(R (R (R Z5797 u48 48) u107 107) u112 112),Z2611,Z2611⟩,⟨Z3616,Z6809,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,Z6932,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4871 u76 76) u107 107),(R Z7633 u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1894,Z5519,Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6115,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4316 u91 91),Z7064,(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5002 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,Z5631,Z2173,Z2173⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6428,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z564,(R Z4556 u107 107),Z7211,Z564⟩,⟨(R u126 Z1542 126),(R (R Z5240 u48 48) u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2365 62),(R (R Z5720 u102 102) u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3446,Z6744,Z3446,Z3446⟩⟩,⟨⟨Z775,(R Z4743 u76 76),Z7494,Z775⟩,⟨Z1724,(R (R Z5432 u91 91) u102 102),Z1724,Z1724⟩,⟨Z2652,Z5826,Z2652,Z2652⟩,⟨Z3663,Z6835,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3886,(R Z6957 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R Z4897 u76 76),Z7714,(R Z1072 u117 117)⟩,⟨Z1977,(R (R Z5538 u102 102) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6196 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4371,Z7091,(R u1 Z404 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5021 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2212,(R (R (R Z5656 u48 48) u102 102) u112 112),Z2212,Z2212⟩,⟨(R Z3234 u64 64),Z6512,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4604 u107 107),Z7262,(R Z646 u79 79)⟩,⟨Z1588,(R (R (R Z5261 u48 48) u102 102) u112 112),Z1588,Z1588⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),(R Z5741 u102 102),(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3517,Z6763,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4799 u76 76) u91 91),(R Z7525 u28 28),(R u1 Z830 1)⟩,⟨(R Z1763 u102 102),(R (R Z5454 u91 91) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u20 Z2676 20),(R Z5853 u117 117),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3716,Z6856,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,Z6888,(R u65 Z27 65)⟩,⟨Z897,(R (R (R Z4831 u48 48) u76 76) u112 112),Z7584,Z897⟩,⟨Z1826,(R (R Z5479 u91 91) u107 107),Z1826,Z1826⟩,⟨(R u62 Z2790 62),Z5995,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z272,Z4084,(R Z6998 u28 28),Z272⟩,⟨Z1119,(R Z4958 u91 91),(R (R Z7768 u28 28) u116 116),Z1119⟩,⟨Z2083,(R (R Z5571 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z6288 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,Z4422,(R (R Z7135 u28 28) u116 116),Z473⟩,⟨(R Z1365 u28 28),(R Z5052 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z5682,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3352,Z6652,Z3352,Z3352⟩⟩,⟨⟨Z685,(R (R Z4654 u48 48) u112 112),Z7337,Z685⟩,⟨Z1646,Z5287,Z1646,Z1646⟩,⟨Z2576,(R Z5775 u117 117),Z2576,Z2576⟩,⟨Z3578,Z6795,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,Z6911,(R u65 Z62 65)⟩,⟨(R u20 Z971 20),(R (R Z4857 u76 76) u102 102),(R Z7610 u116 116),(R u20 Z971 20)⟩,⟨(R u104 Z1855 104),(R Z5502 u91 91),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u120 Z2860 120),Z6052,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4224,Z7049,(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z4983,(R Z7849 u116 116),(R u7 Z1146 7)⟩,⟨Z2149,(R Z5606 u102 102),Z2149,Z2149⟩,⟨(R (R Z3123 u116 116) u128 128),Z6368,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4506,(R Z7192 u28 28),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1484,Z5223,Z1484,Z1484⟩,⟨Z2330,Z5707,Z2330,Z2330⟩,⟨Z3415,Z6725,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),Z4706,(R Z7444 u28 28),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5312,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2618,(R Z5802 u107 107),Z2618,Z2618⟩,⟨Z3633,Z6814,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z6937,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z4877 u76 76),(R Z7643 u28 28),Z1032⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5523 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2945 57),Z6128,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4336 u91 91) u107 107),Z7071,(R u71 Z363 71)⟩,⟨(R u20 Z1193 20),(R Z5007 u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2183,(R (R Z5636 u48 48) u112 112),Z2183,Z2183⟩,⟨(R u126 Z3204 126),Z6452,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4563 u48 48) u112 112),Z7220,(R Z572 u28 28)⟩,⟨Z1554,Z5245,Z1554,Z1554⟩,⟨(R u126 Z2384 126),(R (R (R Z5725 u48 48) u102 102) u112 112),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,Z6749,Z3456,Z3456⟩⟩,⟨⟨Z798,(R Z4750 u76 76),Z7505,Z798⟩,⟨Z1734,(R Z5437 u91 91),Z1734,Z1734⟩,⟨Z2659,(R Z5834 u117 117),Z2659,Z2659⟩,⟨Z3670,(R Z6839 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3976 u76 76),Z6967,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z4925,(R Z7732 u116 116),Z1076⟩,⟨(R u7 Z1995 7),Z5549,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6224,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4388 u107 107),(R Z7097 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5025 u107 107) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,(R Z5661 u102 102),Z2244,Z2244⟩,⟨Z3257,(R Z6536 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4622 u48 48) u112 112),Z7287,(R Z651 u79 79)⟩,⟨(R Z1603 u79 79),(R Z5266 u102 102),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R (R Z2453 u79 79) u107 107),(R (R Z5748 u102 102) u117 117),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3527,(R Z6769 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4804 u76 76) u91 91) u107 107),Z7532,(R u65 Z847 65)⟩,⟨Z1773,(R (R Z5458 u91 91) u102 102),Z1773,Z1773⟩,⟨(R u20 Z2686 20),(R Z5859 u117 117),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3725,Z6863,Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38072 ok38072)
