import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s25893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301525556) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 1103472078591655956) (lf 11476967587) (lf 11476967587)) (node (lf 14295916691) (lf 7453205258689818394636) (lf 14295916691) (lf 14295916691)) (lf 3260753)) (node (node (lf 352267) (lf 105565599039546) (lf 352267) (lf 352267)) (node (lf 169328347856932) (lf 1103486373048336416) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832803997) (lf 909808495569223700) (lf 14832803997) (lf 14832803997)) (lf 102258474123275)) (node (node (lf 117108525670533) (lf 981894675970048072) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911309471) (lf 134702925938750) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728691) (lf 87967910199328) (lf 1728691) (lf 1728691)) (lf 1867787)) (node (node (lf 18143888187405) (lf 136354475212896) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259987013) (lf 7305658325498614562824) (lf 57729259987013) (lf 57729259987013)) (node (lf 3260687) (lf 972888577166475338) (lf 3260687) (lf 3260687)) (lf 123156845822004))) (node (node (node (lf 1204359) (lf 8486340043499488362550) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 137998642249748) (lf 1368103) (lf 1368103)) (node (lf 9003002018649834406036) (lf 7453340366678639755276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244383)) (node (node (lf 385035) (lf 1026940574290886714) (lf 385035) (lf 385035)) (node (lf 105015642841255) (lf 1103486373316771876) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101296800) (lf 101165136740374) (lf 15101296800) (lf 15101296800)) (lf 954865384912748602)) (node (node (lf 10805764233) (lf 136352864600136) (lf 10805764233) (lf 10805764233)) (node (lf 12953526433) (lf 1103500669518282826) (lf 12953526433) (lf 12953526433)) (node (lf 16712130791) (lf 909828290939273254) (lf 16712130791) (lf 16712130791)) (lf 1116978477548339228)) (node (node (lf 121506572181645) (lf 1130494775062216712) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874249) (lf 7453367386077380771848) (lf 57729796874249) (lf 57729796874249)) (lf 3391773) (lf 981890283426496576))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (node (lf 162734700544036) (lf 1130514567211335702) (lf 162734700544036) (lf 162734700544036)) (node (lf 66526426882121) (lf 6125012668180596998164) (lf 66526426882121) (lf 66526426882121)) (lf 3375481)) (node (node (lf 2214731785) (lf 109964048269376) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 1130512369261789222) (lf 1531963) (lf 1531963)) (node (lf 13208400238713586335814) (lf 7010483408616565243930) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 1035937874518523976)) (node (node (lf 828750302433935496) (lf 15302557780) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235375299) (lf 630578721601978376) (lf 15235375299) (lf 15235375299)) (node (lf 2056413) (lf 104465953521726) (lf 2056413) (lf 2056413)) (lf 9150449837458353291292)) (node (node (lf 253975) (lf 134699302060040) (lf 253975) (lf 253975)) (node (lf 119860593516682) (lf 6124985642184786214924) (lf 119860593516682) (lf 119860593516682)) (lf 3375413) (lf 1117012565899018330))) (node (node (node (lf 188423) (lf 9150566945342316298294) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1130507970409906202) (lf 4228243499) (lf 4228243499)) (node (lf 16711885001) (lf 720657311219318804) (lf 16711885001) (lf 16711885001)) (lf 837755301926486044)) (node (node (lf 14161191059) (lf 1026940574693539904) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 138001461477438) (lf 12953559213) (lf 12953559213)) (node (lf 679987) (lf 972862188887408666) (lf 679987) (lf 679987)) (lf 704523)) (node (node (lf 102814874558611) (lf 15435874390) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 5903651732698609958920) (lf 1630279) (lf 1630279)) (node (lf 3449251) (lf 7969885257028256448574) (lf 3449251) (lf 3449251)) (lf 8265123215508996046876)) (node (node (lf 123705863954589) (lf 1130507969470382092) (lf 123705863954589) (lf 123705863954589)) (node (lf 5302214727) (lf 6051225687487578062860) (lf 5302214727) (lf 5302214727)) (lf 3408193) (lf 105558888153140)))) (node (node (node (node (lf 286731) (lf 15033172020) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 1130496974890811412) (lf 12013854883) (lf 12013854883)) (node (lf 1744981) (lf 7010510422517748121612) (lf 1744981) (lf 1744981)) (lf 3424597)) (node (node (lf 1400971) (lf 8043681238323460374586) (lf 1400971) (lf 1400971)) (node (lf 1499191) (lf 1103492970118201376) (lf 1499191) (lf 1499191)) (node (lf 794711) (lf 6125012669280108625942) (lf 794711) (lf 794711)) (lf 1105972)) (node (node (lf 10256777031044682629126) (lf 1117002666804428872) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015844192414) (lf 1130514570298343492) (lf 105015844192414) (lf 105015844192414)) (node (lf 2007253) (lf 891813892295540772) (lf 2007253) (lf 2007253)) (lf 15436177510)) (node (node (lf 1279038238836817932) (lf 1103458883646619656) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453641) (lf 855785093397463048) (lf 44535120453641) (lf 44535120453641)) (lf 3195157) (lf 100067101556790))) (node (node (node (lf 1335435) (lf 7822284278442500816950) (lf 1335435) (lf 1335435)) (node (lf 6912663591) (lf 1130491477466808342) (lf 6912663591) (lf 6912663591)) (node (lf 5973401671) (lf 891789697402585100) (lf 5973401671) (lf 5973401671)) (lf 3408225)) (node (node (lf 1187975) (lf 123157785346106) (lf 1187975) (lf 1187975)) (node (lf 135802505322647) (lf 1103492970386636836) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504023779) (lf 855766397941694486) (lf 15504023779) (lf 15504023779)) (lf 1008908577555300359)) (node (node (lf 14563860617) (lf 1035944469373567060) (lf 14563860617) (lf 14563860617)) (node (lf 5033730115) (lf 134704670638160) (lf 5033730115) (lf 5033730115)) (node (lf 2039929) (lf 7305766428382346068006) (lf 2039929) (lf 2039929)) (lf 1026920781068025884)) (node (node (lf 8117414157133615939724) (lf 138001058430984) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119310502125765) (lf 891787498379329544) (lf 119310502125765) (lf 119310502125765)) (lf 3211553) (lf 12886310976))) (node (node (node (lf 10000343173) (lf 8265096208204882935862) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 1130522263792844822) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526963769417) (lf 7231817312605183361044) (lf 66526963769417) (lf 66526963769417)) (lf 3473785)) (node (node (lf 10805715085) (lf 8265096213702441074752) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814563866) (lf 1130522264866586662) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16577781959) (lf 6272640667264605274138) (lf 16577781959) (lf 16577781959)) (lf 1117002668079775816)) (node (node (lf 972878685320429704) (lf 1008926169741606998) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 125907571876035) (lf 7231790284410349322248) (lf 125907571876035) (lf 125907571876035)) (node (lf 1810621) (lf 972885284000301124) (lf 1810621) (lf 1810621)) (lf 109961632350236)) (node (node (lf 12819112095) (lf 1103464381473275916) (lf 12819112095) (lf 12819112095)) (node (lf 5436432397) (lf 7231790286609372577804) (lf 5436432397) (lf 5436432397)) (lf 3522869) (lf 1867948))) (node (node (node (lf 1237127) (lf 9150593966940080570422) (lf 1237127) (lf 1237127)) (node (lf 1581201) (lf 137999044706330) (lf 1581201) (lf 1581201)) (node (lf 1558295504352788506) (lf 855785094202769428) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 10470121500)) (node (node (lf 12013756563) (lf 8486511185782886891584) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 134703731900490) (lf 1564735) (lf 1564735)) (node (lf 2007267) (lf 7305658338692754096160) (lf 2007267) (lf 2007267)) (lf 1008926172627337306)) (node (node (lf 120407194820755) (lf 8486511200076538052698) (lf 120407194820755) (lf 120407194820755)) (node (lf 98530627489893313900199942) (lf 7453178234893030866952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3178761) (lf 891820483728162884) (lf 3178761) (lf 3178761)) (lf 1026943870812553244)) (node (node (lf 12953329821) (lf 1103492968776024076) (lf 12953329821) (lf 12953329821)) (node (lf 1695947) (lf 7010456379322219577356) (lf 1695947) (lf 1695947)) (lf 3547567) (lf 12885426228)))) (node (node (node (node (lf 548899) (lf 15435874356) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1103489670777962516) (lf 1351717) (lf 1351717)) (node (lf 1531272257522515988) (lf 7305676342096147333132) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3359063)) (node (node (lf 95118293049477) (lf 954865381355978810) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091763) (lf 1103500666699710496) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288977) (lf 720658409120333846) (lf 6510288977) (lf 6510288977)) (lf 864791193073483830)) (node (node (lf 10671546515) (lf 1026943873765343304) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028256) (lf 1130514570432561222) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121147479) (lf 891802891542118436) (lf 8121147479) (lf 8121147479)) (lf 900814493943660572)) (node (node (lf 86322065875085) (lf 1130485978969063432) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852101) (lf 972878683709308936) (lf 48933703852101) (lf 48933703852101)) (lf 3227927) (lf 102266124812346))) (node (node (node (lf 1597603) (lf 1026926280371077174) (lf 1597603) (lf 1597603)) (node (lf 100066766635142) (lf 1130494776001740822) (lf 100066766635142) (lf 100066766635142)) (node (lf 7986667543) (lf 909804097522712588) (lf 7986667543) (lf 7986667543)) (lf 3457383)) (node (node (lf 1695883) (lf 1117018064396681274) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 1103500666968145956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 909809593470238742) (lf 15504007331) (lf 15504007331)) (lf 12483387450)) (node (node (lf 14563942549) (lf 1026940576035717204) (lf 14563942549) (lf 14563942549)) (node (lf 13356277955) (lf 138003205652568) (lf 13356277955) (lf 13356277955)) (node (lf 206716307046488) (lf 91266445082662) (lf 206716307046488) (lf 206716307046488)) (lf 837755298369716252)) (node (node (lf 2214846491) (lf 1130511267736879112) (lf 2214846491) (lf 2214846491)) (node (lf 118760746303684) (lf 909801898499457032) (lf 118760746303684) (lf 118760746303684)) (lf 3227943) (lf 116559775973460))) (node (node (node (lf 11074117765) (lf 1008906378532274230) (lf 11074117765) (lf 11074117765)) (node (lf 102266058326154) (lf 1130491477735243802) (lf 102266058326154) (lf 102266058326154)) (node (lf 136904298930389) (lf 6051252713483388846100) (lf 136904298930389) (lf 136904298930389)) (lf 3219847)) (node (node (lf 1319057) (lf 9150539929242110165056) (lf 1319057) (lf 1319057)) (node (lf 9224227824150620029098) (lf 1130507971483648042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8121032807) (lf 7453232287984164061210) (lf 8121032807) (lf 8121032807)) (lf 14228217940)) (node (node (lf 50031738707987) (lf 1117012562409111638) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907571875973) (lf 666607518621007880) (lf 125907571875973) (lf 125907571875973)) (node (lf 3187075) (lf 108864000032838) (lf 3187075) (lf 3187075)) (lf 8265096193911231774748)) (node (node (lf 855771900802187414) (lf 1103469879031496716) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 663621) (lf 7969660049559096819724) (lf 663621) (lf 663621)) (lf 3522871) (lf 16644407416))) (node (node (node (lf 4899086345) (lf 136351656640566) (lf 4899086345) (lf 4899086345)) (node (lf 3959857203) (lf 137999044902938) (lf 3959857203) (lf 3959857203)) (node (lf 1126020867820175514) (lf 7453367392674450538516) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 102266124582923)) (node (node (lf 46732801187861) (lf 15302393920) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576148527) (lf 134704671424600) (lf 34638576148527) (lf 34638576148527)) (node (lf 2023651) (lf 855771895499833376) (lf 2023651) (lf 2023651)) (lf 14630871130)) (node (node (lf 8043492070650799079562) (lf 1117018066544164954) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127007083520195) (lf 828750301493461000) (lf 127007083520195) (lf 127007083520195)) (node (lf 3326217) (lf 107759119499332) (lf 3326217) (lf 3326217)) (lf 1035953269090598940)) (node (node (lf 15100813457) (lf 1103500665357533196) (lf 15100813457) (lf 15100813457)) (node (lf 53331750363153) (lf 693631313797922828) (lf 53331750363153) (lf 53331750363153)) (lf 3260743) (lf 1008916274136809524)))) (node (node (node (node (lf 1204357) (lf 837769592020877366) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 134700107169812) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510599237829) (lf 909828289194442764) (lf 121510599237829) (lf 121510599237829)) (lf 3391835)) (node (node (lf 774704907479523466) (lf 1008908577555529786) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 135802505339063) (lf 1103475378200330276) (lf 135802505339063) (lf 135802505339063)) (node (lf 1585320401054597152) (lf 7010510428015306260502) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 125356540518454)) (node (node (lf 10805764245) (lf 1035953272043389000) (lf 10805764245) (lf 10805764245)) (node (lf 106115691389089) (lf 134703462809670) (lf 106115691389089) (lf 106115691389089)) (node (lf 974903) (lf 7453250308979743342630) (lf 974903) (lf 974903)) (lf 1116987276057837596)) (node (node (lf 121506840682645) (lf 1130491476527284232) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166948361) (lf 855758701360300040) (lf 48933166948361) (lf 48933166948361)) (lf 3162395) (lf 1035930180420157498))) (node (node (node (lf 2483101701) (lf 7822320307239519846454) (lf 2483101701) (lf 2483101701)) (node (lf 2617548809) (lf 1130507970141470742) (lf 2617548809) (lf 2617548809)) (node (lf 48934106603593) (lf 5682272796012252938260) (lf 48934106603593) (lf 48934106603593)) (lf 3359091)) (node (node (lf 927828394321723526) (lf 900825484362317888) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 136902151184567) (lf 1130496976098770982) (lf 136902151184567) (lf 136902151184567)) (node (lf 1099004218327990436) (lf 6051252716781923729434) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1008911876090232843)) (node (node (lf 12416458889) (lf 8486511196778003169364) (lf 12416458889) (lf 12416458889)) (node (lf 13624729795) (lf 5903588682303826657288) (lf 13624729795) (lf 13624729795)) (node (lf 1121531563521802424) (lf 891817192172601406) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 7379562406379015110684)) (node (node (lf 2080595991) (lf 134699301863432) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 5534689831825006821388) (lf 1663051) (lf 1663051)) (lf 3195179) (lf 123156845822038))) (node (node (node (lf 13221798021) (lf 1116992771199778870) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 1130494776270176282) (lf 11611185293) (lf 11611185293)) (node (lf 16711885013) (lf 7010483405318030360596) (lf 16711885013) (lf 16711885013)) (lf 3408255)) (node (node (lf 1812127763) (lf 1035933474257289280) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 1103500667370799146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1884366) (lf 101165405372442) (lf 1884366) (lf 1884366)) (lf 123151745466379)) (node (node (lf 85232590957989897410068490) (lf 1117015860944044118) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026930679425286276) (lf 7305586267904576503816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 3260675) (lf 118759604551760) (lf 3260675) (lf 3260675)) (lf 1008892084881113116)) (node (node (lf 10625756950164884652048) (lf 1130496974353940492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1695823) (lf 6272568601973985820684) (lf 1695823) (lf 1695823)) (lf 3506491) (lf 125356808290356))) (node (node (node (lf 900799099506311300) (lf 8043645209526441345082) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282388627) (lf 1130494776672829472) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 7969885233938512265236) (lf 14832853205) (lf 14832853205)) (lf 15302230027)) (node (node (lf 117108525670547) (lf 1026937276695478344) (lf 117108525670547) (lf 117108525670547)) (node (lf 96111964126363120197550110) (lf 1130514569895690302) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2056403) (lf 891800694129475616) (lf 2056403) (lf 2056403)) (lf 15033171979)) (node (node (lf 1286173) (lf 15302656096) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 828752500516749320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3260685) (lf 972886377069412422) (lf 3260685) (lf 3260685)) (lf 136349911810076)) (node (node (lf 2617548835) (lf 1103464382010146836) (lf 2617548835) (lf 2617548835)) (node (lf 6107603027) (lf 828750301761896460) (lf 6107603027) (lf 6107603027)) (lf 3293515) (lf 1117002666804314164))))) (node (node (node (node (node (lf 155653) (lf 704564) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 1130493676355878932) (lf 12013838499) (lf 12013838499)) (node (lf 14698569923) (lf 720652911562194956) (lf 14698569923) (lf 14698569923)) (lf 3342673)) (node (node (lf 614411) (lf 9150449853951027707962) (lf 614411) (lf 614411)) (node (lf 169328347856916) (lf 1130507970812559392) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008927827197329564) (lf 972858889278717972) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 102263909990452)) (node (node (lf 954848892909928580) (lf 1008916274136924232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935583414) (lf 138001460822078) (lf 105565935583414) (lf 105565935583414)) (node (lf 9224480056518695862450) (lf 828753601907441700) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1867915)) (node (node (lf 10477894764999764770828) (lf 1117019166726881382) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 40136939708425) (lf 747672310303211528) (lf 40136939708425) (lf 40136939708425)) (node (lf 3293455) (lf 118754235842640) (lf 3293455) (lf 3293455)) (lf 1409076))) (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (node (lf 3691307043) (lf 1103466581167652886) (lf 3691307043) (lf 3691307043)) (node (lf 9002984002601856041108) (lf 855760900383555596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277151)) (node (node (lf 647215) (lf 119859250413626) (lf 647215) (lf 647215)) (node (lf 105015642841239) (lf 1130507971080994852) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101264032) (lf 972878684648833046) (lf 15101264032) (lf 15101264032)) (lf 102260353220619)) (node (node (lf 12416458903) (lf 981901273039814740) (lf 12416458903) (lf 12416458903)) (node (lf 869299194305118368) (lf 1130522267282505802) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16712130743) (lf 101166210482214) (lf 16712130743) (lf 16712130743)) (lf 7084369465202851627036)) (node (node (lf 6936696433977169445004) (lf 1103475376321282056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57730333745161) (lf 882780299124572168) (lf 57730333745161) (lf 57730333745161)) (lf 3440925) (lf 1008911881190768704))) (node (node (node (lf 4630683653) (lf 9150485880549023481910) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 134700241387542) (lf 1400875) (lf 1400875)) (node (lf 53332287332425) (lf 6272586620770541846548) (lf 53332287332425) (lf 53332287332425)) (lf 3408249)) (node (node (lf 5435957257) (lf 9150485886046581620800) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 1130514568285077542) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400238713586335782) (lf 7231844337501482516506) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 13422878792)) (node (node (lf 972865490509791368) (lf 1117018066141511764) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1613893) (lf 5682263782215928414216) (lf 1613893) (lf 1613893)) (node (lf 2056381) (lf 891820490707484740) (lf 2056381) (lf 2056381)) (lf 8265042150715703230492)) (node (node (lf 516127) (lf 137997836943368) (lf 516127) (lf 516127)) (node (lf 119860392116362) (lf 6272559594774731063308) (lf 119860392116362) (lf 119860392116362)) (lf 3391797) (lf 125359359361120))) (node (node (node (lf 319495) (lf 1026943872557383734) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 1130512368456482842) (lf 4228243495) (lf 4228243495)) (node (lf 1117015867454554312) (lf 738671709728833556) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 125354795687964)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (node (lf 12953559197) (lf 134703329247300) (lf 12953559197) (lf 12953559197)) (node (lf 1666396739890462770) (lf 6125057710773940551712) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1138774)) (node (node (lf 120407060603027) (lf 1117019159478976598) (lf 120407060603027) (lf 120407060603027)) (node (lf 47833655337027) (lf 6272586614173472079880) (lf 47833655337027) (lf 47833655337027)) (node (lf 3514795) (lf 891817186803892286) (lf 3514795) (lf 3514795)) (lf 1026940572277620764)) (node (node (lf 15100813471) (lf 1103489670241091596) (lf 15100813471) (lf 15100813471)) (node (lf 647243) (lf 6125012663782550487052) (lf 647243) (lf 647243)) (lf 3440961) (lf 981890277923356724)))) (node (node (node (node (lf 548875) (lf 1117015860944044084) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 134702523645972) (lf 15235080355) (lf 15235080355)) (node (lf 46734814781461) (lf 7453232280287582666764) (lf 46734814781461) (lf 46734814781461)) (lf 3473749)) (node (node (lf 1663115) (lf 8486403096093294919738) (lf 1663115) (lf 1663115)) (node (lf 34638307581975) (lf 1130514567882424352) (lf 34638307581975) (lf 34638307581975)) (node (lf 745559) (lf 7010456384819777716246) (lf 745559) (lf 745559)) (lf 1138740)) (node (node (lf 10256777044238822162438) (lf 8265123239698251857992) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581121) (lf 134703328395332) (lf 1581121) (lf 1581121)) (node (lf 2023543) (lf 101166076264484) (lf 2023543) (lf 2023543)) (lf 16643981323)) (node (node (lf 88521223397525) (lf 1130480481410842632) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745223) (lf 882806691161735176) (lf 57730333745223) (lf 57730333745223)) (lf 3227925) (lf 981884785868357686))) (node (node (node (lf 1597579) (lf 864791189785149494) (lf 1597579) (lf 1597579)) (node (lf 30239724199971) (lf 1103472078725873686) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973401623) (lf 891789699013197836) (lf 5973401623) (lf 5973401623)) (lf 3440993)) (node (node (lf 1302673) (lf 9150593969139103825978) (lf 1302673) (lf 1302673)) (node (lf 7010591510958326464662) (lf 1130514568150859812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 7969849206241004863510) (lf 15369789635) (lf 15369789635)) (lf 1008908580441292858)) (node (node (lf 14564139159) (lf 14227783764) (lf 14564139159) (lf 14564139159)) (node (lf 5033746499) (lf 16442523728) (lf 5033746499) (lf 5033746499)) (node (lf 1693419988264484952) (lf 7453340380972290916390) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 8486322014807327686684)) (node (node (lf 8117414155484147122316) (lf 1103486371437723656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 110514274869385) (lf 7969885227341442498568) (lf 110514274869385) (lf 110514274869385)) (lf 3244321) (lf 109962706206792))) (node (node (node (lf 11074084997) (lf 1026937275487518774) (lf 11074084997) (lf 11074084997)) (node (lf 94569476931722) (lf 134700241584150) (lf 94569476931722) (lf 94569476931722)) (node (lf 12691792317210438565960) (lf 7305604288900155785236) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3506553)) (node (node (lf 1187981) (lf 1026937276158607424) (lf 1187981) (lf 1187981)) (node (lf 1414162721943142426) (lf 137999850209318) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16577781927) (lf 828753601236353050) (lf 16577781927) (lf 16577781927)) (lf 116557292945492)) (node (node (lf 972878685320413320) (lf 125358956036182) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125908377182403) (lf 7305577260705321746440) (lf 125908377182403) (lf 125908377182403)) (node (lf 137455329837244) (lf 107764488405060) (lf 137455329837244) (lf 137455329837244)) (lf 9150485866255372320796)) (node (node (lf 10671579287) (lf 1130485979237498892) (lf 10671579287) (lf 10671579287)) (node (lf 614469) (lf 7305577262904345001996) (lf 614469) (lf 614469)) (lf 3359031) (lf 136354744074360))) (node (node (node (lf 1368199) (lf 1035953270835429430) (lf 1368199) (lf 1368199)) (node (lf 12886311056) (lf 1103500666297057306) (lf 12886311056) (lf 12886311056)) (node (lf 121510733373595) (lf 101165002522644) (lf 121510733373595) (lf 121510733373595)) (lf 1116978478823964700)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 138002266783818) (lf 35738356244535) (lf 35738356244535)) (node (lf 2007251) (lf 747685506053357600) (lf 2007251) (lf 2007251)) (lf 125358956437594)) (node (node (lf 120409073901723) (lf 123159932829786) (lf 120409073901723) (lf 120409073901723)) (node (lf 98531217785703672605851654) (lf 693629114774667272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3211529) (lf 7969885260326791331908) (lf 3211529) (lf 3211529)) (lf 8486511165991677591580)) (node (node (lf 15100813469) (lf 1130514566540247052) (lf 15100813469) (lf 15100813469)) (node (lf 1695943) (lf 7231817308207136849932) (lf 1695943) (lf 1695943)) (lf 3162439) (lf 954873077803057204)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557072901) (lf 1103490770289606676) (lf 3557072901) (lf 3557072901)) (node (lf 1531270608053633044) (lf 7453250294686092181516) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178841)) (node (node (lf 6346382602072256233604) (lf 1026937275755954234) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107957927) (lf 134700912672800) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288929) (lf 720658410730946582) (lf 6510288929) (lf 6510288929)) (lf 900819990092513334)) (node (node (lf 12282159251) (lf 8486511190180933402696) (lf 12282159251) (lf 12282159251)) (node (lf 21475368992) (lf 134703462613062) (lf 21475368992) (lf 21475368992)) (node (lf 8121147447) (lf 90166933454884) (lf 8121147447) (lf 8121147447)) (lf 94568469676060)) (node (node (lf 121506572230805) (lf 1103466580228128776) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874309) (lf 101164197412872) (lf 57729796874309) (lf 57729796874309)) (lf 3277079) (lf 981886984891613242))) (node (node (node (lf 7158066364012550996100) (lf 8486367065097252634678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 1130496975025029142) (lf 126455045701766) (lf 126455045701766)) (node (lf 103367511405016791359471638) (lf 972854491232206860) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3539303)) (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651826838) (lf 1130522264732368932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 125909316706469) (lf 909809595080851478) (lf 125909316706469) (lf 125909316706469)) (lf 900825487650652224)) (node (node (lf 12416360585) (lf 119860995244116) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 5460866824533992112136) (lf 13624713411) (lf 13624713411)) (node (lf 136905775325369) (lf 972868785957175334) (lf 136905775325369) (lf 136905775325369)) (lf 1026922980091314204)) (node (node (lf 2214846487) (lf 1103490769484300296) (lf 2214846487) (lf 2214846487)) (node (lf 110514207752328) (lf 972852292208951304) (lf 110514207752328) (lf 110514207752328)) (lf 3260711) (lf 125358554054740))) (node (node (node (lf 13221601413) (lf 125356540084278) (lf 13221601413) (lf 13221601413)) (node (lf 11611234469) (lf 1103472078994309146) (lf 11611234469) (lf 11611234469)) (node (lf 15101272277) (lf 6125039689778361270292) (lf 15101272277) (lf 15101272277)) (lf 3416479)) (node (node (lf 1204243) (lf 981890277923536960) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1130512369530224682) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274569) (lf 7453250302382673575962) (lf 7047274569) (lf 7047274569)) (lf 119855827861590)) (node (node (lf 85231410240267290920763402) (lf 125359358738518) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182341) (lf 6272568599774962565128) (lf 125908377182341) (lf 125908377182341)) (node (lf 3195139) (lf 111063023091786) (lf 3195139) (lf 3195139)) (lf 116558702215196)) (node (node (lf 1318945) (lf 1130491476795719692) (lf 1318945) (lf 1318945)) (node (lf 5436383245) (lf 666609717644263436) (lf 5436383245) (lf 5436383245)) (lf 3359035) (lf 125356539822132))) (node (node (node (lf 9740205138888510980100) (lf 7379562422871689527354) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 1103472079396962336) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 882786896194338836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 116559775957003)) (node (node (lf 10182981046450943836164) (lf 136352327729216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228341815) (lf 16443179112) (lf 4228341815) (lf 4228341815)) (node (lf 2023635) (lf 7969849211738563002400) (lf 2023635) (lf 2023635)) (lf 1117012563684425818)) (node (node (lf 8043618172539944263818) (lf 9150621008329054142554) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 927851487757353094) (lf 7305631303900850290696) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 3178765) (lf 972885278631592004) (lf 3178765) (lf 3178765)) (lf 15302098972)) (node (node (lf 15101075617) (lf 1130522263121756172) (lf 15101075617) (lf 15101075617)) (node (lf 12396644407632502259728) (lf 6051252709085342334988) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3342663) (lf 125357747929140)))) (node (node (node (node (lf 1335429) (lf 8043618185729653817398) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 137998642053140) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311307415701) (lf 101164465651724) (lf 119311307415701) (lf 119311307415701)) (lf 3490139)) (node (node (lf 774704907278172292) (lf 125356808519738) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 1130496975964553252) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890961569) (lf 747680008495218710) (lf 123709890961569) (lf 123709890961569)) (lf 12214951990)) (node (node (lf 10134659209) (lf 15302459464) (lf 10134659209) (lf 10134659209)) (node (lf 12953575585) (lf 138001997692998) (lf 12953575585) (lf 12953575585)) (node (lf 7986798679) (lf 855785095410728998) (lf 7986798679) (lf 7986798679)) (lf 85767678754844)) (node (node (lf 103914654638221) (lf 1103472077786349576) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259970569) (lf 7969849198544423469064) (lf 57729259970569) (lf 57729259970569)) (lf 3195163) (lf 12483657786))) (node (node (node (lf 4630585349) (lf 900819986804178998) (lf 4630585349) (lf 4630585349)) (node (lf 7046750245) (lf 1103489670912180246) (lf 7046750245) (lf 7046750245)) (node (lf 66526426882133) (lf 675621313334919188) (lf 66526426882133) (lf 66526426882133)) (lf 3391859)) (node (node (lf 1140957193) (lf 8043681241621995257920) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 134702523793446) (lf 16711622839) (lf 16711622839)) (node (lf 134155788124324) (lf 6125039693076896153626) (lf 134155788124324) (lf 134155788124324)) (lf 125357210992651)) (node (node (lf 14563942537) (lf 123159530176596) (lf 14563942537) (lf 14563942537)) (node (lf 14161600707) (lf 7010393326728413020168) (lf 14161600707) (lf 14161600707)) (node (lf 136905573990584) (lf 909831590682116158) (lf 136905573990584) (lf 136905573990584)) (lf 1026926278626246684)) (node (node (lf 4228112411) (lf 137997836746760) (lf 4228112411) (lf 4228112411)) (node (lf 12175256455500754599946) (lf 5682263784414951669772) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3244331) (lf 15302230102))) (node (node (node (lf 7231862348606289805445) (lf 8265123229802647207990) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12684992653) (lf 1130496975293464602) (lf 12684992653) (lf 12684992653)) (node (lf 136904298930377) (lf 7231844334202947633172) (lf 136904298930377) (lf 136904298930377)) (lf 3441023)) (node (node (lf 10134659219) (lf 12885606464) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 1130522265135022122) (lf 12953559227) (lf 12953559227)) (node (lf 974931) (lf 891797395594592282) (lf 974931) (lf 974931)) (lf 123154631229526)) (node (node (lf 87421711769747) (lf 126459138850902) (lf 87421711769747) (lf 87421711769747)) (node (lf 8412670170696942895236) (lf 7453160220494521352200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 3285391) (lf 12348883024) (lf 3285391) (lf 3285391)) (lf 125354795253788)) (node (node (lf 10625756967207516225552) (lf 134702523580428) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436465227) (lf 7453160222693544607756) (lf 5436465227) (lf 5436465227)) (lf 3244351) (lf 12482723892))) (node (node (node (lf 1138699) (lf 8265006138411358617658) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 1130496975696117792) (lf 12550824099) (lf 12550824099)) (node (lf 14832853149) (lf 891794097059708948) (lf 14832853149) (lf 14832853149)) (lf 15302230155)) (node (node (lf 10537312389) (lf 8486457146985404858440) (lf 10537312389) (lf 10537312389)) (node (lf 106115691405495) (lf 138001460625470) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056371) (lf 909815091028377632) (lf 2056371) (lf 2056371)) (lf 15033524320)) (node (node (lf 18143888236565) (lf 1117018066946818144) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646665) (lf 7305649318299359805448) (lf 1646665) (lf 1646665)) (node (lf 3162383) (lf 108858631127110) (lf 3162383) (lf 3162383)) (lf 116559775957044)) (node (node (lf 2885984291) (lf 1103466581033435156) (lf 2885984291) (lf 2885984291)) (node (lf 6107619411) (lf 7010483400919983849484) (lf 6107619411) (lf 6107619411)) (lf 3178833) (lf 14227767348))))) (node (node (node (node (node (lf 548869) (lf 14630469684) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 1103473178103300116) (lf 15235063971) (lf 15235063971)) (node (lf 14698569875) (lf 720652913172807692) (lf 14698569875) (lf 14698569875)) (lf 3375445)) (node (node (lf 1155211) (lf 7822320309438543102010) (lf 1155211) (lf 1155211)) (node (lf 1387137825643986964) (lf 1103489671583268896) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510305367) (lf 81370840432660) (lf 6510305367) (lf 6510305367)) (lf 109960223064116)) (node (node (lf 1237015) (lf 1035937872303800392) (lf 1237015) (lf 1237015)) (node (lf 105565935583390) (lf 1103490773510832196) (lf 105565935583390) (lf 105565935583390)) (node (lf 2040053) (lf 747687703466000420) (lf 2040053) (lf 2040053)) (lf 136354743648267)) (node (node (lf 1279039888305635348) (lf 16644866168) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933703852103) (lf 747672311913824264) (lf 48933703852103) (lf 48933703852103)) (lf 3326223) (lf 136350985551924))) (node (node (node (lf 1597575) (lf 9150422830154240180278) (lf 1597575) (lf 1597575)) (node (lf 3691372583) (lf 1130488178931875862) (lf 3691372583) (lf 3691372583)) (node (lf 9003002017000365523092) (lf 855760901994168332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 81605370723245044590002182) (lf 1026943872825819194) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100617327796375) (lf 1103489671851704356) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709823844512) (lf 101165136936982) (lf 123709823844512) (lf 123709823844512)) (lf 981886979388424203)) (node (node (lf 14563942551) (lf 1008922871206690900) (lf 14563942551) (lf 14563942551)) (node (lf 1597507) (lf 134703731245130) (lf 1597507) (lf 1597507)) (node (lf 16577781943) (lf 972878685722574886) (lf 16577781943) (lf 16577781943)) (lf 819740899860201500)) (node (node (lf 8117288054694580748428) (lf 1130496974085505032) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99135754527527676485877828) (lf 7969876220142187741192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 3490077) (lf 125357211877440))) (node (node (node (lf 4630814725) (lf 954863182332723254) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 137998776270870) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 66526963769429) (lf 828747003763834900) (lf 66526963769429) (lf 66526963769429)) (lf 3424633)) (node (node (lf 5436088337) (lf 954868679890862144) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 137999850012710) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007367) (lf 7305631313796454940698) (lf 15504007367) (lf 15504007367)) (lf 13422911560)) (node (node (lf 972878685320429716) (lf 126458065109076) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 5704851525) (lf 5903624711100845686792) (lf 5704851525) (lf 5704851525)) (node (lf 2007261) (lf 909834889216999492) (lf 2007261) (lf 2007261)) (lf 1026930676672823324)) (node (node (lf 10805829787) (lf 1103463281961631756) (lf 10805829787) (lf 10805829787)) (node (lf 981897982089117834) (lf 828743704692031500) (lf 981897982089117834) (lf 981897982089117834)) (lf 3424565) (lf 15033794656))) (node (node (node (lf 581639) (lf 8486511180285328752694) (lf 581639) (lf 581639)) (node (lf 1581229) (lf 1130514567479771162) (lf 1581229) (lf 1581229)) (node (lf 1794139) (lf 828753600833699860) (lf 1794139) (lf 1794139)) (lf 1035913685531148316)) (node (node (lf 12013723795) (lf 9150566950839874437184) (lf 12013723795) (lf 12013723795)) (node (lf 12684992669) (lf 134703463465030) (lf 12684992669) (lf 12684992669)) (node (lf 2023669) (lf 738678306798600224) (lf 2023669) (lf 2023669)) (lf 136348770959446)) (node (node (lf 120409073885339) (lf 16643981398) (lf 120409073885339) (lf 120409073885339)) (node (lf 47834058006599) (lf 7010456377123196321800) (lf 47834058006599) (lf 47834058006599)) (node (lf 3547567) (lf 972881979022901310) (lf 3547567) (lf 3547567)) (lf 119857237147676)) (node (node (lf 123708011454623) (lf 1103490769752735756) (lf 123708011454623) (lf 123708011454623)) (node (lf 647239) (lf 6272586616372495335436) (lf 647239) (lf 647239)) (lf 3506497) (lf 1008911876090232884)))) (node (node (node (node (lf 286739) (lf 1867828) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1103486372243030036) (lf 12013887651) (lf 12013887651)) (node (lf 48933972254741) (lf 747674510937079820) (lf 48933972254741) (lf 48933972254741)) (lf 3490133)) (node (node (lf 1155085) (lf 109963645616186) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 134700912476192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153246644708950046) (lf 693636811356061718) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 837769595309211702)) (node (node (lf 10256777044239291965446) (lf 119860189937736) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 21475369022) (lf 1103500669115629636) (lf 21475369022) (lf 21475369022)) (node (lf 991351) (lf 972878685588357156) (lf 991351) (lf 991351)) (lf 16644137080)) (node (node (lf 88521223397517) (lf 1103463281693196296) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166964745) (lf 891813890416492552) (lf 48933166964745) (lf 48933166964745)) (lf 3162391) (lf 125356540788790))) (node (node (node (lf 1335443) (lf 8043645207327418089526) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1130493676490096662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48934106488855) (lf 909804095912099852) (lf 48934106488855) (lf 48934106488855)) (lf 3490145)) (node (node (lf 1695889) (lf 1035953271103864890) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925158) (lf 134701180911652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 891795194960723990) (lf 15369789603) (lf 15369789603)) (lf 125356808953914)) (node (node (lf 10805747849) (lf 1117009263874195540) (lf 10805747849) (lf 10805747849)) (node (lf 5570650179) (lf 16845176912) (lf 5570650179) (lf 5570650179)) (node (lf 206716307161192) (lf 891803991053746214) (lf 206716307161192) (lf 206716307161192)) (lf 100066027552796)) (node (node (lf 8117414157133615890572) (lf 1130507969201946632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 119310502125705) (lf 891787499989942280) (lf 119310502125705) (lf 119310502125705)) (lf 3277089) (lf 1035937877001551944))) (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (node (lf 102266125508746) (lf 137998776467478) (lf 102266125508746) (lf 102266125508746)) (node (lf 12691900407449987498056) (lf 693635711844433940) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3539321)) (node (node (lf 10805715081) (lf 8486457142587358347328) (lf 10805715081) (lf 10805715081)) (node (lf 105016045559963) (lf 134702523826218) (lf 105016045559963) (lf 105016045559963)) (node (lf 15503777959) (lf 7010510430214329516058) (lf 15503777959) (lf 15503777959)) (lf 981901276328181844)) (node (node (lf 1269787) (lf 1035947767908483158) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 666607517010395144) (lf 125908377215173) (lf 125908377215173)) (node (lf 25636552766) (lf 108863999836230) (lf 25636552766) (lf 25636552766)) (lf 954848888681562140)) (node (node (lf 12819095707) (lf 1103466580496564236) (lf 12819095707) (lf 12819095707)) (node (lf 5033730061) (lf 7453151215494289850380) (lf 5033730061) (lf 5033730061)) (lf 3408183) (lf 15436447846))) (node (node (node (lf 1630343) (lf 15302311990) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 1130522264061280282) (lf 1466419) (lf 1466419)) (node (lf 1126020867820241098) (lf 855765300040679444) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 11543150603)) (node (node (lf 7748434236364146507923) (lf 9150593972437638709312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592315) (lf 16443179088) (lf 4362592315) (lf 4362592315)) (node (lf 2007219) (lf 101165807829024) (lf 2007219) (lf 2007219)) (lf 1035947770391609434)) (node (node (lf 120409073868947) (lf 9150593986731289870426) (lf 120409073868947) (lf 120409073868947)) (node (lf 98531217821735768226848774) (lf 6051252706886319079432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3227913) (lf 891820485338775620) (lf 3227913) (lf 3227913)) (lf 123155772080156)) (node (node (lf 123705863938193) (lf 134699570298892) (lf 123705863938193) (lf 123705863938193)) (node (lf 53331750412361) (lf 7305604284502109274124) (lf 53331750412361) (lf 53331750412361)) (lf 3211591) (lf 109956934729780)))) (node (node (node (node (lf 1106053) (lf 7379535399074901999670) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 1103492969312894996) (lf 125905692565667) (lf 125905692565667)) (node (lf 1531272257522401300) (lf 855785093665898508) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227993)) (node (node (lf 702640716170477700) (lf 116560715481146) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015777091751) (lf 137999447556128) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223393) (lf 738672809240461334) (lf 6510223393) (lf 6510223393)) (lf 981884783653765174)) (node (node (lf 12282224791) (lf 123158724870216) (lf 12282224791) (lf 12282224791)) (node (lf 12953575613) (lf 138001997496390) (lf 12953575613) (lf 12953575613)) (node (lf 974951) (lf 972867686445547556) (lf 974951) (lf 974951)) (lf 125355869569052)) (node (node (lf 121506572230797) (lf 1130488177992351752) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120437257) (lf 7305766411889671651336) (lf 44535120437257) (lf 44535120437257)) (lf 3293463) (lf 1008908582655885370))) (node (node (node (lf 872488965) (lf 105565330604086) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 134702523662358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1777753) (lf 76972793921548) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 1695879) (lf 136351925076026) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 134701181108260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155788370116) (lf 972859988790345750) (lf 134155788370116) (lf 134155788370116)) (lf 105558888153099)) (node (node (lf 14563844233) (lf 9150566961834990714964) (lf 14563844233) (lf 14563844233)) (node (lf 14161584323) (lf 5534653800828964536328) (lf 14161584323) (lf 14161584323)) (node (lf 136905708437720) (lf 101166479114282) (lf 136905708437720) (lf 136905708437720)) (lf 102265050841116)) (node (node (lf 4228128799) (lf 1130512367248523272) (lf 4228128799) (lf 4228128799)) (node (lf 118760746303624) (lf 74773770665992) (lf 118760746303624) (lf 118760746303624)) (lf 3457321) (lf 14228488276))) (node (node (node (lf 11074183301) (lf 1035927976699150390) (lf 11074183301) (lf 11074183301)) (node (lf 11611234445) (lf 1130493676758532122) (lf 11611234445) (lf 11611234445)) (node (lf 136903762026697) (lf 6272613642368306118676) (lf 136903762026697) (lf 136903762026697)) (lf 3359103)) (node (node (lf 1543675923) (lf 1008911876090413120) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150619963546) (lf 1130514568553513002) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8121032777) (lf 855785094605422618) (lf 8121032777) (lf 8121032777)) (lf 119856096297046)) (node (node (lf 85232590831888008332066826) (lf 1035951066443415638) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026937276696404162) (lf 828744803935240200) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 3219847) (lf 972888582535184458) (lf 3219847) (lf 3219847)) (lf 9150539909450900865052)) (node (node (lf 53330676293661) (lf 1103472078054785036) (lf 53330676293661) (lf 53330676293661)) (node (lf 663565) (lf 5682272791614206427148) (lf 663565) (lf 663565)) (lf 3391803) (lf 12214255668))) (node (node (node (lf 13490004101) (lf 7822284280641524072506) (lf 13490004101) (lf 13490004101)) (node (lf 12550856883) (lf 1130493677161185312) (lf 12550856883) (lf 12550856883)) (node (lf 1126020317460381850) (lf 882786897804951572) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 11543429131)) (node (node (lf 10537312403) (lf 954873077937373256) (lf 10537312403) (lf 10537312403)) (node (lf 4228341807) (lf 16845832296) (lf 4228341807) (lf 4228341807)) (node (lf 2023603) (lf 855771897110446112) (lf 2023603) (lf 2023603)) (lf 1035951068658057312)) (node (node (lf 8043618171440365453450) (lf 136354072559706) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035937878814244998) (lf 720650712538939400) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3195149) (lf 909835981749305414) (lf 3195149) (lf 3195149)) (lf 1117018062383415324)) (node (node (lf 8265006124671624773776) (lf 134699570495500) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1728595) (lf 6125039685380314759180) (lf 1728595) (lf 1728595)) (lf 3457353) (lf 1035937872303685684)))) (node (node (node (node (lf 1597573) (lf 8264979114614571089974) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 1103500665894404116) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510330671253) (lf 972878683977744396) (lf 121510330671253) (lf 121510330671253)) (lf 3162463)) (node (node (lf 253969) (lf 12482953274) (lf 253969) (lf 253969)) (node (lf 135802102669479) (lf 134702523777060) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101296856) (lf 765694405394120726) (lf 15101296856) (lf 15101296856)) (lf 864793392365174842)) (node (node (lf 12416376981) (lf 1117018065336205384) (lf 12416376981) (lf 12416376981)) (node (lf 12953559225) (lf 134703731048522) (lf 12953559225) (lf 12953559225)) (node (lf 7986798647) (lf 882806693175001126) (lf 7986798647) (lf 7986798647)) (lf 981870486713958428)) (node (node (lf 121506840682637) (lf 1130493675550572552) (lf 121506840682637) (lf 121506840682637)) (node (lf 57730333810761) (lf 855758702970912776) (lf 57730333810761) (lf 57730333810761)) (lf 3244315) (lf 900825490133680192))) (node (node (node (lf 1409392645) (lf 8265042165009354391606) (lf 1409392645) (lf 1409392645)) (node (lf 7046750217) (lf 1103490770423824406) (lf 7046750217) (lf 7046750217)) (node (lf 53332287348809) (lf 675621314945531924) (lf 53332287348809) (lf 53332287348809)) (lf 3506547)) (node (node (lf 2214731789) (lf 8265042170506912530496) (lf 2214731789) (lf 2214731789)) (node (lf 16711688377) (lf 138001058676774) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 6272613645666841002010) (lf 1892455) (lf 1892455)) (lf 12885426187)) (node (node (lf 14564139169) (lf 9150593983432754987092) (lf 14564139169) (lf 14564139169)) (node (lf 15235342531) (lf 7305541231908302716936) (lf 15235342531) (lf 15235342531)) (node (lf 2056411) (lf 104465953325118) (lf 2056411) (lf 2056411)) (lf 8486367050803601473564)) (node (node (lf 253979) (lf 1103500665089097736) (lf 253979) (lf 253979)) (node (lf 120410416439491) (lf 5903624713299868942348) (lf 120410416439491) (lf 120410416439491)) (lf 3260715) (lf 1409110))) (node (node (node (lf 1105927) (lf 1026940574022451254) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 134702523695130) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101272265) (lf 7305631310497920057364) (lf 15101272265) (lf 15101272265)) (lf 3539327)) (node (node (lf 10403094675) (lf 1116998268757917760) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 134701583761450) (lf 12685107373) (lf 12685107373)) (node (lf 974899) (lf 972862187813601306) (lf 974899) (lf 974899)) (lf 126453166162006)) (node (node (lf 102815008792731) (lf 1867862) (lf 102815008792731) (lf 102815008792731)) (node (lf 1026937276495052932) (lf 675614716265152520) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 3350935) (lf 118759604682840) (lf 3350935) (lf 3350935)) (lf 10469687324)) (node (node (lf 10805829789) (lf 138001058463756) (lf 10805829789) (lf 10805829789)) (node (lf 5436465223) (lf 675616915288408076) (lf 5436465223) (lf 5436465223)) (lf 3350935) (lf 900825483422728244))) (node (node (node (lf 106507) (lf 1026926280639512634) (lf 106507) (lf 106507)) (node (lf 12550824083) (lf 134702523744288) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 909808493958610964) (lf 15101305045) (lf 15101305045)) (lf 126455381057638)) (node (node (lf 14295474325) (lf 116561655005256) (lf 14295474325) (lf 14295474325)) (node (lf 106115691405471) (lf 1103500668712976446) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859795) (lf 909815092638990368) (lf 1859795) (lf 1859795)) (lf 1117015861950873696)) (node (node (lf 18143888236557) (lf 126458870415456) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453701) (lf 738665111048454152) (lf 44535120453701) (lf 44535120453701)) (node (lf 3211535) (lf 972886378143219782) (lf 3211535) (lf 3211535)) (lf 11543429172)) (node (node (lf 2886000675) (lf 1130488178797658132) (lf 2886000675) (lf 2886000675)) (node (lf 14698586323) (lf 7231844329804901122060) (lf 14698586323) (lf 14698586323)) (lf 3211601) (lf 119852807929908))))) (node (node (node (node (node (lf 155659) (lf 1117012562409111604) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 1103475377126588436) (lf 11476983971) (lf 11476983971)) (node (lf 981901281160872082) (lf 828753600296828940) (lf 981901281160872082) (lf 981901281160872082)) (lf 3391829)) (node (node (lf 1269899) (lf 900822185827434554) (lf 1269899) (lf 1269899)) (node (lf 169328347742228) (lf 1130512368859136032) (lf 169328347742228) (lf 169328347742228)) (node (lf 794715) (lf 5903651740395191353366) (lf 794715) (lf 794715)) (lf 119856096297012)) (node (node (lf 10256632915856606773254) (lf 13422477384) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935550622) (lf 1103492972534120516) (lf 105565935550622) (lf 105565935550622)) (node (lf 2007269) (lf 855785095276511268) (lf 2007269) (lf 2007269)) (lf 136354743804024)) (node (node (lf 1279039888305635340) (lf 136354877866086) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729796874311) (lf 7305676339897124077576) (lf 57729796874311) (lf 57729796874311)) (lf 3178773) (lf 954863188104085558))) (node (node (node (lf 1204363) (lf 7379562420672666271798) (lf 1204363) (lf 1204363)) (node (lf 6912598055) (lf 1103469879702585366) (lf 6912598055) (lf 6912598055)) (node (lf 9003002018649834291348) (lf 7453376395475658784780) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3342687)) (node (node (lf 1187979) (lf 8486511182484352008250) (lf 1187979) (lf 1187979)) (node (lf 105015642742935) (lf 1103490771363348516) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 7305766419586253045782) (lf 1859683) (lf 1859683)) (lf 981886982677020730)) (node (node (lf 12416376969) (lf 125358553350228) (lf 12416376969) (lf 12416376969)) (node (lf 4765294659) (lf 138002266128458) (lf 4765294659) (lf 4765294659)) (node (lf 136356019617974) (lf 101166210678822) (lf 136356019617974) (lf 136356019617974)) (lf 8264961085922410414108)) (node (node (lf 8117414157133615939732) (lf 134702523547656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99135754527523827993837576) (lf 882780300735184904) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 3178785) (lf 1035933478955040832))) (node (node (node (lf 9463472261) (lf 8043735279319965663286) (lf 9463472261) (lf 9463472261)) (node (lf 1342097980609806346) (lf 1103500666028621846) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 66526426865737) (lf 7010456383720266088468) (lf 66526426865737) (lf 66526426865737)) (lf 3449251)) (node (node (lf 9731940489) (lf 8043735284817523802176) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629402) (lf 1103500667102363686) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007335) (lf 720660608143589402) (lf 15504007335) (lf 15504007335)) (lf 1117002667811340360)) (node (node (lf 972878684649324680) (lf 136353669906516) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111478853827) (lf 828743704423596040) (lf 117111478853827) (lf 117111478853827)) (node (lf 2007229) (lf 107764488208452) (lf 2007229) (lf 2007229)) (lf 8486403079600620503068)) (node (node (lf 10805829783) (lf 1130484879725854732) (lf 10805829783) (lf 10805829783)) (node (lf 5436432453) (lf 7010429357724455305228) (lf 5436432453) (lf 5436432453)) (lf 3506485) (lf 126459139424358))) (node (node (node (lf 1122439) (lf 123157516910646) (lf 1122439) (lf 1122439)) (node (lf 1417361) (lf 134700509823002) (lf 1417361) (lf 1417361)) (node (lf 6107521051) (lf 747678908983590932) (lf 6107521051) (lf 6107521051)) (lf 10469212171)) (node (node (lf 14161207443) (lf 1026943873228472384) (lf 14161207443) (lf 14161207443)) (node (lf 864795044787617948) (lf 138001998348358) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 2056437) (lf 828753601639006240) (lf 2056437) (lf 2056437)) (lf 1008926169741606923)) (node (node (lf 102815008776339) (lf 1026943874973302874) (lf 102815008776339) (lf 102815008776339)) (node (lf 56630687899719) (lf 7305604282303086018568) (lf 56630687899719) (lf 56630687899719)) (node (lf 3383707) (lf 104460584615998) (lf 3383707) (lf 3383707)) (lf 9150566931048665137180)) (node (node (lf 10805813393) (lf 1130512367516958732) (lf 10805813393) (lf 10805813393)) (node (lf 13893198023) (lf 828747003226963980) (lf 13893198023) (lf 13893198023)) (lf 3522881) (lf 1035933474257109044)))) (node (node (node (node (lf 548883) (lf 136354743648308) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1130507970007253012) (lf 15235113123) (lf 15235113123)) (node (lf 1531272257522516036) (lf 7010528436916257636364) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3539285)) (node (node (lf 9887580933094851559428) (lf 9150485882748046737466) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11437512784544503578646) (lf 137999447359520) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 7010483406417541988374) (lf 1843297) (lf 1843297)) (lf 837769595577647158)) (node (node (lf 84023517546408279781031942) (lf 9150566955237920948296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028256) (lf 134703328591940) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121147495) (lf 101166076461092) (lf 8121147495) (lf 8121147495)) (lf 819749700650844188)) (node (node (lf 121506840682651) (lf 1103464381204840456) (lf 121506840682651) (lf 121506840682651)) (node (lf 57729259986953) (lf 101164197216264) (lf 57729259986953) (lf 57729259986953)) (lf 3211543) (lf 12215222326))) (node (node (node (lf 1597587) (lf 8265006136212335362102) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 1103473178237517846) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839052823) (lf 7969903243938975268876) (lf 5839052823) (lf 5839052823)) (lf 3514795)) (node (node (lf 1302667) (lf 15302344762) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 137999715794980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 891795196571336726) (lf 15504007363) (lf 15504007363)) (lf 12482723851)) (node (node (lf 12416458901) (lf 8265123246295321624660) (lf 12416458901) (lf 12416458901)) (node (lf 6644392003) (lf 134704670769240) (lf 6644392003) (lf 6644392003)) (node (lf 206716307161176) (lf 891803992664358950) (lf 206716307161176) (lf 206716307161176)) (lf 9150404801462079504412)) (node (node (lf 1302559) (lf 1103489669972656136) (lf 1302559) (lf 1302559)) (node (lf 119310502109321) (lf 909801896888844296) (lf 119310502109321) (lf 119310502109321)) (lf 3326241) (lf 13423181896))) (node (node (node (lf 10000375941) (lf 981884780365398070) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 1103469879971020826) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709622493385) (lf 693635713455046676) (lf 123709622493385) (lf 123709622493385)) (lf 3187075)) (node (node (lf 1187977) (lf 116561118134336) (lf 1187977) (lf 1187977)) (node (lf 105015911211163) (lf 138001058709546) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108012517094375590) (lf 7305658335394219212826) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1035944471856726100)) (node (node (lf 50031738724379) (lf 14630469718) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853765) (lf 7969660047360073564168) (lf 117111478853765) (lf 117111478853765)) (node (lf 3162371) (lf 972886383511928902) (lf 3162371) (lf 3162371)) (lf 8043735265026314502172)) (node (node (lf 12819095703) (lf 1130488178260787212) (lf 12819095703) (lf 12819095703)) (node (lf 614413) (lf 666609716033650700) (lf 614413) (lf 614413)) (lf 3424567) (lf 1117019162968784998))) (node (node (node (lf 1122313) (lf 9150620988537844842550) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 134700510019610) (lf 3691421747) (lf 3691421747)) (node (lf 1126020867820241050) (lf 7305793440084505690132) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 100067101294603)) (node (node (lf 1220629) (lf 1035953271506518080) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 16845832272) (lf 4362592311) (lf 4362592311)) (node (lf 2056439) (lf 101165808025632) (lf 2056439) (lf 2056439)) (lf 14630469643)) (node (node (lf 6862900449933387776138) (lf 15302606938) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821735768159698950) (lf 6125039683181291503624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3260681) (lf 972885277557784644) (lf 3260681) (lf 3260681)) (lf 9150593952646429409308)) (node (node (lf 123708011454621) (lf 137998105182220) (lf 123708011454621) (lf 123708011454621)) (node (lf 6510223433) (lf 7453178237092054122508) (lf 6510223433) (lf 6510223433)) (lf 3227975) (lf 981894675969933364)))) (node (node (node (node (lf 1138821) (lf 7822257256844736544822) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 1130514567077117972) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510330785989) (lf 882806691430170636) (lf 121510330785989) (lf 121510330785989)) (lf 3277145)) (node (node (lf 774698310208405636) (lf 981886979388653626) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091735) (lf 1130494776941264932) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287299617) (lf 828753600967917590) (lf 53332287299617) (lf 53332287299617)) (lf 1008906381149601846)) (node (node (lf 819742003734659206) (lf 9150593976835685220424) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575609) (lf 1103500669249847366) (lf 12953575609) (lf 12953575609)) (node (lf 974935) (lf 7010528451209908797478) (lf 974935) (lf 974935)) (lf 11544002588)) (node (node (lf 88521223348365) (lf 1103469878763061256) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745221) (lf 7453340364479616499720) (lf 57730333745221) (lf 57730333745221)) (lf 3326231) (lf 125356809224250))) (node (node (node (lf 1409359877) (lf 9150449851752004452406) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375686) (lf 138001058545686) (lf 126456052375686) (lf 126456052375686)) (node (lf 53332287348821) (lf 972854492306014220) (lf 53332287348821) (lf 53332287348821)) (lf 3482023)) (node (node (lf 1695903) (lf 7822320312737077985344) (lf 1695903) (lf 1695903)) (node (lf 12953526455) (lf 137999715991588) (lf 12953526455) (lf 12953526455)) (node (lf 134155788370084) (lf 82470352060438) (lf 134155788370084) (lf 134155788370084)) (lf 981890281211904064)) (node (node (lf 14564139157) (lf 1026943874570649684) (lf 14564139157) (lf 14564139157)) (node (lf 15235326147) (lf 5682227753418909384712) (lf 15235326147) (lf 15235326147)) (node (lf 136905708437688) (lf 909820590197129258) (lf 136905708437688) (lf 136905708437688)) (lf 9150422815860589019164)) (node (node (lf 270367) (lf 1130514566271811592) (lf 270367) (lf 270367)) (node (lf 118760746287240) (lf 972852293282758664) (lf 118760746287240) (lf 118760746287240)) (lf 3162411) (lf 1117009267364134996))) (node (node (node (lf 13221666949) (lf 12214517814) (lf 13221666949) (lf 13221666949)) (node (lf 12684992677) (lf 1103473178505953306) (lf 12684992677) (lf 12684992677)) (node (lf 14564368585) (lf 828750302298767380) (lf 14564368585) (lf 14564368585)) (lf 3383707)) (node (node (lf 1812111379) (lf 125357211172928) (lf 1812111379) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 138000118448170) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892559) (lf 101165405175834) (lf 1892559) (lf 1892559)) (lf 123154362794070)) (node (node (lf 85232590957989897477251082) (lf 15033172054) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 954873085387358340) (lf 7010438362724686807048) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 3252619) (lf 111063023288394) (lf 3252619) (lf 3252619)) (lf 981870486714236956)) (node (node (lf 10625612834976808796176) (lf 1130494775330652172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 565261) (lf 6124994649384040972300) (lf 565261) (lf 565261)) (lf 3440955) (lf 102260353220660))) (node (node (node (lf 13490069641) (lf 864793388808405050) (lf 13490069641) (lf 13490069641)) (node (lf 12282388643) (lf 1103473178908606496) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 891794095449096212) (lf 15101305051) (lf 15101305051)) (lf 123156845821963)) (node (node (lf 14295408787) (lf 8265096218100487585864) (lf 14295408787) (lf 14295408787)) (node (lf 4228309039) (lf 1130512370872401982) (lf 4228309039) (lf 4228309039)) (node (lf 2056419) (lf 891800692518862880) (lf 2056419) (lf 2056419)) (lf 15033491552)) (node (node (lf 8043618172539877081226) (lf 1035953273654001760) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035941177416278150) (lf 720650714149552136) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3244301) (lf 909835983359918150) (lf 3244301) (lf 3244301)) (lf 126454307012636)) (node (node (lf 1335331) (lf 137998105378828) (lf 1335331) (lf 1335331)) (node (lf 5839167571) (lf 6272613637970259607564) (lf 5839167571) (lf 5839167571)) (lf 3490121) (lf 13422362676)))) (node (node (node (node (lf 1138823) (lf 1026922981836144694) (lf 1138823) (lf 1138823)) (node (lf 125355869642884) (lf 134700107366420) (lf 125355869642884) (lf 125355869642884)) (node (lf 9003002018649834406084) (lf 101164465848332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211615)) (node (node (lf 253963) (lf 8265123232001670463546) (lf 253963) (lf 253963)) (node (lf 135802102669463) (lf 138001058660388) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709823844512) (lf 909828289865531414) (lf 123709823844512) (lf 123709823844512)) (lf 954865381221548043)) (node (node (lf 14563860629) (lf 126457259802696) (lf 14563860629) (lf 14563860629)) (node (lf 12953559201) (lf 138002265931850) (lf 12953559201) (lf 12953559201)) (node (lf 7986667575) (lf 891813892429758502) (lf 7986667575) (lf 7986667575)) (lf 10469408796)) (node (node (lf 103914386137229) (lf 1103473177297993736) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933703852041) (lf 7305793433487435923464) (lf 48933703852041) (lf 48933703852041)) (lf 3326235) (lf 105564659695680))) (node (node (node (lf 2483134469) (lf 8486403093894271664182) (lf 2483134469) (lf 2483134469)) (node (lf 7046733833) (lf 1130512368188047382) (lf 7046733833) (lf 7046733833)) (node (lf 66526963769431) (lf 6051225691885624573972) (lf 66526963769431) (lf 66526963769431)) (lf 3252619)) (node (node (lf 5435957261) (lf 8486403099391829803072) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 1130507971215212582) (lf 136352328261814) (lf 136352328261814)) (node (lf 57731273252903) (lf 828750302701420570) (lf 57731273252903) (lf 57731273252903)) (lf 12886040640)) (node (node (lf 14564139145) (lf 1035953272848695380) (lf 14564139145) (lf 14564139145)) (node (lf 14161633475) (lf 630578719991365640) (lf 14161633475) (lf 14161633475)) (node (lf 2056379) (lf 972881985465417790) (lf 2056379) (lf 2056379)) (lf 105563585773596)) (node (node (lf 4228112407) (lf 1130522262853320712) (lf 4228112407) (lf 4228112407)) (node (lf 113263322349706) (lf 6051198665889813790732) (lf 113263322349706) (lf 113263322349706)) (lf 3309867) (lf 14631141466))) (node (node (node (lf 73735) (lf 119858981978166) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 138001058578458) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 720657309608706068) (lf 16711950553) (lf 16711950553)) (lf 837755296490422283)) (node (node (lf 12013707411) (lf 8265123235300205346880) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 138000118644778) (lf 12685107357) (lf 12685107357)) (node (lf 811091) (lf 84669375315994) (lf 811091) (lf 811091)) (lf 1106006)) (node (node (lf 120407194837147) (lf 136354743648342) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026937276696404100) (lf 675614717875765256) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 3416479) (lf 891817185193279550) (lf 3416479) (lf 3416479)) (lf 1116978477548617756)) (node (node (lf 106113677910173) (lf 1103486371706159116) (lf 106113677910173) (lf 106113677910173)) (node (lf 663631) (lf 675616916899020812) (lf 663631) (lf 663631)) (lf 3375425) (lf 954868679756480564))) (node (node (node (lf 221195) (lf 8486367067296275890234) (lf 221195) (lf 221195)) (node (lf 837769598262853778) (lf 138001058627616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101304989) (lf 7969903248337021779988) (lf 15101304989) (lf 15101304989)) (lf 1409163)) (node (node (lf 14295408773) (lf 9150539933640156676168) (lf 14295408773) (lf 14295408773)) (node (lf 106115691372703) (lf 1130522266477199422) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859763) (lf 972865486348484640) (lf 1859763) (lf 1859763)) (lf 1117015862219309152)) (node (node (lf 15944730714125) (lf 9150621011627589025888) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964805) (lf 828753600028393480) (lf 48933166964805) (lf 48933166964805)) (node (lf 3244303) (lf 111057654382666) (lf 3244303) (lf 3244303)) (lf 119858310889524)) (node (node (lf 11208532131) (lf 1130491477332590612) (lf 11208532131) (lf 11208532131)) (node (lf 14295916739) (lf 7305631306099873546252) (lf 14295916739) (lf 14295916739)) (lf 3244369) (lf 123151745466420))))))
set_option maxRecDepth 524288 in
private def p25893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12dc4784e93881e10d40a14e8f843e13ec27781411cc60aba738c6590bab194c2ea4a6d80be03040d981d7020e27f671485aa8b6f39c44fe85b7026a04b408d8a6d14a22894746c5411d1916de4ca85b71ce227f409b8a5e8b6f29b474785b686e70cc41b945b78b6e29c2748ca551c83032c12c826a8b6f017c73889fd04160a2411f823d14be295452c805503fe0a6c14a8219144a2984097825904a6390452889cf14b63894060803504c201cc2b4864f0b1a16dc083800d048d39c6105828901de297c15b8e71024604e409e8a25132a29b403080371c1229840df8e550b1a193c2b480d104d63a3c03980bb139e096452a823f14e13a3e1d18a709ce3297c1058a511ce206d472b829714c139c62a1854101de069c52f820b056e3a3c72f8e3d14aa02141448e9314c239c414d8a251c3a018472a8a5b1c4a164c13081fb0c6a3a42738c20b14be0adc52c8e710472049c4ca4e938a86150407781a714be082c15b8e8f1cbe38f452a80cb05120a5414b8a59144a09ac03181f91caa09542c98a5b1c4a18d412f8e918b7a091a747c53f0e3e1cfc39a85d384e20bb42e94e3d810a032c12c8e3c9d1339f42f14e838c6e16d22efc019008e06b40ba420b84163a0c17985de8ac7158c306420b84163a0e29e853f10bf217c4514e818a7e0c5c181485f89162272105c20b0bbf14f4740885e8abf215c24488668aaf1434296420b8bbe09cc74482110aae082c3f445578abe2b842ab81cd14bd157e28c853d057a3a0c2af8e7e9d17021c29e853f02ee05cc2a18541005a006406e8e8b04313a36249842b093e255a745c2590359186632986189d13139c27b84b70a7a3a1e4b7848b12b93a1629e8e7f900a122c401455f84e6157a2efc5df1cfd3a0e29e897509162592740c48b10ad39fe3ea82710ba539f632386449cf7298410f8a389cf3194c3034e7784e20a0a73ac3c515f139ce29f879b05da1ea2738ca5914c213ec277853f144a0ad4145882305e60bb441a45d38ba60b1a2efce670ba70c342ef85d29cdf09c41404e6d839a0c22735c1c51c29087e0e5821e9cd3021c29e853f01ba06440ba4e6784e60bcc1634d979b2e2652726c3e507c63932732c53f039e0a5c1844e6381ba3802730c1ff0431397e72f8e61138e05ec4e74e61830205f44fe4e5f93fe29440bf89d29cbb14fc18482b70609396e54581b314813966138820a9caf390451281b11451395608380d901aa27f2729c53d15aa36cc5694e518c7e16c2727c5ab0adb18fc2b64e4d958636cc5604e4b80c20294713810e84170a0410582c69c9314f4723c08b078139166f2852c9c87021404b4e41836606e45284e3f8a7e13ec27781c906320ac418445758ca215d271ec051012538ee32885b89c73046c0d3455d8be602942ae85849c6f15fc0524e35814a0dac2bf8e338c7e17ba718c06300ca2b02717c53d078138b6195842f06dd087e043821e9c57389c052455b8ab60292714c63f0b21389e2c8863f0afd156e2ad85809c4b01fc0408a5a9c47014410c4e218c9e16326fcc0a51bf215a270fc06b052a08c270ec53f040e094270dc53f062e0a5418145b38b66156e2ad8593020d386604280949c2f06e40834e15831a380a709c6510b35384623381549c1f193c2f54e0d8b36382e328857c9c13072429f8e0786360c12702c5a703b1154606c80610aa1380e29f853d1bef021c0b945578a7e0c222aac4fb09de01a403582b11bed0c6629f81c906320c122a8c57b0afa15fc2a885550aae169c2cd859103b2055424281089c0307346f34dff8b2618d42d94dfb8b1a193c2b445898ca2162210fc53f0a7a37ea10dc21b0036087a6fec0871bf7038c0bb4df98c9e15ea6fbc53f01660c226fac53f1be702ac1844df183fe08c26f7c50d0a9a363c2954ded80da0cc41ba4deb803a37a601882189bcf14fc29e8dd5810e05da6c9c50d1b25174629f84d90acf02dc18245658aca17422afc2c70ba617542b3855f0b8219042e682810a5a08ec146420b9baa174a104c2090416140a29ac50508aa14d22b1c5630c9537963218de38ca6170a2b0c6450ac2178c1864de18a46377e28282bb0a6d377628282bb0a71376e2918505057214e26ecc2050065177e2b385de8b97195c2e54dd788c2373a2e2c5c5061e15842f146558caa375632b85c09ba7168c304c6470c11186e30d862f0bb13746068826a9b9f141429a46118cae18426e6c53f05a60b5413d824a9b97168c6e4c6470b89371e13480b89b8b0b8c2a5462b8c8a191c3154dc38a0e12d26e0c51905de0a326dfc4391b7b0fdc2074dbb803200bc1ab4db9840608046d74db79b5e36d60448201049536ce04583e706720f126d8cdb117660e1c5d54db19b5a2ed41c58ba885af14fc16e82d69b5f14fc16b4dad873a0e145d64dab80da0dca000c005000600041ee8385085a0da40848da98be2369e31a85929b4b02c405a8032840b080c10285029b4701b41f383729b4300bc081461d8c9e187229dc45b0a75367e282853a9b3b019c06780789b3717ac6ccc64f0bf5365e23389b69b2b0b942a54d938a5a36462a68d8f8c82363632b86549b1713f42798231099d362626a84490a61361e289852e87ff0ffc2008032874b10f41f783a49b0b361421f84411179361645c844911a9237646e88ed087a230a1d2c3670749) (q (ReplayFast.packedGroup 6 0x6bc17c8e691d16389426c84bd146e0e3c71782e90166074474f823f155e2bbc14d8df09c5f14f42ff86030c7e17742f7858506d60294192832b04c20f1456a4d99892a366251bc2f91d1628dc5308e1b14bd28de05b84d9097a06bc51b8b03165a073c1c48e3f149928de05b84d9097a06bc02f838f146e393454181c7147203647174e4d85f2386c0e48a7e946f0e3c05b84d9097a06bc02f8e4d039e28dc71fc0d91c7d393605b80af0a7a2bec24a83f30bfe18fc2f7836b064a0cac73a4a3783a60be474581d11c3628da71fc05f1c5f10bc0848da906d92a7e7248b108e4710bc72545bd8af6029217cc2f9038e1c8c53c80c11d16296403f85bd035e017c72680a50af6193c2fd8acb158a2a5e24a83a107e51c8e39182f9038e3a2c11c823d152a29c405b84d90a8214f427b84ef0a7e133c55b84a1165a36cc5168495164e2b7c23382c3113d1c8e17c81cf1d1d16f617c81cf0b7a098c74745bd85f2073c55f8261157228b454b42f985f216f451845db818629122dec23d14991546057853f03ee07f41288a3285f313ec27781050aa216f47178e3f05d20ad4745823d14e208e41458263035e02dc02f87231d2607f416182f90bb618fc2d88e9a8e4708e41458e1505862a7c190882d029e121c39181e1105d2a7e5678a2d153d385629e853f1c2a206a717ce2f1c7f16f42a88105047a2c0c71f8a949d5f194c31d84e29d330f2457c4e2f8b7a041427d84ef05d20ad47174e9583fa181a748c48f07e538be1458e9905da385629f848b103116f62a881051d1602dc057853d09f613bc29f8a5914f238fc15a8abf0b7a21e42338ac31b660f145608031085e094455c82c31c230bbc40c487985de3a622dec55114f2041471f8abf09f613bc15a8e8b14b202dc057853d0a7e16f455c8251049a00c41e28ac308ce0994416c53d0a7e20b417988788b7b154453c81051c7e2afc7458a590a7a14fc16185bd10f2122c43b45bd8aa229e42cec3211579154670885510b3a0a247408abc8b3b167470885511d16296406081af00be19142c6864f0b4e076c24a8ac48aa316f41448e810aa208e454f45519d16297c03f80c1035e02dc057805f145a3854567855104be02941f18e2f15d5167629f830b0b3a0a241818e1183a6041474581d08b3b3a2c0d7805f0b3a16f452c86450b1a193c2b98e11152f2a5c11f8aca9c233a2c52c807f018238f44eb80351c2116f674585bd047a29c22dec5bd047208f474a4e1182fa023a2dec05f035e19142c986350b7a01fc0fe825f048d167618581d31d16150c2a081a91d5e3a4403f85430a82074c74581a900be06bc74886450b2218fc2ce80d902f238447584e919d1608e47484eb183a6150c2a08e8b035208e47588e4115553ac605b80af1c5d3abe7458179035e02dc057805f0a7a296403f80d90c8a164431f859d02aa119c1e08ac28db31504040808314f6394c21784a115ae125436c4ead899a1362755c05f00760e6c0394e4d8a7a3932754c3c116213a9e06080c3151d3a9654d823f15bd3a8e25e82329d3f12541f94e9b845a12f426c4e998a7a14fc176881a9d2b2adc5168ade9d2729ec5168a749d1f08f45814e8b829a05ca736c53f1cd93a16714859c9c17004c0528e0b0aa528b61008a2c8be717742f94e83810a14fc12a824c9ce7080410c4e0d8586029470681529b3302941f98d990af5395629e853f1caa041c04380d302e939a60448e1c9c3f3a241894e1582f205f471e89dc945b14fc0448253049d280e0ff8e1e916b017c05d808f00e615b42bb464581b2041a303c2c3048912d606884b48ba714fc2da45c380d637c22dac1cd060912d60e28de7004200b410f808709f613bc70485b505690906040824482e713ec277820b0b6e087c0b98e991406090415a81cd1d1509061058e850b6e05cc74c8a03116a01bc74782b71d2a087427384f7096a143410f80870a7e0884035824109aa170c2978435028603740198349111a23042e987f68b87190c32286530c8e170c30385e3145a0c341a1853f05da1f6c4468281050e0d3427080ef1d262252120c55704823a0c3244a2d8a7e220473787e89407087c04384fb09de07146f380211c120ad406885b58172135c119417382e616dc04385b5038a379c70a802d1d3516d674285b7043e28b40b9808704160a2402f806f0a8613ec27788b51d1e29d428680c103663a8c15a82211c3a09747348143140610d401b80d50a5e041c324858d0c6e193c2da85690482135403941739d0a16dc105806f1d3e05cc74782b71ce63a8e0e68e5c9d43379c06e81ac82e716dc7428e9f010e14f429f81c502e607a47048e739ce62a8a74fc5b704163a5410c8e99843e13ec277802d03fe380415a4e95810e150c2a0853d0a7e006402a805102ea05dc0e281ac9d0b3a1474c8e949d3b0bb41864e998b6e021c10881c51c2a379c0168e9b0a7e082c10f8e990f061e6c2e982b70f513a1610885b7043e021c105853f116a07146f38e15005a3a647428e9b0f361f442e982b90f513a6e2a1853f04a2097274cc4fb09de382415748b58b6e082c03788b51d1e0aec40948b5841616dc0378e8f05760adc29f88f30ba622d274ac23f041616dc0378e8f0aae191432385e304220adc27384f70a7e3a5418682ed096e22ba74bc4f709ce12da74ac4e709ee) (ReplayFast.packedGroup 6 0x1ac03f805f02ae029426b823303fe3a941308b03047e2a8a2c8ca8304c229ea0abc5ef00220e24734806b02a201fc17b805f0af615f42bf82f90c9e194431f84bd0bf6166c2c8823705120a6c1f9848f13ba0c840fa81790c8a055c51949dd950628a421789d68bdf054418cc54103a6128424a853d12d50be62bf863f0bde15f4328859b063229b47628af8802300441ef8ac480230be4008853f05ee0c1418b8aee8023004429f82f905ee0c1470481510a8214f425089dd14f21254374855493bb14fc17b8305062e0ba40a884e70a7a13bc2aa85370de608f46c9401185ee0be429f8305062e2bbc17c81bd07d614fc17b8305062e2b9c17c853f05ee0c1418b8abd05f20fa429f82f7060a0c5c03f801104be2bac29f82f7060a0c5c1e48acf1d062772008c38905ee14fc184828900be02942bd857f0c9e18fc2fd85ef0b622a54536801104592a5670484bf1d3e2a52562c3d90a7a388c6d983e3163d0be617c8eb515892b2e2fd83f2956f022405c49f785861a9a17cc3df05f23a3c55f42f985f227da504c0d1017127de0dd815100fe0bdc02f853d0a7e388c0368db3159227dc5658ab90742098416180a50af6193c504889693ef06ec0a8807f05ee14f429f8263156e0e845938adf07920b0c4fb86a7019602e255bc05f014a15ec32785fb047a08e45938af5156e0f2474f89f7152a0c847204ac98a7e022412688bb84ce02e217cc2f911760fac57b4ac187922782526cad107923a0c4f048bb85f2017c0dd83d900fe0fa41f58b111582098c052857d0ca216e4131807f0792279c7418e9515a50be61b08e2305f22afc0de83dd00fe017c1f48af911760c6425f8b02917717bc31f857f014a0f2412f89e11d062b4217cc1bb07ba01fc02f88bb05f229340528263085e10a451881251591293617c838907ba15ec3278a098bf612241f942f987d206ec1c483dd00fe017c17c89d780be15f42bf86510c7e166c2f78ec506d122ee1f481bb07ba01fc02f88bb05f30294130826305f22ae474183c913ad22ee1f480b507120f741b0815105ee017c037853d09f613bc29f857d0afe194431f859b0bde3b141b48a6d149a28247638117076a0ab415b888905da22ea526ca4d097e10bc5184a4d885e2932763c0b509f613bc504811702560ab2504c1bb016201fc29f802d01a6036c128815902aa0b0c5044ec58376054403f800f0656056416182f89c4f029471381089b370f7426c84bd1b353b0e29e83c581160f126cdc36d1b360fca760c06b01713afe4f78e8315ad388e27b84ef1c453af651b8ead07e60e8458d4e8b837601fc7454eb5847a2cb2759c05f1d693a8e7518b111d530f6c58a4ea387c20f7458f4e8b81b20a2c7254e1b9c362bba70ec12315d50c661ed805f06560c62536c05f06330e241b541518a7a29b47238a6d02a20c6423382f70a8214fc57c8b1f060a38242aa84a115161aae24a86aa8aab371c18b855494db054418c84670a8214fc1f583e916222be47548eb9085e121c44c8e0909410c6629e85db1c3a09845368467037a054403f805f1d722c7c06183df014a15ec2be857f0c9e194431f85fb0b7217bc2d8831909b212f47458b111d5a2b0c14581fd04590c6658f83df016a0c62536c1510a7a387413085db08ce06f403f805f163e030c1ef80a50af615fc327863f0bf617bc53684d9097a3a2c5888ead158608f45934e8b87be030c02f838907e612141b64a6d80fe119c58f80c3037a017c1ef80a50afe18fc2f7857d0ca216e4034831987d62c441c4824500be07dc00881fd06d63a8c56141518a7a176c74584671d6605440a782f70a7e3ae457c8309060a0a241858a6d15160c645754eb388ce3a2c29e85db1d532be47328aea9d4f14fc0448251006214f41f483c49d170b0c70ec4670a7a176c17cc53f15aa022470e82f89c47133c26c45db81160fa41e042f984a22b0c100823915550bde74582f7018629a405b82f905ee030c2ed8a379d5a2c522edce23038e072417b80c305f239a42ed8ad7146e14f429f8afb058610bc44b4a3785ee02dc06180af0a7a119c51b4e239d4e0bda54bc1ff04b2388a17bc2f91d1602dc17b8a971d5a298a54bc2f71d160be47348e25035e02dc02f8ea9152e071c0e48eb71d6602942be86510b363ab475dca3f15a62bdc06c82c302b1055e0aa815701b20b0c51c4eb5800a01ca54bc2f905ee3acc7458e691c4a06bc05b805f152e3ad430181cf0bba3adc2c2c58501493ae62338a409d530be405b82f7015e14f475684671d513ade75b82611d5a2bda75bce691d5a2b4a75ac2f91d16074470d82f7016e3ab45734eb3816e3ac675683df16292a5e17b82f9016e3ab45438b1b152e2c5274dc53d15ee36cc2338af89ca7119c7294e93815602bc04c4a0994f605ec5044e7580be0422726c0b7015602bc29e83c1012a119c4f54e3f815602bc04a41d785d6075a17bc0b7015e14f417b83e107ba28de1e08b1e85ef02dc26c84bd05f23a2c7348e25035e02bc02f853d146e0bdc56f8b2d04c20e24052857f0c7e17bc1e0836b06562c9a17bca37016e136425e8e8b05f239a4057805f0a7a0e3c71f82f706da0dac217832506560f1452081c715150bde71281af0bde17c431f86350afe164c052826114f6296c0e38a3301b210bc17b810e9c7f074c02f80af016e))) (q (ReplayFast.packedGroup 6 0x278456f42f99cd216cc2aa8541094206f42bf80a50afa19442cd85b905f22b5c23385ef8586181c006815885f306f4734846705f20a6c75d89d705861912122ce690b6616741b985550afe09122d9c2610b222b5c23383188b3b0f641f08eb08aff15042508e690afe188c56b457f9cd203143118a7a8aab1504250853f00ca2b4c58a8a8705861254354437387d63ab2122c54306460dcc0de8e691c4a02942be86510b72155456b8245155d155627b84e7096e02942be86510b7215042508e690aaa119c2bf8245858607ec122457f8a7a29ec24a89668aab14f429f8a9b14ea0b0c233881886e701ac15b8df085eb004409c89ac849b019c025807883bf049c15a415782ae077c5308a5914e20934516823b14a909365328a6907b602dc26c84bd010629640088995035e093405f80c5139e0dcc528424d94b607f4131806300222654052857f14be18fc2d88127045a0a2c51241df83be09340ab82f503a10dce0ee80471c7d0bd600889ad02722b82126c1df15f6055c2ce8361038e2a0c74d831883bf167403f8157035e02dc26c84bd03be2b0c593806304c6093452080d905160bd40fe85b304590bd611d8554849b2c7c0d780b70166071c5458a9f07be02942bd864f0bf63a7c1bd839306e62c220efc157015e13ec277853f049a0ad435581de8487117425241df89f613bc12682b502ae074412182f503be099474942438d3617bc1618e1508ce0a2c121424d82ae02bc27d84ef0a7e1c8c741824d04ca0fc409382ad05e91c8e0ab8541038e12842ce83610e46188c2a084a10a7a14fc56b8a7b1ca6125442d82f3113d206624a889e8e4704540ab4623858629e22f7cad7079227622cec157016e388a17ac46705f1090e2ce82f882af055c741824314ca20b4534424382ae17bc1f5824305ea2be45268afa8bdf14fc044825100462b2217ac07f05ea055c044853f04a23a0c75186230bde1c8c5618a4116222c7c4f582630516036421780bf1c951c8e27784fb056a14fc04486ab849a119c13282f88d3729141e489ca8c4700441f889b68bdf00b401184fb09de049c156811687e300444dd83c91315055e0ab82f5837a070c53041578b6e0bd41f885ef00da0fac0ab80cf017202143118af915822bea311c53f05861ac22f7c4fb09de0ad43918e250a7a388c2f78af9157e2bdc51c842f08ce213c11484d7129917be711853f058617bc3118eb908ce2b0c588828b085e2062311c2f903e6275a2f7c3d90a8212844eb8eb908ce03645618b11153e17ba0abc4fb09de0ad4008853d0a7e26844c889ad1b2e055a1f8c4fb09de0ad400889a515a22b5455c8a3300ce033c14583f107d61a6c05c43f1946614f4569842f08ce213a17ac2f500d2004431180d107e202e40908995002214f429f8d9713ee26b21f8c62300220fc4090899487e3188c70e83eb1c620f6431182f50e46389435586510afa17b4052812108ce0fac71883d90022150429e853f135a26ec4da82c306560fc444f812509390fc624483f08d5704842dc801113423a544d6462380d21c8c00886ab132a29a452880cf018a188c40d80b88d570bd454a8e230a8212841b08069002214fc5518d971d36119c06782c3163e2a2c35580b8954715042508069002214f44eb82c3135a2bec54180cf092a1ba405c4a9585ea1c8c3118a37152a2a7e58f80c515152a561618541094229e623389d687e30fc41b44a3795f603145414a098022266406289ba90f338e404a42f5802226940908ad7002226940678a5b15aa01a439185410a7a29ec06286230172128423382f48e471c8c130825f157d1c8e3918ad08c470fac71883d91c4a029431185b707b20fac71880a50afa19442dc859b0af6193c2fd887905862bec5418af7160627861c38e9e90f3091400681fd02b2119c56146238b0218d4311857d0ca2166c1ec8ad115aa296c5698ad714f6119c24a848d08523b1c56d45d38ba639b418b82b0905b0f244e7481b810e021404589cf07922992391c263157117be145872282e7383c2b44011802205ca2aacad5145a2aaa008ca790021054670985ec8023004406180bb15f63afc161801102a2150429e853f00e222244eb83c188ba127217cc8791059055e161828b10350046008815707b20bdc51b82f707b20f847248b1e85ef0f641ee83db1d5a2a7a0abc1570022386c0ab80111cd2054429e853f15f617bc56b4157837a055a17ac4950dd1055e17a82f70a7e0c140ab81510a7a1bc42aa42f580fe017c0ab801105ea3adc052857b0c9e17ec0ab80111cd201ac0a882f70a7a14fc7568ebd15ee2b4c24a82c3150e1a9c50442f582ae0044035815105ee0bd418c8a8301a202e4042808b1d32278217ac01102ae136425e8e6900d6054403f82f700be14f429f83c101a202e404586a705f20bd405243c18712054403f805f0a8214f429f84a1152a164453d80a505860be435383c0952b14f424a8e9f0dd238ba0abc15714f338242a084a102a214f44eec96b0912253a4ebc53d0a7e227c2448896812f099404b46458a82128429e8a7b14661254217894882af004473481510a7a14fc1f581bd02ae2bdc56985ef8586228a0abc07f00be17bc05281570c8a09845704645802239a40ab8ace8bdf055c1c4857b0c9e17ec1f983e907122b8424489d682af0fa405680111cd2) (q (ReplayFast.packedGroup 6 0xaac27a82b28beb015c6d045ef8102181a2f4c3df1d3d179e1318e8a8bbf0f8c71645dd80fa22d22e9cd8511b9055e0d981568b9f06cc73a45c987ba29b22dfc0111b2d16f602a82188b6f0e7c6d6453b8a0a14ea039c05f00e5054e03f815282ab01fc0aa415980fe05621b5c06506d5023e03e808e86d301941b4436f80ca0dba1b6c06506d908b6031822c821f0184087410980c20422085c06102150436030810c820f018408345b38c8e173a2d0c6530b4116c631f86148b1718fc2c545ad8c9e16f22a7c64f0a9d16962f485e68b3317a42e445958c5e18b22c9c62f0c19164631785f68b1b18bc2d245838c6e18c22c0c6370be9154e32b85528afb1774313457b8bba180a2acc6350c2d155631a85ac8aa319442a844e38c7a138a2a9c63909c5004e2ac80128aa3154c009454f8a9e004a29cc0d900c2385a04dc085013512de28384b6846301ac11843bf81160efa1e1c08b078508d60358234846701ac119423780d608da128c08904a1092e044824a849f022412742d38a7e0b4a210c509084111be29e846e88e314f423844738a7a11ca236c53d08d9045e0348116812702140494099810a026225dc507097512e628384b8884f142421344238a12108a20fc509083d1096284842480f3019c03c45378a0a14da23ac5050a710b6629f82d885ab14fc16a42d18a7e0b420b8c08702e105be043816e82eb021c0ba43b98a7a11d21bac06d06e90dde0368376812f0ee404b44f9811216ca273c5211b9d12d619c8da287e3012c6ce43bb802226fa1bcc01113750cbe00889b6865b00444da4319802226c217bc01113490bd600889a0858b00444c84247802226b20d2c0111385068e0d285490345025604280c9012905de0368378812f029427d84ef012e087c2e9409782ee091c0528e81012e1672123c5b7014a38242a185410a7a06a412384670eca397c09a849f13b9091e0088d970589025e02380a50a7e0c2405783031bea025a0bbc247014a13bc27d817705620bd470485b70a8615040d4853d02360bda17ac4ef09f60ac405280cf010a011c70485430a8221e2123c59d02ef0a240528e090106150c2a0853d1cca395c0bb85b705ea28b474181a9048e04cc17bce5f08ce1d9217ac53f014a0c5c18280ab015e38242a1854105ea0bdc0238133034e025217bc53f014a0c5c18280ab04d616dc70485430a8214f40d4825d009604cc72f8765079e393217ac0a5062e382400889a11b2e0b140088e41133a08ec4e142c5802226642db85430a8214f40d4898b02fa1d92123c011132a26646cb899d1316036401f817d017a023c0aa8573048b193c2cc4177814a14fc18b83051cca091404182e90a7a28c451285511d720f8c0bb8a3304be238c12388a30b7616fc162830d0c7e18942f085b10bf2194c11683bb0c761454196832f09c505de0528e651d061a6a0abc0d5020d02962ca806b02ae021c29e853f014a07140bb802d096a08c2052c59502ae029457c8ae1029a39ec00889ad07e201ac0678133141e035409f8aff00f20dec54181b300c22bec51b83db092e0bd4118802d1bce0dcc05b8af7085e366a17ac0610512041c2c6864f159502960ab821f029a13ec27780a5055e082a052c1570b0616547348157043e0a2418c813305ea396c56a8a41142e098403080d5020e164c31a8581043e29040308e6915aa020472d8a9f163e0bdc05242f58632055c1f8859500d6033c09f8541094a020c15b813309ce13e4210807906f60a2410f84f706e615ec1d881c30b2215f472084b70bde02dc26c85df097a018417a85550c4a16fc12381fb14ea3a34559459182ae087c18c8595027e0aec73482610b2228cc56f8adb0aaa124c21584d112b1177e5228a29018a177a2f7c0870a7a14fc0bb85eb805e0d722bec21f0a8615040d6857d1c0602dc2ef80611c5639522efca451452292451f849300ca10a46cd43198b2a055c00889b7002226640da80831cd201ac043853d0a7e0dcc18c84bd09b208cc05b802d02ed16ce29f82508b3b00444d4459582ae087c27d84ef056a160e0a6820a87e3012404385430a8214f429f85de85eb160c2ca80a5020e03544ff80c51435091603080631461055e1228a6502ae39a41b98a6307c2298452d8261002226547128a6914e20e1c17a85b314a10bd603281b5018a3662122c3f115c20fc417a824487e309140ab801107e216cc4db43f182ae09142ce83f10b6704e4068806b09f613bc2d9801b002e08c411982af09ae16e60e380b88b6713dc27385b3096e0dcc068806b0a8213ec27784f9024201e4157813b025a08c421083b100620d722d9c06b09f613bc6f88121055d0fc61f880110586139c29e84f70a7e16cc72084b71b2e22822d9c011064226a22cec157048a004473489a502722b3a2cdc1ff043915fe08980ec8afb15f454780bf13a515f606280bd13dd15ee1f08ea88aab0dcc7348a7b15ae3a8c56f8ad3018a0e1c032832b06d617ac32785fb07e6125c09f8ada863300444d28a09137626d44e1826107b6019419582f9870e38d2122c24515f2119c541831915f509160ab8e69048a2b541618a8b0a8214f429f84a1163e125444f848b113109160de81571cd238941b985550b3a16cc12282f915de15ec0628a7e8af702942be86510b72166c2bd864f0bf6119c2f78a7b15a6) (ReplayFast.packedGroup 6 0x3a8c63c839f18ed3a8e1c6838919052d3e0368067169e2d2a736c06d1cda3a8a754c06d00ce3a946d88ea9070a2ed2758ceb11ad60e8c6b64eb187320e6c6be4ead87060e3c1c68d729d573a3c75546d7885e1b5a755c06d00d2019c5b98bab09262d6421586d69d5301b40338db1176d3a961c6838f0712360a751c06d00ce2e345c88385171d3a7e7228c58865f009400a85090a0e0d6a04bc097065d3a6e0b2827505a53a6603683890742354274acb9307022e2a749c2391a153a3e747839f074235f2747cd79074635ea746c3a118f53a2e2298356969f2d3c1c28b4c9d0b17c47198da71c6e001c0844e8387022e8a73dc4a9096d16462c8864a9ceb378c1434e6d9cda0e8c1c68d509cdb353c1c78d5c9cd339a41cd83831aa139a66a1838f1a9533161c18d4697ff03cc20484628d5702a43554bed97da33140bf8bfe97db06040bd8bec96c3141c2a54b45816a00941df4b438c86378c1404b3996722d14599817d16852ce67348b3902fe2d82734c18102f62cda732ce5b1719397e0368067171a0e1c5c94e3580da019c5a8838716951bd6036806900ce2d7c1c38b588d2f1bd434b8e349cb70e241ca8d429caf148c15c85368c7709bc31d4e5585d20ad234bc69704521bd26ffc22d1bfe043a729c30d0b4a1972726c54b09020d5a724c06d00d60e3c11e8d2c9c7f094c1354d0588f6152a5becd05047a2df271ccd310472344a71ac06d00d6134c1b38d2e9c6308e45da4e2f80da01ac716c4a9099d2c562a38b149c5715bc2f883891d660da2713c2dd05a53896193837f06d1388e00e8025005600c41ff84229c3b02b426c4e1b86660f1270bc2090461385623381589c1b06e406c810e9c0b0d042814e03818e01e26fac3e906820efa54ac2db152930e629f82db0a95136e26d84dd187137c623f84a09b5b12a46e14a63896e370c02c8a629b470d241a880328bd700642f54da188a629426cdc2291a4d365e07782849b0b116423a4d75878e347236dc6d5090e1b6a66ac08b010e11ec2384cbd8a4214da64fc0290461315e22f8474988b11dc23844e389c6164c2074b1f98ae31140be8bc49613099433f4aeb96122bac1618b1e98d3113c20f4c5984de0a0a62ac085010e120407e81aa988f31440be8bbe963f02140438b1f15d52fde3218de31cdd2c260448b0917ee05f40bf8c5497ef2c240428089178605ec5fb4c4387f210425f4c08b010e11e45f44c3988222fee1418bf18b32183a5f4c3fd08e52f56042808904b92c7e58f828b1872321c0c08bd4964f02bc0138116963f02140438cbb188206045f14b1593520972584c0850112021c5f28cbd0302310a581c25d15ff005c014821c95d702140438ae795d62b9c62c817f17f52bae5758cc095f71b3422286e895f31b4422286fa95ef07a419145638ac61042341c0f10d052bd60c0817b17e12bae623818117d12b9e0bd817d178d2b7e66a8c1502fe31a256dc20704652b5e7558ad59bf6041a569c1ff04652b4603181f90a9d2b3e068832104d52b2613181c31c6d2b160688ac3839202e2560c3eb06ed2afe1e483c7179105ce0b983688c4f010c3134ab988f606aa559c0d501b22eea557c0611c4d2aae0dc81531d0a0422257c4af154714942814a9f8396038c08b4a9b9b92178a54ac2fb04ea0b42543c45f1b3d2a0e1fb8437082129fe22f847f093d29ee23e854a94f303740b746298b4218a253ac4fd1b8529c61fe841e86bf14146ca435586aa00741af4a6d80b20d7a534c4f70a95298e199835694c3373c52fc4f1096d29662cc828094ab074c24f4a5188f20ff42104a4d87fa1092164c2ed059129260b281aa947f0d34213428f84de0bbc1474a3989fa12dc6e18059066a0d5a2ebc5d71b9239da51bc43b144a1042518c47b145b05942374a29869a370a512c5930c9614ba50bc50d0a5d283e321852e941312b4255803293ff0ff423649fd85ba152a0f6ce89061d07860f681e1017127de229849c93df074c25049e181fa10820c4c0f103110b2e13882ca93af01fc03e818783aa061a234c3f908d1273e04280c90171270e00c8218937f014c70c49bb80aa08724dbc1bd0386070464549b580c210bc2ef8da9021d26c601e8061017a26b40ab8e210ae526b60c0808e9353141c10e49a588fe06b20b9c17300e526860e580e302dd267622e84a28b53023c2d481d89333014c721499587be0f946ba44c9898a1324281499184b6152a4c5c4810a950cf619e833b0a05237604082611c1922d66ff810691430cdc1ab4899863e152a43cc121193d213e068831b04d520b603481cf01710c7618e854a90370e7c03985710af60fca40cce211c091c8e182830705be194a2dcc0690b711aae00a8e188d53013c70c464781960144323469b858606ec0a94657860e194e13a8dae8ca30b9412e464f85fa02e2323c2591c85191619383688c7f036c08b463d80b20d5a2d4c5750b510aa615482a30a0518ee1408de30bc317841864639892e076231bc33106ad18d6282854a8c63124c21581d913fa0422317c1091c42161a316c5ad1c09189e20680f28c4b0cc40bb462380a2386230bc5530b8118560cb8e188c1b011c70c419d86620d6a0cdc19b033a152a19bc337066a140a303c1bd0b59180e6fd8538812b014404a45f98b9617022fbc3f9068a103a159c1210557)))) (q (q (ReplayFast.packedGroup 6 0xfdc51b4e59803a0872724c4e50a9538e622284148c7f18fc0a444c186ce130271ac0f1150528de0788a369c5711bc275853d13f928de2888a369c2b183c2cc8c589c1712244b241ed83da361a701c217097137ee0e280b89ba710dc4b24dcb85da3962342c0110d0936de24488029b63372c1434d9b828a0ebc0a04d4381e21054696cbf1050d061607881851ba610520c2c1d5030918a607881d5093218a40c249098886111421b89089a2307140fa4ce9952612545954c7585e6399c738854c98d312446344c6f88220a0e270828298d312545484bff857e2bc22d4c0bd0b5118c60db863091bb06ec46e4baf818638aa5c3c4d11b352b260318ac896cf03040ec49b5838226d237ac0d10de92d261c78b48969f3ab47584b4d837a385253fc1eb14fd2aae06c8aaa935b00f44d645ef84c217ba2f4c0c50bd1177e03285de8bbb00d42ee4b4588fa31a2532c47b16891fce23c87f282af01840ab4a5b80fe020c53280811d4e296a5a5c53d0a7e05d40178df7016e0f140e680a4816b019c03680b506592cf60238e02945b2cf45a38e42849f391c1df8031067e28b41274b478036092a5a2c16508e12cfe0b2846f0a0236ba165c07f01020b2a59ec0ad049600c41df499187fa23e607e84248fe70594112474584ea0ab237ec02d0032087237ac32103e91b5e27f84ce8da737ec03946ab8096398231fc63f0295183602a81028bcb11f421045e381a2128a2dbc38904810cbe1978db08b2336bc1298db689630cbc5da85b7176d0d963f988f901e21d12197cea51d1d0b06063860c845711dc112c3fd08dd088e2818337096200ca04ec309060e0b6c6d74093840e092a02ec47f1b29004603480670022024c02e8b5d00221bd202ec06907120e3c65b401587f2103a008c591013a0dec01280151d161b4c04982c10b22004404e8b4500ba0fbc36b405d827a03541bd806b00ce01740128015044a01f401e8baf17062dd41f0832b0366060405e83570812114c22c80f30446161c710854f0456055a112c37b00ce2cfc7518225065e26421b1c219097108960598e5d0149088e06a85ad0b0e2ffa04ecb470023024c3698591058204f42f286ab04461bf41bd83830712178c00882590139088e1c4838f186a0e3c1c4806b1a62060403e80c1006e0174111858f0aea023a111c1b3018200dc06a81570b9e0894111836306ca382a37ec38f071201ac71c46cb8ad238840fe46ab87120e3c68045e58b220dec75185e48c5f39e420745e581260e0c1c4838f1ae1178e1978b0a8b233aa4049458b8bc639f42ab440d89e6373a1f6c313093216542f243a78776152a18ec59d0a950b0616080671cbe2e3a160c093071e0e246ad41fd838202a621781088127024c03680a91aa20e846a640a9815207f4049424184820e541cd8d7a848335a41d08d6c83fb01b409e8e8e8153024c054806b00da33a411e8cf8815307f41f7809307420e5405486d3018200dc1bd806d004a005412080d5036607642d5858b01e610241ab8d6c848301b40348cae83fb024c0368e491af502a604986d300da01ac0bc8181015234b46148e3d04723442054c6d302f2024c1d0818100da1aac615409d81520c74135409380ce01b40348b590da62e341d3809d16e606cc06a81091c5216ac5d480c507de07640bc8181167a019c03681fd01262e1a0fec0c500ce01b40348b59036603540848e290b56163c71d806b170202cc010808104be07f4557824107da0b040ec816f02f62d9a049c0a9002a0954049409d80da019c04e813d17550276033806d06f6009400a809d081210341ab8b9e813b019c03680ef0d96027459e80a9002a3864033806d00d2027459e843501de050c033806d13660cb40cd409d80ce01b40348b5901aa02745b381b90c5e164204ec03d00ce01b40348b5901aa02cc010817102f203cc2c3858b1c4215dc084809d011d1b2e21a8a510d950e9e033806d17520e9c2db8baa8d2f29441ab4591807a05fc07943a7874e114c1bd8025002a0d5c5a3443189e610821d3c06700da2e340348b5908562eac09e8b7306f6009400a8ba9092a0e9c299845905762d1c1ad8e2f0d2d0e9e033806d17522e340348b5908562eac09e8b73092a10c437e83a706862d1a1d3c4d50a5616441d34b4780da019c5a38b9f17520e4c5d64b4796922e9c1be8bb48da72d345a3806d00ce1b4c74a8b8c8da72d345a7806d00ce1b4c09b8b4a96930e1c74146d3968e2d345a48b4e816b02d4059806900ce0094010853d058a3b0c6f3842f0b7e1b4a5a4cc6f00ce0e045a44c6f80ce04dc5a84b49826e2d225a6cc6f07362d3463a8eab00da31ea63acb4700da39a2637cb4d168e2d3c0368d43026e31ba2bec48d0afa165a5a6c38f07062d1c5a7806d1cd204dc63a4b47969e0dec0128015168e0d5c20d8b4d07120e3c6424b4d80ce0dec012801506ae106c71a8b4c932302a418e899104d52d1e0368b4718ee01b40338e8d16953ace0c68e18968f2d1c755c137169d3a6616f817096ab16641434b4780ce3a645a38b8f071e356a5a3ce991d56019c5a78389168e04c45b884950942019c03486d716a93a660368d4d00ce01b474c8b8c9d570dec5a78ea3804a005420c83569cdb14442974b4f80da39b45a78ea3025e3aa47554ea3825e128a63cc52d1bca0a0a5a7c06d169e) (q (ReplayFast.packedGroup 6 0x20a643a82f310513da617782ed10492396472848711d93d9e2d9865a9ecb11fc31a4f6381be038428149b5897e26d27b0c481084204f40d641e783ce01e2753c1e71d4d3d7e0e483049ebb06a409881aa9eb7355c60f83c91ab53d666ea81a29eaf11ec236469197ee155a346c0691a82349c652828b0d1a0bb434847e5845237023f1c7e5090e1f8a4bfc22912fd3d5603480b3060a0aaa7a9c40508dd3d4607781a29e9f11fc2a54f4d88c6050a7a5c15d01713d2622087bc9d1f3a3c47e844112553d1e45b844111893d1627989e09e87143432c854c9e830bbc18648d387f20fdc4694a5994b2183a79fc45f09cd3cf65f880149e7704dc2524b478a422d1a76ac3f91da93ad675a89669e7312243dd4f378af616ba3d8c43f088a1ec279ac48912a1283e2898a0e9e0b2fc4209420d9e0a08344bc4f3389162142798c2ef10b5061e0c38a649e5f05340d34af7857a2bda106c20d1e0a3bc2796c5211bbd3cae24488da841b059416f8a310a0236bc23d8165041a11c2794c489124d130e11484c2867f0fa419f83c49e4f370c792c059043136466c8852e9e4712243fe4f218b1217b278fc46114593c7623d86349e37368c6e14f19896e370c6f4c0591bd20d5a78bc02d0062101a782cf0d08f63c126dfc3451b7d3c462898f109e2b05340d14f13868612ea788ca2500293c3e00d803106ad2a8e28384a915453c363e284870f7d24b6268892c8f43121c3d0492d89aa23ea484c8c9089222da47bc087003e3c2a47ac8f7121223d44964e0584fa0b4247bc8f71c0a3c3247bc925127a110447b4f0d922e10e44ac492d925a10f447f4f0b85a60b54044827c9e13021c04482d499e3124c2488cf099e733cc24a8d6484fb09ec13e80329e0f0ccc1df4f0585be141c29f854a9e07120407e8457084d3c0613682809ca7394c2a64eff899e3bf61f58daa9df73aa41778e529df3081410c4ef7895212e277ac3330785202640487f38fe620124fbc1870bb51fce2428802830f061423c89f7030a061c3f98edd88b228b615e8d9e8fe70614284847913fa28b43e44187830a11e42848c39030a3b744c2847907fa11bc3f98979030e10fc4ae41878ee625e40c388f09de710fc22489069de3121c75c4eef90c20bbc4724eed8916121c4ac4eeb890223e2773c24b1b5d3b7e23e81f30941397623e89f69ad3075472e438b873a0e5c1c58d68945b27f45164edd945a3af623c8ebc844714941114ed78a0a14fc13a85230a0515862b0852c8c770bbc31d4ed587f624b2769c3f91d7f0fdc4a847818f02121c3bf4a0f84de3abc5074eb58916254a0c2c1850bb5195e0b8865705a93aae2308d9e97f72fec20a4e7588720fdc73a4e8d84de14742a94e2b9d5624da70ace151505381621d84471205373675f8d86945b0d8c5164b4788b6373a04dc05101352cfe1378280877b11ec16f8b3e830b06141de81850f910cfe19f8e04945b093c1df4871887611144a943bd9dd20d8e018801d06c5093e056826a841b21c45a38a2d0126022c12782df02ca06a405b83bd1b4a11bc0d58dcd041a13cc08c812f03d20ac41834dd387d202e254dc2db04ea0bec1694871805a092a1b1c34106660d8a235c0f11cf9061616e853f1c563b4c0c2863508d60b546d784ff04f609d44388265060d21c605580b7077e00741998e1904ba194e6e1821c830b06147158265128e1d4c467850d10e214bc32689410ca6141c76f893a90e33b5c49546538b4a075418941859c560614329876d1dbe141c3b9465390e211dc76f8507101a03c4329898490e3260440480f11d1a39f2329ced51cf906167158ed304ca123c773818509121d720c2c265030a1fa4479862981e23b920c2c1d50ca6204c0788a9b10e209d46e982d7029a06141e886288ca707542228edd05ba141c75a89fd0faa11ac3294ee792f238ac4c2877311e23b744064187829a14340c34ed39dce3b4a774c3e9077d3b9e1298df5096d3b962228e7d8a1a39f276ec0f1088a136c76e4ee381e2136c72f43d584220a020c3c1d50a5e190c32585a10b2a061c1ea84989dc30ccc6d283be9dbf11dc4fe4edd888a075475642838506104a769ced312813b5e21a843f1dae24ea76dc48912753b4e16e853f1da618d423b8ed992ba12244bc47698ed212243ad4ed788ee1272769c80d1c563b4a76ac43509393b4e4c2895d146e1dca6dbcdb710113b4629f8275095d3b3e19c83e7077d3b362808e269d9711147464e0b9c162602764c3b1009a0ed2715c47b02ca38aa32bc1710cad3b1e0e281c905a93b1628389fc9d7f09bc5a14e5f9cbe14ba75ec50913fb14fc4fe4ebb816e0c1a75cc48912953ade224844112ad07b617581ec8d8f004436346b380221aca75ac2ef03d93ac601682509d2b02dc74a4ead9c3e14ba755c43f124d3aa628c82ef0a993a9e0ee80b88c37186c2344de59cee37942ab4ea587d23a52751c3410666370a107c20f040212da74ac25100620f12747c43b088e241a746c43b12ad185e137861718b1195632a854c9d170d0c6e14e838396038c0b84e7d8a5e31be3218de31cf231ba73acbf1082134b669684109ce311841d84923890e122449148f5887e112447a4e5f9cea190a258c0f11cbd0cbe19784b09cd334b42094e618916255272fc1d51537316454d83129cbb0c4c744852c946f) (ReplayFast.packedGroup 6 0x88c14984ce874f00940158ed105ca099c2e184cf09ea135c7a585908327008c1728d910a0e23940c9880b1d8a35241f8802305ca0e9a405c50713fa30e20c9c19308f611fc4c8821111a223d47768f35101523460118991042a085c47281930d8e0b946e184ff095603ec4684991897623960c9802305ca141c4728ad307e21b1c10a8dbb042e380404b8f4f06ae0cc42318c1c853f0afc181829e91cb008c1728d910a0e35644fe8990853f239414f4d5988fe15040c98507096e13fc27884ab114201342318375183b0cbc4904b918392068a1d3c50708c623d41d3419380460b946c8850703262e4460e8d4983d63d3c4d281a91d4214f407a8f3d016e345672380a4983b364401182e503262e444c8850708c623d41f883a69723064c3f1cec50045064e01182e51b2205e423f81930fc6118c47a8c1d13220fc45c885dd09aa35724c8c25d132212da14fc29f1a81234e25684b68fc7064c23f8d910fc6061423188f5183a35541e68d4891a309f401988b982c21642440c03302c23c2a3f1c19308fe36440bc88b909560cc423188f5183a353c25b8d5d07e22e441c785dc853f346c11e8b8883270a7c46980231b220b9414f81931872085410b82110b7a11fc23d87e308c623d41f88f271ee6369426c47e391a21f8c4408a169873097425c8991895a09420c9c29f0326234e2558dc28327008c2de82bf053e11fc17284bb042e0854231827501f616441f88193031e3e32464c1610f4f03d42bf429f853e1e9c1a185bd057e11fc23d802305ca364445c80310f5a0fc423188f5142e190c73c8f271ab203bc20a8874853f16f4011850711720afc13a847f0a820b9400e833705320b4c0c9818f053e099c03c48b980460d0c23f847b05ca36441ab8217009a097456d88f508c6285c3218e790fa224b4207801507ee253a3e8cd15176e08e469947a78b7a11fc46887a7142d1eb6128825c8f4f16f423f88d108f60d0c3d388d310e91e9e3218e79081e232424388c68f4707ac7ba47a19c5e0ffa011cc391b5a3d341a58e7b00b212a40118e63043207fc21a8f451dfd195617686551cdd1e4e26889048f033d1c21d84471171008e3d08dad1cf6016410c80230052398c3c084d70f251e863e885bd0f02141c3ce8d91142e19342d286430baa1eb43d4879b1f0e074c3c18de504e203bc78a87948f3f09c43ca479d8a7e0b7c7a7479383c212823c0cf4d0f2636b473d82110f3e3dec3e8820d142e190c6f1879b1cde1e023c9c7d10f3a08347a685bd1cc626443c987a08f3b1e743e8479f87d23c1a3cecf4d068616f43cf8f7b041a1e743c9c79305da220a3ceca170c9216043d6879c8f3f16f41278f068f3b1e743d387a3074a1e7a07dc087011236ba02dc0fb00b53d660778f909c03022c7ac47cf8a8602941dd8e011eb91eb63e787ac9f23074c0d1479585da0b1a3c9c7930f293d4e0d4812f03553d362de8de913293c9e0e98e1f9c3e285a0b1c1631ea53a862a58ea103510d8e1b183be8f631ec43e24de99b5a37a473d41e7809a079a6c9c0591b851ace35986c70022364c17786929cc716f42408e63132a37a46d64e639cf630e62de89959c3a09aa2decd91132a11fc0f782650b7926566c8899504ca12040f485bd8a0e0b8c2a584f7187202d42de84b8932b0b8c6c885071cc6265461c854b04ca07a42dec2e3035206b47c785bc840713fc1018f26932b07a413289949e7b07346ea49959cc6265407d8219006212b41ab8dc2932b11ec4ca8e631b22068c4e18dd5015609340e58f4c938700b44e14e6385c636442838f3d1872152c27b84b903d202d605a81a9035a021c7c780dd1cc6015c0528f59866600ca79ec1e91b22265473d847b096e12ec2558dbb06ae136405b80571eb12656132820c92db0354084493d87c626523c9c4870f2522ae1328218901724f4405891712da22ac1a28f3d1cdd3e3e018802d0a7a375470080b71f133b0c05248f987fe23e24a8ceed12a212244b64eef9f120afa472c8e51dde0bbc24388688b8b17141404f7381ea3dca7c6cf71028601a40194f8b855a3e2609582b49f0b056c0d381c701d936467c280511b22032c72147a18f421e8a7c3c2ed061d36466c8825909752eae1c08baa9f0b364425d4ed5880a3afe23d8f5708de0efc0b18da48bf33b5475f8934851f2cfc2fc828e9103190c6f18e6f11013dfe27a8e2f04f91eb626887ac853f14fc15f827508c60cdc14f814283bb057418081dd022a07426c8cd911efd221e47a8a170fe62fdc4434f838a4a3da67268502906f3da441b4f8185da20527bfc0cb13313df601b80729ef70ff47ab4f798562039c28147cf89aa1f3a5c6c38707422e327bbc46302951f3e26987ce9eeb114c2524e4d84ee39327aac06b1ea93dce15f8f718226050a726c2790065364612c8e4c92472d7c2178bac8ba3174405248838a1a36423f9c7f30fe120de44182f3106d12661f7849890eb248c43a4f6f9a4a343411c8b908d8313443604f6d86ae12ac25b4e4d80a639327b5c40f002a0fdc4a44e4d85ca141c25b84f709563932708c15b01ea07740d14d598346050c0e581131ba924be60e8d5507923562484c1dd03a1222628082ac910f2224245888691db0bb47084817888a205a468c9091186234422188ec921324242238445117921d6492848b125d))) (q (ReplayFast.packedGroup 6 0x21c0d186990cc62bac35645df813a1c1c29180a7002e01e42308ddc813b027417cc0b109b10546161869d05de1a3a04ec0af0112021c0a882f909ea149404e42f985f205445bd80af0112021c2ef84ff013a377c21786e48bbf054401484cf1eba133c0a88b810a6e1c1a1b7c17d03b10be617c8151015e009c08b8525052e14dc38642f981162d6c0428b3507922d720a8c4bd16f6022c042807b0112021c3838f2d164e2d5c4db8151166a2d4c5ad826107ca0cac5ae8065017e0be20a8cf2d164e2d5c29084bd011600ac00b83e5085e05442ef836f06da0c9c1bd8ba106b62fa45fe86da8bbf021c0458b6901b217c46d381fc82a312f404280870bbe17b4709815116ca2cdc16180d9169905462ef85f11b4e10bc044808716c6036470682f302a12d9625e85df1c660f940df806500f6021c1308e091c6e02fc5b54b57897a022c0438b9716ca2d5c704c1b901b210bc70485de9f4b022404382dd05a90546044808716c62d4c2ef815116992dee7d28b7b0e192e060578089010e0a5404e4b7b8a4214dc15d802904622e0400b8b7a8dff1bfc24486e49f4b005c014823317022dee11d821d16f509fe018802f04fd3e8e16e8fa3049238127d1c03302da3c2a701c3531c053e8612e8f9f819638627cdc9c11f362caa7cec389154d3e6e1c48b189f330494157410b81aa042a7cbc5131c8a2cfa7cac2bf15e518ce2a284a48acb159431949378a0e142449b41ef83de127a7c9c43518d2124c5464f918186173a0cec5070a1206727bdc3eb0769257e7bd85070a0a3e344af4f8f8a8a12727c6c4350a8a141c222849d12a53dee2838509124d3dce28487590ffe03c44924f6d8a4a0ad2261c51d09853da6175830c9ecf1424172898a9ec33d8c0194f5d854208c2111ce4d044536461148d908337141c0cd4b5980be01840328b589eab142429e84790a953c4623b847f02e1330e7c48333014932fe2228f1097cf330c65f8be69ea712042124d398a8e15140d34cc383022f9a629c18102f62f8a620cd39097e346a444c4f3111121fe43f82f3106516160da80c50b092ebe28e8229175d2ff62288dce97d72fac0bf817b17f92fae5f5818119852fe66208bca8d432fe45e046838d061a82625cc4902fa316a620cc5d02fa312a5fccc4102fa314a5f3cbf902f62f9a65fc17f197d3be60258ef8993f327c05c4f4d807201ca7a5c23704660a741044f4781b204227a2c0d902a93cf6642838918f53c9e2178c7a991706d46454f1d885a112a78ac03500e533ce23e8f74858f09cc1634be5810201fc5f246538096194a31cc0c50c7133c66788cf29ddb081c118498392ee24fc22289829d8b0f9c19c81769d4308bc10c4e858a7a3c7230fc48d02aa384c30f4e6780b238025d5c43b175501a60348f0b01c600ca147c519051d398e2338cca80270ca402280129c0f072470341e782aa079c0394e2587ca3892717c3e106560da25ebc493036e2d9a541cbdf166a08f45eb422588f2089237bce7717e22a0a369c0c102ae00dc36946df8dee1b7a704c5f11b4e04226f2cd5d1a9e12fc69242d385be0b4a4f0c48113c137064fe820c9b4b03c462c4d9584e20b1a37bc4890ded3646139828c9ab305347334d49870635c262bcea91ece37022a9c2710aa5158e2b1852a987310bc0b94baf84e60bac1464bab942e2d3e3218e791b7929c6292802509fe0ad24d6c34d1b592646266823291f302f44d6416388f6058a47bc47914e1239629f8f8e91a3148c15d8c568ab701842ad488780c23a12405c1b312d9173e1ca803b00e505ce5d783891b4e173c007800302e51f8e3ce820c8f9f03c473b47a180ae0d5a363c4530bc91b065a78ba517562eda359c2990a051a4e08982b08d1b0b7c0438089015e1c8c47b468589560d2c6e145bd9eda12ea265ce090149083e27f84f1055d079e709856a8357132c28140b387f2104a012c525099d008e6c885bd00460b9401280b31b5a0d4c73d821518aa1a34107834b0952120428380fd035a079c2ce81ab1eaa14941ff8f68835702cc6d680250902008c1728d9101fa06b40f381ab0b7a0d4c73d821518aa1a341088a9f028e10d435986850d8e00446e686928d670094240802305ca364407e81ad18aa02cc26b8ea68d1b0afc07e85250f423d8214fc3fd08023752059cd910b7a008c172802501661a341078c39042a085c2408c55053e3d5447c468d890203f40d6813d084d0a7e2de829f00463644172820f016630e410a802518aa085c24088f8874f0f0c05240b3841e0094240802305ca16f46c883a70d1a00840598f551ea603f46ea83fd1ec11a362de802305ca009462a8d9109020d2c18e8353041e0ffc01980f90356038c7b085b504660aaa1d3c5bd00460b940128c55063a083c15f8303046a0e9c36380110d821a321d3c0231b220b94240834b063a0d4c01980f9035a079c2ce84810a0e3654011431d895a085425b429f8d8e004436086b2841f009424087e28327083c1284025832612a45318dad004639ec10b8357066200940158a391b760b942de8d910a0e0a7c7628d4907e20c7440588f50f9d0a7e0c984a91b5a008c73d821706ae0cc4012802b147236ec10885bd0a0e150423d847f074e0fc4405829f0b86088c15284d71d4e118c0a4429f899e149414f8463065e221a405c2bf0a4a) (q (ReplayFast.packedGroup 6 0xafc14481af12f6034c2a28509147e1284231837b0dd201cc56a8a428dd3173c27684eb022203b402281c50a8e15147c2826706f61ba22e7c97b008a141c37e802d0b9e044c0958231153a2ad611c8aba8b9f034c28386fd008a25ec0108027117628fc0178019156a2ab45008a2b006e173c1bd83eb00e61b2c55345cf87b2141c282850906b62a941ca8aeb0b9d2ad6022897b0042009c45d8a3f07b214142848039156a2ae4009807315d715c42bd8e9108c52ae6022806f005e0064283850907d60d741d94ab5808a034c4bd8021004e22ec51f8a43156a15a471083eb03fa2c4a55ac045155f004c7a64a3f81860304546813d15d925ee4bd80450a0e1bf4558823f165d26de0df823915fa0a5456349af8a0a2ffa4bdc435126f151424e870c9037030c40d470d92be1c2628385050e1224dc21d897a8e13141c2828509086e10fc4a14703892e254a022c2670032011403c82650a0e1bf401080270a0a1c0c26b80b902221c344d78709057e2a7411d8aba935f044426b802d0a8a1394276854709d6133411889b71f1e28fc157813302723e144d78a891652291c50e8c69085e3dca544cf93085226ea51fc02d046200840138295158a2bc47c989bb146a10bc57249bb8a0a14244928f8d12b126de08884e509da13ac09f8135055e0734076470d835e12f41bd80d316561bb45258289020e165c2f98709099a2c641ee836d06d610b41938b2f075e2c3a384c4e509da13ac7b682b1039a1c1e09980ec8e070994022802d09ca13b411987030dda044c1588a4b027e207459747038e0e00b41198265008a139427687090e1a1c0c089813f05611c0e1338019008a1c2438149af947a2c5c40ec42b12bd1c3628282bf15ca12fc55d4709805e05da383c02f0e0e05de1f581768e0f01143838507027e04a451a8ae5085e256a383c26700320114381c0790a0e14242f583b0808b26e428485070bd6099437f8113131e018414485070dfa266c069802d135e01144e081c1020e163c1e9898904aa268c04081fb0aa20c9c11d89b31322267a37fc505057e269a37dc11101d91ba628386fd0df600e437446fb818601cc2b8857b005e006428385090bd238641ae89d107a62a12379c3c903022a22378c45d1f1d1ba601b8a008db72b6c569825c8027004c36d837b0a0e14241aa8b0a8dcb0d54587401384ca1b94037805f07320e0c1cd8b2f16321bb414486f1025604dc09e86e9143e2a4c06a81571362369c4fa825504b22b7455a8ecf010207ec0098b248de31b941cd8af28dcb1b6c37289b88ddb14147ca46eb8062007458a46e9931e0e6c52546e58db60dec1338079009a2c2c36d8b2b072e2ca409f8aec8db71b6c1c98391072a2cbc4e0813f15e50676029819c8db70dec283850906aa2c3c1d0839d135e2c3409f8ae28daf141c28483548dab278c5828ecf07922c1a368caaf110e1b3e00783688d9b1b346878d2704722e4a366c6cd047a08ec5bc46cd9a0608fc5bf46c585ae073416846a783c6128a101c20304351a1e671823d16d919ee11f823b16dd19a617682ef103915de1778f8083af03642bb85730af238a412285550a72075c0a9466587120df45d345c7819e1716026807884830e4c6bc419994c60d52053c01b00620d6a00fcb09003e090435880af0d3a0c1c7d2401f803e135458481990e06029c04280870d7e1b143848e7b1b5a1a2c1088343069a09c46e58e6f0da20bb40a785c707f2171433485931eb2104a120c0170052086433d419989a2007a058c47f03d6090a053c0a7048202c400b802719aa040a058c017004e029c1208103016203bc00f86870cca084414385c70b261a9c57f8dad03311a9e36680ef00560d0c71c86e908fe090c3d046658dd6007c73d819989a21bb2058c0a701de007c33281eb033203f4058868715f639f43664665814e009c00b810304832fa437840a78cca1bc4120867f015e029c13281f505ca02140438ab88d2b11f424e46658de21c0c3458695003e021404381a317d2199435380f11cfa10ec37146a7803e13443674665803e13443324695810a021c0d18e7b0422007c5f486690da218a477186fb086a11dc252467d869a29d45a2444f88fa113c51f467b803e134433d8e7b0cf9194604280890ca1007e00f86950dfd02c6045808708e1007e00f80b100561a9c0bb46b784c2156a353c0b10056007c6d585211bad1a5600f80b100561a546d58b4702ed1a56372824109161bca120c08b010e311204ec38f0481007e04e801f0e1915766238c3e82a32fcc65c817f18a1007e6f080af014e2c24183801f1f4a09aa00fc01f011600a404381510772362c17c41519612007c05780b1014e327c11e83070116022404381511992346468b84670d4e1adc175869482a32c2400f80af0162029c64f823d164e021c18389b700be022c042807b02a233446678be3191233341f1838f017610bc130855d1c5d05465938b09015e0c1c11e801f0162029c64f808b02a234ac64c8d2908ce10bc36a46ad9376068a04ec09d1bc21c3234ec089010e09d416b46998792348a331c17f17e9027604e82f9016202bc00f80a7193e38b4290870c8bbf2fb45fc409d813a177c33187068d1f13d436b4663816202bc00f80a7004e005c044808700f2327c6eb84611e3e045c27a8d9f060e0b640998139010a) (ReplayFast.packedGroup 6 0x1294386436584722b1a0f3c1a90a8a04f424e81e68653020435b41e7835214141328123027a04bc15f8289030a09540a9826703ce287450389f90e1207ec1948179031a27ec55582c3141a0a541adc23914090ca637a8d11035e07244fd810d141a0c962c78e3b0bdd079e0d4850504ca048c09e82bf0512061412a81530072017c133870d15b2291c04081fb01aa26dc083858f1c7615440f386f51a22072453585ef15f9079e19285070a1202441ae8b0d064e0ca458b8ecf164106a60a9823f15e506160a9803904ce099400981a9018601cc2b48e21030a276c28282bf06b60a244e281e7027a04ac4e881571391079e2a289f112be1c2425281eb0a0a0afc144812303ce272429c89cc86b7141415f82890a8a04dc08e812f13e2272425285ad13a106160d48013004217741e983c906b6099413380130bba05e40d480c302a600e403983d30ad2388401085450a0a142415f828906ca06140818137023a04bc02b84a5150a2c3451d85ad8e12167e0d9810c830b004c2ee817903520f241e980210a8a14242758a11030a28521b2c1790a8a1424275818102fe0d94379818515090d9609e81e7126e29aa0f3c1e71a210d6e0bc85450a1213ac5718ae9030b0ccc0c241a98026151c0a9821104ba0084284826704ca0d6c1b281a90206007402b85ad0a8a142427581850b3d16b611f89f4835300e42a285470a0a05e40d485dd13a2030403985690ade38842aa85ad13be06d40ec89db091e0afc09b811d051227c44e48709021916b60e682cf06090d96098812f023216b41b281790bba27b22d6c4e509da0abc7768ab486cb15140e4849d03e90d6e50c801304ce09944f685dd02f206040bf8a8d14ce344457681e78a8a04f424e415382a60d940f383950da9079e1b2815303ce094c375835b0a0e142453789e3078e3ba44f4435b86ca054c0f382530dd600842a2850909d62abc1e483d306b62c1a1b2c15303ce094c37585070a1229bc009815313da054c0f382530dd600841b2859f963a0f3458543658a8a1424275835b830a05e42ee4185877e0f0c05b818502de11ba0f3caad02a6275401a80130176099403985710af617740bc835b0a0e142413383c907a62aa4552833303ce0d74553805707ba28041f9817f091e344452941e782a6275401a86d707522ac40cbc3df0922206a0a9c25914e6079c0a9837b072a0674552415383ce29cc52e825904aa2a64040835b04ce0d940bc818d032e294c500803701ae01b4042805f07d601cc4e785b9158a15a40d78a2b15420f7c71082450b5a054c178810686cb079c539825906ca014c5528ecf0df90d961338e1883cf29cc52e825906b601bc010850904ce2a9c1c481e70766167c1b28a010c2b013c08143658a0e14241b2459f84b22a9c1ad8a5d14e60f7412a8a9900be13b40bc818d032e294c16b8a0101ae23742cf41e78712096430a8aa9137e05e40c6819714a6280406b803708ce06f40f3461580a6141c284861494e709645564a5d84b2030c556459f9c0e2a821adc26506b6030405d8a731c8227421adc35b0b3e0dec36a8259154a2ab40ce8f9c8dab0dec36b8b0b07121b522cfc35b0a0e1424132859f155a2c2c720825300b21bac1ae459f86b60084284859f14ba2adc54289e30bba05e40c0860d14212ade12986eb155f141c2848a6f80b20d7252ec50914e62a944ea85dd02f2060450086e980ae040a2cfc35b0a0e142412c8aa500a6167c30ac33306b9167e1ad8259154a014c53980210a122aa430a8073000600dc5008103032205e452981b10bd6167c2e7c46702a90d6e132803b06b6173c12c8aad072a01cc37485708dfb0f1c55446e984b217ac55645cf84ca0d6c01d85cf13da0e5403986158ae217ae2bd85e88b9f00842e7839507062c4c76783cd1639173e2e783d31559173e28485dd02f2060430683d314310d6e5398a8d1c820f4c4e8411193f223e44e440458a0e151c13388bb156e021458140218a0e1414133826500321bf4022811101b6037401082bf025e03d4144835b1456294c53985390182369c2b780131e2a38644ea435b8a0e14242f580450042044407a812f0032099c2e7835b047e2c3a2e7c0c1017638644e8435b84ca141401082bf0512044406e80db008a0d6c2e74603847e292a1adc23f06b5173e132850500420afc1448111026e037406d804514d6004c52386031e990d6e1cc8f4d0ad238840fcca4b0a7229ba010c111008a00641338021018202ec53e861513b5008608880db008a099413385070dfa2a7401c81f90042009c45d85cf07b201bc01780190a0a14240a48aed15720d6c5718aaf072a2baa2e7c3d901ea04c40fa8af1091e206c57641f9816e044406d8a3501ba297428386fd153a01140108027005a151427585cf158a11bc53e80c115f62b8c55786e90ad207e47108abb0a720a241184afb8a0e14242f546e9808a0084013802d0222036c28386fd153a037452e85cf158a29f40608a3500fe00e402f80d3155e15a4710854f03fa0ca45728db315d1173e27284ed055e08c455a4111808a01bc28386fd01a613b428284eb04ca173c0d7811101da07140a082bf05121ba45008a2b14e600dc08380c115ab369c2b78a3f802601ca374c04500721ba24bdc23f15251ba62e784ed09d6044407682650a0a011403781c50282))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4a36bc0c1085e0f940b98bce8dab3b3c5e6432986522cca362c1cf022d18565dc8365177a06d40678289046612f430a807906f61b140a28d9b075a2f245e78bcb064e0f741b585f11b4e10bc08646c5851204fc5e88365177a2f3c35b899117951ade06283250c6706a42bd85968c2b0d945de8bd30096013477b8bc9178a2f3c1c9813f00ea2f4424b84a31221039e03582a50a060cdc07383ff080d0a9e195836a801b06fc030828b054e38dc7258e51001a08b2153c007001237fa0dac1b3036a2ee41538bc68c0708fc5e945ef87be36622ebc067019e02e22ddc08104c238da2d6cbc10b0b08f45e945798bf617a2103c20703fe2f3c1ee806506ca2ef42bc82e104b915e610381ff019e2f3c00d807906f62f0c040825d05ba0c142f48bc70af609842c24551875617121b2c13917890d6e5e88329827e2f1212fc01f17a5090e56d8bc283f7049c5e241f98bae36520f3cbe7163d06160ab883105e621f20abc2ef05da207a0a9c87f05de0bb4410411182220bb433482ef102d04464148445008b20bc179887a80830b743624021957e31ca009c01318fa0f345e7401387a60f1c5e64001802600040108997008204f409189bd103a263a020c013134e00860008021027204fc0938a91103a289a010c00114fa008409d8af08043000453e895f024210ac51a400180260084282850904ce09940008289057e1bfc0208049023601e40818135146a0dec0bc89af03662bb406284970c7216bc2bd81a907e62b941ed8ecf15d10106132850500020a2415f8a0b0082276c00986ff03a615145768045146a04a42d689ae808b23e42bc8555030200f428282bf0a1206cc2d48639091e26bc23183af02a5010613280010512004c37f81d30a8a099c59e804704861c344d7812903f100060e9801304ca00040c280410dfe26e44c780c5036601140a0898d052a26c406a89ab131209544d183df0651011627284ed030a099400980410dfe044409b82af131e26e400080210a8e055c36d822f008a01544d440458002099400980410dfe151c36d822f00d601120abc1b3018a142430a819102f2264c29c8e290b5612540ec4041822204d400081e7022204fc0c2854703f63bb41188a35153a282c12e8acd03ee018406a815700822cf4040858f075a0ebc2a88ae5064e2b8a0fdc00103ce044409f818500d61394276854704ce0abc0fc801b008e08cc022c25d09ae0944180804483f304fc0e9854500f2090c1d681f9092a2bb20fcc507146a2b94217895283cf012c0a141858222004c09481fa8223074c2a284a50222074c00985450a0e06144de84a513721c2438141858266079c50e81d30309079e099850504ca000415f829b03a6061452381f902ae2cf42cb837b0af617a459441438a0e166a000c0130002267c0a18ac71576049c40e8a2e828704fc55d4001802600040a181e703f704ac4d341e78026074c4de81858c661c320a1c1d3000204a4319812702231c345784001828607ec0008111027e28d44d88135027e282a088c13f13b500060fd818502860084132825f0002079c08889e5147a26c45094111818a06a42ff85fd1c5215d40888325836610b408640018a1204cc024810302f2276c51a8ae515da06cc24b80010b51097e27284ed135e07e409982b083f706140a1801309ca13b413286ff131e26cc4c482b1036602f44d8898d026e26f4216810d0b2e15ec4dc81a987ba125c1c283f2830b050c0e980130a8a06140fd898f131226c44c68137137a12944dc8497035226f20fdc143030a04cc09f81f903a615142a381ad0a0a142425281e7092e07ec4e489f90302257c3a8843b0edd07ee24b81d30a8a12940d441f993e2291c4d88a1c83cf27b450c89b1148506a621589ba830b004c27284ed04ce099415886ff13b628d44d88a0b009201e41d58aed02a70f4c571414383a61394276826504b206140a984ed09ca141413282bf056a004c12c81a900da0fac02281cd028604cc69c82c08353266c5158b3d075a2074558418584b209540e980130a8a09940c281a90476266c5538b3d027e090c5448ab08353270456e8a4b16562c64099808104be06cc06283dd023a287a0c2c4e509da054e15886ed04762a720a1c23b1381047606a855a8027050c06081a904ca141415f811d052e0a54144818502a600840098f4d0ad2388411c8509145e055c29c8a0514ae064430a41438352099428282bf023a0a540f38153047229da08ec1e702a625ec0d4811d0256050c30181528287054c0d4811d026e050c11f8a1e828703040a982650a0a06a415f828900722b540ab411d830a09540a9811d047e2b7208ec18500de141413281a903ce054c15f8365023a050c28480210c2a064414481fb064a03040fc43259502289c1928a4e83f3141413281a902a60afc1b2811d03f208fc58041f982a607ec0c2806f0a0a09940d481e702861424010861503220afc14481f9148e29ac192c3250a7107e60a981fb030a01bc0f381430a12008430a8191007207e451185ef0b7615b451f41f9836a0614037850504ca06a40f381430a12008430a819102f20afc144815306b62d9c2d5823f1c5207e21adc1b502a6099428281a9057e0a2401c848f0e122b54086411d823a0a6c1ad436583ce099428281a9057e054c037854501de050c14d83650b5b) (q (ReplayFast.packedGroup 6 0x1bca005c0c5001506a606281a88ccb0e1c3324543805a150a05ac53f016910c622b84308b7713a42dd464587ba19123edc0bb1e291f562148e248d1b00ac34647a388f227fa2e4c18b0b911dbe03e8be48397072c6fe475185be220238fc2791ef1150e00c8ed4816b150c05a470d88fe1e8a346c0170d191c264808489121515f62be896c819303244df470381923aca37ec0551bb10dbe05e836e8deb06e47a346899cca35322ddc4f109fe13dc2dd40d181a236da33dc3f509fa3a2c20743ed83aa0fb2312c47b1b8116ce22c8dce851b16cc14645f78a3a364224fc23315a6234a234c5211c5a170c73d445b876e18941da443181fe0d3c211422b81de3cba0f7c47f03dd079622385f681a3034411588130dea10d40f28023101908ae11587fb08be139c40888d10faa03443fb8803087208a426982371a6508ae22f847d093e19ec5fe812f086107963c181e508d2116c3fd8e7f045629e46d0445b88b603443fb8dbf1005116e22d87e908d21f6c1768e791e85116e132878281a3117422d849d08fa1fec25180d110261a2434586a701720fac1d883430df9116e22d86f59006127423b848b100911a629f82dd08d21fec30cc50914f511a616e853f0a1a00042a58f4f0a5e11dc38f8643100a1bd473c8619002a310c0bd83cb08d11bd613286f48dff3a247c341e58dfe1fec23e85091eea14340e981e50fd214bc3c1864d13fa16947c387da8dff02dc37e8343101a36b426c46fd9756200a37acead0fd11bae26982291a5d1b5607884148da30b7c742433d9386183213fc27f06791a1e0da82b08cf711446cf427384e63aba319cbf7142d0a7e21f8e6c835b12040d681a305be0a7a2b1c3f70a22158a0b9c3dd02e518560d981d88c0713fc13c82771e3517be236817485670adc16d82fb05660c8a0e3c253038d17ae1cc856597ae393c0e744c39b22159426145e785c23d522ebc0dd02e1172606e81c502e116ee19e83748b5b23b4415434186820f0a11fc5ad047e1a1c24a8b7c847f19ec11f823b092a2e0a2d6c5ad19ca125468945ad8b5a16ec11c849519d516ee24a8b768b5b38c469841a785ca069a2c2cd411a6a0b0c66c436b83e226721b2ce9905a10d6e045806b1ba50ca64a6848912d10a6e16d8322852b0d3453a842284c30b7c29f85091315097e27f84f10559090e0e68b90841307fc569821b1e4a36b2103c0531c0100360608c38800b003459985ad000a003459985c30c062efa002c20717822f3c00680051665081e006824283f70dec25a41b5841208ca006c00d00ce2f4c00f81b5019e135c05c41b583f62f2c5e981b5178212fc00f8365177a003414a8bcf179a0f741c3832b04bd06d60fd8bcb17a6007c1b28bbd00ce003411b8233036a006c06780b900f20dec1038365177a2f3c24a826107b20fcc300855503b60c2c12741c7809639ca005c3dd03660e1421681c700161b420e3c385038d0a561f485d6838f06cc21681c6800b2f14144829b052a2ee40028bc684871614599415982b206ae23283c4821f043c6d48e2e80c3131c0d540399c4e024c16c4005837e01841308005007215a42b68e0f1c42041c007837317960f742e485bb097a090a01cc26100e60e845e94005837e00140018039020e2efc2cb8ad30be612f42e484cd1795097e1b58e330bfe17a20fdc3eb001a097c2eb41cf818201ca0e3c88706d1003630a8b33001a0dec5e780ab178a04fc5e885c507222f22054c3ad096900365e7800d01522f2c1ed86d4801b2f3c0d781c7177a00345e381cf039a2ee455981fb17a210ac08485eb0b2d07ee30a8328801b2f3c13085e70c2a2ccc00681c7177a07ec5e08063035e098c2f7400d979e09840548bcb03f62f0405b808300fe02845e68bbb0672072c0e68bb9178e00342158dab075a2f420e3cbcf04c207ec5e081af038e07140e4835b1771098606180c504c1179e25e80a91796185459985e707562f240548bcb1d8a004a2f3c0a9179602dc1bb40a9979e07ec5e08063035e02a45dc81cf0396071c5e38bbb177a098c03f80c50bce2ccc1c485ee8bcf02a45dc85e7025218ca322c37d0c8918ce5e780a91772071c5de849517a2128c1c284291205179e5e780a91772072c5dd807f035e07ec5e08063038e2ef406281cf178e098c1bd85ee815310bc054435b978e2eec559826305161baa19fc5ff07e502a65e7833f177a0f740628173166602a41ad433f979e0f740fd8bc106ca07140e48b3317762f1c061842f0bcd02a65e783dd03f62f0421680a9177a0d940e281c916662eec5e380c30bcd02a65e780c50c6607ec5e0832501520cfa30acbd303f608f45e0433f85162f1a130cbbd06ca2cca054c1af039e07345dc8ab3015107ee1308bb903f60cfa130c2610c2a0cfa36bc5970be60db2130c237099a08c400d80ab067e01e41bd8365177a3bb45e18081046e12f40d78bcb178a04fc5e8842d179e03141ee836d0da217c41308da7178e04240e68ab28c2b1b5c11781050c291b5e1b28bbd046e0a245e2813f17a20dcc5e586b7179d0cfe5e98b33035e271c4e2823f177e2f142e1829b052a0a4c144829d17722f1c36b8bbd038a2b3c5dd8ab304a614e45e1858f0586384c5a68159179a119419f410d9b520432379c42f06d91bae03f855a8daf2ccc11f8bbf0dd61b5c5e546eb899a) (ReplayFast.packedGroup 6 0x378c7378eaf0422129c25b41c59aa20f940e2400d927a2ec46bf8d7719fa003465941c59aa233bc6ad8ca5001a2e4a024c04900f105460a8855c82f705ec0bf817d18bd05ee002817b180506fe0438dfa82a305440c0817b17c1069e6808c35136232120d1c47708fa101a0a1c1a3041a3752087c381048104366b98d7d06fa360a085c6d501e20a12005c00b07e1039e152806b01cd041e0e0842f021a1bca074c07d01062fba070c2dd05a1002e0ff800b0465031e040807d0106304a05ac3ff0849028e217842b1ac1023e07b842280d714f42818061880a0182032c1eb08fe069a030c4030065002e00581ff009608742548652801707fc11981ff0096086412c81ff00ce002c00f81bf1b46034c02585c307560d2403584c70a4a0a2425e808f075e0dec0a180e1014604e40998a03016a01840d88065018e320a051c0e1014607fc033800b003e06fc02585c3069239342638525011e0ebc0a182af15de0dbc41080e90289031e63b8c7d07c2031a070c5c3037e019c005801f00ee023c292804b069239340708139055e135c56140e98b22381a070c04b03fe019c2e181bf098e050c07080b586de150405a8b4a81c3019c02581ff0b860eac005801f037e0d240358e4d1b460a2404783af01d20514070810707922a2c5208b230d6e2c42083c9cb13a627cc35b89e681d3002c00f8077011e280c26b81d11d81031e1928106814707fc02582570431018604780611875023e005801f03fe012c03385c3043a044c6d1406181de0184005801f07560dec0ff804b00ce2b4c2e181c704122a5c25e821d0e660d246d1806b05ae034c0898cb1191a32b464e8bdd07c205fc15385ed1c2615d434d88f91952381c648406580ca019c02581ff0756002c00f8061075e0dec06a85c305120874399834900d60abc09c81b119fe33dc0878cfa80cb019c02583ab00c20ebc0e981b1011e2a5c03280d506f607fc2e18289043a0d244d8806b1852043c616406580c22bd40e983af0756012c0338c8d148a32b45ee8ca90b86071c06b8065017a028c64e88dd07c232c2047c1d30362359465a8cdd011e2a5c619408f82f602f401e81d7011d01860308ad31436012c0a181ff00ce170c10e84b306dd01860ff80670016007c025821d1b4603a407584b3018e01841d7814300ee042c2e18233038a0dbc1ad84ca82172a3c0a28503053a170a063c6ab03a60184005801f075e012c03385c3018e0ba40a181ff043a051425987331b460a7407585030a7a3bd405240c78b860a240e98061018e32a44d882591845031e5018d9a80c3002c00f81ff0096019c085400b80c2002c0638cb68217038c1b240c7824e356a005c1ff0096019c2e1821d0692002c035c0c700d5002e030800b04120964085812117be0f24659410b980a0f2467e400b8016012c0ff821d0692082456984bd04b20dec1d5806102160f7426b83bf0bd20dec2ff85fd1c6615d41538c8111f230c2085ccaf024e3542030c5c300160ebc1d5837b0096050c0ff806705120db46428d831af62cb4216810b043a165c2f98e2f1afe022c700873300c10db60ff823306f612f41b683c50b2e17cc37943c5898e0a2400583af0096050c0ff80670a7208741e2810b085a2cc41b78ce0878b28841b78c4e86db131c00583af0756012c0a181ff00ce2c6c63d821d06920dbc66d806b037235dc1ed8d7d08560db2035c08b07d20f14399806a86db35f41b68d768ab70f24615436f8692021c6d180eb1f050db623384910af90c9621686d6818f0fa476140a383fe380413c8143043a0514259829d0a06101477a400b801604cc6ad400b80160374069859b110e06cc2e18289075e0eac1bd81071c5216ac0518d7d19b6125c31c836f02f230ac06386a88147034c0d98289020e165c2f98279009607fc1ee8233097a0db42168b3101c1002e03381ff1cce221c2e182890b360ebc1d5837b00960d940438ad3097a002c6bd8d7f07c20c92005c0a300f6021c09988870b860a242cd83af075603140058d5081472b4c25e8085010e221c2e182890b360ebc1d5837b01460c942ad8d7a864b224c2f88da7064a14e4670489386da0a9c2168d808ab730ac1e48d76801706cc1ee800b0ab6036467040e181c22a8c10e4887823604cc652459b825a04cc67743659b460872087c42d021d06fe025859a83770aec2918d84836306c40dc81b3037e33020d8c365036206ec64743659916321a16cc36505b101ae0358033046608c42028aa280c30fa41198e1b080a0182440c16d080a03b2303c07f0c0d21fe21586f490fb2fdc295487b85b60b42418cd871b1e3aa2415c9f70f4520a60db81c11925208603380491ec11ace72686b2903f020403e8c108ff71fec18e8da2903b10a42158ca6878315241e04817842239ba409c2e50ef120463b3848b0ebd203613c857e900b053c1634803888a310a2c5c0cd04990c3e176858b061d1fee3fd8dc2820700bc00e81028ff7282410b84ba8fef0c7478d47e99b761ba2163c2eb058d1f660ea8f868d0f13fc343473389fe09e478d46ff8dfe285a362c0d10e6a03c444a43d782f63e1a142cbf105090f461e583d107ae30b22f7c7d91126229439986291161039607286c48bd717bc23940ff81d205d207bc0f701fe00ca111c11304450dbe0d8836e807700ec2f546f387ca))) (q (ReplayFast.packedGroup 6 0x36b41a8831d00d626b443a4297807200446d6801f0bfa149428384a906a208bc18e806b135a180c08981071cf60d2414b82c50b6e2d2c38383ba852f044c158800b07763d8c0a3422f8072004408389ad1cf636b41a483510686135c292801f0bfa086419e81d71c5a0eac11786f3052e3e2455183f50f6218be50b86430c5e1ed2379c525055a213c0a5422f9eda0ba43d8888280ef36b41a884d71cf6007c2fe826500ee086417f811503ae3db2083c011007226b46d683510952149425e801f0bfa0dec2838289086a0ebc1d48e2d045e132c0358113020e2a8c162c3f50686285c321862f10e9041e162810706591a6e0ea84988d270a043c1463d9b8618f425b401180221354349408f8d0a007c6e184fd095a023a2dcc4ff0b711a4e268891309122412347c01f097612dc332c3530b3517d611982ac8b7313c42bf4145828e162c0a2457f893e0ac2262c4ad01ed00462948039004636b473d80590952149400f80110d0a3bfc29c822f02be00cc1ff80f7169615fa008c05909521494283801f1e1e0d5c51c846311ea0cc4716800b07762a8c2fa80110526051a1eac0ad016e07d216cc061077100e601c83d5098e13142dc853f05b20f044ce81d309a2387c4ad843b0c3224fa2f7c4770a9516e601c83d50a1a134447788ad05da394a264c4d11305131e26888ee898b00e4239c2e70912100a159c2fb05b6007c15b82b306460aac13481251ef616e2218c1f31339105e05b84d8880713444ad43d58072099426887c686e73bc475a42e789a225da16cc4d50d3500e601c82650f9109de779891484470ff423c85eb01ba11ca03bc01f080500e6219803909ae0dac28682e90a9a19742d2830d11ae019e24488ea807310cc01c8457003e135c033811504ee3b241d88a71068e330c11784c702bd019e219803909ae0dac22b8509003e02e403b83b5076e0dc41b984c504ee0d3c66183bf0226088c0af85390f46222420b82d900ce152c20282e680cf048c065806685b30b641248ef10f8509de1b883731eda1404218853883bb007c202415f8a120ffc2db4039886609dc01c80ff85d2220a01cc039086609dc0ef80ff0a1a0f5437940ff89ae03fc0af801f080a1f220afc11502bd03fe01c843303be09dc286852f0c9a169426486f2807303fc219852504ea077429f850d04ee14bc3218e79003e27dc01c84d702d602e403b84c706e60ecc1a185ef07ea103c4a045ef88da151428143138eb2249423587fe83bb10cc13b81df0bde077418945ef89ae077c13b801f06261014106415f82be2422264c48b0912227c74e88de862721d4332880884ef1bf40efc4d706d503fe21984d706d61d442198525003e03fc03a827703be0ab207fc4330a4a03fc3478f8b076903fe07f843309ae0dac39986fd06261404379843309ae0dac399850d1d9e3d5c37e83d58a5e19342d284890bde3a74475431381fe14f4219850d09ae0dac37e852f0c8218443998525003e0ad47c58115080a086c26286f3004a140c563823b156103fe21984d7003e03fc03b8075017204547b682778d1e0dc429c40ff8866135c1b586fd04ee1a3c07f82670f9109de2928f8b0e1214947c583b507760dc429282b50992044c20340ff88660dc426b836b0e66007c05c81151eda09dc29c826b0a1a1bf4297864d0b4a190c6f1826d10120c4c0e880ff05ca02441ea87ac8627074c18986928e6710cc26b836b0e661d4617487458dfa220a399c52504ea14fc21984d706d61bf42868745056a3e2c09381230a5e0ed41db86430c820dc473c86110e1213241fa802506860d7402c840f047e2492384cac7047a26f237ec8711c550dae00f845d06d61a9c05c46f391ae220c176889a8dbf0c0405c469391ce121c47046659cfa03c43b684870ec917be29485ee8867135448d429b8cca10920f0c47f03c21292033c0fd00cd041617d829a804b14941fa84fd0a02009415a8361020a10ca208c2790d2507be22e81ee816b03e405a428587ee03c414284108daf03bc62c80d08d8729547c346b78e12121c24589028d6720f4244883a8aef15dc413857705e621ca355ce8305691a6e26889188bbb307c6ad83d31a9505fe0bf85dc81cf039c1e6c3cd07920f1c60b43cd9a8a0f4c60c40e79836354c1e68d468133032c04c40118022039a05ac011016906fe00881be80d70044035406180220182047c011011d199600886fc81ef004407b465380221fea327c0110d65088e00882228c0700443fb45fd8022180a103c011040d17b60088fa28b6f00447c1459b802228222cbc0111c0915f600887508aeb0044753455d8022193a29cc0111c9909f6008827c89f7004478544cb8022368a213c0111589101600888ba83c300440f044038022371a05cc011017100ce008803287ff00441ff43e19e4e30f21e2c0d10e9211ac49043bd8022380c7d1438185be29221b7c011077a28c4124806086db07cc191436581e238521adcb71092a2e3a192c05d1c850abe23c8a4c854f0b7c74d41ad87ba0da2033c457035a2782008c6df00221174033406d836e0762033c01100da019c1da401180221b0a14ec0a31955096612c8bb51a9235ea138c4ff09ea13ec2808e17099d09662db866517590336066813b0b8a109a120c4f11451082622c8a6083ff115c14a41d7895a07fc25b41c784e2) (q (ReplayFast.packedGroup 6 0x56c28686fd0a5e19046c682b112a6153424582e912ce27dc0b58ecd07710ac628686fd0a5e19046c6848911ae3aa4156c2ad05620b12203c31311050f46132815a878b0c4c3a243bd89da09c21ddc6a118a6198c65d43298652121c730415b82b613443e643638a5213220adc10702b626b43e443518a0e3712159c3710761056e159810701621ec43e48e7b1b5a08441a1815a862700440c242c580221ca2159c1070f9226b46d68e7b0686084400882b3058a1dec5d5877c858b1ed41628bab0e250b1613782a108761ef2159c7870f1210ec0ad42b1802211ac3e942ad8022212a152c01110d9041e26884d5020e247a150c0f117f5041e15084330952041c18e801f1c060ffc342810b054210cc00882a509aa041c254831d003e1a1425b82b10a520afc2548e030066084416e8841055a0ba41de84fb00d203743f98dcd086a0512158c4d5054a004421984a9096e08444208577055b03442948b3f1b9a378c2f085d2854b041c26a82a10866007c18e84a90d0a380c1ff810b0bce1ada150c4d50f5d0a6e1118a50813b02745a48b9f07262ea2127cb8d171e0e3c6a641df82ce1bea083c433002239ec108810703be135445b88390c761faa0efc433020e39ec108801103be111c21d8781107618ec3f641df886614a401184d50789057e42484891089056e0ad84e10c5d056e50b8b430f05041e1328de90865034e1728b6080ef12a471683311dfd00961a580248073129c745402589520d4c0af4011820e00e40088025003e01dc329850d005e05dc24f80d304ca19f4144845d02260ed426c815b133a12740e9813908ee0aac17481d18a9a19742d283110346045424588c6834710ec46d415b88ba0ed41f4899d027234946a78ca3136a3552083c01103be009203bc0390022009400f85fd00ee09ac6e8824f019e38746d685251cf60d441a489c304320d8c0eb80971c5a2a8c1d481a3094901de0088431004b004401c801f004a11f43428077020e0c741ff810b81ee1b1a083c011004a11f476f8dd1094103d644c84a080ef00641a9868f0d0a141c00f8dc309fa13dc278829a804b14a401c80230022009418e8077125a1434132810b0422085c12b80f5068636ec77085d116c211dc08340f5804a00e4008810b042e14a40118077063a08cc00f8dc309fe13c42cd80f51106044c72a410b802200e40128529004601dc18e8233096e13fc27880f511060ba412f82b5024604ac2514107821603d649684d508761e4a03bc039147236b42548dbb0fd218f453180391b5a0cc426b8e7b0a4a38b400585071da2007c12b840500ee0a8421384af0a82128203bc5251c5a02945518b6105260a9423b8175028e126c0e84025807201dc01c8529004603d41a18e8f0c5e00943c187b507ee03c438940f5807214a40118de90c7a03d41ba84bb04220fc4747815b0256041a0adc0391bd218f474784ad046603fc12f41078d82056c3c187b501e21c4207ac4ad046613c427f857f056a0c5c4ca40778062007410c85bc804b041c3218a16802301dc0088039004a0d34781402581ea084403b80250072004400f85fd055a194c172802f0a8622e414b88090c660ac426888a68563121c40484890c66225a156c297041a1e0c31984d10f31056e2868e5f0f05041e73c84150f6903d601c8011004a01dc08382ad096e12b427884fd003e17f408980f501da056c0b08233060a0ad2083c4bb096e0d4415b8106855b007c25d88d3099501de008803900ee023e1a68457011d01de0128077052f0ab408a843f052d0ab6222843b09a2255203bc039002201dc012801f0bfa0c4c108850d0a5e190c73c82ad06860acc3298113058a0ac420380ef110221d2162c50d042208bc23842ad80ee009401c8011055a0c4c28682c50a5e190c73c8ad3015a188c05b801f0bfa370c27883bb049e194c08982b5060a27dc44083d1056221d2162c0250072004403b82ad0626143410880b7015a07d400f85b7058a194c0898d9b01de101a162c343058916de6e18107042e093a189c2ad016e00e40088077004a007c2fe84bb096e234c1a1835109e2166c1198113056a0c14286852f0c8639e41588470845f14bc32685a50c8639e46f1822f1b7a138418982810e361f843ec87d68aeb12144994471822a122414b44079cbe03421ddc137067b04cc1db42c584220ace29786431bc618bc27086928563005420a8dbd01de22043fe846b0ead0a5e2688938822b13444944077804a004401c82b700ee0d3413287b10072004401282b700ee0d4408384b7093e0acc13289c3022a05bc10883430a1a0a5c27982ad07d20ee43da810b845e0fe41fb810b0ff9045615b82ff022a0aaa156c02509b1042e27083f907ee042c3ab4297804a004401c82b7093e007c2fe80ff055908be512840e820f007c2dc81130b3501de1328269003e17f42838dc3097613f427b84f1095a16e477c85f5105a0fac1d94025802200e44d684a91b5a149473d82c509ae007c0838077045e15d414b86030f6200e40088dad0a4a39ec162801f0bfa0eec0128aa2852f03d47b84025802200e46d6834906a2135c73d89ad0432270c0eb840708f60efc10682970a1a285c44186410c22009446d82ed0f210a5e2da8470845f004411782971d960ac2162c3ab001638b2158c5250072007c2fe85070952) (ReplayFast.packedGroup 6 0x186415f884d01e20a0c1e581a2819b1e7c1eb8e768163112424c862b1b11024601c806700b6215c386884d087614c43218e791b7e02c442040678abe00e6068826f00b6144c01c8c7901de040404880670a521c5c07880cd0f69040601c81730202019c04885070f3905ce01c87a8816b07441394091812200e408087a8812300e403380d10a26016c296826f18f203bc3218de3167e084410687a90c9616543e287170c5207543da81e10f5e11240b940678f9200e6289805b0a5a190c6f180390a5203447cb821100ce024405a8da511a639ec15f8235170e251205ac03900ce024402d80d11f2e084429488d31cf60afc11a8b870eed0246289805b0a5a190c6f180b501a1019e048851300ce016c29686431bc6034462c80ef007214a4284847d1b420334289805b0a5a190c2ea877313fa22bc402896e8123019c02d80d10a2614b43218de303ca02446d28d691275024601c851300b614b432180d103ca02447cb82111cf21db43a9844503be1d720f2c0910a26019c02d852d0c86378c0688c5901de3e5c108803903c2016c0688f97042209bc289852d0c82172c0f281ed1cf61f944be41ed8a26016c296864b0b2a075477981ed0932241c4468485105624320f2c05b01a23e5c10885130a5a19042e5875d0eda39ec24287770eca2ebc415873483c3115c1a684b909fa108a048c03901a2144c02d852d0c86378c04880b58ee636944a040918072019c3b9897912ba075421f81ed090a22bc75e896e80cf019447880390e7e144c02d852901a209bc63c80ef01e2033446740659e5623aa01cc0670a26016c29686430baa00e46f186d700ca0534163820b1cf20b94294814b115e186405881651282246c0f2896e80733b6405a851300ce016c29686430122255c21d803901a10246289805b0a5a190c6f186d70c9a169473c844501a23e5c1088f6903c2077c44e894f0dc602420efc3f703be36f205aced9016a088e49d8489125502d6172852918aa02d2033c52911b6019c0a588f083c311141fc8cbf03bf283c1a181d1894e12e20a5c0b10045051e3298022820f22142208890819b113c15f80cc807309bc01c40cd88fa114c08380cd0949041e22985e50296051c20081e3022d00e673c83f71b7a00e4757410180b6041c289856081f3040407c859a816b120401180ff0ca60d3418e82170169068e4fb8d5682e712643e2416b86ea0cec20f415f818205ca074c07f01d1039615180e482bb1474261415b837a187a034cf0900d104567d285ec82233c242cb410785d61e6a06dc223077e02dc53c822480eb00cc05c81e300e9024623d838101220dba047c08f022a2122047c445087e211203ac14b01b6052202dc05b020e023c03a805b1cba11ca07fc34d097501d60ad826500b6041c4d68509002214a415f807505ca120407f831306062b842a540ff80b6098403ac15b04ca14a400882bf00b6041c4d6811106260c0c69e807509ae095c7208f55182a391c0ae40758022056c13281110606016c08389ad062614a415f8d0701fe00440ad826502220c0c02d8107135a0c4c29482bf00ea096c60a8d3d09ae08c401883bf02bb0f2469d407589ae00440ad826502220c0c02d8107135a0c4c29482bf1a7a099c7aa8e471a7601d470c816a8223016c0ad8107135a007c08884d7008209ec03a821c8223056c13382dd0a7e016c2848107003e135c2a584050222386412e8249003e115c0ae841d056603da0aec45707fe108c1a3827d03be00ca088c10700b601d61a7845700ea0eda07fc23b1a35016e088815b020e0044294801f04ca0afc02d80ff0a0e194c18e8019005e08d42a183c302ba02dc183857d014a01740d18e4102be08ba0d1c011016e0c1c25d829702be34fc68d8d07075e08e45c4416b8792305207fc05b0a5200440ad8265057e044408384c702ba02dc183850d01620d8c173852f0c9a169407f82ef054903fe07f8d3c82bb016c26c40ff892a0c4202dc15b04ca0444083801f00b6194c26b8e7b02d6101202dc111003e135c02d843503c21bf202dc15b04ca101c26b801f02b61014132811105ca057402d8e4104a636e476386ac80b7056c1328529022200043ce8011020e135c00f84050c4a391c0ae82bf01fe0b94008801f05a60b54138825506e209f449783a9075a016a0b5ce411c21045621d88508223056c08880ab015a0772088c11102b6099426b816b052e10d425181d3093a11dc28681a303a20bbc08a41a38346233a08ac011022a10ec2688854822b004408a848b108d05ae083815b003e05ac32980191c32004408882650a520afc15683e908ba24ba156c15b020e044400f816b0ca6006470c84d7055a056c13282dd05610ab6008815b020e099429483d5057e007c329802f003202dc18382ad04a6165c158c15f11050ab600f8653005e006418e84bb0f5a17b427d80690bae366a0b5c1070222135c0b5843507d60ec41a18403175625020b5c15b0222135c13284c710620ab20b3c16b05b1010620282530081044608884d882bf004426881528223041c1b582b11cf6041c0ad801f0ca600bc1df80191c32004413281111efe0b7420281670b21044673d82111b5a0d0c1818529057e057c088822f982a0f3c69d415f8a1a285c117864d0b4a057c6e68f410fbd0ac6083836b02b6007c20283d1078a)))) (q (q (ReplayFast.packedGroup 6 0x232432940938126019204cc5110a1e1b72032c09900ca03e407f80db9d6e09da04cc09100b6155c321864d0b4a17546f180f901fe0194283847d086a034406d89fd0132041c220848b1219041e18988da81b73d243d7406580b61434295864d0b4a190c2ea8de301f203fc04882490956042c08382ff0686034403283130916277406d82ae820f042c12484ab095a041c047809100b6143429580f901fe1a740f3825f04d1079e083808f0d3a042c12484ab095a024402d850d0a5603e407f835303cd092625c810b0686024402d850d0a5603e407f824905ff19342d286490b02190c2ea8de301a20d8c0328313062a0e9445480cd0ed9092625c810b01f20d2c0838e03011e024402d850d0a5603fc34e82dd1f4209240f3c03303ce09a6325859504d22774245875d120e1a6c4ab410b81f2041c286850708fa27f407c847d00b60244085845305fd0c5632685a50c8617546f18777019a22ca189c75d019a227217fc52b0c9a169413486c310bd09a646d848b11c5042e2298098820f024402d850d0a56192c2ca80f901fe1ea425b810b020d097e07b82ae821712ac25684fd0cfe042a083c7c50912041a0f3c16d0449041e3d587130d361ee207cc0f9020e050e765892b087e24ea083c0f90446143402d852d0c8639e40838f131b79041e06883830eb903e628680b50122016c28380f90a5a19342d2814303ce097c21a850704c211dc13486c30782041a134c3c10f01079e16e826104bd050e07c843b0a1a016c048852d0c9a16940a188db1d3a22720a1c0f9087602d416e88d30466141c130808f04ea1434048805b0a5a19342d288db061a0ba452f836a81f302d4286809100b609a416e82ff01f2016c29586431cf2079c0a183430972129c068852b0c820e0c175855285ff0bfc25d40f981f222541768dee8287050c362856285ff02d413482dd0a92016c04882ff016a09a416e854900b6024407c889513de1bfa17fc50d068614ac3218e790baa103c6de80f907ea13840a1846f029a1e52134c4bb00b6143429586430a0e098473c834303ce097e49981ef891624aa0f3c0151b7a1ff41c1875682871cc41c187d681f3034439f8383119d02d64ca80919cf60242058c4fd01f23d4a048c0b103d2023c15b809103de0b8c28384b704ca09a425d88d303ce0a3411980b509e2266417f84110286046c36640b19cf6024407f808f04be0c5c18a80b105f612dc05a834f09fa12ac4d0827109050a6e27e84f70d0d097e73d808f056e079e25b88d30466097a058c4310123099404840998536294447b833301b5024604880991dbe0c4c048409986e21f12048c091012714a401140919cf6099404780911dbe016c25d82b7012609a404c80b1063e3d5478640b18b8a357420d81e70e2d024e16d82fb152a2a6c7aa80931d060aaa048c265097602440588f0f0fd2023c29482690b8a08cc7bb831b055604947b740b181223c3c047823301620c5412f84b681630d0c02d850704c202c21a7c50714d212da05ac5b9096d02c629886431cf20d3a048c2b7011f023c04882650f1e023c0588265012102c604780b10a520e02058c78306a202c4047820d0a26016c2968e9f0c861ed43cd87b11cf20d3c1a1840b01690d46047847b012214f41a840b1811e02c41718090870303fc01140b18a0e3a5c7a7408f80720994058808f0f690de64df84ba811f0e0421d844701620de401c883b0862023a1c0c03904ca0e021c1c0f107050e0606883791cf6016c78983808707136c637852a87030e04321852b09ba143c150872a870339e436a870e86f3034401c805b0a2609bc63c80f104ca1c5a1b7c0f11e0a3692058c0ff0162099401c40b181620dbc1b8c4490f5d0dbe1b787c481631e3c3c1836f0f8a1ebc73d823700b6144c29586431bc6316404c80b10f9a1c5c114818118190dbe76f803883cf079c4d0814086d71aac7134363911a1d2446087d912290d3e3da80150f7d0c6620787b486271ebc22387b48623166c03542f385820272175c2eb0e9a0fec3a742eb87f20fdc3ab42e785ce216428d886e85cf147428f896285a725944c08437128d0b1e1b386ea858b02dc0b742b39da6104a139c27312390ac65f58c4b000901163348044855b3cc446f42a59e7a2d4214bc24b052d0a8e1688307052f0b440e68dae851b14f468242838a321534146865a821f16b417988ed10ed0436086838b050635c41c28d6c821b04340878d6f070e35aa141c39106fe35ea13dcb9d1ace0e246b14273868a250a138cee90771098629e85ee84b337b4197424f8a7a34520a8c151167108be680838919f107b65ce8b5f16a22d045bb81ed13610786197863702fb08bc0f083a3072e0e745d140218bbe2ce41c18beb000a093c0be8c488027004c0108c70849f316c1c18c5c845f0784117839907222ed2117cba7073e35c20f0c1e1045e0e4c1ca8bb6845f2ecc1cd8d8282a3054411c83ba83db2d7c1458b8483cb2dfc68f83891a4507866b98d6f07422e920efc4cd1581076e25a809683a300dc01a8004818303040ed409d813a09620d1c37906320df41964173849e05ca080c689020233145c741739726356c1c48d508203396c1be8b8a80cf14f423d8b608073019c01c883501221cb4068805b0aae190c6f185d50c9a169406688230a7e39e4294878f05ba) (q (ReplayFast.packedGroup 6 0x10a448342a388521f6c2b785590922112a01ac0fd06f60a746928d230812032c01a8d1f07620ed41ee89bf025a046c6038ce7192e02fc24b8f1d0b620cfa01ac0fd053a00d41db88f7058236cc073403581fa0a7469180cb137e0eac6038b7f006a065c692429d8836347469180cb01fa0a16354817e84e701e45bf4259825a339a102c125192d032e10280cb180d081634c8204849f0f241998d20847710b408d8c9684430f4c68e420f87a6348a102c2051a41082e1e48c06840b348c05683d31e0e34720f0c119192d075e1e48d208357060440c880a82ff0f4c6034123878e348206fc129192d02ce0eb82308163288450f854a812b085410b831080eb318c5a8823918cd00b629f8e951bcd009e1fc80f10c2d004e058802280171f7445b817f0e71001624e84770bb6128c34a849d08fe11dc00580b30216162c04a81ab024600142f1820b0a92004c306812f0232172402a81f30d4e00b401380df00ea164401c84d7060a2b4c15540058356048c251849d08fe02cc08580950016162c23b8695091e1fa402c8ef506ae001419881e100b631ec6428b51041e0f7440d41e1800a320c1e48c7e8357128c24e800b08fe02cc085858b0d2a06ac02c81e08357002c251849d08fe02cc085858b02f9048e34a849d08fe002c11040b38016128c0d580b30b160814091422181a223f407887488247128c09183211b3d081627381dd84b205f2091c4e7093a152425185e31b9e367c09184f50a462b044838e3f0d4e0a8c18381dc816706ac0058695094602cc40787f904421e12059c69503560844005849d08ee11fc10281ab00161a5425180b30475082e08180128167002c49083450356127423b847f0d2a02cc49a876701e2082c30782b281671a540d5800b093a128c059847f050902ce105860f016608ee47f87b70443085c2c581e0841708445aa420584e61dd44b8894307f203c473441ab83562614005869506aa128c6cf813902fa246a0eec57703b7207414e41ab94c2002c73d84bb0b8e37b460e400b83b6128c24e847f035603240f886a703e6002c2a481dd06c209ac1da8bd5080a04e426b86db1aba343411d8d2483bb128c0f881f303b9076e24e847703563bd4251847f03e207cc005810b03b6077613584a3093a11fc0d580c90d4e002c2a48bd5080a0fac26b83b50db604e46a88d1f047634220edc37b091e0d84214844d0c26383c1c18e2f076a04e443c41ab89461a9c24e800b0a9206ac1d841a38852068a0d5c3eb03562f5420241ab83e207cc135417f81e2004a005c49d08ee082c77a86a70416178c24e847f1c7a1a54251848f001614ec09c8acf02fe0ed2005c6a7094607cc10585e3093a11fc23b85490a821a547c7848f1c7a374471f817f076a002c09c812d02423d6c02d81dd09ae06ac155832305d20c1432b871f0a16394c47941ab80b2084418382e70a4e081410e8349022237dc41b8adf073505fe1bd83eb075606fc05c81dd004e18340bf8005186230d461b8b4107b606aa0bfc20f03b6321466f817f1769076e1e48d811762076c40d420f806a00f45a8420b893a11fc71e84a307620edc1f5813903e61a9c6e881dd0bb9076e1ef83e31afd06ae01b881a83470dfc3ea85f10ab211320aac1ab02a9025e1078097071e0e1c5ba409799ee0e845b9402f803a00c412781db0462025c29e801d005e00c46d98ee10345076e00e824f0b3a0074127853f006208c417a820b03b60f2a105c01d049e00c474084f9048e0bdc161820a83b713dc277822103b6133a1e5c8150452222a127c53f00f202b46f9824e8573084403241058a460ae40828dda878b122448343c3895214842e18efe87831494283853f004a09d445043a588b2139a1d1c2170229053e461890f0ff21d2c447814f1b950e76286852d0c86378c14087ef09161fb21cdc7210e6e19543a0422f842e085401941d183a201ca107c22f16ed02d627884ff016a083a1cbcdf507d23c1c6e1439382a21c621c5c05900a61eb2189c2dd104a0b8415f881305ca15241c584b506ee37b41898375015a02dc430801d1bee053c70c83cd19ad0e2e42c886f10860d9c26982e1057e35421c1ce211c1e10bc1f286cf03f9081678b820487030e841c38b94852f0a5c0b88ee686e32ce40bd83890bbd0d8e722828686a311ec237434f87ca347a19dc8ff00421d5218fc31f062a2d12191c4f1053502c61a680b11b8505ee0bd8cc702f62bd462641a7834e32da18fc4ad042a12e218ac4fd1c060ffa189cec506ea0cec2364309945207fc34284c485ff14946d68e7b00ee016475042fb8b7637b46e142af8cca02c2142c77901e2251a13bc43904ed041613a82fb1f32041213bc3f70a36138a134c3090645097e2778e48849300c472c422b9cee08ac6ca42418436024a0b3c26f0509042e0858065012623c43b9816712f1079e79c87c28217042c29f806501a225743e48773146e0b7430c89408217143408581e70022019429680d10ee6033606688ae83cf024c03288f0819b190c3268de30baa1694066416780b614346b4410b812600e2083c2410a6903e60578166816b3d2c15a409384ca01943e440919e6e17a2047c2e30519019e172806680cb39ec0328093016a194432988d3096e024404780f909e213fc27e823302261e9c2da82b481f312dc27f84fd0ca2) (ReplayFast.packedGroup 6 0x347c02781e5070a0242027c03d1a420cac2b68e331a4603140018c65035a013c7be8b7e8093348c01e8d211aea012468f837b0246301c6918495036e000c63280cb07562dfc02f806c80930dec0918c071a4606dc01e8d2101960cac0078d1d0092349421481ad0be2155402f863880930dec0918c071a46125406281b701960ebc02485ab00be0762054c4291a4902460948d2480db00dc0e78e4f16cd017e0bc89be808f3474007c00f007b000c632805f19ce00f408d8c06807b017c6738d23018a00f468e81b7092a011c0ec817905822dfc1ca80d8808f00f468e80470b5615b47c88b7f00da02a468f406d807a34742d5856d1f222dfc719804f0c89017e01e8d1d008e022c0658d2300da2dfc02f80c31f2215a41228091016e347c1f383391a4e049464b80b9037e06bc0e48ccb15ae346c1ef860705e2056205bc047040a011c048803d1a3a01b45bf86cb1f2102460018c6501aa0812036c13b008d00f6023800318ca01b460381091a3e348c01e80bf0302339c09d8b7f03ca07442b481250706325a036c333008e014c036809108ae0d72048c0cb13320c741038053019638640b18ef480db014c0658e1913320ccc55e8f6706ad011e00180b7180e0464023809100da34741d580de80db05240bc809106720f9c0368ccb037a000c63280d71a4a189c2c3824502a9024605b8c070232011c0658e191a4a347c214834f000631940368ccb01ae05e40488d1d1a4612440ad84651de904b60908b7e80db348c05b8c071a4a12440968149031a339c0db80c503b216bc2bd806d0bd1052605b8c0705820462096c0b7180e04640bc82c0816f02dc0918ce6816f046409680b70263032c2a8412d9a4a347c69183851a3e349469180bf0242325c24883dd07062b2a091c00318ca046e0c0803c823334940018c6516fe00dc0cb8d2281bf0ccc34b8db280db0e140fd8d1e807b348c1108d2303ae01b419880df1a4a348c0018c65007a12441ef881b16fe36cc02683ab0d2d01b606f8d251a4602fc0018c65007a347c0368ce71a46347c1ee8d25070a124440d83f316fe17ec1c18121192d01b605f8497035201b430040df9a46088406f80cb075e171206fcd2316fe0f4c68e80df0fb615a42b883c90af634840848d1f0bd20e0c1028ce682130ea425a40df9a4607940fd81d6816f083c68e40918faa3c843134057992e03540fe404f885210bc06f8d2480770fc425b403587920d5c0298c06801f048c69140038076000c68e80571a45000e69180351a3e013c692803b01960f741c280030bfe17ec2b686a9180e1f6c5bf811b025a325c673842d0366003a001c0350006024402780b7076a1e8205bc0351a3e013c692812d0352339a048c03b01960ccc69089bf0415000e2048d1f00062dfc0278d25070a02441518c068007347c0278d25070a000c11d8907025a267201acd230122301c1e480348123032c01d86a8809f0244691804f1a3a106c0278d1d0076032c4df87a1049e301a048c45d0005013e02b803b957a2aec001803b180e032c02783248077000c01d8df080db1554036403b8076083c68e81790006062c66581e116fe123c6918d27037202ec1d087db079215a42b88d21048a15ec7a284651c360f641f9403b84b2000c09a81d3094500d67678d20801f383c7108369001e0422001c1311a4a348c01a811902f2000c64b811b16fe024401d8ce68123000c0f0403b86f602445eb4003823205e469183df02623494248803506f60704215803b16fe05fc71081830212339c0018564807704640bc8d230076347401a837b0756347c05b82588233348c1ef81311a4a124401a814919ce046464b818302be05fe1bd817e830710ac0e08e210c3a21fc2468ccb08ca17220bfc0c307be124456541499a4604c401d8d1d006a05fc64b81d306f605241d58d1f070615e20bfcd23006a0dec08d8b7f01b317a406285ff0ada1f6c7a68c071c7a340a01dc1311a4a348c0cf8ce701b2325c08d8b7f030600ea06cc0c502fe332c06c81830c6105fe02b819102fd067e69183df026234942488119192e10ac0cf81c119961724232848d025a18845bf856d1f21067e0988d251a46046464b887f1b4e15bc7c8815f825a2dfa098cd23006a04c409a811f19ce2dfc64b815f1a3e0ea468e8f910ade155406284950c2a060e0bc805682bf04c4673811f192e04d40af8b7e80932dfc2b68048816f031424a83830b4e185202bc0cb050901263ed8c070c8e1b3201ac035019601243548d1d02fe348a01ac03500923474691817f157a067c0d08634806b015c01a846280af349401a88f50a5234940248d1d0196015c67384930346139c68f837506ee11d400e80b70a4601e431f4057825a04645bf8c97073210ac48340498196015c0248d1f04e63494214818284e704d45bf811f192e01241398d1e82bf348c217815e84e7349c217838f120d060e483838d04e5012601a80570c6d00d607784091a460a7469280350566325c161804916fe030c17b80fd02921fc43a181d30856112c30985591c4215bc37a87db1e9a36c40c142f79a460a742488d24809300d406580488587032c1c8839f1a3a2dfc02b807885670a746928d2305660e7c08d8b7e85670a746928d23006a0acc68f849101fa12d469087a312163a0c73142b3853a34946918385006a))) (q (q (ReplayFast.packedGroup 6 0x375c2788521096e011410880a512f9003e010826501a2003c15f8ac1016e21944aa88e90192116410482110606028c14740c990ca255428f826511d222a4068893b07ee071c32c8ea8816f034401080b70a36147442840b79152245443380b709be071c2e685f6816f134c0ae40a59cde17042e585f710cd008613280210976370c10b84ab05d20114039c25305ba0442010c021066205da010c26501a2003c15f834305d2003c18e8235008a01cc25b820914c213fc49d84350256118409f8137027a038405b80c7014a0bbc41e885109a6084c1f0892304aa0082063c86505de23a205bcd43016e183c2cc8b3f10cd01ce02282dd06860ba4108821704a60384088826d09ea0d241a5893b00e6350c52c80b7808a00546de82ad0da21d62052c82f117a0b1c46a400f863a08d40018039014a367c29b84f509e212dc6e18211016e02e400780450187094c07040b99d761362007c00f10ca18ec47440b787520bea052c97f10d1026620c835480b3146c26984c080ab00442ab40538422042a028c4e7009336b423483a906620f0c73d403787fa28e2002c00508ee032a013c55d0dbe00e2010c829004210bc6158cf9030216a2010cc95047208cc64d400b885e06aa002c0b7000a002c277845309e2370c78780bf068612dc1088507043201740108435004e03443b28d431265009e21a805b0a62190c73c801503dd0086283800b09de13c425b800508a602dc6e18f0f017e086402e845f0686084421a80d10ef2350c4a3400d89e23c62005c0b7000a114c0058dc3017e3c3c0288005016e002c6e184b700420034501807708a602fc1ab833114c628e422f80b90296009c0d2832d169616fc17a805b097e25ca013c5070a060a4415f400d800a114c05b800b1b8636ec01080bf06ae12dc53180a508be008c51c85070a0609b419880b9025604dc1088049057e0a2413a829302ea3e7c013805b034e0e740f683890ab60032013c14f06e22042010c00b1b86001422980b7017e0d5c1988dbb14c612dc51c845f017201242838021014a140c011860d0282009c13a800508be02dc0118dc308a602fc1ab8331096e084453180b902e63e7c7ad805b029d009e08b83bd082d00860058dc3000a114c05b84b71472117c05b8dbb01720124283814b0c1a16740a080e50a05002e0028453016e13dc25680370b7a002c23f80d30431002e25484ad046602dc00284f7006e02e4013804900423a0c0a0805108a6141c27f88a10b760d0422f82bf1f160ba47cf809d0016241c28b8e5280a3114c45585bc804f001422980b7006e16f425688ab000a04dc08f8507006e12a4013829b0071009e00280ef08a602dc2de821108be10d42fc80d11a5a251a010c00508a602dc01b85bd042213dc28384ff114212a42dd84ad0956129c51c845f086a02e4024805100a600cc4068039130e0b9c01387f905e600843bc402780aa23fc487874b004e210a02ac2f300420cec397875f068a09bc13b4053895216ec27f801f00a6026429886431bc61a2c00f80890cfe21f414382d70d061982029c0850d92008433540518b7a12b4455403780b2012405c800508be13fc2568019006e12ec10b8055095208cc028814b00a60d0412580c7016e16ec06480cb0a920db404e84d902560f645ac81b10e220ac40bd8b3907762b9c7c880c304c637e2065c049094103261a0831701cd016601b84bb042e12a44ca40539d0605d40a08297059a0b6c7774037800a117c05b8023000a117c254805900ca014c25580b708a61e8400c84ad09fe02e402480cb04ca092c064803702e9032e002845f095201640328053095602dc22987a1095a02e402480cb02823a0c11981510ef1032e02c806500a612ac05b800508a61e8400c84a91472117c05c80490a0e04ac25082bf09ee3d2c05a877902a2073478840c984ca08cc1c940bf9b2612da05cc0b70092141c05c84b7097613dc27f84f1009a33cc45040b987e202de024899c815309d41b540498092141c002849b016e374412b89fd0a963d7c05440b7800a126c283831b01ea02a61cb80a48093012422f8a60809307cc0f181f10152001422e813b027a049473d8ac10a0e0194469898704d627f411983050b3a01241558b6104520c4a054c49b000902461088e6f01a101ce21a8dcf11e901b613d83811abe0e3c5cc405f80b20d6422a8a6e80af050c169404f9b5a39ec23480590c6d011e1778e52807b2d3c14f403790f60bf40b84035930e20dc007cc411a81000e01a8ce7001e347402b805f1a4600f469083c9180e032455e833100a6011c5bf837b0006319401b80c300e615ac2c481790e06332c06b80f30812013a02fcd23007a34846ba805706623bf2023c0570262011a02bc057006a339c024812103c9015e01a8ce71a46012402b80c30259015e01e8d2100ae347c71785f30ae200d46738049000631947be812c80af347c054803519ce0494024404f83360d72024cc971a4600f4690803519ce0f241e38c071a3a014c064870302f2332c0dc800318ca035401e8d210092163c70985ce8093000c63280d503fa347a01ac00318ca032c0db8d230246031424a8c07001e34744df817903b216ac71480351a3e013c02b40359a46048c603800f1a3a032c4df80531c860b94024803d1a422af4198803506b212045b0404f9a46) (ReplayFast.packedGroup 6 0xd4c49d80190dd201341a180d108c6378403a896107ee045a03ac435000a034405080f1054209bc01084d300e902863a18759058e1c9a02cc4ff004a389c16e80fb095212ac27884a709fa14fc18e8265000a141c518857d02c2085c32982af097606d401183430c6a01346f08dcf031e10d402c823f01a2031c49d8f6b055a18141fc8e8d01410166002843509760d0c132812112763dac305860f0b06169418688e9117a016446a402d800a041c241402584ca03a475d80ad05ba13fc07d84ab09fa27dc6f0802d004a0ee40b682cf045e0de412e402d85ba13fc07d84fd004600b432940258a0e27f416e84ff01f6001401283090905009628380e904ca3aec6f089fd015a001405584630832009425d40ab8952001403581dd0d6d009e07d80ab004e2542074c4a909b1034e12681f50281009600280d3010e1a7417c802501d1034e12b8685019a3bf41268215042e0994002850707fe14e411780f7022603b45a58d110a963dc420c809d0d6d033618489ad05f1015e0028056818b0bac20785930c9601544a84097800a0424108809702361f9c46c80cd1066059c39e4097842200140848097018a219421e8854812f084400280d307e20844002810905f605cc04e832f068604f404b8495127603446a1876a81a7031443283ed0e55031631d80d0817701ac0368005017615dc36886b6817701ac26981a501a6134c09284b31c8201ac0368ac1046e05e4240819902e60cbc49e81c3025604f409b8b59012e0a9400582630452069c24a80c480172e146068d2f193634c405d800a824b01ac0368ac11b8613dc27f80d30a920b4404e857680db2b04002812508f601b435b4125848e034e069899482473094604823d1675048618e8233097616f4026823e823f0014111408f85ba14fc0478634823b0ae4737411b82360014465411b92761224462411790ca0dbc3b54111858e2302084c83f0e8e1fd447d8913096222fa035c3f10b8e12ea012c06b05fe034402a86431bc612a403282111cde1ac42838525042a0c5401285411e02140a012c065042a042410880d100aa190c6f18011062a00945a580cb1b5a1a14598841b101a08ba084c52900d6008a012c4a90a0e149401285030a0209b46cb842480d712a40888dc3068603440328215021226b402a86431bc60844140826d09c239bc28385251cf2032c207892b112a1a74002806b0aea24ea088c9ad01a201543218de300ca084414084e11cf2032c6d683430631042610b8064818b03140844007800e0472084c0070c5903f60038ad081eb001c56440f3800e153a074c22512a10336466844311d1028e16d820305a102862438f32812b36940788e748107016c29686430103378c73788a280ff0b7c7b2400b83661254005407d9bd6270c066407b92ee08a443140098a3231d2003c00700120c2c01c807f0102015432185d505921abc13a85a10e02141c02d807b00ca001437c848713ae1bbc3338165054e058c3f18cd905320252004c00701420024380807d04ca020a047c0050905020e00389f7010636d40324083800e016c04180811a6d01f628386430b4201fc03e80e9000a22a4340867105c2121c352808f1eaa028a074c6430baa0b2c06840a38d3e062432f40098012001435d40a180b6155a003c0a1014619b400380a301d219dc4eb85a30c121c2c079866f037619cc71a867481e7028c00380e90cee275c2d18dc90e162cfc6d282110ce6082433c40e98146001433c40a381461bbc24586e08147042403f80810146001c35786bd059217642c689d70df200143804007800e199a051c2dd0e16001c08b863508ee03f437c40a182121af2003c0070e15027e0b18146800f042453f8006805b058405140098d72122435a4007800e03d433b4007805a01f4041811f023603a42da8c2101e6072c5ed8111085e10ac6138c2f000e1184560400780fa020c0048007013e028425e84cd18160a2c45a822c823f046c079802d023e1dbc03e80810b6a303c040807d0ede072c5ec8db3103e10bc088411f823603cc752411b8a7e0d7c4fb808300fa00b4074818f1802020c03e8c2d092a1be2088c6b505da1a8a016c02d022201fc041808113ee0954669411185ca3a140168a5b1ece044424386ee822301fc04180810d721b9c454893b0c360b22016c19506be020c03e80810a7e296c08889d9005a27aa088ca5b11ca14fc735825114b6087c04086d91465042608481110233117c516402d9d6200b208bcb4b14b5044608480050e09042637c826501e903f624486e081eb122433a40f388f614f41af40e784a23e82072c6d3149502de05b80d081bf007c04480870b0a1ac206dc7c30f2e1bdc3d940d986ea37b471140d785c62bda066c3bf0bd5032e06b80cb1dbe0296065800512ba1104288805b0a5a035c06580cd0d7e23043d480a511e1033606580d701a211f428480050e1a1dcc3e489fd0199035e06c843b01ae250206cc95d01af0014065c14300a7016c06580ef01fa036c06c805301ad0366371830912b9035e288836301a1032e06b80cb12f1035e21a829501b5032e224843f120e07fc4ae843f12f103267498b8e816f39bc454402d8a7a00b2052c34d063d028e13c87a6805f0c0c29e802f074d008648d80050d65003e1328021001e36b473d846906620f0a010c8a901a2)) (q (ReplayFast.packedGroup 6 0x46002801100120dca008c0150022238a00ac96b002a3ae445180070f7d005600a871d100e075402d830e802b005410889751cde1664326801100aa00e200ac10b1e69004600a82650022009401680550c86378c286810b04220a04041826d05b62a5410089c3052d009672b8011804a0044016c2650f81009606882650216084402d8f970f150056132877e802328b422f80111e4600240088015129621741b28762802b3b74004893080233b7478f800b01a21d8442d893b012a2522000c0110a0e1414000802e8023004401281df00290096012801109d213940168eff138200746ce402d80222b0400ac01516310096000850900221414005806f0a0e0d540be84630436009404687cb021600b42a2854703d63cec4d240258022002c0198b2b13ea2cf47cd89c1033a0092019c5070a0a00be02d87ca802b002c283850916560df4372401180660dec2a28547002a0a24008803715e600bc09f813d026e04ac4e08a9301ca02c200ac0350de200541a183b3076204fc02d8af2802b142428685070dfa14bc3218e790076010428485070dfa143429786431cf200ec2ea84eb007a005420a880110a6252c078875b14620d446ac889a808314242838f2880771424283893b1b7a254a01bc2b715e500d61bd85450a8e00cc065805b15e62cbc09e83ad075204dc0958a9313822cac58780b114963e4436981b30ade0a242aa86ed061633a406040338a0e141400087ca805f029402d8b2e805b2bcc57683a1134d00961ca8b0e8017009400540278a7e01fc10640258012246a005c7af1242246c00580550c86378c00380d1023a2232011c30f03a60bb411540218012249a007cd8108ce3382006c47907fa270c03e82c5044900260078edd00123c7c15e800d0a6d003e6f08051132a0026003802d09e214dc010806b00120c7425482331b9e01d40074021805a13c46eb4009805a12a425584b3001205dc7384009805a002425981930952099420b83051bc20492004c02d09ee13c4004825716c2373c00284590905002601684f7095213f4132850700ce00bc0038033096600940118087029a26840138169080a159c1f580b51ce201ac04e8009004100ce18e84bb0716039a017c02d09fa1524236802d09520fa426c402d896e095c6f0802d000a00d4019800704ca370c007831d005e375c1a4830309e61484119817709b209c41ea89a1006e0ebc02040379bae0ed4299800306b608f40e2402f806e298c6dd804f0772105c0b7402d806a00cc002848304ca00cc6f0802d000e00bc31a402d9bae00b412f4035806a097c2d940359b86041c01d8f55000a106420e84e701b20cbc35b4033800e370c6f08265001e0c0c01a84e71b3e00cc1a48177076a04e4020ccf10912043a019c4e7006500d66f08461009200ce01d8265060612dc0c980bb02a601b2013c4ab063a08bc019838b0975003e00380051bc2003a012c007000a009445440198a52007c00280650422001c00580550c86378c05b805b0032014c28680d110fa0096244889c803f0014705401980aa019432182111bc6034473786c5050d002e0598019042e099400382bf00720c740028507060620dc6a08951003e027c030800b1b5a009411784d7072e0ee40b48404804b1a14751834902060ee423189a10289002e181883715c200d4293827f0015008e1388ea3077100661328007057e00e418e8e7b096e08d4255800b860605dc01a4007803212dc6e18027009a001c03b84f505ba03ec26b8040800f0064013804d096e02fc4fb82dd063a099400282fb004600e402b8f09004a1a1402c825300760b4416a8e4109ea2a7c29b8dcf026e04f402380690176023c07c840507b2001c633800b19d5001e1148227004220a40398071024631b467a80bd000d01ce6498caf187a2a0c1b381810e4901c60388b51168226c45bb4071905201c407a80071c5231841f0859e80d300140344047800a27dc0238069812e2994194404789a6241c01081110a36011a02cc2bf08c623d46f2898680af099405c8023804e00646e184b70a7e0014283827500ae01643428335066e3b5c15482990046118c081814480b30c0413a869d017e12dc29f8265000a141c117805905ae058407580e301ba193c13380d280b3094c25b405784ea006406184b6809b0c74119831d046202fc6e1831d0d3a0f02013c0191b860d2405f84b705ba0994013868d0ca609f40b082531b5d009e00c8dc3069228a405f89f705ba0c741328005009a015c75d8307015e03e413e808f004d015e00c8a29017e27dc18e869d0ca60164047805680b305b416c4057803212dc5148005023e015c6e18343042203146a18808809b370c1a48025817e01cc25b401989fe0094070825309e212ac01280590a7e141c25484fd09fe00640da80691c4e0b7407d865302da001407f808f12a1006627f84a9004a016400c84f1095614fc28384fd01c206d4034804d0a6e373c09f825300eb04f411f406984ca00e405483a300c901361ba800500d2085c25d804d06a6118c19783c480d304544a84019895612a41ba805909fe009407082dd09e213f429f831d04ca001428381b5003201a415a803900ea373c12984590b7901d64c3891712b20b1c4344019800a085c25d8065009a0d4c00c8dcf130e245c47a84d30fa1006600282170976) (ReplayFast.packedGroup 6 0x5e009c0008efb00710006015802f007200bc00080d1000a01740014005804e000406884bd000a005c394826f18ad001601380d1000e001401e848710c50006000801901a200246f18da5004e00bc43640098a2a00bc00386591d521534013815710a63aa40178489091601244314007805e001c013878c800f0344137822918ae00bc012400584de0bbc011400180423974002800100b2006c0144001800e00040178009002a00ea004c0590021001e0038ec5001200fc1da400980b2003a002c4f300b2012a000c027003e000406680050062018401f8cf080030164008804b09e6010c0008420800b00240028cf30012001400e800a801300c4006802d006a00cc004801d002500d60068cf3006700bc4a9402d801a03340168cf312a500b601f800a801b003400fc0590015004e02b8013003d00360188059091633cc0238033029a03bc678800c805721ac01b802b10c5002e005801100aa1082000c04d0001006e0998000802704e4000400b825e0002004c001027a013a001c001006a016c394826f05de000c00b8282800700dc3b44001804e014c028800b000200bc001824900a200bc02280128007000411b86cc8003033c0288001001600bc0048079003608d403d800280130104004402b8912214a014c0110841007e014802b003e00b45ca40299732357c0148d6480572e6c0158d6080032a1c000404580be0002002c00500890186002818480bb29fc000405b85760002025cdcf0001010e2908000807f11540004039800a23c201ac0050e7500c60028302804b00143d2401d88a20002005c461000100260008eab0012002c1f58d4c8017007400480ad049a002a004c00100120004018800300c60074028845914da09246a38dab1a9a00941938129026a2cf409d804b194231ac60d8ced043a035402188f903ee00e2018c001003a32f4569401d80020024000801d00a2117c0f3401d80020144577801d18362cf412d80c9000600d465e8233013200c4009401d8002342c028803f197a099c02d8129026a04ec2e38079194231ac6768d470036007406a88f904660dd42b980031a9a0c9c07e405b8002014422c80c9000608cc01880a70025016622c800080af00446f6816a80ab10340004021874a000200cc02100323b6a01bcf3f0001006601080010916006422f849c804f3784000402180420002002c001057a0004004802704ca00040688119006e1f0c3dd87b3000a385406d81050f19001606880370009009e0008e5704ca002465e823704361b3400082e303d2035c72b826500aa28b459e81350486009c13440559e3e0002029ccbd000100de76e800080270dd401240118002373c2798d9f002604e400840138002004c6e78521076a0fac22d40138002373c2908ac1006e171c009404f89ce0002008c04f0022171c01b4011800206ec02784e7002211f4516834700a63aec0bb83b5024e00040dd800900aa076c678895280ab00040048a2d0916236c177885280a7000427384d880a3367c000404f8002108c6cf8dcf0a420cf4026c133001d00de0008dcf0a42003a017c0090001001e0038036804708a4141400b805e008c0058b8e805f00bc5c940498032005201dc4870f8500e60798572806f00440244033800e0044210402f8056356a005c387001500b61c2800a80570e240054029871a002a011c38f0015007e1cf800a802311e4008401988ee004200bc72904521dc2009c3b1021a002a007c1dd0015003606881f9115100060068001003d00360008984800f0ff400840058f6603c438a4001800e0994000850d00ca032c108805b01a221f43cd8005041a001c000805b00ca026c6da80a313ee0c5c7ad40078002003c003803900aa190c6f18019002d001e00780050002001c00687830f8a3b940788716801b000400380050f6a0034786400f800a000400780070419003e0008529007201543218de3001e004c172802300ca024444a40138cfe004c3da400f800200e402a86431bc6003c00bc0650f36205c3c1400f800200140078529007201543218de3013e01940088211090e02da007c409007201543218e791bc6016c04380290112005c0158085011602bc57c872300ca19ec1088ebf016e004406f8803001e04f47a8402398aa004a002c005000100360008065001a00645f483fd02c63bac1a5822e801b00045f4852900260004032882b001900063e48ed900460b740008e86804700b44a080230ee6016c2ab86431bc622bc3e780d0805b008c23e8015021608440264023806e22bc017802d006600ec02782e500aa190c2ea8de308fe016c068802311e1013e008848b0f7500ee016853d00761f2201bc037005b00b44bc8487030e0042016c979005a1f2404988af007223c402a86430baa378c172805b090e004423d802301a100b6108802d00aa190c6f180b70f92121c01ec03d0021013602d80d10d2222ba01ec2e5007900b601c802d12f101262368010808f0894008404187de002a000c00104c100f6000828c8077000402e403780021e7201ac0010a9500ce01c802f84ca0902016c00105c6121c1468010804b04040054011804a00240088ef112cd00460128a7f00210096012897500721efc4b7897500aa190c00280650422001c0408808804b09943df4011802225ba00ac00113f9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25893 : (runProg 6 (evenMask 217) (s25893,get4 s25893 0) p25893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h47 h54 h63 h64 h76 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u111 := (R u47 Z2401 47)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u53 := (R u62 (R u54 (R u38 Z2780 38) 54) 62)
  have u50 := (R u62 (R u54 (R u38 Z2789 38) 54) 62)
  have u22 := (R u62 (R u54 (R u38 Z2792 38) 54) 62)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s25893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z6114,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2119 121),Z6940,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3692⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5517 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6314,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2393 126),(R Z7161 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z4259 u90 90)⟩,⟨⟨Z484,(R Z5672 u107 107),Z484,Z484⟩,⟨Z1591,(R Z6594 u116 116),Z1591,Z1591⟩,⟨(R u121 Z2963 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩,⟨⟨Z663,(R (R Z5848 u53 53) u117 117),Z663,Z663⟩,⟨Z1821,Z6811,Z1821,Z1821⟩,⟨Z3386,(R Z7838 u116 116),Z3386,Z3386⟩,(R (R Z5201 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5426,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z6164 u116 116),Z917,Z917⟩,⟨Z2185,Z7003,Z2185,Z2185⟩,Z3753⟩,⟨⟨(R u7 Z309 7),(R Z5560 u50 50),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1378,Z6366,Z1378,Z1378⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R Z7252 u28 28) u104 104),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z4384⟩,⟨⟨(R u76 Z577 76),(R (R Z5703 u53 53) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u88 Z1649 88),Z6658,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u121 Z3046 121),(R Z7591 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4950 u90 90)⟩,⟨⟨Z696,Z5980,Z696,Z696⟩,⟨Z1837,Z6857,Z1837,Z1837⟩,Z3452,(R Z5239 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5450 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z6212,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z2250,Z7055,Z2250,Z2250⟩,Z3858⟩,⟨⟨(R u7 Z339 7),(R (R Z5594 u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,Z6424,Z1447,Z1447⟩,⟨(R Z2634 u55 55),Z7298,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z4494⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1704 65),(R Z6729 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z3198 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4989⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z6022 u116 116),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6888,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,Z3563,(R Z5290 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5486,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z6260,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2288 76),(R Z7080 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z4068⟩,⟨⟨(R u65 Z422 65),(R Z5626 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R Z6536 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2947 57),(R Z7393 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩,⟨⟨Z631,(R (R (R Z5807 u53 53) u107 107) u117 117),Z631,Z631⟩,⟨Z1765,Z6764,Z1765,Z1765⟩,⟨Z3333,Z7778,Z3333,Z3333⟩,Z5029⟩,⟨⟨Z788,Z6068,Z788,Z788⟩,⟨(R u7 Z1990 7),Z6918,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3615,(R (R Z5343 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z6124,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2136,Z6962,Z2136,Z2136⟩,Z3710⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5524,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1341,Z6326,Z1341,Z1341⟩,⟨(R u63 (R u47 Z2407 47) 63),Z7175,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨(R Z515 u12 12),(R Z5678 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6608,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7524 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4696 u53 53) u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5954,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1825,(R Z6839 u28 28),Z1825,Z1825⟩,Z3413,(R (R Z5213 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5433,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),Z6176,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u47 Z2194 47),(R Z7017 u104 104),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3759⟩,⟨⟨(R u71 Z319 71),(R (R Z5568 u53 53) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1386,Z6378,Z1386,Z1386⟩,⟨(R u121 Z2535 121),(R Z7260 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4393⟩,⟨⟨(R u76 Z581 76),(R Z5756 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1666 1),(R Z6674 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z3071,Z7598,Z3071,Z3071⟩,(R Z4960 u50 50)⟩,⟨⟨Z702,(R Z5992 u28 28),Z702,Z702⟩,⟨Z1846,(R Z6864 u104 104),Z1846,Z1846⟩,Z3470,(R (R (R Z5243 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5466,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,Z6220,Z1054,Z1054⟩,⟨Z2259,Z7060,Z2259,Z2259⟩,Z3862⟩,⟨⟨(R u71 Z362 71),Z5610,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6436,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u119 Z2656 119),Z7320,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z4508⟩,⟨⟨(R u76 Z597 76),(R Z5789 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1741,Z6740,Z1741,Z1741⟩,⟨(R u126 Z3209 126),(R Z7744 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4998 u53 53) u117 117)⟩,⟨⟨(R u71 Z739 71),Z6034,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u38 Z1928 38),Z6893,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3570,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5492,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z6276 u104 104),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7128 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R Z4108 u53 53) u117 117)⟩,⟨⟨(R u65 Z430 65),Z5633,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R Z6546 u28 28),Z1553,Z1553⟩,⟨(R u121 Z2951 121),Z7416,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4624⟩,⟨⟨Z638,Z5818,Z638,Z638⟩,⟨Z1787,Z6773,Z1787,Z1787⟩,⟨Z3351,(R Z7798 u104 104),Z3351,Z3351⟩,(R Z5036 u50 50)⟩,⟨⟨(R u76 Z796 76),Z6078,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6923,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3620,(R (R (R Z5348 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z6138,Z864,Z864⟩,⟨(R (R Z2159 u46 46) u58 58),Z6975,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3716⟩,⟨⟨Z290,(R Z5542 u107 107),Z290,Z290⟩,⟨Z1368,Z6334,Z1368,Z1368⟩,⟨(R u47 Z2459 47),(R Z7197 u104 104),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z4318⟩,⟨⟨(R u76 Z520 76),(R Z5687 u50 50),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z6632,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u57 Z3021 57),(R Z7547 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4925 u22 22)⟩,⟨⟨Z683,Z5964,Z683,Z683⟩,⟨Z1829,(R Z6844 u28 28),Z1829,Z1829⟩,Z3425,(R (R Z5226 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5437 u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z6184,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u47 Z2208 47),(R Z7025 u116 116),(R u47 Z2208 47),(R u47 Z2208 47)⟩,Z3789⟩,⟨⟨(R u71 Z326 71),(R Z5575 u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,Z6386,Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R Z7278 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4408 u53 53) u117 117)⟩,⟨⟨(R u76 Z585 76),(R Z5762 u50 50),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1689 65),(R Z6696 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7625 u104 104) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4970 u107 107)⟩,⟨⟨(R u7 Z707 7),Z6000,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6872 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z3501,(R (R Z5268 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5474 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z6236,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2280,Z7068,Z2280,Z2280⟩,Z3868⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z5615,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1495,Z6460,Z1495,Z1495⟩,⟨(R u20 Z2675 20),Z7326,(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R (R Z4576 u53 53) u117 117)⟩,⟨⟨Z618,(R Z5794 u107 107),Z618,Z618⟩,⟨Z1754,(R Z6746 u116 116),Z1754,Z1754⟩,⟨Z3318,(R (R Z7752 u28 28) u116 116),Z3318,Z3318⟩,Z5014⟩,⟨⟨(R Z754 u111 111),Z6042,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u54 (R u38 Z1936 38) 54),Z6897,(R u54 (R u38 Z1936 38) 54),(R u54 (R u38 Z1936 38) 54)⟩,Z3579,(R (R (R Z5308 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5504 u53 53) u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u57 Z1242 57),(R Z6288 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2345 u111 111),Z7146,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R Z4199 u22 22)⟩,⟨⟨Z459,(R (R (R Z5639 u50 50) u53 53) u117 117),Z459,Z459⟩,⟨Z1564,(R Z6554 u28 28),Z1564,Z1564⟩,⟨(R u121 Z2955 121),(R Z7456 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4636 u53 53) u117 117)⟩,⟨⟨Z647,(R Z5826 u50 50),Z647,Z647⟩,⟨Z1794,(R Z6783 u28 28),Z1794,Z1794⟩,⟨Z3359,(R (R Z7810 u104 104) u116 116),Z3359,Z3359⟩,(R Z5042 u50 50)⟩,⟨⟨(R u76 Z802 76),Z6086,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z2048,(R Z6927 u104 104),Z2048,Z2048⟩,Z3647,(R Z5356 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5422 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6150 u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2173,(R Z6995 u28 28),Z2173,Z2173⟩,Z3735⟩,⟨⟨(R Z297 u102 102),(R Z5552 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1374,Z6354,Z1374,Z1374⟩,⟨(R (R Z2480 u46 46) u64 64),Z7218,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z4348 u50 50)⟩,⟨⟨(R u76 Z573 76),(R Z5693 u50 50),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1638,(R Z6646 u116 116),Z1638,Z1638⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7572,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4935 u22 22)⟩,⟨⟨Z691,Z5972,Z691,Z691⟩,⟨Z1833,(R Z6851 u104 104),Z1833,Z1833⟩,Z3441,(R Z5230 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5444,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),Z6200,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2244,Z7037,Z2244,Z2244⟩,Z3833⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5589 u107 107),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1427,Z6404,Z1427,Z1427⟩,⟨(R Z2611 u118 118),Z7293,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4443⟩,⟨⟨(R u76 Z589 76),Z5769,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1698 65),Z6716,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z3120 u128 128),(R Z7734 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4979⟩,⟨⟨(R u7 Z716 7),(R Z6010 u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,Z3519,(R (R Z5278 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5479 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1114 88),Z6244,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u76 Z2284 76),Z7073,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3882⟩,⟨⟨(R u1 Z398 1),(R Z5620 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,Z6478,Z1499,Z1499⟩,⟨(R (R u119 (R (R Z2877 u87 87) u117 117) 119) u127 127),(R (R Z7360 u28 28) u116 116),(R (R u119 (R (R Z2877 u87 87) u117 117) 119) u127 127),(R (R u119 (R (R Z2877 u87 87) u117 117) 119) u127 127)⟩,(R Z4595 u107 107)⟩,⟨⟨Z625,(R Z5800 u107 107),Z625,Z625⟩,⟨(R Z1761 u102 102),Z6757,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z3323,(R (R Z7759 u28 28) u104 104),Z3323,Z3323⟩,(R Z5022 u107 107)⟩,⟨⟨(R Z780 u12 12),Z6056,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1977,Z6905,Z1977,Z1977⟩,Z3595,(R (R Z5334 u50 50) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5513,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1277 121),Z6300,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),Z7154,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R (R Z4231 u22 22) u50 50)⟩,⟨⟨Z473,(R Z5666 u50 50),Z473,Z473⟩,⟨Z1574,Z6580,Z1574,Z1574⟩,⟨(R u121 Z2959 121),(R Z7472 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4659 u53 53) u117 117)⟩,⟨⟨Z652,(R (R (R Z5839 u50 50) u53 53) u117 117),Z652,Z652⟩,⟨(R Z1817 u107 107),(R Z6796 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3376,(R Z7823 u104 104),Z3376,Z3376⟩,(R (R Z5052 u53 53) u117 117)⟩,⟨⟨(R u1 Z814 1),Z6102,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2089 57),(R Z6936 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3668,(R Z5361 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z6116,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2126 121),(R Z6941 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3696⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5519,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6316,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2396 u102 102),(R Z7163 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R Z4260 u90 90)⟩,⟨⟨(R Z491 u90 90),(R Z5673 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z6596 u116 116),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u121 Z2964 121),(R Z7491 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4680 u50 50) u53 53) u117 117)⟩,⟨⟨(R Z673 u30 30),(R Z5855 u50 50),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1822,(R Z6813 u104 104),Z1822,Z1822⟩,⟨Z3388,(R (R Z7844 u104 104) u116 116),Z3388,Z3388⟩,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5427 u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z919 20),Z6170,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2186,(R Z7004 u104 104),Z2186,Z2186⟩,Z3754⟩,⟨⟨(R u7 Z316 7),(R (R Z5562 u53 53) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1379,Z6368,Z1379,Z1379⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z7253 u28 28),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,(R Z4387 u107 107)⟩,⟨⟨(R u76 Z578 76),(R Z5753 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1655 u128 128),Z6660,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z3048 121),(R (R Z7592 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4953⟩,⟨⟨Z699,Z5982,Z699,Z699⟩,⟨Z1838,(R Z6858 u104 104),Z1838,Z1838⟩,Z3454,(R Z5240 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5452,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z6214 u104 104),Z1023,Z1023⟩,⟨Z2253,Z7056,Z2253,Z2253⟩,Z3859⟩,⟨⟨(R u7 Z341 7),Z5596,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,Z6428,Z1461,Z1461⟩,⟨(R Z2635 u55 55),Z7299,(R Z2635 u55 55),(R Z2635 u55 55)⟩,(R (R Z4498 u53 53) u117 117)⟩,⟨⟨(R u76 Z594 76),(R Z5777 u50 50),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1712,Z6732,Z1712,Z1712⟩,⟨(R u126 Z3199 126),(R Z7741 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4995⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z6024 u116 116),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6889,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,Z3564,(R (R Z5292 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5488 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z6268,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2289 u107 107),(R Z7093 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R Z4100 u50 50)⟩,⟨⟨(R u65 Z424 65),(R (R Z5628 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),(R Z6538 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7398,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4608 u53 53) u107 107) u117 117)⟩,⟨⟨Z632,(R Z5809 u107 107),Z632,Z632⟩,⟨Z1767,Z6767,Z1767,Z1767⟩,⟨Z3337,(R Z7780 u116 116),Z3337,Z3337⟩,(R Z5030 u50 50)⟩,⟨⟨(R u76 Z791 76),Z6070,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6919,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,Z3616,(R Z5344 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5401 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z6130 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2145,Z6965,Z2145,Z2145⟩,Z3712⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5527,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,Z6328,Z1358,Z1358⟩,⟨(R u63 (R u47 Z2413 47) 63),Z7179,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨(R Z517 u12 12),Z5680,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1606,(R Z6610 u104 104),Z1606,Z1606⟩,⟨Z3018,(R (R Z7526 u28 28) u104 104),Z3018,Z3018⟩,(R (R Z4715 u53 53) u117 117)⟩,⟨⟨Z679,Z5956,Z679,Z679⟩,⟨Z1826,(R Z6840 u28 28),Z1826,Z1826⟩,Z3415,(R Z5214 u22 22)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5434 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,Z6178,Z928,Z928⟩,⟨(R u47 Z2196 47),(R Z7020 u116 116),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3760⟩,⟨⟨(R u71 Z320 71),Z5570,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1388,Z6380,Z1388,Z1388⟩,⟨(R u121 Z2541 121),Z7261,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4396⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5757 u53 53) u107 107) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1672 1),(R (R Z6682 u104 104) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7599,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4961⟩,⟨⟨Z703,Z5994,Z703,Z703⟩,⟨Z1848,Z6865,Z1848,Z1848⟩,Z3471,(R (R Z5249 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5467 u50 50),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z6226 u116 116),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2264 u12 12),Z7061,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3863⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5611 u50 50),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6444 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u119 Z2657 119),(R Z7322 u28 28),(R u119 Z2657 119),(R u119 Z2657 119)⟩,(R Z4554 u107 107)⟩,⟨⟨(R u76 Z598 76),(R (R Z5790 u50 50) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1746,Z6741,Z1746,Z1746⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z7746 u28 28) u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z5000⟩,⟨⟨(R u71 Z742 71),Z6036,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u54 (R u38 Z1930 38) 54),Z6894,(R u54 (R u38 Z1930 38) 54),(R u54 (R u38 Z1930 38) 54)⟩,Z3572,(R (R Z5301 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5494 u50 50),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),Z6278,(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨Z2330,(R (R Z7132 u28 28) u104 104),Z2330,Z2330⟩,Z4116⟩,⟨⟨(R u65 Z431 65),(R (R Z5634 u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,(R Z6548 u28 28),Z1554,Z1554⟩,⟨(R u121 Z2952 121),(R Z7421 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4628 u50 50)⟩,⟨⟨Z641,(R (R Z5819 u53 53) u117 117),Z641,Z641⟩,⟨Z1788,(R Z6774 u104 104),Z1788,Z1788⟩,⟨Z3352,Z7799,Z3352,Z3352⟩,Z5037⟩,⟨⟨(R u76 Z797 76),Z6080,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6924,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3642,(R Z5353 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z878 20),Z6142,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6976,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3725⟩,⟨⟨Z294,(R Z5545 u50 50),Z294,Z294⟩,⟨Z1369,(R Z6342 u116 116),Z1369,Z1369⟩,⟨(R u47 Z2461 47),(R Z7200 u116 116),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z4322⟩,⟨⟨(R u76 Z522 76),Z5688,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z6634 u104 104),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3022 57),(R (R Z7559 u104 104) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4928 u22 22) u107 107)⟩,⟨⟨Z685,Z5966,Z685,Z685⟩,⟨Z1830,(R (R Z6846 u28 28) u116 116),Z1830,Z1830⟩,Z3427,(R Z5227 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5438,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z6188,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2213,(R Z7027 u104 104),Z2213,Z2213⟩,Z3792⟩,⟨⟨(R u71 Z327 71),(R (R Z5577 u53 53) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1392,Z6388,Z1392,Z1392⟩,⟨Z2596,(R Z7281 u116 116),Z2596,Z2596⟩,Z4422⟩,⟨⟨(R u76 Z586 76),(R (R Z5764 u53 53) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),Z6713,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z3107,(R Z7628 u116 116),Z3107,Z3107⟩,(R Z4973 u50 50)⟩,⟨⟨(R u7 Z710 7),Z6002,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6874 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3503,(R (R Z5271 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5475 u50 50) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1103 88),Z6238,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u76 Z2281 76),Z7069,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3875⟩,⟨⟨Z387,(R Z5617 u107 107),Z387,Z387⟩,⟨Z1496,Z6468,Z1496,Z1496⟩,⟨(R u20 Z2676 20),Z7337,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4590 u107 107)⟩,⟨⟨Z620,(R (R Z5796 u50 50) u107 107),Z620,Z620⟩,⟨Z1758,Z6752,Z1758,Z1758⟩,⟨Z3319,(R (R Z7754 u28 28) u104 104),Z3319,Z3319⟩,(R (R Z5017 u53 53) u117 117)⟩,⟨⟨Z758,Z6044,Z758,Z758⟩,⟨(R u38 Z1937 38),(R Z6899 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3589,(R (R Z5321 u50 50) u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5509,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1248 57),Z6294,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R Z7147 u104 104),Z2346,Z2346⟩,(R Z4215 u22 22)⟩,⟨⟨(R Z462 u12 12),(R (R Z5648 u53 53) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u63 Z1566 63),(R (R Z6562 u28 28) u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2956 121),Z7457,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4644⟩,⟨⟨Z649,Z5830,Z649,Z649⟩,⟨(R Z1813 u107 107),Z6786,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3372,(R Z7813 u116 116),Z3372,Z3372⟩,(R (R (R Z5043 u50 50) u53 53) u117 117)⟩,⟨⟨(R u76 Z803 76),Z6088,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z2055 u56 56),Z6932,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3651,(R (R Z5357 u50 50) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5423,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z6152 u104 104),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2177,(R (R Z6996 u28 28) u104 104),Z2177,Z2177⟩,Z3739⟩,⟨⟨(R Z298 u102 102),(R (R Z5553 u50 50) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1375,Z6356,Z1375,Z1375⟩,⟨Z2493,(R Z7225 u116 116),Z2493,Z2493⟩,(R (R Z4356 u53 53) u117 117)⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u88 Z1640 88),(R Z6648 u116 116),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u57 Z3032 57),(R Z7588 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨Z692,Z5974,Z692,Z692⟩,⟨Z1834,Z6852,Z1834,Z1834⟩,Z3443,(R (R (R Z5231 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5445 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z974 20),Z6202,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2245,(R Z7048 u104 104),Z2245,Z2245⟩,Z3835⟩,⟨⟨(R u7 Z335 7),Z5590,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1430 76),(R Z6410 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7294,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4447 u50 50)⟩,⟨⟨(R u76 Z590 76),(R (R Z5770 u53 53) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1700 65),Z6722,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7735 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4985 u50 50)⟩,⟨⟨(R u7 Z719 7),(R Z6012 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1897 u53 53),Z6885,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3521,(R (R (R Z5279 u22 22) u50 50) u107 107)⟩⟩,⟨⟨⟨Z87,Z5481,Z87,Z87⟩,⟨(R u88 Z1116 88),Z6248,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2285,Z7074,Z2285,Z2285⟩,Z3883⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1530 126),Z6480,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2940 57),(R Z7381 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4596 u107 107)⟩,⟨⟨Z626,(R (R Z5802 u50 50) u107 107),Z626,Z626⟩,⟨Z1762,Z6758,Z1762,Z1762⟩,⟨Z3324,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3324,Z3324⟩,(R (R Z5023 u50 50) u107 107)⟩,⟨⟨(R Z783 u12 12),(R Z6062 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1981 7),Z6911,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3609,(R (R (R Z5336 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨Z194,Z5514,Z194,Z194⟩,⟨(R u121 Z1279 121),Z6304,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2384 126),(R Z7156 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R (R Z4232 u22 22) u50 50)⟩,⟨⟨(R u76 Z477 76),Z5667,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1580,(R Z6584 u104 104),Z1580,Z1580⟩,⟨(R u121 Z2960 121),(R Z7474 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4660 u53 53) u117 117)⟩,⟨⟨Z653,(R Z5841 u50 50),Z653,Z653⟩,⟨Z1818,Z6799,Z1818,Z1818⟩,⟨Z3382,(R (R Z7825 u104 104) u116 116),Z3382,Z3382⟩,(R (R Z5198 u22 22) u90 90)⟩,⟨⟨(R u1 Z817 1),Z6106,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2095 57),Z6937,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3689,(R (R (R Z5378 u53 53) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z6118,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2128 121),(R Z6944 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3707⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5522,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6318,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u47 Z2402 47),(R (R Z7165 u104 104) u116 116),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R Z4266 u90 90)⟩,⟨⟨Z493,(R Z5675 u107 107),Z493,Z493⟩,⟨(R (R Z1603 u87 87) u127 127),Z6602,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7496 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4687 u50 50)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1823,(R Z6816 u116 116),Z1823,Z1823⟩,Z3390,(R (R Z5206 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5429,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z922 20),Z6172,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2187,(R Z7007 u116 116),Z2187,Z2187⟩,Z3756⟩,⟨⟨(R u7 Z317 7),(R Z5566 u50 50),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1381,Z6370,Z1381,Z1381⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z7255 u28 28) u116 116),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z4391⟩,⟨⟨(R u76 Z579 76),(R Z5754 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1659,(R Z6666 u116 116),Z1659,Z1659⟩,⟨(R u121 Z3059 121),(R Z7593 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4957 u107 107)⟩,⟨⟨Z700,Z5984,Z700,Z700⟩,⟨Z1839,Z6859,Z1839,Z1839⟩,Z3456,(R (R Z5241 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5464 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1044 u22 22),(R Z6216 u104 104),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2254,(R Z7058 u28 28),Z2254,Z2254⟩,Z3860⟩,⟨⟨(R u7 Z343 7),(R Z5608 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1464,(R Z6432 u104 104),Z1464,Z1464⟩,⟨(R u119 Z2651 119),Z7300,(R u119 Z2651 119),(R u119 Z2651 119)⟩,(R (R Z4500 u53 53) u117 117)⟩,⟨⟨(R u76 Z595 76),(R (R Z5779 u53 53) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u38 Z1723 38),Z6733,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u126 Z3205 126),(R Z7742 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4996 u50 50)⟩,⟨⟨(R u71 Z733 71),Z6030,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1923 u117 117),(R Z6891 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3566,(R (R (R Z5294 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5489,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 (R u88 Z1223 88) 120),Z6272,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2295,(R Z7097 u28 28),Z2295,Z2295⟩,Z4104⟩,⟨⟨(R u65 Z427 65),Z5630,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R Z6542 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2949 121),(R Z7409 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4616 u107 107)⟩,⟨⟨Z635,(R (R (R Z5812 u53 53) u107 107) u117 117),Z635,Z635⟩,⟨Z1770,Z6770,Z1770,Z1770⟩,⟨Z3339,(R Z7787 u104 104),Z3339,Z3339⟩,(R (R Z5032 u53 53) u117 117)⟩,⟨⟨Z794,Z6074,Z794,Z794⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6920,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,Z3618,(R Z5345 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z6134,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2151,(R Z6969 u116 116),Z2151,Z2151⟩,Z3713⟩,⟨⟨Z247,(R (R Z5528 u53 53) u117 117),Z247,Z247⟩,⟨(R Z1363 u28 28),(R Z6330 u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2423 47),(R Z7183 u104 104),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z4314⟩,⟨⟨(R Z518 u12 12),(R (R Z5683 u53 53) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6614,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7527 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4716 u53 53) u117 117)⟩,⟨⟨Z680,Z5958,Z680,Z680⟩,⟨Z1827,(R Z6841 u28 28),Z1827,Z1827⟩,Z3422,(R (R Z5216 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5435,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z6180,Z943,Z943⟩,⟨Z2198,(R Z7022 u104 104),Z2198,Z2198⟩,Z3762⟩,⟨⟨(R u71 Z322 71),(R Z5572 u50 50),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1389,(R Z6382 u104 104),Z1389,Z1389⟩,⟨(R u121 Z2542 121),(R Z7273 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4400 u50 50)⟩,⟨⟨(R u76 Z583 76),(R Z5759 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1677 1),(R (R Z6684 u104 104) u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7613 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4962 u53 53) u117 117)⟩,⟨⟨Z704,Z5996,Z704,Z704⟩,⟨Z1853,(R Z6867 u116 116),Z1853,Z1853⟩,Z3472,(R Z5253 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5469 u53 53) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z6228 u116 116),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z2267 u12 12),(R Z7063 u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3864⟩,⟨⟨(R u71 Z365 71),Z5612,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1476,(R Z6454 u28 28),Z1476,Z1476⟩,⟨(R u119 Z2658 119),Z7323,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z4560⟩,⟨⟨Z599,(R Z5791 u107 107),Z599,Z599⟩,⟨Z1752,(R Z6743 u104 104),Z1752,Z1752⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z7749 u28 28) u104 104),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,(R Z5012 u107 107)⟩,⟨⟨(R u71 Z745 71),Z6038,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1931 38),Z6895,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3574,(R (R (R Z5303 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,Z6280,Z1235,Z1235⟩,⟨(R Z2342 u111 111),(R Z7143 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R (R Z4191 u22 22) u90 90)⟩,⟨⟨Z436,Z5636,Z436,Z436⟩,⟨(R u63 Z1557 63),(R (R Z6550 u28 28) u104 104),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2953 121),(R (R Z7448 u28 28) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4632⟩,⟨⟨Z644,Z5821,Z644,Z644⟩,⟨Z1790,Z6779,Z1790,Z1790⟩,⟨Z3353,(R Z7801 u116 116),Z3353,Z3353⟩,(R (R Z5038 u53 53) u117 117)⟩,⟨⟨Z799,(R Z6082 u104 104),Z799,Z799⟩,⟨Z2035,Z6925,Z2035,Z2035⟩,Z3644,(R (R Z5354 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5419,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z6146,Z897,Z897⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6992 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3727⟩,⟨⟨(R Z295 u102 102),(R (R Z5547 u53 53) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1372,(R Z6344 u116 116),Z1372,Z1372⟩,⟨(R u47 Z2463 47),(R Z7213 u116 116),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z4340⟩,⟨⟨(R u76 Z525 76),(R (R Z5689 u53 53) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u88 Z1634 88),(R Z6636 u104 104),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7562 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4931 u22 22) u50 50)⟩,⟨⟨Z687,Z5968,Z687,Z687⟩,⟨Z1831,Z6849,Z1831,Z1831⟩,Z3428,(R Z5228 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5439 u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z6194 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2242,(R (R Z7029 u104 104) u116 116),Z2242,Z2242⟩,Z3823⟩,⟨⟨(R u71 Z329 71),(R (R Z5582 u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,(R Z6394 u116 116),Z1393,Z1393⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7283 u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R Z4435 u107 107)⟩,⟨⟨(R u76 Z587 76),Z5766,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1694 65),Z6714,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7650 u28 28) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4975 u53 53) u117 117)⟩,⟨⟨(R u7 Z713 7),Z6004,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6876 u104 104) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z3512,(R (R (R Z5273 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5476 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1105 88),Z6240,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2282,Z7070,Z2282,Z2282⟩,Z3880⟩,⟨⟨(R u1 Z389 1),(R Z5618 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1497,Z6472,Z1497,Z1497⟩,⟨(R u20 Z2686 20),(R Z7353 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4592 u107 107)⟩,⟨⟨Z621,(R Z5797 u107 107),Z621,Z621⟩,⟨(R Z1759 u102 102),(R Z6754 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z3320,(R Z7755 u28 28),Z3320,Z3320⟩,Z5019⟩,⟨⟨Z774,Z6046,Z774,Z774⟩,⟨(R u54 (R u38 Z1940 38) 54),Z6901,(R u54 (R u38 Z1940 38) 54),(R u54 (R u38 Z1940 38) 54)⟩,Z3591,(R (R (R Z5323 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5511,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u121 Z1274 121),Z6296,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2347 u111 111),(R Z7150 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R (R Z4219 u22 22) u107 107)⟩,⟨⟨(R u76 Z467 76),(R Z5663 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u63 Z1568 63),(R (R Z6564 u28 28) u116 116),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2957 121),(R Z7459 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4654⟩,⟨⟨Z650,(R (R Z5833 u53 53) u117 117),Z650,Z650⟩,⟨(R Z1815 u107 107),(R Z6788 u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3373,(R Z7818 u104 104),Z3373,Z3373⟩,(R Z5045 u50 50)⟩,⟨⟨Z808,(R Z6094 u116 116),Z808,Z808⟩,⟨Z2083,Z6933,Z2083,Z2083⟩,Z3656,(R Z5358 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5424,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z6154,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2180,(R Z6997 u28 28),Z2180,Z2180⟩,Z3750⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5555 u53 53) u107 107) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1376,(R Z6362 u28 28),Z1376,Z1376⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z7233 u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z4372⟩,⟨⟨(R u76 Z575 76),(R Z5696 u50 50),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u88 Z1643 88),(R Z6654 u104 104),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u57 Z3033 57),(R Z7589 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4944 u90 90)⟩,⟨⟨Z693,Z5976,Z693,Z693⟩,⟨Z1835,(R Z6854 u116 116),Z1835,Z1835⟩,Z3445,(R Z5235 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5447,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z980 20),Z6206,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2247,(R Z7051 u116 116),Z2247,Z2247⟩,Z3840⟩,⟨⟨(R u7 Z336 7),Z5591,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1439 76),(R Z6412 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2613,Z7295,Z2613,Z2613⟩,(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R u76 Z591 76),Z5772,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1701 65),Z6724,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7736 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4986⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z6014,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1908,Z6886,Z1908,Z1908⟩,Z3522,(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5482 u50 50),Z88,Z88⟩,⟨(R Z1127 u118 118),(R Z6254 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u76 Z2286 76),Z7075,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3886⟩,⟨⟨(R u65 Z418 65),(R Z5623 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R Z6486 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2941 57),(R Z7388 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4604 u107 107)⟩,⟨⟨Z628,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),Z628,Z628⟩,⟨(R Z1763 u102 102),(R Z6759 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z3328,(R (R Z7764 u28 28) u116 116),Z3328,Z3328⟩,(R (R (R Z5025 u53 53) u107 107) u117 117)⟩,⟨⟨(R u76 Z785 76),(R Z6064 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1984 7),(R Z6912 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3613,(R Z5340 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5515 u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1280 121),(R Z6310 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2386 126),(R Z7158 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z4236 u22 22)⟩,⟨⟨(R u76 Z479 76),(R (R Z5668 u53 53) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1582,Z6586,Z1582,Z1582⟩,⟨(R u121 Z2961 121),(R Z7477 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4666⟩,⟨⟨Z654,(R (R Z5843 u53 53) u117 117),Z654,Z654⟩,⟨Z1819,(R Z6801 u104 104),Z1819,Z1819⟩,⟨Z3384,(R Z7828 u116 116),Z3384,Z3384⟩,(R (R (R Z5199 u22 22) u90 90) u107 107)⟩,⟨⟨(R u1 Z823 1),Z6108,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2115 121),Z6938,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3690,(R (R Z5382 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5395 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z6122,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2131 u107 107),(R Z6961 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3708⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5523 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6324,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z7173,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,(R Z4284 u90 90)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5676 u53 53) u107 107) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6606,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7522 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4688 u50 50)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5864 u53 53) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1824,Z6822,Z1824,Z1824⟩,Z3412,(R Z5212 u22 22)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5431,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z924 20),Z6174,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2188,Z7016,Z2188,Z2188⟩,Z3757⟩,⟨⟨(R u71 Z318 71),Z5567,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1384,Z6374,Z1384,Z1384⟩,⟨Z2507,Z7258,Z2507,Z2507⟩,Z4392⟩,⟨⟨(R u76 Z580 76),(R (R Z5755 u50 50) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1663 1),(R Z6668 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7595 u28 28) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4959⟩,⟨⟨Z701,(R Z5990 u28 28),Z701,Z701⟩,⟨Z1842,(R Z6861 u116 116),Z1842,Z1842⟩,Z3469,(R Z5242 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1046 u22 22) u53 53),Z6218,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2256,Z7059,Z2256,Z2256⟩,Z3861⟩,⟨⟨(R u71 Z361 71),Z5609,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6434,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u119 Z2652 119),(R Z7302 u104 104),(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z4506⟩,⟨⟨(R u76 Z596 76),(R (R Z5784 u53 53) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1740,(R Z6738 u28 28),Z1740,Z1740⟩,⟨(R u126 Z3206 126),(R (R Z7743 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4997⟩,⟨⟨(R u71 Z736 71),Z6032,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u38 Z1925 38),Z6892,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3569,(R (R Z5298 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5490 u53 53) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z6274 u104 104),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u47 Z2310 47),(R Z7105 u116 116),(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u65 Z428 65),(R Z5632 u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1547 u90 90),(R Z6544 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2950 121),(R Z7413 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4623⟩,⟨⟨Z637,(R Z5817 u50 50),Z637,Z637⟩,⟨Z1773,Z6772,Z1773,Z1773⟩,⟨Z3341,(R (R Z7789 u104 104) u116 116),Z3341,Z3341⟩,Z5034⟩,⟨⟨(R u76 Z795 76),Z6076,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u71 Z2016 71),(R Z6922 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3619,(R Z5347 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5406 u50 50) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z6136,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6973,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3715⟩,⟨⟨(R Z268 u22 22),Z5530,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1364 u28 28),(R Z6332 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,Z7193,Z2454,Z2454⟩,Z4316⟩,⟨⟨Z519,Z5685,Z519,Z519⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6622 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3020 57),(R (R Z7529 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4922 u22 22)⟩,⟨⟨Z682,Z5962,Z682,Z682⟩,⟨Z1828,(R (R Z6843 u28 28) u104 104),Z1828,Z1828⟩,Z3424,(R (R (R Z5218 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z6182,Z958,Z958⟩,⟨(R u47 Z2207 47),Z7023,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3763⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5573 u50 50) u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,(R Z6384 u104 104),Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R Z7276 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4407 u53 53) u117 117)⟩,⟨⟨(R u76 Z584 76),Z5761,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1678 1),(R Z6694 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7616 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4964⟩,⟨⟨Z705,Z5998,Z705,Z705⟩,⟨Z1859,(R Z6869 u104 104),Z1859,Z1859⟩,Z3475,(R (R (R Z5254 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5473 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),Z6234,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2279,(R Z7066 u116 116),Z2279,Z2279⟩,Z3866⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z5613 u53 53) u117 117),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1487,(R Z6456 u28 28),Z1487,Z1487⟩,⟨(R Z2663 u116 116),Z7325,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4572⟩,⟨⟨Z609,(R (R (R Z5792 u53 53) u107 107) u117 117),Z609,Z609⟩,⟨Z1753,Z6744,Z1753,Z1753⟩,⟨Z3317,(R Z7750 u28 28),Z3317,Z3317⟩,Z5013⟩,⟨⟨(R u71 Z748 71),Z6040,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u54 (R u38 Z1934 38) 54),(R Z6896 u104 104),(R u54 (R u38 Z1934 38) 54),(R u54 (R u38 Z1934 38) 54)⟩,Z3575,(R Z5305 u22 22)⟩⟩,⟨⟨⟨Z141,Z5501,Z141,Z141⟩,⟨(R u57 Z1239 57),(R Z6286 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u111 111),Z7145,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R Z4195 u22 22)⟩,⟨⟨Z440,(R Z5638 u50 50),Z440,Z440⟩,⟨(R u63 Z1560 63),(R (R Z6552 u28 28) u104 104),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2954 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4635 u53 53) u117 117)⟩,⟨⟨Z646,(R (R (R Z5824 u50 50) u53 53) u117 117),Z646,Z646⟩,⟨Z1791,Z6780,Z1791,Z1791⟩,⟨Z3355,(R Z7808 u104 104),Z3355,Z3355⟩,Z5040⟩,⟨⟨Z800,(R Z6084 u104 104),Z800,Z800⟩,⟨(R u38 Z2041 38),Z6926,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3645,(R Z5355 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5421,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,Z6148,Z909,Z909⟩,⟨Z2167,(R Z6993 u28 28),Z2167,Z2167⟩,Z3729⟩,⟨⟨(R Z296 u102 102),(R Z5551 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1373,Z6352,Z1373,Z1373⟩,⟨Z2472,(R Z7217 u28 28),Z2472,Z2472⟩,Z4342⟩,⟨⟨(R Z545 u107 107),Z5691,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u88 Z1637 88),Z6638,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7569,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R (R Z4933 u22 22) u53 53) u117 117)⟩,⟨⟨Z689,Z5970,Z689,Z689⟩,⟨Z1832,Z6850,Z1832,Z1832⟩,Z3430,(R (R Z5229 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5441,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z6196 u28 28),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2243,(R Z7032 u116 116),Z2243,Z2243⟩,Z3830⟩,⟨⟨(R u71 Z331 71),Z5588,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1426 76),(R Z6396 u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7285 u104 104) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4440⟩,⟨⟨(R u76 Z588 76),(R Z5768 u50 50),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1695 65),Z6715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7676 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4977⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z6008,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6879 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z3517,(R Z5275 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5477 u53 53) u107 107) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1113 88),Z6242,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u76 Z2283 76),(R Z7072 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3881⟩,⟨⟨(R u1 Z392 1),(R (R Z5619 u50 50) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1498,(R Z6476 u104 104),Z1498,Z1498⟩,⟨(R u120 (R u119 Z2857 119) 120),(R (R Z7357 u28 28) u104 104),(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,(R Z4594 u107 107)⟩,⟨⟨Z623,(R (R (R Z5798 u53 53) u107 107) u117 117),Z623,Z623⟩,⟨(R Z1760 u102 102),Z6755,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z3322,(R (R Z7757 u28 28) u116 116),Z3322,Z3322⟩,(R Z5021 u107 107)⟩,⟨⟨(R Z779 u12 12),Z6052,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u54 (R u38 Z1943 38) 54),Z6904,(R u54 (R u38 Z1943 38) 54),(R u54 (R u38 Z1943 38) 54)⟩,Z3593,(R (R Z5331 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5512 u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u121 Z1276 121),Z6298,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),(R Z7153 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z4227 u22 22)⟩,⟨⟨(R u76 Z470 76),Z5665,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u63 Z1571 63),Z6576,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2958 121),(R Z7469 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4658 u53 53) u117 117)⟩,⟨⟨Z651,(R Z5838 u50 50),Z651,Z651⟩,⟨(R Z1816 u107 107),(R Z6791 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3375,(R Z7821 u116 116),Z3375,Z3375⟩,(R (R Z5047 u53 53) u117 117)⟩,⟨⟨Z811,(R Z6096 u116 116),Z811,Z811⟩,⟨(R u57 Z2086 57),Z6934,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3658,(R (R (R Z5359 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5425 u50 50),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6162 u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2183,(R (R Z6999 u28 28) u116 116),Z2183,Z2183⟩,Z3752⟩,⟨⟨(R u7 Z308 7),Z5559,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1377,(R Z6364 u28 28),Z1377,Z1377⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z7251 u28 28),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z4383⟩,⟨⟨(R u76 Z576 76),(R (R Z5698 u53 53) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u88 Z1646 88),(R Z6656 u104 104),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u57 Z3034 57),(R Z7590 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4948 u53 53) u90 90) u117 117)⟩,⟨⟨Z695,Z5978,Z695,Z695⟩,⟨Z1836,Z6856,Z1836,Z1836⟩,Z3449,(R (R Z5238 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5449,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z986 20),Z6208,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2248,Z7054,Z2248,Z2248⟩,Z3854⟩,⟨⟨(R u7 Z338 7),Z5593,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6416,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2623,(R Z7297 u28 28),Z2623,Z2623⟩,(R (R Z4456 u53 53) u117 117)⟩,⟨⟨(R u76 Z592 76),(R Z5774 u50 50),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1703 65),(R Z6726 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7737 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4987 u53 53) u117 117)⟩,⟨⟨(R u7 Z722 7),Z6016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6887,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3524,(R (R (R Z5288 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5484 u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z6256 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2287 76),(R Z7077 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z4067⟩,⟨⟨(R u65 Z421 65),Z5625,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),(R Z6488 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2945 57),(R (R Z7390 u104 104) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4606 u53 53) u107 107) u117 117)⟩,⟨⟨Z629,(R (R Z5805 u50 50) u107 107),Z629,Z629⟩,⟨(R Z1764 u102 102),(R Z6762 u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z3331,(R Z7777 u104 104),Z3331,Z3331⟩,(R Z5027 u107 107)⟩,⟨⟨Z787,Z6066,Z787,Z787⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z6915 u116 116),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,Z3614,(R Z5342 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5516,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1282 u90 90),(R Z6312 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2390 126),Z7159,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u76 Z481 76),Z5670,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1585,Z6588,Z1585,Z1585⟩,⟨(R u121 Z2962 121),(R Z7479 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4668⟩,⟨⟨Z657,Z5845,Z657,Z657⟩,⟨Z1820,(R Z6808 u28 28),Z1820,Z1820⟩,⟨Z3385,(R (R Z7835 u104 104) u116 116),Z3385,Z3385⟩,(R (R Z5200 u22 22) u90 90)⟩,⟨⟨(R u65 Z840 65),Z6112,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2117 121),Z6939,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3691,(R (R Z5383 u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25893 ok25893)
