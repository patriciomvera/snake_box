import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s38060 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740903416971292) (lf 972874287541846052) (lf 90117)) (node (lf 24741763391493) (lf 94563771777068) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933166964745) (lf 134702523547656) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696963152) (lf 101166882029576) (lf 24696963152) (lf 24696963152))) (node (node (lf 9740205152083120300038) (lf 1008906381149601846) (lf 972885283463430212) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 109958276907060) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 1130511268676403222) (lf 13893198023) (lf 13893198023)) (node (lf 7449862207) (lf 96766418747404) (lf 7449862207) (lf 7449862207))) (node (node (lf 5570207763) (lf 1035953267681312868) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 8265006138411358617658) (lf 16711688377) (lf 16711688377)) (node (lf 745557) (lf 1130525563401519142) (lf 745557) (lf 745557)) (node (lf 3227943) (lf 765693305882492948) (lf 3227943) (lf 3227943))) (node (node (lf 837755303000948874) (lf 85769021243420) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1153027620096901296) (lf 1026930673317609544) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13208400242012121219142) (lf 134705745281094) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 999881586957221910) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597573) (lf 102263909990440) (lf 828755801064947750) (lf 1597573)) (node (lf 1368103) (lf 864785692495446060) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 1130484879725854732) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056419) (lf 7305766411889671651336) (lf 2056419) (lf 2056419))) (node (node (lf 81000833945388945089052676) (lf 102261695397895) (lf 999903583229689918) (lf 81000833945388945089052676)) (node (lf 11879678096) (lf 123151745499188) (lf 11879678096) (lf 11879678096)) (node (lf 6107619411) (lf 1130511268944838682) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 972874285931233292) (lf 3293443) (lf 3293443))) (node (node (lf 10182981046450943836164) (lf 774704904928591900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 1008908577555529786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 16845832368) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375413) (lf 8781532965983954173972) (lf 3375413) (lf 3375413))) (node (node (lf 103364630364308) (lf 6040223784) (lf 103364630364308) (lf 103364630364308)) (node (lf 8338874188302428700867) (lf 123151745466452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1130534362850115672) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 101165405175834) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630585349) (lf 94567328546860) (lf 1071957877524906022) (lf 4630585349)) (node (lf 22542605918217) (lf 1116987273641639980) (lf 22542605918217) (lf 22542605918217)) (node (lf 927853687049044106) (lf 1130514566540247052) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974903) (lf 1044953869933281288) (lf 974903) (lf 974903))) (node (node (lf 385041) (lf 1026930675263766600) (lf 127558248497246) (lf 385041)) (node (lf 169328347856916) (lf 864791190053584950) (lf 169328347856916) (lf 169328347856916)) (node (lf 65426780905495) (lf 134703462531104) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260685) (lf 127552744718348) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 837755298638151708) (lf 10134659209) (lf 10134659209)) (node (lf 4362592311) (lf 105558888316992) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668568) (lf 134706147754094) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375425) (lf 96767089836054) (lf 3375425) (lf 3375425))) (node (node (lf 12819095707) (lf 105558753935400) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 136347495776340) (lf 112713432342661) (lf 112713432342661)) (node (lf 61030076604459) (lf 7231790284410349322248) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 107763951239200) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 102263909990452) (lf 891806190077001770) (lf 13221798021)) (node (lf 1417261) (lf 1116992771199516724) (lf 1417261) (lf 1417261)) (node (lf 129756131049668) (lf 1103490770289606676) (lf 129756131049668) (lf 129756131049668)) (node (lf 136904835801273) (lf 8191020978444014092300) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1695903) (lf 123154362794070) (lf 1044946177512521798) (lf 1695903)) (node (lf 135802102669463) (lf 1116992771199762486) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900403601495457864) (lf 1130514568150859812) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3277079) (lf 1044919785877618708) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 8486421093999130017820) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8265060189303468556360) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 1130525565012131902) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342663) (lf 1071953478404653078) (lf 3342663) (lf 3342663))) (node (node (lf 6644097059) (lf 7114227752) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 1035953265466703962) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927759) (lf 7453178234893030866952) (lf 7449927759) (lf 7449927759)) (node (lf 3416479) (lf 127556636950560) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 85770967351324) (lf 101166076264484) (lf 155655)) (node (lf 55528088969221) (lf 1116987273641361452) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933703852041) (lf 1130511267736879112) (lf 48933703852041) (lf 48933703852041)) (node (lf 974899) (lf 96766150705160) (lf 974899) (lf 974899))) (node (node (lf 1138699) (lf 100062672109575) (lf 972886382975057990) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1117004865827602484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 137998776270870) (lf 16040714439) (lf 16040714439)) (node (lf 210014103650366) (lf 76971182915596) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10403094675) (lf 774704900767809564) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 900822185827434554) (lf 34638576050203) (lf 34638576050203)) (node (lf 794701) (lf 138000521838634) (lf 794701) (lf 794701)) (node (lf 3408169) (lf 96766956011540) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236557) (lf 1035913683316555804) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 112156226519116) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 1130522267282505802) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211609) (lf 1044957169407737878) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597575) (lf 9328820264) (lf 96768163971110) (lf 1597575)) (node (lf 56628540153895) (lf 9150449846254446313516) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044953874296242312) (lf 134699569905676) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1859763) (lf 7453367386077380771848) (lf 1859763) (lf 1859763))) (node (node (lf 112710479126669) (lf 900825487650652224) (lf 127556503666756) (lf 112710479126669)) (node (lf 3691421747) (lf 123152416636980) (lf 3691421747) (lf 3691421747)) (node (lf 5704933445) (lf 137999044706330) (lf 5704933445) (lf 5704933445)) (node (lf 3482023) (lf 101164465651724) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 85767947190300) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559227) (lf 102261695660090) (lf 12953559227) (lf 12953559227)) (node (lf 123160269275294) (lf 138001864065092) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 8191246162823429537812) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 136347495333928) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 123151745499220) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 5460866824533992112136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 1044943975536443418) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483200005) (lf 900814492534374444) (lf 7969885243834116915238) (lf 2483200005)) (node (lf 58827026571307) (lf 8412724198492798189612) (lf 58827026571307) (lf 58827026571307)) (node (lf 113263322349706) (lf 1130534357749841932) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130791) (lf 666609712812425228) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 112159514902604) (lf 1044943977952362558) (lf 385055)) (node (lf 30239992635415) (lf 900819987072614454) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 16844980256) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 5682272796012252938260) (lf 3211535) (lf 3211535))) (node (node (lf 14563860617) (lf 864776895999770652) (lf 14563860617) (lf 14563860617)) (node (lf 4228341815) (lf 1035933474257272896) (lf 4228341815) (lf 4228341815)) (node (lf 17181712600) (lf 138002266783818) (lf 17181712600) (lf 17181712600)) (node (lf 3522881) (lf 792723704437309462) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 105560230330408) (lf 14966841503) (lf 14966841503)) (node (lf 918844288368394372) (lf 7114276950) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1630363545428901930) (lf 8191020976244990836744) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424627) (lf 15570698272) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 123154362794036) (lf 111063023878218) (lf 188423)) (node (lf 164929764360204) (lf 102261695397940) (lf 164929764360204) (lf 164929764360204)) (node (lf 129756131000460) (lf 134705744871444) (lf 129756131000460) (lf 129756131000460)) (node (lf 9187586568371679461560) (lf 675616912067182604) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214731789) (lf 126450683002891) (lf 1044953874094030918) (lf 2214731789)) (node (lf 105015642742935) (lf 1116992771199778870) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 1130496976098770982) (lf 15101272265) (lf 15101272265)) (node (lf 3195163) (lf 909808493555613716) (lf 3195163) (lf 3195163))) (node (node (lf 50029859659795) (lf 1008892084881096732) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115691421881) (lf 1008916274136907848) (lf 106115691421881) (lf 106115691421881)) (node (lf 125909316706469) (lf 1130512371275055172) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 127555698081814) (lf 3244363) (lf 3244363))) (node (node (lf 12013838499) (lf 125351037157416) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 136347495776346) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960551) (lf 891787497707929608) (lf 7449960551) (lf 7449960551)) (node (lf 3441023) (lf 15569911840) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 1008892087498440732) (lf 891802891542118436) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8412535047308448284716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 137997836746760) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 855785093397463048) (lf 2023669) (lf 2023669))) (node (node (lf 614411) (lf 918836587893719098) (lf 972888581998313546) (lf 614411)) (node (lf 4228243499) (lf 125351037141044) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 134700509429786) (lf 5436465225) (lf 5436465225)) (node (lf 141303889002688) (lf 747674509326467084) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013723795) (lf 85767544438812) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 8486421110491804434490) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 630813) (lf 1130512369530224682) (lf 630813) (lf 630813)) (node (lf 3195179) (lf 1071953478270435348) (lf 3195179) (lf 3195179))) (node (node (lf 18143888187405) (lf 94564040146984) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 112156226535500) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 1130534361910591562) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342681) (lf 101165404782618) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335443) (lf 125353386082344) (lf 855785095410728998) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 94563772039212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979623499) (lf 1130496974353940492) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 891787498379329544) (lf 2007269) (lf 2007269))) (node (node (lf 112711552835717) (lf 1035933476472012864) (lf 127556637884486) (lf 112711552835717)) (node (lf 3959873587) (lf 7379535399074901999670) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1130534358689366042) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 1044942875085275148) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856606773254) (lf 7527091322972686172188) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 1035930175990972474) (lf 12953559197) (lf 12953559197)) (node (lf 6510338137) (lf 138002266718282) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 972858889278717972) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 100061598367784) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 136347495645268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608659657) (lf 630578719991365640) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441003) (lf 90165322481696) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000343173) (lf 1026915279751708679) (lf 127554489548838) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1116987273641803820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 1130493676355878932) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 792714907673067532) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 123154362794068) (lf 1044943978355015748) (lf 1187979)) (node (lf 11437512780695877238806) (lf 8486421108292781178934) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348809) (lf 1130494776941264932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 675621313334919188) (lf 3326223) (lf 3326223))) (node (node (lf 14564139157) (lf 8486367050803601473564) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405495) (lf 1026926274868330560) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181492323) (lf 16846225592) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 792727002972241942) (lf 3227973) (lf 3227973))) (node (node (lf 10625756950164884652048) (lf 109958276907048) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026932878649892996) (lf 1117015860944044118) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906480301) (lf 828744803935240200) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 15570763808) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1237127) (lf 136348502523956) (lf 15570763952) (lf 1237127)) (node (lf 130304007577771) (lf 105558753935412) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 137998775877654) (lf 6376005711) (lf 6376005711)) (node (lf 2056381) (lf 675616915288408076) (lf 2056381) (lf 2056381))) (node (node (lf 5436088337) (lf 123154631229530) (lf 127556905467978) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 100062672404534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087627) (lf 138001058676774) (lf 6376087627) (lf 6376087627)) (node (lf 3178785) (lf 7305649324896429572116) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 1116978477548601372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744817) (lf 109957203279944) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041039229124) (lf 134705745264708) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211601) (lf 1044942875756363798) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 136347495645224) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 1130485978969063432) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449927759) (lf 1044925282630533128) (lf 7449927759) (lf 7449927759)) (node (lf 100064618266635) (lf 127558247759904) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 1106053) (lf 1116978478823964700) (lf 972867685371740196) (lf 1106053)) (node (lf 125355869642914) (lf 837764095804915756) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668906181) (lf 134705744773128) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007219) (lf 101164197216264) (lf 2007219) (lf 2007219))) (node (node (lf 1663115) (lf 1008908577555300359) (lf 127557845778520) (lf 1663115)) (node (lf 7449600047) (lf 123151745466420) (lf 7449600047) (lf 7449600047)) (node (lf 5436416017) (lf 1130496975293464602) (lf 5436416017) (lf 5436416017)) (node (lf 3219847) (lf 855780695619387404) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 774704901304713244) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 1008908577555513402) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 1130525563669954602) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391789) (lf 7305766418486741418004) (lf 3391789) (lf 3391789))) (node (node (lf 103914386186389) (lf 1116987273641295912) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161600707) (lf 1026932872340865100) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 138004682096720) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342687) (lf 101166882177050) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1089541) (lf 9329000488) (lf 101166210482214) (lf 1089541)) (node (lf 100066766635142) (lf 94565114216492) (lf 100066766635142) (lf 100066766635142)) (node (lf 99740291179273090748661770) (lf 1130507969470382092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 972852292208951304) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 109960223162440) (lf 15570763856) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 837769593363054646) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 16443113504) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 1044943974596919308) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 819740901202378780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 900825484362317888) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510223393) (lf 138003206242392) (lf 6510223393) (lf 6510223393)) (node (lf 3244351) (lf 1044953870738587668) (lf 3244351) (lf 3244351))) (node (node (lf 4228112407) (lf 102260353220648) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 1117015860944044116) (lf 112713432342723) (lf 112713432342723)) (node (lf 1117020816129425608) (lf 6124985639985762959368) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375473) (lf 91264834125856) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074117765) (lf 1116987274648551468) (lf 891809494651682858) (lf 11074117765)) (node (lf 94569476931722) (lf 100061598367796) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436448781) (lf 138000521658388) (lf 5436448781) (lf 5436448781)) (node (lf 25233924184) (lf 7305577262904345001996) (lf 25233924184) (lf 25233924184))) (node (node (lf 1302667) (lf 126450682986507) (lf 127556502814788) (lf 1302667)) (node (lf 105015777091735) (lf 100061598613558) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 138001058660388) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 828747003763834900) (lf 3277077) (lf 3277077))) (node (node (lf 118759605059732) (lf 900805693421453340) (lf 118759605059732) (lf 118759605059732)) (node (lf 105565935583414) (lf 8412724209487914467392) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504007363) (lf 1130512370872401982) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 891809493309505558) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 5772050472) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 1026943867054456922) (lf 47834058006599) (lf 47834058006599)) (node (lf 909419) (lf 7969669054559328321544) (lf 909419) (lf 909419)) (node (lf 3506553) (lf 127556502716448) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40134926016521) (lf 100064618512438) (lf 972881984928546878) (lf 40134926016521)) (node (lf 97318390243469) (lf 1035933474257109044) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 134701986791446) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 828747003226963980) (lf 2007277) (lf 2007277))) (node (node (lf 1204243) (lf 1026943869403299936) (lf 1071975465952673872) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1116992771199942710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 1130512369261789222) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326241) (lf 7305658332095684329492) (lf 3326241) (lf 3326241))) (node (node (lf 102814874558611) (lf 1116978477548617756) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595545776) (lf 1117002666804428872) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041038983332) (lf 134703462613062) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375445) (lf 8781541974282720559126) (lf 3375445) (lf 3375445))) (node (node (lf 29139809902627) (lf 1117018059967332392) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964805) (lf 1130494775062216712) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902862) (lf 1044926382142177288) (lf 16040902862) (lf 16040902862)) (node (lf 136348502523915) (lf 855780697230000164) (lf 136348502523915) (lf 136348502523915)))))) (node (node (node (node (node (lf 155653) (lf 837755301926486044) (lf 127555161325604) (lf 155653)) (node (lf 55528357437477) (lf 94564040212524) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 138001058430984) (lf 48933703852101) (lf 48933703852101)) (node (lf 24696963152) (lf 855780695350951944) (lf 24696963152) (lf 24696963152))) (node (node (lf 13490004101) (lf 1026920777309929479) (lf 127556503601220) (lf 13490004101)) (node (lf 6936768500368374268044) (lf 1117002666804314164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1103490770423824406) (lf 14966972619) (lf 14966972619)) (node (lf 210014640652382) (lf 855760899175350284) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1812127763) (lf 1117018060974129252) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 864793390150582330) (lf 136352328261814) (lf 136352328261814)) (node (lf 745549) (lf 138004279902246) (lf 745549) (lf 745549)) (node (lf 3260711) (lf 855780696156258324) (lf 3260711) (lf 3260711))) (node (node (lf 837756402512576650) (lf 1116978477548650524) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1597507) (lf 9150611991234194735176) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 138004280164422) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408215) (lf 127553415806998) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138823) (lf 109960223064104) (lf 101166882275366) (lf 1138823)) (node (lf 30239321546787) (lf 8265006130714777223212) (lf 30239321546787) (lf 30239321546787)) (node (lf 1044945627757707400) (lf 1130485979237498892) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056403) (lf 8191210127429340741640) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 102261695397899) (lf 127556101013566) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 7114276916) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839151171) (lf 1103490770692259866) (lf 5839151171) (lf 5839151171)) (node (lf 3318163) (lf 127555161128972) (lf 3318163) (lf 3318163))) (node (node (lf 10182981059645083369476) (lf 9150359765465805717532) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150619963546) (lf 102261695627322) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15034212558) (lf 134702926528574) (lf 15034212558) (lf 15034212558)) (node (lf 3391797) (lf 7453376399873705295892) (lf 3391797) (lf 3391797))) (node (node (lf 103364630364300) (lf 123151745187880) (lf 103364630364300) (lf 103364630364300)) (node (lf 1613893) (lf 125351037157460) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 138004280361054) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424613) (lf 127555698114586) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409392645) (lf 819749699509993516) (lf 8191210143922015158310) (lf 1409392645)) (node (lf 162730472685604) (lf 1008900880974168108) (lf 162730472685604) (lf 162730472685604)) (node (lf 927853687049044106) (lf 137998105182220) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798679) (lf 1044957168468213768) (lf 7986798679) (lf 7986798679))) (node (node (lf 647185) (lf 1035937874518523976) (lf 130857454469230) (lf 647185)) (node (lf 1387137825643986964) (lf 8265006136212335362102) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 138001997414432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293453) (lf 1071933684510752780) (lf 3293453) (lf 3293453))) (node (node (lf 12416376981) (lf 8412553052910864777244) (lf 12416376981) (lf 12416376981)) (node (lf 4362592303) (lf 105559156752448) (lf 4362592303) (lf 4362592303)) (node (lf 15101313240) (lf 138004682637422) (lf 15101313240) (lf 15101313240)) (node (lf 3408193) (lf 891795194289324054) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 105559156588584) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 123151745499222) (lf 125907571875973) (lf 125907571875973)) (node (lf 58830516477995) (lf 7305577260705321746440) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539313) (lf 108863462883360) (lf 3539313) (lf 3539313)))) (node (node (node (lf 7231862348606289805445) (lf 109960223064116) (lf 1044943976610185258) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 864793387331960884) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713499443340) (lf 1130512368053829652) (lf 112713499443340) (lf 112713499443340)) (node (lf 9445854497302812360920) (lf 1044916486805815308) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 927828394321723526) (lf 123151745466379) (lf 972886377069412422) (lf 927828394321723526)) (node (lf 105015642841255) (lf 100061598629942) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987498056) (lf 1130525563267301412) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293463) (lf 765693303332274196) (lf 3293463) (lf 3293463))) (node (node (lf 32437539397651) (lf 918820093004709916) (lf 32437539397651) (lf 32437539397651)) (node (lf 21475369022) (lf 9150503904843137646664) (lf 21475369022) (lf 21475369022)) (node (lf 1603336999258325028) (lf 138004280098878) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 891813891356016662) (lf 3457353) (lf 3457353))) (node (node (lf 3422904355) (lf 136347495596072) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 125351439925338) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 96766150311944) (lf 7449927727) (lf 7449927727)) (node (lf 3359103) (lf 1071965570347876384) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 85771235786780) (lf 127555698196516) (lf 155659)) (node (lf 29140078338053) (lf 819749695819005996) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101460473106039095364) (lf 1103490769484300296) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 811091) (lf 972874285662797832) (lf 811091) (lf 811091))) (node (node (lf 106507) (lf 100062672109579) (lf 127556637818950) (lf 106507)) (node (lf 8707709974640019669132) (lf 5772050484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 1130522263792844822) (lf 16040845519) (lf 16040845519)) (node (lf 17249018081) (lf 738667310071709708) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013707411) (lf 85765396955164) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 900822186095870010) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794653) (lf 138001058709546) (lf 794653) (lf 794653)) (node (lf 3457321) (lf 972874286468104212) (lf 3457321) (lf 3457321))) (node (node (lf 2214830107) (lf 819749693805658152) (lf 2214830107) (lf 2214830107)) (node (lf 5570617411) (lf 1008918473160163404) (lf 5570617411) (lf 5570617411)) (node (lf 135805726957799) (lf 1130525565817438282) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227993) (lf 1071984264730230806) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1204363) (lf 9060401192) (lf 972874287676063782) (lf 1204363)) (node (lf 56628540203047) (lf 900814489111822380) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 137998104789004) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7969876220142187741192) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 105562176651328) (lf 108863999836230) (lf 112711552868493)) (node (lf 3959857203) (lf 1117015860944044084) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1130522264061280282) (lf 46734814781461) (lf 46734814781461)) (node (lf 3514795) (lf 972878683977744396) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1026906483658752028) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 1116994970223067194) (lf 12685107373) (lf 12685107373)) (node (lf 123160269275294) (lf 134703463399494) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359031) (lf 1044943975133790228) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 918834384642424872) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 125351037190228) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266164902) (lf 828739306377019400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457383) (lf 1044953871141240858) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630683653) (lf 94567060373548) (lf 8191246172719034187814) (lf 4630683653)) (node (lf 58827831877675) (lf 1008900881645305900) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 1130485979774369812) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 6051198665889813790732) (lf 16712130743) (lf 16712130743))) (node (node (lf 647199) (lf 1117004866834595916) (lf 972881979022901310) (lf 647199)) (node (lf 34638307581975) (lf 918834385313693750) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 138003205521440) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 675621310113693716) (lf 3244303) (lf 3244303))) (node (node (lf 14564139159) (lf 864776896133988380) (lf 14564139159) (lf 14564139159)) (node (lf 4228341807) (lf 105560230494272) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 16845832272) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 1044925283570057238) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 1116998268757737512) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412634141899923931268) (lf 136347495645270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630361895557480490) (lf 1044916486537379848) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506547) (lf 130853695766560) (lf 3506547) (lf 3506547)))) (node (node (node (lf 319495) (lf 125351036878855) (lf 12349472848) (lf 319495)) (node (lf 97318390292645) (lf 1116994970222805044) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 138004279754772) (lf 1695823) (lf 1695823)) (node (lf 2056379) (lf 792716007184711692) (lf 2056379) (lf 2056379))) (node (node (lf 5435957261) (lf 7114244107) (lf 8781623065464292442182) (lf 5435957261)) (node (lf 135802505322647) (lf 1008906378532306998) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 134701986922534) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 81369229426708) (lf 3244315) (lf 3244315))) (node (node (lf 50031738740763) (lf 1026906483659014172) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421873) (lf 1026930672914825288) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307766132933) (lf 134703328395332) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260747) (lf 8191210135125922136086) (lf 3260747) (lf 3260747))) (node (node (lf 11476983971) (lf 7114244136) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 1130480481410842632) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076833871) (lf 74772159660040) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473791) (lf 130849266335776) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548883) (lf 1026906486276390940) (lf 7969885242734605287460) (lf 548883)) (node (lf 125905692565667) (lf 819749697295401004) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906183) (lf 1103500665089097736) (lf 128107668906183) (lf 128107668906183)) (node (lf 2056437) (lf 882806691161735176) (lf 2056437) (lf 2056437))) (node (node (lf 1155211) (lf 102263910203450) (lf 118759067680848) (lf 1155211)) (node (lf 7449468971) (lf 7114227764) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 137999044313114) (lf 5436448841) (lf 5436448841)) (node (lf 3162371) (lf 792727002301153292) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 85767947091996) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 918836585679126586) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 1130514568553513002) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 891813891221798932) (lf 3244331) (lf 3244331))) (node (node (lf 2214830101) (lf 1008900880973791272) (lf 2214830101) (lf 2214830101)) (node (lf 14161584323) (lf 1008918473160212556) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 138003205521488) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391835) (lf 855768595756744730) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 126452897726504) (lf 882806693175001126) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 94564040474668) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 134701986709516) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 7969885227341442498568) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 105562176831552) (lf 127556906319946) (lf 112711552966797)) (node (lf 12550856883) (lf 7527109351664846848054) (lf 12550856883) (lf 12550856883)) (node (lf 5704818709) (lf 137999715434528) (lf 5704818709) (lf 5704818709)) (node (lf 3227913) (lf 8781532961585907662860) (lf 3227913) (lf 3227913))) (node (node (lf 10256777031044682629126) (lf 819740899725983772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 1116994970223198266) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 16443113552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 999880487445594132) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 1026920777309929512) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 1026943867054456916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 5534689829625983565832) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457387) (lf 127554354970656) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074084997) (lf 1026915279751708683) (lf 8191327237512327004198) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 918834384642424884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 1130494775867523092) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161176) (lf 828743704692031500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187975) (lf 123154631229524) (lf 8781541999571487998020) (lf 1187975)) (node (lf 101717107957927) (lf 918834386655871030) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1130496975964553252) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 1044917586854330388) (lf 3178773) (lf 3178773))) (node (node (lf 14564139145) (lf 864776897476165660) (lf 14564139145) (lf 14564139145)) (node (lf 106115691405471) (lf 1008911876090445888) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504023779) (lf 138004682702958) (lf 15504023779) (lf 15504023779)) (node (lf 3260741) (lf 101166882144278) (lf 3260741) (lf 3260741))) (node (node (lf 10625756967207516225564) (lf 1117002666804314152) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630279) (lf 125351439925334) (lf 1630279) (lf 1630279)) (node (lf 130307430383788) (lf 7231799291609604079624) (lf 130307430383788) (lf 130307430383788)) (node (lf 3424633) (lf 891817184522125344) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 837769595577647158) (lf 130854233178222) (lf 1368199)) (node (lf 103915460059301) (lf 105558888153140) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 1130493676490096662) (lf 7449747535) (lf 7449747535)) (node (lf 2105589) (lf 1044917586317459468) (lf 2105589) (lf 2105589))) (node (node (lf 9731940489) (lf 126450683035659) (lf 1044953874362466378) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1116992771199811638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087579) (lf 1130507971215212582) (lf 6376087579) (lf 6376087579)) (node (lf 3211553) (lf 738671708118220820) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897477251082) (lf 85767947468828) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557171377) (lf 1008916274136924232) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041039229092) (lf 138004280148036) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244369) (lf 891795194960723990) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 1026943867054456872) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 1130488177992351752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958118) (lf 792724803009429512) (lf 1958118) (lf 1958118)) (node (lf 112159246352395) (lf 792724804888477732) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 1138821) (lf 9060122664) (lf 127554355331108) (lf 1138821)) (node (lf 1026915284114751620) (lf 9150422824656682041388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 138004279656456) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056439) (lf 972878683709308936) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 1026922978682372154) (lf 1071975470382039128) (lf 1155085)) (node (lf 106114751766673) (lf 125351037157428) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 138000521707546) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227907) (lf 882802293383659532) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122323) (lf 774704903452196892) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911211163) (lf 102261695610938) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338135) (lf 138004279935018) (lf 6510338135) (lf 6510338135)) (node (lf 3440941) (lf 7305793440084505690132) (lf 3440941) (lf 3440941))) (node (node (lf 103914386186381) (lf 100059182432296) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 9150611993433217990732) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 1130525566756962392) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 891809493577941018) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 136347495235591) (lf 972878685722574886) (lf 872488965)) (node (lf 126455045701766) (lf 1116987273641623596) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291233317385855918090) (lf 1130511268005314572) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147447) (lf 999873890375827464) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980976582794) (lf 109960223178824) (lf 999917876880851032) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 9150422830154240180278) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 16845766688) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 8781541968785162420236) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 7527109337371195686940) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244527) (lf 918839882737614912) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287299617) (lf 138003608895582) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 1044957169273520148) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 102260621656104) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 125351439925332) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080093896) (lf 792714907404632072) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408241) (lf 96768432095264) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221601413) (lf 1116987273641295883) (lf 972874287944499242) (lf 13221601413)) (node (lf 102266125508746) (lf 1008906378532012084) (lf 102266125508746) (lf 102266125508746)) (node (lf 112713566560397) (lf 1130507970007253012) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775325369) (lf 7453151215494289850380) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695883) (lf 136348502523988) (lf 1071964470836330564) (lf 1695883)) (node (lf 135802505339063) (lf 1008906378532257846) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 1130507971080994852) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 7010456383720266088468) (lf 3162391) (lf 3162391))) (node (node (lf 972878684649324680) (lf 918820091528314908) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105565935583390) (lf 8486511185782886891584) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504007331) (lf 1130514569895690302) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 96767090229270) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 6040485928) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1035951066443415642) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960527) (lf 8191029983444245594120) (lf 7449960527) (lf 7449960527)) (node (lf 3539321) (lf 1071964470836232224) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740061023700435124228) (lf 100064886947894) (lf 127556100948030) (lf 9740061023700435124228)) (node (lf 130304007577765) (lf 105560230330420) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 138000521674774) (lf 6375989319) (lf 6375989319)) (node (lf 2007229) (lf 7010456379322219577356) (lf 2007229) (lf 2007229))) (node (node (lf 1543675923) (lf 1035951068658057312) (lf 127558247759952) (lf 1543675923)) (node (lf 12953526455) (lf 7527136375461634375738) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 1130514568285077542) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 747678907372978196) (lf 3195173) (lf 3195173))) (node (node (lf 6862900449933387776138) (lf 1008892084881145884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231151800) (lf 109958277054536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 138001997496390) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 909809593470238742) (lf 3391829) (lf 3391829))) (node (node (lf 55528088969251) (lf 819749693805723692) (lf 55528088969251) (lf 55528088969251)) (node (lf 40136939708425) (lf 1130496974085505032) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040902862) (lf 828755799051681800) (lf 16040902862) (lf 16040902862)) (node (lf 85771235426332) (lf 882802294994272292) (lf 85771235426332) (lf 85771235426332)))))) (node (node (node (node (node (lf 286725) (lf 900805696441352220) (lf 1071953479344177188) (lf 286725)) (node (lf 29139809902597) (lf 1008900880973856812) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120437257) (lf 1130507969201946632) (lf 44535120437257) (lf 44535120437257)) (node (lf 3014736) (lf 882802293115224072) (lf 3014736) (lf 3014736))) (node (node (lf 13490069641) (lf 1026920779659116598) (lf 909835988191756358) (lf 13490069641)) (node (lf 8707709976289488486564) (lf 112155823800372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 1130512368188047382) (lf 16040714443) (lf 16040714443)) (node (lf 210014640652350) (lf 891789696731185164) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3422773267) (lf 1117019160485757030) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 9150449853951027707962) (lf 1531963) (lf 1531963)) (node (lf 745501) (lf 1130534359494672422) (lf 745501) (lf 745501)) (node (lf 3309863) (lf 882802293920530452) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 9150593952646429409308) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1035937872572366920) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 1130534361642156102) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490135) (lf 1044953870872805398) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204359) (lf 112159246352424) (lf 882802295128490022) (lf 1204359)) (node (lf 30239724216359) (lf 8412580083304722071596) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262138234951729288) (lf 1103466580496564236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2056371) (lf 1044939576281907208) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017453136398098442) (lf 102263910383674) (lf 891820490707484740) (lf 81000834017453136398098442)) (node (lf 12886352016) (lf 136347495645236) (lf 12886352016) (lf 12886352016)) (node (lf 5839151123) (lf 1130512368456482842) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 1071953477733564428) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 864776894657495068) (lf 10537312403) (lf 10537312403)) (node (lf 9224218816401005428890) (lf 1008908577555562554) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160269275294) (lf 138001461411902) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 891794095449096212) (lf 3424565) (lf 3424565))) (node (node (lf 846763051944411276) (lf 125351036878888) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 42336097181763) (lf 7114244180) (lf 42336097181763) (lf 42336097181763)) (node (lf 9076870068535266394278) (lf 1130534363252768862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457381) (lf 7305793443383040573466) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 837764092583575559) (lf 882796791798988838) (lf 2483134469)) (node (lf 162730472669192) (lf 94565114265644) (lf 162730472669192) (lf 162730472669192)) (node (lf 113263389532298) (lf 1103500665357533196) (lf 113263389532298) (lf 113263389532298)) (node (lf 7986798647) (lf 5534689831825006821388) (lf 7986798647) (lf 7986798647))) (node (node (lf 385035) (lf 109960223342664) (lf 7305793463174249873470) (lf 385035)) (node (lf 169328347742228) (lf 864791191127326774) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151126) (lf 138002265882656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 1044953870201716748) (lf 3326221) (lf 3326221))) (node (node (lf 14563860629) (lf 837755299711893532) (lf 14563860629) (lf 14563860629)) (node (lf 4362592287) (lf 1008911876090396736) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668568) (lf 138001461477438) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440961) (lf 127553415413782) (lf 3440961) (lf 3440961))) (node (node (lf 12819095703) (lf 1008911876090232872) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 125351037190230) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 7453151213295266594824) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359091) (lf 11811815456) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1105927) (lf 9060384820) (lf 107764488994884) (lf 1105927)) (node (lf 164929764409380) (lf 102260219002932) (lf 164929764409380) (lf 164929764409380)) (node (lf 129756131049612) (lf 1130514567077117972) (lf 129756131049612) (lf 129756131049612)) (node (lf 9445854497302812360888) (lf 8781316788803793485836) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187857) (lf 125353386082390) (lf 999907975236288582) (lf 1187857)) (node (lf 105015642841239) (lf 1008906378532274230) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987481672) (lf 134705745002532) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326231) (lf 855765297221861396) (lf 3326231) (lf 3326231))) (node (node (lf 50029725442067) (lf 85767679016988) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223028256) (lf 109956934828104) (lf 175926223028256) (lf 175926223028256)) (node (lf 195719848296484) (lf 1130534361105285182) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162443) (lf 101165136740374) (lf 3162443) (lf 3162443))) (node (node (lf 11208532131) (lf 6040502312) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 1117018059967332442) (lf 113812943986883) (lf 113812943986883)) (node (lf 909391) (lf 101164196823048) (lf 909391) (lf 909391)) (node (lf 3383707) (lf 118753162035232) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 85770967367708) (lf 7305766427282834440228) (lf 286731)) (node (lf 55528894341157) (lf 819749696221659180) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 1130512367248523272) (lf 119310502125765) (lf 119310502125765)) (node (lf 811059) (lf 127555161096200) (lf 811059) (lf 811059))) (node (node (lf 221195) (lf 100064887128118) (lf 1071965574777389126) (lf 221195)) (node (lf 8707709976289488437388) (lf 6040485940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978770998051014) (lf 1130525562327777302) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17249018049) (lf 1044925282898968588) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161191059) (lf 864776894657396764) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629402) (lf 900822187169611834) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 696397) (lf 1130507971483648042) (lf 696397) (lf 696397)) (node (lf 3522857) (lf 999895884232376340) (lf 3522857) (lf 3522857))) (node (node (lf 15944730714125) (lf 864785690750451752) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 112157300260940) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777095) (lf 134705745313866) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277145) (lf 747682203089240090) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335435) (lf 123154362794024) (lf 127555161341990) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 900814489246040108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50032947060803) (lf 1130493675819008012) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 1044942874816839688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293049477) (lf 105562176667712) (lf 972886383511928902) (lf 95118293049477)) (node (lf 3557187619) (lf 1117018059967332404) (lf 3557187619) (lf 3557187619)) (node (lf 5973385285) (lf 1130525562596212762) (lf 5973385285) (lf 5973385285)) (node (lf 3383707) (lf 127555697999884) (lf 3383707) (lf 3383707))) (node (node (lf 47830836371475) (lf 85769020932124) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685107357) (lf 1008908578226700346) (lf 12685107357) (lf 12685107357)) (node (lf 14966964382) (lf 138001998282822) (lf 14966964382) (lf 14966964382)) (node (lf 3424567) (lf 8781541973183208931348) (lf 3424567) (lf 3424567))) (node (node (lf 2214846487) (lf 100061195714600) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 126450683035732) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 7231754255613330292744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359083) (lf 96768029392928) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630814725) (lf 94567328809004) (lf 1044943976341749798) (lf 4630814725)) (node (lf 58827831894059) (lf 1026915280154820652) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 1130488178797658132) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 9060401236) (lf 1044953873557159998) (lf 647215)) (node (lf 65424633159703) (lf 918834385582129206) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 138003608223776) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 792716007721582612) (lf 3260687) (lf 3260687))) (node (node (lf 12416360585) (lf 864776896402423836) (lf 12416360585) (lf 12416360585)) (node (lf 4228341791) (lf 1116998268757901376) (lf 4228341791) (lf 4228341791)) (node (lf 7181475939) (lf 138003608961118) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 792724803948953622) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293661) (lf 109956800512040) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026930679425286276) (lf 1026943867054456918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676941) (lf 8781316786604770230280) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 108863999754272) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 125351036878859) (lf 118759605272664) (lf 581639)) (node (lf 103915728511147) (lf 900825483422728244) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 1130534358286712852) (lf 5436465227) (lf 5436465227)) (node (lf 2105595) (lf 7231799293808627335180) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 136348502523990) (lf 1044957172628963398) (lf 2214731785)) (node (lf 135801968320663) (lf 1026920777310224438) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885001) (lf 138000521805862) (lf 16711885001) (lf 16711885001)) (node (lf 3277083) (lf 1071938082556870676) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 1035913683047972892) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389105) (lf 109958277005384) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 138001863278660) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342667) (lf 7453367393773962166294) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 123151745499176) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 1103463281693196296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960527) (lf 972852292208558088) (lf 7449960527) (lf 7449960527)) (node (lf 3539327) (lf 127557845057568) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548899) (lf 85771235967004) (lf 1044943976207532068) (lf 548899)) (node (lf 125905692565637) (lf 837764094328520748) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125705) (lf 1130522262853320712) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007267) (lf 891813890416492552) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 102263641817146) (lf 15570698320) (lf 1269899)) (node (lf 4228243495) (lf 136347495596084) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 1130493676758532122) (lf 6510223437) (lf 6510223437)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 1026906483658653724) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 102260353433658) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 138000118448170) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 101165002522644) (lf 3260715) (lf 3260715))) (node (node (lf 1946329101) (lf 1026915279751708712) (lf 1946329101) (lf 1946329101)) (node (lf 15235326147) (lf 112157300310092) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 138003608223824) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 891797393312579610) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 126453166161960) (lf 891813892429758502) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1008900880974118956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 138000521592844) (lf 58829979607107) (lf 58829979607107)) (node (lf 991351) (lf 1044943974328483848) (lf 991351) (lf 991351))) (node (node (lf 6346382602072256233604) (lf 105560230330379) (lf 118759604551760) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 837769592289312822) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 137999849668640) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260681) (lf 891789697402585100) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044238822162438) (lf 819740900128636956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864795044787617948) (lf 7527172407557188288576) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690018337) (lf 16845766736) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 127553281589268) (lf 3473723) (lf 3473723))) (node (node (lf 4228112411) (lf 100062672109608) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 1035951066443415636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835899593) (lf 666607513789169672) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539307) (lf 101166210138144) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221568645) (lf 1035922481355735084) (lf 101166882308138) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 100061195714612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448837) (lf 1130496974890811412) (lf 5436448837) (lf 5436448837)) (node (lf 25233924214) (lf 7010429357724455305228) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302673) (lf 125353386082388) (lf 1044946177378304068) (lf 1302673)) (node (lf 101717107957911) (lf 9150503894947532996662) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 134701986906148) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 6125012668180596998164) (lf 3195157) (lf 3195157))) (node (node (lf 101165137297544) (lf 7527172387765978988572) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015911309471) (lf 105560230543424) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 1130511271360757822) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 855780696290476054) (lf 3342661) (lf 3342661))) (node (node (lf 10625756967207516225552) (lf 112155823800360) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47833655337027) (lf 126450951569494) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 891820483057057824) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 891817191635730494) (lf 1630343)) (node (lf 95119232770189) (lf 1008911876090232884) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1130494776001740822) (lf 5302214727) (lf 5302214727)) (node (lf 2105581) (lf 6125012663782550487052) (lf 2105581) (lf 2105581))) (node (node (lf 11879456909) (lf 7114276875) (lf 999917870841004112) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 1008906379203444790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107521051) (lf 1130511269750145062) (lf 6107521051) (lf 6107521051)) (node (lf 3244321) (lf 1044925283435839508) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 1008892084881113116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 1026930672914841672) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003056068993060733092) (lf 1130534361507938372) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260753) (lf 7969885235038023893014) (lf 3260753) (lf 3260753))) (node (node (lf 8338730055520019054755) (lf 123152416636968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 137997836353544) (lf 1646665) (lf 1646665)) (node (lf 16040902862) (lf 828753600028393480) (lf 16040902862) (lf 16040902862)) (node (lf 9060401163) (lf 828753601907441700) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1204357) (lf 100064618266664) (lf 8191327236412815376420) (lf 1204357)) (node (lf 125355399856260) (lf 864785692092792876) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595131529) (lf 1130534357481406472) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023651) (lf 999900281473581064) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 1026922978950807610) (lf 127558248431710) (lf 42334217805837)) (node (lf 105564995944592) (lf 7114244148) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839167571) (lf 138001058578458) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 891809492638416908) (lf 3252619) (lf 3252619))) (node (node (lf 46732801187861) (lf 774704903854850076) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 1116994970223018042) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087639) (lf 1130534359763107882) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 882786896194338836) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 105557411659816) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 1117004865827848268) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 134705745428568) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 972874286870757402) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 136348502523944) (lf 999900283486847014) (lf 1409359877)) (node (lf 1035927981061849222) (lf 94564040491052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1103490769752735756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974951) (lf 127552476282888) (lf 974951) (lf 974951))) (node (node (lf 7527046286980775231620) (lf 109960223211592) (lf 127557845844056) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 7527136373262611120182) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 16845832224) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 972854491232206860) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488019) (lf 837755298235498524) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592315) (lf 8265060184905422045248) (lf 4362592315) (lf 4362592315)) (node (lf 12986944728738332016672) (lf 16443572400) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309887) (lf 693636808134836246) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 102261695397928) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 1117018059967332436) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080077512) (lf 828743704423596040) (lf 136355080077512) (lf 136355080077512)) (node (lf 3441009) (lf 891806189405683744) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 127555161374762) (lf 11074183301)) (node (lf 837764100167843978) (lf 1026920777309929524) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871693) (lf 1103489670777962516) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303956185305) (lf 666609716033650700) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1302663) (lf 136347495596043) (lf 1044953873959813188) (lf 1302663)) (node (lf 101717107859607) (lf 1026920777310175286) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 1130511269615927332) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 7305604288900155785236) (lf 3211543) (lf 3211543))) (node (node (lf 118759605059720) (lf 918820091930968092) (lf 118759605059720) (lf 118759605059720)) (node (lf 105565935550622) (lf 1008911876761583680) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 138001460625470) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 972874286602321942) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 123151745450024) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 123152416637018) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960495) (lf 792718205939564552) (lf 7449960495) (lf 7449960495)) (node (lf 3187075) (lf 108857020432416) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205138888510980100) (lf 100064618528822) (lf 891820490170613828) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1116998268757737524) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 138001058545686) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 7305604284502109274124) (lf 1941693) (lf 1941693))) (node (node (lf 1812111379) (lf 123154362876000) (lf 1044957173836922968) (lf 1812111379)) (node (lf 136902151184567) (lf 864793388674187322) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287405265141786) (lf 137999850012710) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309861) (lf 792727002838024212) (lf 3309861) (lf 3309861))) (node (node (lf 711654513434574986) (lf 1026906483659063324) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027620231151792) (lf 1117002666804461640) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029808365639) (lf 1130522267014070342) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473749) (lf 1044946174291296278) (lf 3473749) (lf 3473749))) (node (node (lf 55528894275619) (lf 864785690750517292) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852103) (lf 134701986676744) (lf 48933703852103) (lf 48933703852103)) (node (lf 24696963152) (lf 7231889363602151653384) (lf 24696963152) (lf 24696963152)) (node (lf 774704907143184412) (lf 891809494249029668) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 548869) (lf 918820095219302428) (lf 891813892295540772) (lf 548869)) (node (lf 55528894308389) (lf 1026915279751774252) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166948361) (lf 1103489669972656136) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 891809492369981448) (lf 974947) (lf 974947))) (node (node (lf 900799099506311300) (lf 1035927978913873974) (lf 108863462965318) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 112156226453556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 1130514567211335702) (lf 14966972615) (lf 14966972615)) (node (lf 210014640521278) (lf 909804095509102604) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10134659219) (lf 136348770959466) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 900822185693216826) (lf 34638576115755) (lf 34638576115755)) (node (lf 794709) (lf 134701986955306) (lf 794709) (lf 794709)) (node (lf 3326247) (lf 891809493175287828) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 1026906484061798428) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 1117002666804592712) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 138002265931850) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178841) (lf 8781623039076013375510) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335431) (lf 9060384808) (lf 891809494383247398) (lf 1335431)) (node (lf 56628003282983) (lf 864785693569187884) (lf 56628003282983) (lf 56628003282983)) (node (lf 1044953874296258696) (lf 1130488178260787212) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1859795) (lf 7305793433487435923464) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 1116994971229945914) (lf 107764488208452) (lf 95118293082253)) (node (lf 1466419) (lf 1026943867054456884) (lf 1466419) (lf 1466419)) (node (lf 14161559698) (lf 1130514567479771162) (lf 14161559698) (lf 14161559698)) (node (lf 3449251) (lf 891813890684928012) (lf 3449251) (lf 3449251))) (node (node (lf 10537312389) (lf 85767544537116) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 1035930175722438714) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15034212510) (lf 134703329181764) (lf 15034212510) (lf 15034212510)) (node (lf 3473717) (lf 7969885233938512265236) (lf 3473717) (lf 3473717))) (node (node (lf 103364630315148) (lf 7113965608) (lf 103364630315148) (lf 103364630315148)) (node (lf 46734143692867) (lf 136347495612500) (lf 46734143692867) (lf 46734143692867)) (node (lf 8781695141208057757862) (lf 138004683096174) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539301) (lf 891797393983979546) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630618117) (lf 837764098019508268) (lf 891803991053746214) (lf 4630618117)) (node (lf 1400875) (lf 1116987273641672748) (lf 1400875) (lf 1400875)) (node (lf 112163810721930) (lf 1130525561656688652) (lf 112163810721930) (lf 112163810721930)) (node (lf 7986667575) (lf 5682263784414951669772) (lf 7986667575) (lf 7986667575))) (node (node (lf 385031) (lf 1117002667811340360) (lf 891817185193279550) (lf 385031)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 16442327072) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 1044957168736649228) (lf 3162383) (lf 3162383))) (node (node (lf 12416376969) (lf 7527136358968959959068) (lf 12416376969) (lf 12416376969)) (node (lf 34638576148527) (lf 1026926274868314176) (lf 34638576148527) (lf 34638576148527)) (node (lf 17181712606) (lf 138001998348358) (lf 17181712606) (lf 17181712606)) (node (lf 3473729) (lf 6125057705276382412822) (lf 3473729) (lf 3473729))) (node (node (lf 14966579351) (lf 1026926274868150312) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878649893058) (lf 126450683035734) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1630363545429098538) (lf 666607517010395144) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391859) (lf 118759067680800) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73735) (lf 9060401204) (lf 108864000622662) (lf 73735)) (node (lf 164929764409356) (lf 1008908577555300404) (lf 164929764409356) (lf 164929764409356)) (node (lf 1062962225558880396) (lf 1130525562193559572) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445854497302812229816) (lf 5682272791614206427148) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1140957193) (lf 126452897726550) (lf 127556637032518) (lf 1140957193)) (node (lf 100617327796375) (lf 100062672371766) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 1130534359360454692) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162395) (lf 891794094777696276) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 85767947452444) (lf 50031738724379) (lf 50031738724379)) (node (lf 21475368992) (lf 109957203263560) (lf 21475368992) (lf 21475368992)) (node (lf 128108474425541) (lf 1103490773510832196) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 999900282413105174) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 123151745466408) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 126450951569498) (lf 127007083520195) (lf 127007083520195)) (node (lf 909359) (lf 882780298318970888) (lf 909359) (lf 909359)) (node (lf 3408255) (lf 122052099571744) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 85771235835932) (lf 1044942876695887908) (lf 548875)) (node (lf 88253503491431971867082756) (lf 8264961094718503436332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 1130514566271811592) (lf 128106595147973) (lf 128106595147973)) (node (lf 1666396739890462770) (lf 1071953477465128968) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 352267) (lf 900822189115768890) (lf 111062486220874) (lf 352267)) (node (lf 3154468903) (lf 123151745450036) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 1130534358420930582) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248821441) (lf 828753600296828940) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403111059) (lf 918820090991149084) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814563866) (lf 918836584605384762) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 696349) (lf 1130511270018580522) (lf 696349) (lf 696349)) (node (lf 3162411) (lf 127555161194516) (lf 3162411) (lf 3162411))) (node (node (lf 1946378261) (lf 94563637493800) (lf 1946378261) (lf 1946378261)) (node (lf 13356277955) (lf 1117004865827668044) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 138004280197194) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293529) (lf 765696601867157530) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1597579) (lf 125351036780551) (lf 1071953479478394918) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 9150503889449974857772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829040083011) (lf 1130494775330652172) (lf 58829040083011) (lf 58829040083011)) (node (lf 2040053) (lf 8781532959386884407304) (lf 2040053) (lf 2040053))) (node (node (lf 112710479093893) (lf 1008911878707740736) (lf 999907981276201030) (lf 112710479093893)) (node (lf 3557187603) (lf 136347495776308) (lf 3557187603) (lf 3557187603)) (node (lf 5973385237) (lf 138004279803930) (lf 5973385237) (lf 5973385237)) (node (lf 3178761) (lf 882782498147827724) (lf 3178761) (lf 3178761))) (node (node (lf 47832447049751) (lf 1116978477548339228) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 1026922976736215098) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 134703731834954) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 909808493958610964) (lf 3359035) (lf 3359035))) (node (node (lf 4228128799) (lf 100061329932328) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 7114276948) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835916005) (lf 7305541231908302716936) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391851) (lf 891802890870751264) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9463472261) (lf 94567328825388) (lf 972868784883367974) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 9150611975841031946284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448843) (lf 137998641659924) (lf 5436448843) (lf 5436448843)) (node (lf 136356019617974) (lf 6272559594774731063308) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 81605370723245044590002182) (lf 9060434004) (lf 7969885260326791331908) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 8412634131997808754742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 138004682096672) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 7305586274501646270484) (lf 3293455) (lf 3293455))) (node (node (lf 14563844233) (lf 8412580074508629049372) (lf 14563844233) (lf 14563844233)) (node (lf 96111964126363120197550110) (lf 1008911876090413120) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778806307) (lf 16443572408) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 828753600967917590) (lf 3195205) (lf 3195205))) (node (node (lf 10625612834976808796176) (lf 109956934729768) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026932878448541828) (lf 123152416637014) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 792716006916276232) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 12348686368) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122439) (lf 126452897726516) (lf 122058140155998) (lf 1122439)) (node (lf 97318390292621) (lf 918839882200645684) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1130488178931875862) (lf 5436465223) (lf 5436465223)) (node (lf 2056429) (lf 7453160222693544607756) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 123154362794074) (lf 1071984267951456326) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 1035927976699183158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007624) (lf 134702523793446) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326235) (lf 792723704303091732) (lf 3326235) (lf 3326235))) (node (node (lf 85231410240267290920763402) (lf 85769021194268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744825) (lf 1117002666804412488) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307497435301) (lf 1130525565414785092) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178833) (lf 882787995705966614) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 7114276904) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 1130484879457419272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960495) (lf 792723703497785352) (lf 7449960495) (lf 7449960495)) (node (lf 85770966892555) (lf 1071975465952673824) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478555529244) (lf 1044946175230820388) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 837764094731173932) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147913) (lf 1130525561388253192) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007251) (lf 909828288926007304) (lf 2007251) (lf 2007251))) (node (node (lf 1400971) (lf 102263910252602) (lf 999917876343980120) (lf 1400971)) (node (lf 7449468967) (lf 6040502324) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 1130494776270176282) (lf 6510223433) (lf 6510223433)) (node (lf 3195139) (lf 101166882062348) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 85769020833820) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 102260621869114) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338139) (lf 1130522265135022122) (lf 6510338139) (lf 6510338139)) (node (lf 3309867) (lf 127555698065428) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 94565113888808) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1117004865827717196) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 16443572304) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 9060565032) (lf 909828290939273254) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1026915279752036396) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 138001058463756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 8191264170624869285896) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 1116998269764829248) (lf 122058139484240) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 8486340043499488362550) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 138000118136864) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 7969885229540465754124) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044239291965446) (lf 8412535038512355262492) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 900825484228100160) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 134704671359064) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 1071938082557263892) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 102260219002920) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115943860034904068) (lf 123152416637012) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136355080093924) (lf 6051198663690790535176) (lf 136355080093924) (lf 136355080093924)) (node (lf 3285391) (lf 891803990382395424) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 1116987273641295879) (lf 855780697632653354) (lf 10000375941)) (node (lf 102815948431523) (lf 100061329932340) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 134701986775060) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161176) (lf 7231790286609372577804) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695889) (lf 126452897726548) (lf 972885277557784644) (lf 1695889)) (node (lf 105015777091751) (lf 100061330178102) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 138000521789476) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 6272586620770541846548) (lf 3227925) (lf 3227925))) (node (node (lf 118757323341960) (lf 900805693018800156) (lf 118757323341960) (lf 118757323341960)) (node (lf 864796144299327646) (lf 1116998268757950528) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789603) (lf 1103490773108179006) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 882802294054748182) (lf 3162439) (lf 3162439))) (node (node (lf 10625756967207516209168) (lf 1117004865827602472) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56629748359235) (lf 136347495776342) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449960551) (lf 675614716265152520) (lf 7449960551) (lf 7449960551)) (node (lf 3473785) (lf 107757508788256) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 918834388870463542) (lf 104465416454206) (lf 1122313)) (node (lf 130303739125925) (lf 1026926274868150324) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 1130496975025029142) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 6272586616372495335436) (lf 2105533) (lf 2105533))) (node (node (lf 11879456905) (lf 136347495645195) (lf 127557845057616) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 1035927976967716918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905995) (lf 1103490771497566246) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277089) (lf 828753600833699860) (lf 3277089) (lf 3277089))) (node (node (lf 102815008792731) (lf 85769021210652) (lf 102815008792731) (lf 102815008792731)) (node (lf 869299194305118384) (lf 109958277021768) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074083391570215076) (lf 1130514570432561222) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 1044943975268007958) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 125351439925288) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1130493675550572552) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958094) (lf 7305658325498614562824) (lf 1958094) (lf 1958094)) (node (lf 123154362793995) (lf 101166882258980) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1335429) (lf 102263641554984) (lf 1071984265669754916) (lf 1335429)) (node (lf 125355869642884) (lf 864785692227010604) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107668906121) (lf 1103463281961631756) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023603) (lf 127555697967112) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 1035930177937129530) (lf 130857454403694) (lf 80999653353768227677749252)) (node (lf 12886352044) (lf 136347495612468) (lf 12886352044) (lf 12886352044)) (node (lf 6107603027) (lf 1130507970409906202) (lf 6107603027) (lf 6107603027)) (node (lf 3285391) (lf 96766419140620) (lf 3285391) (lf 3285391))) (node (node (lf 10182836931262867980292) (lf 8412490002516081475612) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029098) (lf 102260621885498) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087631) (lf 16443179184) (lf 6376087631) (lf 6376087631)) (node (lf 3522861) (lf 1044942875622146068) (lf 3522861) (lf 3522861))) (node (node (lf 86321998758028) (lf 5771788328) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 6040502356) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 138004280311896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 891813891624452122) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483101701) (lf 136347495235595) (lf 127555698212902) (lf 2483101701)) (node (lf 126456052375686) (lf 1008900880974135340) (lf 126456052375686) (lf 126456052375686)) (node (lf 113813212455107) (lf 1130512367516958732) (lf 113813212455107) (lf 113813212455107)) (node (lf 974935) (lf 8191327221019652587528) (lf 974935) (lf 974935))) (node (node (lf 253969) (lf 1008916276754251848) (lf 1071975470918910040) (lf 253969)) (node (lf 169328347856932) (lf 864791189650931766) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 138001460477984) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 999876089399083020) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 837755298369716252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211759) (lf 8412634137495366893632) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345490649) (lf 16846225584) (lf 141302345490649) (lf 141302345490649)) (node (lf 3350935) (lf 1044919786011836438) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 1116994970222805032) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 126450951569492) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076801067) (lf 7010429355525432049672) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457393) (lf 104465416306720) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221666949) (lf 100064618266676) (lf 127555698245674) (lf 13221666949)) (node (lf 102266058326154) (lf 100062672109620) (lf 102266058326154) (lf 102266058326154)) (node (lf 130305886822541) (lf 1130511268542185492) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956185273) (lf 7969660049559096819724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695879) (lf 136348770959444) (lf 1044957172494745668) (lf 1695879)) (node (lf 135802102669479) (lf 100062672355382) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 1130512369127571492) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227927) (lf 693635711844433940) (lf 3227927) (lf 3227927))) (node (node (lf 118759605043336) (lf 8265060165114212745244) (lf 118759605043336) (lf 118759605043336)) (node (lf 105015844192414) (lf 1116998268758081600) (lf 105015844192414) (lf 105015844192414)) (node (lf 195719848542276) (lf 1130522266477199422) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293511) (lf 127555161210902) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 125351037141032) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1117015860944044122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909415) (lf 7305604282303086018568) (lf 909415) (lf 909415)) (node (lf 3219847) (lf 999907975236206624) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 100064886997046) (lf 107763951337540) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 109957203165236) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1130507970141470742) (lf 7449862223) (lf 7449862223)) (node (lf 1153058959936815292) (lf 765688905285763084) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 3422724115) (lf 1117015861950873696) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 864793389076840506) (lf 16711622839) (lf 16711622839)) (node (lf 794715) (lf 1130522264866586662) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 7305676346494193844244) (lf 3162407) (lf 3162407))) (node (node (lf 837756402579759242) (lf 1035913683048022044) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1153027620231119024) (lf 9150593976835685220424) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 1130525565549002822) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 972859988790345750) (lf 3490133) (lf 3490133))) (node (node (lf 29140078370853) (lf 94563637559340) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 138000521560072) (lf 44535120453641) (lf 44535120453641)) (node (lf 3014766) (lf 7305676339897124077576) (lf 3014766) (lf 3014766)) (node (lf 85771235524636) (lf 96768029753380) (lf 85771235524636) (lf 85771235524636)))))))
set_option maxRecDepth 524288 in
private def p38060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc3ad91eda3da01fa90fc385243b033c1ef86cb24371f343ad521980d601b467c521783b2097a90ac1df045d484e1c49211897e0f8a907c57f07bd48368b5920b8062097a904c06b0cd608b48c981d904be3422903c47908fa4816698913b1a59480e2e0838909f610f210fc095043d480689d8d7ea3ff1b7c09851d981f2040c8d98c989a43040c8f9476b80f6000c0984209841234848ec91a100e619c433582d706be08e406c80e10392070401a81e50346112465d8c9b186a335c6848d3b1a62062427d826312390826039876b03ca08228fed1f7019d47ce8f980cea3f71f3436f51f9897e31f28fbc6df23eb1f3436551f38d3e1b328f8d1ef195a06ec63751ef836606dc64651ed800e0f7a8f5c5c1190d47a6046808f1931281e3ee86da8ed71dac039820984720b5c6904201840208241028a06a36f01a48db51e780d200fc07691e580f64786067918fa31e1aba8dcc4bf0271465e03982d704711dae338866f0126354c1428699003e00d48d180d501c206a40e480b9016a112422581851a1200c48d9808f232e326c69d8d31020611fc27d85c108761dac0b846ed8f6e1bb28d1c6710cda19ac1ad835f05ae0e028cbc66b232e0d7c16b82e918f9465e0e28c7a99bb33745fb83fb19bd354e33591968d3319c4337866b23721a6404991e10536354c142919783d6097a6a9c29b1b42354a88cc361039d3686335836d05ae0d6214dd1e119ce1a6414d8d05232e090460e8d531b4e01bc0278087083a105c20f8147029a333c6ba8d851b42323c6368d99223212ec29d84b11741465e8cb91e119ce34140ed806b0d32024c14d91b90cd6350c1378d1d011e0a3c8ce91a306be0d6c163836d045a1c043e691bb0d96038c23580cea34746e434c826f1a3a0a3c047806b0cd607246d29189019e1b2c34e870123260b1c8d1519da33a333a8d1d1a306b1478e381869f8d3e1b8409851e18d3246e413c8d42a3bf0d841638358a35746ac37f51db836604c28e5c5b1043946563ee86fe8d331a6406c91de8d33312466780e90116476c68e91cb23be03740e481c5038236946478cb10312040c0349189232a46d4067828f1a0a08e416381310db61b7434a86990de21ba40e8851702e1477e8dc91d90cd6477a8e5d1b923b219ac8e591dfa3460d6a8e5cc492372333c01891b3196206248ed8d1d0ce219bc14581e51a0a0a3c035803501d2465404580e1039207142248da5191e36448c4810309f6472a8eec7df0dd1476e62491b923b2333c074919501160984335826b04be339c0188035008a46cc6588189013e1aec34a86e723b60d6c07081c9038a11246d28c8f1b22040c27d8170a3b746e48d191d98ce219bc8ebc66b05120a348e9c09723a5475614691d383ce097a14dd1b90cd603541ad829b1a854746241852ca39f1f743ab51cd88de01b40db80cf0d8e1b2c34a869d0ede1d6c24d851507b9472e0b880cf0dd247263ef86c8a37346e46a9476b8dda1edc3b551c78de207428dac10300d246d28bbc6710cda19ac8bb51c58cd60d6c071836108d6470e0e780cf231e1bc28e0c66b237f02540bf518da31a06240498c48a37b19ac1af51bb8c4a186c038807305ea46128dcc66b1a860db41ad80d5053946de08180cf236b1b1c36486cb0d2a1a6434e86f10dd21b7c0e881710a2a04ca8d9c1c122d546c637087b70e0546be098807b235b1b6c8d5c7dd0d5d46a637991a78fbe1b528d2c7e50f89468e1b68d52a34319ac8cfc09704b546760788d98a24b0264892519b8d461c128ccc7e70f5f1f843d751918e0a033c35186ce843f19ac8c842198432007c10f5197999e46560d4866b035606b46588c8f012a46428c9c1df045946460878182a31f1f74363518d830a061c0c48c6d1892462e02b80b4a31311ec23b91879b0a44ec6c851858cd603741af51838cd6460606a835ea2ff01cc8bec1e5047145ee3f587bf8bfe1aa635487bea2f3144c2a3517781ee0e041ad51758ca61a9e3e986a70f7a17fa8b9c63522b21a128b8c075071e0fba8b7c02122db00d410b516b8cd645a604a8182a2cf121c296510b8c6a442a356c30d0e5e1ab43e78654a29b453439741ef83da07bc316516586624512355c6ab0fb145668ac87e2a2c718d434351618582457e3e8915d8fc21c8a8adc7d30d4e1d141b147818f02456635687cf0cad455e32183db09854556325862f0d1a0bf433351538d5a1d028a8c6410d0d1cae3f2872aa29f1f8c8a6c7e50e411f263e4860ea2971de48a4c7e50f01451e335832106460ae412c47258faa1c928a2c0a90345450e3108615222945061d880170e9a1f74349513f8c820d0416741e983d2079c89c513da272025c0f3825888830e5c220513b813212041cb8448864b19ac1958324a27319ac1925137865e19fa89ac3fd1c6944ce03a83eaa2631d74897c7b70dc144b61f685878b0e1644316512b81b6037c01b512980ea12041f551278132305c892c4830891448e24580e2a2430434253511f8c9219a288ec06f01ee021a88dc06f083a021a220c0990902110288cc66d0a91149e60784fb182d148e29380e10a45445e199867ea22b0cc433f51138caa1584888c7d10f431f843d0510f821a443608b81a0a217195434291098f9e441e3f287e2a20b045c0be51038c76195a880c5db0bba033a87fc2290485) (ReplayFast.packedGroup 6 0x4acc3a242058e5e1ab41a48671257a08140d08c4d259624e2102c6a1038645ac07c80950cd605fc0c289a70d5a1cbc95e92c5040a0d24444929b035e04c436d87dd0de2074c573c52f0a451a864d386ad0e5e4af41028349043e19c494d92a70cda0cdc1bd86a118ce4b04961830102a6366a350caf10a3a2b9a102c34906962bc410f82050d42070c94c8c8c8d4319b4338929b254e0cdc5ea837c840b2bc44458889043e0254336867125364a9c19b837d0cd631cc52f81f9040a07fc50991bd02fe45ac0d380b3006603e41378ad3088e31dc6438251085a1c5c00b87970d4146f610f91bca5ab3234969c681191d4b4613c82a0a59f1c9c966c7c10e154b16356872f06924b128c7c0cf231e01f2965ca5f023a2b7a962d2bd0d5a4a6c95383370ce219b41bd8c93189e087c63892c1258a2fd2964c01d009e4b1e0d38180a58b19b4180815315f2332c56f84d90a922bd2960c0fb0ce21ab494d92a70cda0cdc1bd872f069a0d2c4458889257a269c03b81310602055c3708a5f15f213243db82ab0c6a195c38a87d10fc21c8c39882bf062207e40ff8250a57b1ab439792bd021245ac0e192c0a587305c57892998a2e4a6457a4ae786922b9a960c67125364a9c336833706f60c040a883491b372bc456f8af915ce14742678d9a979f12e429a8bcea57b1ab494d92a702323274180872f257a297c57c92bf85560b04394874b0fb61cca95ec72f06921ab295dc6710cda05341bd52b78ce219b40a1837aa53319b42a351bd81c2070c6468b238d021dfe2fb8c8e8e5f19ac594850116351aae355877e8d5b1ab48de866b0cda1cbc6af8b1b164615245964b238cd6132c591472f8cd63514594872f165a145c2918d608e5f13ac3978302a37b1ab43358a69237a4a4494c472f8cd62ca4180872f16654a663358671189a0684945c945023a2c6a8ded27d193a453464d4a9d8ce2035454e829ca29b19ac1b683588e5f1ccc3e787e50fc6458c28e8b228d5b453433592b70d5a1cbc9488ac506da326a397c6ad14be1ab4155830d0e5e1cdc3f2874b0f9e1fb43998af90c26186c336866709d62b9c94c8af4a29b35143568a5f256e1ab456282ab061a1cbc3f287cf0e660c0457c47338c6a1952356d2b705621ccc0fb86ad229a29ea356c6ad1a8a46f40e08c9c8d5b19ac945835f251607040e48cad0c821ab2945c7330c82327c6928bd503863584356c3010d5a4aea5eac0950cd6060c0bf8671006200740848a9d042d2f4e29a84b90a2615145e74a9d84f2069a3c9c7e10f251cce32082b1134e4af454e830d0e5e1ccc39b87e50faa1d2c390872d0fda0afc167820704522f4c95d868697a7454430986210cde2f4c9458be70a3a2f525e9cbe30a3a2f4a945c5af0ae52a7654e915125161f9a54ecaa30a3a2a7295ec6410caa1f44945c7e10e624a2a356c2b10d594ade95b82b122a54aee5f4851d17ad4ae6128813123f61c4a95bca5f0556454a95ac2fb05e54ace3ea87d2a5631b3c06749b5993e087c63f49a78cd626f4338866d134e0cdc19e8349139226d4957c2fb06f527ae10f8c9c934f19ac4de89ef13d618fc28e86870fce1f8439889a68ef71f843bd52ad85560b02955c4491ab54a8612f8d0ca5370d8433592a125354a9e33592a6a55319ac50c833d144d4a9e9508b02a54b325c64f86250c3619ac63782f905964a8455c52a386da3272950c349067a2b128a9c30d06c6454c397529f8b4a16a494ec4890bed4a6e1a08ab8a53318fc28d8686a52f0aac15f52959ab611e46b25293812a19ac12d529183820d7a10fc1bf043d4a3604a866b25194a3e04a866b007600f461c8c5b251b04240cb8180a5170ac41a4830c934f0c3415589a6a5131f943f191628dab1b543ef86b0a50f32642e08ca6a2ef03548bb45278a4e2fca8ecc48b0bed46e60348d191a2247640dd91b8a50b0e2400b5283a4ee0d7a92bc47b08ee495a940c66b038a0b641af527f81e648aa93ec109236549ee0f28216a317035406c918aa4f349e493d8c21030e309a93dc1910312313293ccc4f1926063461552758cd649d293bc0e10bed49d61af82fb06b549ce66281ad190d491e9238c6f035631c2938c1a9196e06ac0d68c99043e31da34fc69f0be149be098810301f631322f8c06b0d9a1c0c06785f1046949b6128926b819e4724388470f8fba1c3a934cd1322763442933c1df0afe08d2932c0cf23ea464a931c7cd0e0149860988c76a4bf1bd492ec7cd0d6548363358089011a023c64b8ce90382483292dc5c119f51a7634e91fea4b311e423e925799f644ec67c525580d2033c8fb8138a49f03e4081924ea4a712fc2968d00a29b0afc8a6830ca4a31f94397524fa366325a926d13b1af5492e15f9249a2be1952923c1ad0366324a922c5df15ed490e39182bea48333ec2bf8d76a47f1f7c35e523d992e329c2bf913b194948ee883879ea47335ec8b38d94a46f15848d2c60f234a1e7a91ac059016948ce3ef8710a3eb47d4380523180d64852917c1ab0312033c050922d8d8e1f7435d522b8126013c05a52298cd6176459852278ce248960a081a0a3db19c4027805103491a5601d86a300fe08bc35780150d2a1d5c1ef46ff88f211f46bb46a58ec2033c35286d08d471bfc38286950d461abc3af91eca4471b2c0675221819e1b1c36586950d3a)) (q (ReplayFast.packedGroup 6 0x4be298cc47f23114b1690892cb085e4c6498992c4a3eb47d411952c581c24b1298cd211085e087c0e086250c36088417c89b0a59710bc0e081c303520364033866b251e32fc6b080ed00f61abc35987dd0f9a1b6c37a8131026e03e428d92caa62f19ac19e8ab4a62b331489d8cc2a6271bdc37081a901b2019c3358131026e03e428a92cb830206140e8521181aa0a941209301038603841b0921125964c4c67185f70d02339a989c1c3253e346494f80e10bee4c463408d1ca61f1edc39d5303996e4a7c659530181aa03b40738cb325a230aa965c42f02c207e40e181a901c2019c2f587b70dc21bdc9658a9d83520364033866b15394846217816103f2070c0e081a901c20364033866b197e336c076929f1a1a17ac3db86e10dee2a7609881cf01f24c02217c16103f2070c0e081a901c20364033842f05964c0c65f8d610482089411480ed1a4a336c94f8d0d011e17dc6b2847f0b82033c6ad86cb227611243e68d5907061d6c908442f8382087c88c821f153a308c01d81c3191a4c140e08c7f052a31c407681a900ce4c2406786c90fbe1a5c36387dd0de21abc35d816103f2035406c866b00f6088c2178181030a073c04f930d86c24c2e130829c885f087c63880e101b200cc07c81090892005c6258c87085e06440504a9d843e070c6469305038231fc14a8c7101da06a40339309019e1b1c3ee86f10d5e4a34625803d00f609046398a9d0d594c26047808b18ee4c1e9778c22a60b11dc23d8c8722763212981c1c101b2019c33582cb251e32fc076807b0d5e1ac43ee87df0d8e1b6c35e92ff018a0a3c6928d0d25264bbc12f8261187200c404f9301830a060297fc1c1197e03b40e18d610352019c97f8c5b01f604cc25f8d592276356c0488477019d4bfe0e08cbf01da070c6b081a900ce4a3461c808b019e11dc238847b249a356a88ccd25059631ea54ec185043e06a46398c7122322a7297ec1a901aa19c4337828b1966446414e45eb851e077c04786cd0e06033c11a857b0bd617ec8c48da4a5f719ac94851d3820606cc0478309059605bc45191fb0dd5472600b80cf23921a5a38bc7970e2d335e3358cd723a6342297cc0cf0af611fc2fd9188a5ef4bdc658529f83ce4a7a97bc3091a394bd62248d308ea31f343a847618e7e1d82979c0f525de33a41488cf325e30db415252ef812619ac137825aa5db11ac92c92eb8bee3412974c73322be4a5a973d22d019d4b9602c827525c7079c10b52e18d92033a96fc0ed19694b7607e80fb192e087c63a52c79a120c2469252b9812e354a350c6a106cd4aa60c281890d5a30da94fc66b012e09ac12e5243a4be073a8b1c2d706f9366e0f2919698a3188430d929e961b0c240b749a780ce039c4d34a69807600f46288c210d5a31624d3c09f00fa22d692e86be9147040c09847e38612093a3e9c66b03820d6a385c5f71a850af6047824e83f324b410289a703f20af410f86250c361ccc3eb87c10e161f8c0e087d305f11f8e496820500ee4b5c10f86250c361f8c93a82f88fc7269c0fc82bd0e661f5c3e0870b0fa7088412147638fae1f0438582428e631f84921417f812a19c4335829d01aa03d40bf8723a2d604240d3451f812a19c4335801d00ba016496341f9857a24b410280770cd61ccc3e987d50e8a07e496b82fb14d229ec205c33d06c50af6496820500ee0af496b82ff155d0af6102892d00ee4b5c17f82fb0cd62d7c6cd8b3283f3269c0ff81f7040a24b403b92d705f6087c04a86710c4a186c337866b0e6607e43e982ab057a1f545818a190e8a0d8c19b82f91aa64ae4145928d18a907e64d38205125a01dc96b87330fa61f543a287cf0fca1f8c3eb87c10ec61f443f087310e4618d410381ff03f207dc17d8067043e025416386130c4a188430d866f0cd60b0408c81570992458c07688b506c60cdc0d78343067a4aa417c8b2911462cbc2b985770746106458692b90816033c36587cd0dbe354c63b80fb24c1102e28f868308e611f420552b98cde19c496e48b58cd622d45aa8b0306220c341488251035e1c443ef86f30a0a073a8b1c92d043e0814163866b18e20d9c07d88b516060c44186916305224ae296ec24725b70a1496cc28b01ea0a9296bc21f0c4a186c0aa927d05e54b2e66692c58d024b0e2fb8ccea2c706ec0dc9163061a1f9c960c7e10e614af603380ed035a073c09892b7a3f61bd2952c0d5054924b64968c9a989b19b45e9c5490a452f3e3368bd2925b2f3c9518bcf040a189430d92b5179e24b495b8c4ca4df03d49684bcf979e24b4626815119392f3e5e7926e99570e3c1f54bcf995619b43358c9306b607140e48c6f195a15145e7526fa4de327a94cc7170f2e1b0a937ccab0cda19ac6548c930a9214ec596833d16b946f664a915381ea09e414e492d993a0814649892d035e491c16c8c9e925b326c33881190342327410282fb125a49e43568c9501ea024c16391bd193e4a6416e8c6f1aa60a74034926f193247a413086e1052207743db9152a533081464e82fb134e325c9528241246b051c5f951bd993619c408c81a1193a081417d892d24f21ab464a80f5058e0b5c16c8c9718de0a7403581db24de098413786e1193247a43db828f22a71c54128492d8cd624b44a989451b370aac19e91528e5f04745a546ad812603d413c92348d43) (q (ReplayFast.packedGroup 6 0xec120807a9adb15ec2fd4cdd8312027a54ecd1d253e339a19fc0ed03520354033833f011a228c36d86e10fba1edc35786cd0e062a7412082a5067706a40708cd703be0a3c0678235240e15ec2fd8d4284930d8411086710346092419f808d0ce208840d1806703520cfc45186db0fba1abc37087b70e062a7412086df0f9a1bac0818185067605c40b784fb1646335c69d824703924b1a591d2ef22a6338c66981c923a6336a54ec0ed03520384033876b00f60a3c14b8005007e335c11892ef0af617ec68e433f81da08840d4833f0ed60a3c64d92ef19310cfe110824115390cee0c280ed044206a4033833b0f6e1b8437b88a3026e0744653852f2276148c65284bf19590cee07686b5067e0cea54ed1bd19350cfe36686710442068c07681a901c20364033866b00820cfc89d844508b602cc6b48d6d04b611bc687828f019d0cfe01f833e867719c411081a30342019c03b807b00fa090419d833f99c2454c698433b80ae038406c913b088a112422d8cdd016645b2124c6710442068c0c280ed025606a407080d900ce325c046810311461b6c37086df0fba1edc3e686af0d9a1bac0b78171049233ec89d844508b633e467e8cf507fe010403e4249811a06a4312861b09f634040e482f919e64a6c19d8433019d08860d480e101b2189430d866b043e07040e1822116460cfc12482f925be33cc6808cb525fe4b4c674929304be09840188035030211240c28cfb01222a7498b8ced26264bbc3db8c2f0d82027a54ed2ff25be073c95e86f725ba1edc62986c1251a027c61742499646070c07092b9263a2a749628248953b19b40478091196e49a425f85471a2a14dc4714249a5720cfc59181c10352019c1248d0d196e03b497e80cf0d962a743e6800323fd4bf695c80e1053217dc68e4a9d96464ae465b80ed263a0cfc0d480d501b2019c33586c70d961f743e686bb0de21b7c0988a9d01f20d840c08d09030a0a7497e8261013d092628f833f164607040d480670492000c9478131052247f2124c51f263a0cfc59181c10352038406e80d900ce19ac1248181006200cc07c844902621b843db86cd0eba033c14882930476356c6b2857b0b3e484c6ac4249849217ac0e082492646061498e833f164606a403380cf0d8e1b2c3ee87cd0de21b7c09b931f19754c8e1488d248493061498e81c10352038403382490a3e4bf40678291052617dc6b253218a6e12fc59052fd867e2c8c0d480670d8e1b2c3ee87cd0de21b7c098813701f64bf498fc51b03a14bf6615928d189d147e07680ef199109260c292b902c207e40d480670136039c98f82610492098c06786c70fba1bc497e81e50a3e085a98fc0e7263a0cfc59181c10352038406e8067013e269c35f86bd07ea1f343ef86df0d9204dc06784bf05220a4c6ac8d650b3e0fc298ed2b9067e2c8c0e181c10352035406c80670cd635846668d1901da023c148931d019e1b1c36587dd0f9a1aec37886df153a04c41b080f9000603ec69d818118ce0a740c2928d04c2027c623531d8386038498d8d8b227635fc23e85f71b494c6e070847508f235fc6d28da38b3e17ea19fc33f03860b1c1108d01257234640b081f901c2037406c82391b4600d411984491b4a48462e08d8a867f08840e081a901c20364033866b24224b7c6798cb524ae4bfc9698ce92526097c1308031006a0604224818519f6024419f87df0d7a027c6179309a5de33b219fc6c90de6033c19f81cea5a7088492b81c119e64b7c0b081f903520384033808f0522033c36587cd0eb64b4c67d85c125d54bfe01d803d185e4a3462952d38442495c59180e101b2019c89d844919f20e0c1c884bf07ba0fec67a521181c24844962c47f0bee4622908d2b916460704908875b0eba1f343db86cb0dc24b1468692ff052635941198d62a58b48443ad87cd0d964ae40d4806725a632dc07692c51a36024411980cf25f30a6468e52d3a4221d6c3e686cb02c207e40d480e100ce023c14880cf01da4b142e092c2a597038406c806700ee338489d844919be0e0c1c884bf19ba0f72908d211258b4ae416381c10352038406e80d900ce19ac11c8031006a06042248185198a356c68980ed011e0a4406786c70fba1bc41a081cea4234ae41638b2302c207e406e80672422170411f8d1b0af616549098d10a42f03748be5211858e2c8c06e8067047e15ec90992111b0a16546d352118b3e08cc6c151e387f60f7a8c9c57b04752c8e10f81c3191a070463f80e1164510be1b082a4846703842c785fa8443070c0e0821f03520384033842f044231c463f8c8d01da0a5498282332612033c36587cd0e02464c1208c73253e31dc0ef82350af617ec969519381b219ac8c9822d242e31da119c21f18f6088611982210bd703b465d4221846610bc10f81c10c4a186c11082f902c207e40e181a901c2019c8f182411a4a34ec65d8cd70bd61edc37086f726264c5c54e51e3885e06a496582950ed546be06c866b232608b490b8cb68ed7019c3b587970e0a08b40088005235d08ce21781c303520364033866b24224b2c14a91e304661dac3cb8705232608b490b8d188ed7019c35b86e30ed5478e90892cb052a10bc0d4806701da039c615928d25de313c65b80fb23c6464a119d21125960a5421781a901c2019c96287b70d9a1c0c1168233001a) (ReplayFast.packedGroup 6 0x5c2219c22118de02340d480e101b2019c89d8449190a0e0c1c8857f19020fec1ef875b0f9a1b2c06780ed18e10d6612482210c4a186c33581c9038e0be463f8c6f18ea0d641208c7b18e64a7c63b830924ee323c21982290bd22ae2219c249038e31d41ac8c7b24ee088463781c918fe0904639929f18ee0c24359808d052a31c407681a900ce10cc2f8cc8f0c42186c335825516621c442d687df22761b246438479019d10ce0e3824924ee176464743598492071c63a81c918fe31c4312861b05f203841ac929b067e1dfc359822118de023414a80ed0352019c2f887050f2e1b3c067843308e611f49268c868be30a541a0822c86b309240e38c750d660884637808d039231fc14a8c7101da06a407080670be208bc2bd85fb18f6323c2bf8c852276321c23c80cf0d8e1b243ee87df0d761c441ac8c770612170412a46b381b219ac0ec81df04be31da2f8c0670492071c0e48c7f044231bc63880ed011a189430d82f903520384338866d0e0a1e5c36785f106fa4a9c880877e8be3071c1248c7101da0884637808d18ea072463f82950352019c38287970d9e033c38087cd0e261b0c070835918ee077c18482550bda1dfa1acc221038e31bc0468c7101da0364335825b25de09848a98c22849306a4033824906b21acc9068295059617c490a925701ce1c0c8d78c2b0e024bbc3e68cb70e72496292bc1a905960a542f89215011a038403391af0e0a1e5c36780cf2586493e23c847d26291c0e90a83370ce219b41be8702a42b088464945f18442324c12082cb052a06a40708067011a32ec980930303be0c241a787390e761f343db87010be208d46b68ccea41b092465f824901aa32f49788cbaa36b072465f46b386c2092406a86b296470fb41fa807e8f8f1f843e3860e8e07023416582950352035403388a30dc21edc3818715235e090465d9303053a2b060ef83090db7098412746b3854a32ea1acc24919690cfe1a09316867719ac560834915fd09261248b2306760cfc1ac82c7229a33c21acc33f04922c8c19d81c91a02495c927920d0442325c07681a901c2019c45192bd0dc206243db8c2f0d9a4bbc0678ce905264baa19fcb23049233b419dc1c901da08840d480e101b2019c19d833f0db60d6437a86f70f9a1edc34d86b30dbe1c0436691b500f608941118c9b1a76023408180cf002e11dc1c192f4a36b03b40d480670002000c09991b5044a34ec06784bf08e211dc9268d30a36b03b407080dd00ce02041fa8cd71a760a3c90a84bf0af60fc46964359835203b40e781d50cda19ac19d82c706b219c419f83810392088464d8d3b030e14d462c81511a711b6e19f80ed044206a403392c50d5e1acc3ee87cd0db61bd40ea8c9b039206a408181330a3634ea19fc33b058e072407681a9229a353419f8cd9258a1acc3e686f503aa14dc6a5433f8442327404680ed0352019c94f92a91a1646d414780cf08e211dc23d924d1a910cee110833b193632741b6833e867706a40768067011a040c45192bd0db61b840c281890fba1edc19f86af0d9a1c0c962833b06da4a82962c067048200fc03d52a1986e1ab466c4b23849203b411081a900ce2c8c9508c9f1a4a040c45192bd0db606140c487dd195630e4357807d0d5a00fc66d52a1a5422c8c09586250c360be4124822101c24b140fc85f70bb232c2962c1a901da0a543b5824101c2019c338866d011a040c45192bd0dc21b7c3db87cd067e1b3439c837d019e0d3c2fb830902ce2a742ed8af0a5432c8c0958221039609240d48067192e33cc45192a10dbe30bc3e68739261233a4148925986120d3a591c12b0442072c312861b05f2092407680671646325c67992a1185e4b140c2925919e619c4336837d254e49dc2ec8d04a58b4a846178221192e03b40d48cdd06124c2467452a18442325c046824901da06a406c866b0312073c66e86f706121edc67486c104b6098401d809ea4b302340d480e125de1ab46748cd105220c240ee8cdd030e314c8c58261049e17dc3888d050fbe49649704cdd820602348de816e9647088407681a901c2037403386710cda0b2c64f91ff011a040c66e818503462c8c0e7837d0dea1bdc97787cd0f6e343434d86b30dbe1b341478133019e4a8403e801707ea0f641c183eb1ab14a8606a803f25a2336a66ec2cb23fe04ac65592a0849304ac335836104920b1c1ac8cdd05962c8c65591ff25434a8401d803f1872336c3569118a543088464f8103011a04ac0e580ed01c2037406c80670cda01f435787dd0d26005c1c184490a46356c2a48387071235546ac840d07d547fe06c866b03b2077c9504b238cd60b1c1ac82cb01da06a40c291ff03a21bd43e686b3164632ae6ae83f501c203741ff84051ab232ac6aa51ff844219ac163835902562b9c0e54b238ce208840d181850cd60b1c1ac82cb193e04ac0e5851301da019c03e803f164644628dec6e90fbe1bcc8b6cae703a133761b0866b04920b1c1ac834119e509261b080ed044206a406a806704920cfc64b808d11461b6c37087dd0f6e1aec36692ed019e45b4668803f19da33c414e92f304c23374617516d8442325c046836101da035467686ad053a30bc13091538076337219fc22101aa0cfc1528c9a867f06a419f80ed00ce023445186db0dc21f743db86af0d9a1c0c9528c350676)))) (q (q (ReplayFast.packedGroup 6 0x483c93b822103164ae48f481a900ce04ac0e287391a1a359414980cf0d921f7c3b392df2406356a96fc22103164ae48f4920f0352019c61d92771aca343414980cf01c2037406c92d58892485c1c88d5482c7059c0b18b23039249dc5918699038a062c95c92c325970a4c63b8d19097e17bc5e452c396460714385818b1b42483c11092b923d206a403380cf0d961f3436f8c7d25ea12fc6a64b23830a30ec90792770e1608840c592b923d206a40338d0d1aca32fc14981870312033c62d8c390d921ab48c587df19b6098434b8711164530ee90792770442062c95c91e90352019c91080cf1876317a673d1e919ce05d408192d499cf4bdc18492ea994308840c592b923d2093c12981dd19ce338c2e092ca98bf483c93b818b0442038406e80d92542112490b8391194130ee110818b257247a490781a900ce49dc91080cf0d961f3436f86c70fba1bc461d8c5f1a3a4bb465b4c5f987608840c592b923d2483c0d4806724ee488406786c90fbe1c44374870b01aa0c240b78011049e09841504c3b8442062c95c91e9241e06a403392772442033c36487df0e221ba438580d501ba03640c28505187649e496e8309258605d400880fd049e317c130805b01694b7665b818718a930ee28281850442062c95c91e9241e06a403392772442033c36687b70e761b243ef87110dd21c2c06a80d925fa0c2496f817525e6004c0088c3b049e098405a92dd07fe310a97ec1850442062c95c91e9241e06a403392772442033c36387dd0d5e1c2c68a8cb707fe062461886ad19a600fc03e52f98896126a36dc1dd0db54bd60338132a5e7062465b8cb303ba098c1274c3b83164ae493b9221241e1c2c11091e90352035406e805f00ae30c49618c3aa5bf062c95c92210352035406e81e525bd4bb691e92eb8d02346296fc239058e10bc1a752dd8442062c95c91e9241e06a403392772442033c36687b70e761b2c3e6875b0e16035406e83df0af64b4e11f829d058e0d841a752c380ce033c36687b70e761b2c3e6875b0d921f7c38883fb070a0f7c2bd823b047e0764163824f261a0d3a955c01f04754a9e25f8c86a543062c95c8221253707e492cd2871961495e2e0843ca47b08840c592b9193206a403381c718ee228c66e83398672073a910c29125f1485e36587cd0eb60e0c01a806707f6464c1ef5215858e08e2907d27708fa11bc6cc520d8892344a900d1b51999478e6d08c7c986b49743b9470b83161c2c6928209046634fa385c0e1186a481c38551cd8b8244028d7c2910612004c00a8175086a095261ac22103164ae48f48d09052206a403380cf1a7e1b2c3e686df0442326c0c592b91a120c240d480670ce219bc1198d4319761a0469d81c718f6040c0988cdd058e06140c3818918b230d490b8285231546260339220a2a744ec6c5510189ea2ca26b7c4bf24a92c8e0c592b91a1a08848f480e101b2019c01f81dd002e09441c185c125551bfe37f8d8508ea364239ccd61038e31fa23fc6c7019d062e07085f7031509261848b24831709240e2818b06b30d6414b829919e50d6668282951ac9062e28f8249038a0d6411081a901b2019c335818b1a0a32c46678d651b4a462404680cf0d8e1f74357847f1a3a097c0f392c519cd11fe1108cb1011a06a40339189019e1b243ef87110dd2038406a80d90612077c1278261231a05bc0b9801309f6364489d84450892361422583911aea0fec8e68d988317147c12481c506b208840c58d011ac232b423f8d1906121ce423c847d0eff48046c5473988fe34640ef8221195a02340d480e101b2019c06786c90d961f7c3e687110eb609542e08d8b227611246bf8383072215fc8f18d6e88ff0884656808d0352038406e80d900ce19ac12f803503b2079c2248ce31b16090401f84790e06033c2bd857f0d8e35fc3ee877e8317147c124873903162c8c676910108fe090466b510183b6335a23fc47f0352019c04681c50e0615fc340857b01c2037406c866b1ab2343412f803507e52c8e1108c9a83171ce4110818b19351ce623f851f044206a407080d900ce1ce40fc8c97164647a464c9287019e170489d84490d9648f4652838307221f34650875b23c52c8e11081a901c2037406c80670cd6097c977929f006a07646138c95011600ec12080cf0e061b1c2bd857f0fba32943bfc6af16451ce623f851f0352019c04680cf0d8e1f74357818b0e7232d496293028e7311fc28f81a900ce0234067818b0d8e1f7435d8249038a1a0404680d90cd6343412d92ef04c2454c61c44338d0234320c5c51f01b2038412481c508fe06a4033808d019e1b243ef86e90ece062c224838322761b2c3e6875b086632d46648cc307fe483a219c24901b203840e2847f0352019c04680cf0d921f7c374876703161114225913b0d8e1f743b786811aba356429b83ff0935062e046847f035210cc3408d5b09f617040c544338cd610cc65f46b38b822ca2219ccc50612170427d8b2884930d64124822103520364033866b18de31d4646808d0d664c142198c7704be00d40f38c73048249dc64782970e721c0c073930718f51ce607080dd0af615fc1f98c848e0746441174433849203843bf824918ea0a3c1ac8c8d260a0884637808d0352019c2198c8709f6170463880ed019e1b243ef86e90ece062e21e80130316) (ReplayFast.packedGroup 6 0x4bbc623846503461144487518b811a19ac1848d19012e354c633825f1a02362c0ec81e7052a338c120803f1b2a019c077846d0e06033c2bd86c90bf61f7c2448697250a35fa66ec071161a13ec5918cab890a17da591cd5b25023522586c4fb02d602343358309161a2c8c04b8d5304be07640f38c5b18cf19ac62fc09704be00d4242844898b7019c6bb8d8719f6338424480ef08e20a5412085fb0af61c0a586c30902d61b6a385c09901c51b6e23d84fb011a058c33785ed013212142228449006a0e44234866b01c6097c07a8d088bdb019c3358cc51a26361c07680971aa6097c1ff8cfb03ce0a546708221819e090401f86cb24ba01fa0c5cda5097e323a0b1c51f0316088407081630bda329489d8da3254117b662f81630442062c95c91e903520384033866b18b607240e391eb24ee1b6c586913b0e16319c37487df0d92033c8de929506122ca466e85ed199d319e0b8817302060c2463f470b81c2062c0b181c923d6088495c91e90352019c8c5920f019d1b6e93b8c5b0392317c0b1866b18ce1b6c385913b252a0c2459485ed230e11b46cc470b9b0a1bfc239924c8db7319c93b80e10316058c62d81c923d6071c62f870b04424ae48f481a901aa019c06786c70d921f743ef86af0dd21c443b3918d0db644ec927810302ea0c246ad8cab24ae4b0e003807ca49f31fc64391af24ad1b6e6ac83090db5319e93b80e10316058c62d81c923d6071c95c918b18cd316e0c592b918b649dc070816323d61a64149870b240736846854c5ba4ee062c38581632406317c11092b923d206a403380cf18b6368434c92c3249e44ec110818b257247a40d48067019e1b243ef87670d8e1f743578c5f2596495c6a452cb81c203740338383000e0fac1fa807ca587058c6a3524f8316484695c8d0a98b71b243ef87670e221ba48f481a918b605cc0b88013247a0c246ac8d652276495c6ad4c5b8352035406c8185247a46349088d59197e44ec0c381891ab6316c61c85c100ae10ec22580b6a42319ac18486db165244ec3409210a31b333c6b2918d061209840ba8011049d48f668693111a31485e36880cea3c7323427d8c86a2db369427d918698bf058c0c581a901c2317c0e481c70a0a47ac8b69217161a44ec6d19295061246f466e91e2a37b323c23c8c86961b071c0e481630442062c95c91e90352330c8de8b0ca42f4ae46888da3231547ae8f58291052635646d18d64a3d74ae46868d111b4648828b6c50518be071c0e481630442062c95c91e90352038403380cf0d921f7c3748711161a44ec6d1920f22da05bc008810304aa47ac647516d98be141490786c70fba1bc40e481a9061245b465f520f8d961f3436f86c70fba1bc40e4818b2572343491e8cb6961b32146888d5902062c328f1d24f199d477e1fa83eaa36f1f3434d518ba4d211e468e4ca1a4424bca36dc1851986061c0c48c63187e1ab48c586db19bd319e110818b257247a40d48067019e1b2c3e686df02c603746888c7711460b1c11f85951a35317e0b1822103164ae48f481a900ce19ac591920318be072c8f186990526033c36386cb0fba1f3437886df18ce328464691df19993286633818b2572058c591822118be072c8f186990526480c8f481a909f6328489d8cc5236e321a650c1630442062c95c91e90352330c8db8c8498cf08840c592b923d2058c90181a900ce2c8c62f81cb23c61a6414980cf0d921f7c388818502ce32846338d7e9943059c0c2822103164ae48f4870b02c6480c0d480671646317c0e591e30d320a4c06786cb0f9a1b7c3ad86c90fbe1c4427d920f2276331464381870312319462086ad23160984650520f82ca06a4642851d25e9478e385818b0442072c6d0816301c2368c6a34c5f8316058c90192b9164608848f481a900ce071461d83090522033c8f186c90fbe1ba4388927702de004412a8c5f1afe369489d921098bf058c62f520381c217dc98c8d7f2636454a8f1c18503164ae40b18b23038a30ec1488309044247a40d48067019e1b243ef871124ee478c6bf8da518cf333489d81870312362c6338c470b82462c1308252a3c730ec62fc4fb0d02461a61dcd591ac244ec27d8d5a964749a427d8d1882c708840c592b923d206a40339277241e058c6588c9918be0a4c0674163987649dc0c592b90cd6058c5918b2923c607246868d6525be17046ad51e382c619ac5918b29240649dc11081cb1a1f176434c4b2382c6480c61d81a91646343c0e491b519ba31fa687d203241e49dc110818b257247a40d4806703961a648f180cf0526343c0818c76a3c7485c591d203241e49dc0b28b230392343c961416382c6480c61d920f24ee08840c592b923d206a403392ed23c6033c97e81cb25961a628f1d20318761c2c110818b257247a40d486c90fbe1ba40b8810323c631fa976c163240630ec90792770442062c95c91e90352019c0b692ed019e343c97ec1c925e734341498d649a1f062c95c82210352038406c806703961a641498c771a3212fc27d92f51a261b8422487b707060e443ae83dd07f6343a976cc3b03521b1c3ee86f1242e45b48da52178d961f3436f86c70fba1bc4901870b031608840d480670cd6072c6d08cbd242e477e0e791df1145485e901920f0316038406e80d9191a13ec6438449242e0e4464052039876)) (q (ReplayFast.packedGroup 6 0x3594241848708d6023403386210c3616b435e9313162205949778ce9052e4c5493886a482cb05940d58c2a962319bc04d845108ca19ac58985e916211af661680bb08d602340b1866b02d6059c99986bd02ca4bbc686835b06da342a0b2cc2d0176122c6b2848308d630c40b28c2ea66730b405d848b1aca120c2358d1319f6059614b81648d7b00ec22880a10d7a1f7c3b88ae6a6630b2c997c5c115714cb62438d7a985b147c616532b80e6038a8e8cd871b3217048e8532998864bbc68a52f99a3a4bbc62451d187a6188430d866b25f233f2616c0bb02c64744616531f880a126a942c09908920e4401484450cde4a140714c2d8176058c616846b0a5930b605d8163185a4c7a955c52d19bb121c2458d84985b02ec0b1852d185a0a4404681b500ce033c36487df0e2213d495580730d961f343ad83091b0e0ffc66e824f04c234c498bc0d705414aae95585d507a630b418486210c3616b427a9313a48248a2955c0bb262e4ca40398c2d052202340da8067019e1b2c3e6875b0d921f7c38886c70fba1dbc18480bb02c619ac989816915ce15ec225843108a24aac45282530a5a098406b848b0172312298bc0bb262e4ca68ec8d90a62f30b4148808d036a019c06786c90fbe1c4436387dd0ede0c2405d931302c62b9c21882550a5a077c2458d04a627058c2968d5389163662573c3ff15ce126a616c0bb185a058c8e84c2d8176058c58693131aa60a640da80bb011a058c03380cf0d961f343ad8c2d2572344c9929316a64f058c2965325a57234542ef8168985b354c14c81b50176058c98d8165185a4c7e27a91671aed30b614c81b5085b34c40468ced00ce033c36587cd0eb615fc0b48d3482cb025c0468067019e02ec0b1866b253e4bbc12d825f04c207640b291671aee1b243ef86970d8e1f7435d808d00ce337c61f803f085905960468067019e1b243ef86970d8e1f7435d8c2d007e4c7467d8c2f0712059298ec0670afe09043814c2d8d921f7c34b86c70fba1aec046806719c230b41c4803b02cb059404f531b853202340da8067019e1b2c3e6875b02c6344c6749315262f459c68853158afe05a468a4d5381762c340b18d532627459c37f4d539a3a025c6a9833706b206d40468067019e350c984c6c70fba1abc68e80971aa634149628a9ca60f0b2c3b55305a60a35dc2368d7aa60b11d42378d86a6070a546764b0d82c61b3e245852c89e70b2c92a40bb817613cc58686cf25fe3584980c7051a754bfe980808d036a0c2497f530181de365297fd13b25fe36946bf847d0526019c06786c70fba1abc36587cd0eb64c0403986c90fbe1c446ca9303121e15ec11d81d90bd20952981c293002a176412a53019b4a35fc23e80671a0215fc927d2c307bd1b3e05d84f31b4a2c3489d8d7f08fa023468c924f0d9e35840da9300a5ff44ec97f8d7ea60344ec6bf809904424bfe1ff8d94a5fb34046d286210c3619ac6bf92f98b5a316e2bf8b30961b13cc27a8d8a8e0b058c3358c5b06b51b3e046816300ce19ac04b8d531a02097c1af829703b2079c1638ce3048208b438287970d9e2c34067442da49a027c216816582ca005a979c5d725db0ffc04c8067121e0f841c1851525f2111a96fcd5906b60db46a352cb82c619ac940ccf325020d6a950c2c706bd4a1607a8468a41b4834224528186da33c2932c5d90bbe48a40b389889acb1a646b2524f81ce03bc68a8d3525de310a926c03b0145483e3408d90a37b035c15251939a920db469840bb995602ea591d25d0e2502ee05d85f682d311b4033838902d1243e033816987fe0f7a05dc0bb1b16365406d84891afe0e241ff8b231ac205a468c890f161b46f48f7490f8cd6058c1af83ff0176362c1c4846d00ce243c5864c5b86da3532487c2c71b1611b4077808d00ce1d6c3ae87cd0f6e1b2c37080cf051e340417488a323c505a60b1866b06be0b1c6ca80ef011a019c6a9825f1a0207640f38ce3048200fc03f86af0fba1a4c00b816902ca243a591c0bb091235fc1ff838901b611b4077808d00ce06d41108d190522033c36587cd0eb62c361ef86db8af617ca110c0670cd6354c12f8d0103ce0a541108ce2817717dc58680bb09f619b43358489090a35dc59191e3097e145c2a38b20817732ac36d8291232613ec0db8b0d011a019c8f18d87020603bc23880cf0d8e1b2436587dd0fbe1f343b786e90e221d6c0b785f71b0e11c407780db01be035c2448d7707fe337405d824e8db713ec0db808d18b61b6c04c8485005211228c9c071161a1b6c1488cab0bee023427d8d8701de06dc0338471019e1b2c3e6875b0d921f7c38886e90d8e1f743b786af00e2036c06b84891aee0ffc66e824f017605bc8c5c00300f9337603381d9002a077c1ef919319f502ee0c2866f04c2337405a80bb00b6118266ecd8708e2310404e851709351b6e27d81b7011a316c63386db24d1316e3358d871a2611c404b8d5304be17b40ec81e718b52c360b5816702da33745868c8d02c619ac8c58d6106be0d6c1638361257a3332906c02901c52c366558b0d09f633740b6816702c619ac8f18d5b06be0d6c1638361257a3312586c4fb0cd60c245868027004600a406f825f241933760b6816b19ba462c6b091bda5023532487cd95011a11b44878d19051e4992487cd9508560584338866f1a76) (q (ReplayFast.packedGroup 6 0x8860c5822119c3365466fc6811b312b9e8d78ac182e6144421b4221836a062c05d808d02c6019c24284891b0e365467e8d7b07120a5406786c90d961f7c3e686e90eb61b6c90983df1912100496f8d928317062c110846b264d08861108cf30316058c29680bb011a121c24584831ab235946ad857f071205a46b48759088b1f7c3b34221844211ac237847308da17dc8c342218316058c110852c887b025c07143eb81321112110c1b5031602ec0468067090e122c2418359019e1b1c36487dd0fbe1dbc3b3822119f233ec6828389262a2b9a110c08d036a019c06786c90fbe1d9c38886c70fba1aec241848701b602ec335822107fe33746bb8ac1087610dc2e0800719bd088604681b500ce033c36487df0ece1c4437486c70fba1abc2458487090602ec1108d77158210f421b4221811a06d403380cf0d921f7c37486c70fba1abc05d918b011a06d403380cf0d961f343ad9309263615fc94f918902d20904670418b81760234033818b04424cdc1f58d6119e635640db80752276356c2fb83591aca033c36386c90fba1f7c35786e90ece35a41c191df1aa94cde238846d0efd0fae110818b0bee0d64999913b011a06d403380cf0d921f7c3b380bb266e0fac99c933d04910fae1fa807507060faa99bc6c90fbe1ba436387dd0d5e06d405d808d00ce4cdc99f918b8612462c0ba533fa2764ce636487df0ece02ec0469339261108860c580bb011a019c06d846b044235846ac81b7227612246ad83591aca033c36386c90fba1f7c35d87671ad2001c99f8d0d26831704227843aa67f19ac977825b1872098422880a29ad3495c21b8d0d08a24bbc61c4d55a276356c05d808d00ce19bc1c1800700260e1c03f81711aaa09040c28d6319b6103c2b680610d5a11941e5422188d6062c05d808d00ce06d46b48359019e1b243ef8767266644ec6ba822126724cf692b933b8d02362a99cc6811b16346421b92ef08a2311a110c18b00ce02ec6b4846b011a06d41ac80cf26661b243ef86e9267208841fa86cb0f9a1c0406f8383002600540ba83ef0af60d2411a4d758d921f7c38886e9036a02348c39309235e35d299ccd010d023412110d13b0d921f7c3b393371aea1a040da846b01b602ec04682209aeb1b243ef87670dd206d423580d701b602ec0469187261210dc184844b089a11440b98d751892061402d80b6844308846c592571a314cde36387dd0d5e339a99ac5d917b94cce6bf86811b0935a60da846b01b602343358485091235dc67c8295019e1b1c36487dd0fbe1aec37487110ece2b0421b8007235e337e68892ef04b630fc13080a295830a5406b80db011a112c22684511ad230fc977805b1a222b0405c443d836a02340338007235e01fc6888241253e337a0c5c0bb0c42186c1e9818b0bee16b421e8cf325ba359221ec18b0bee0d64237808d00ce06d421e80cea41b02649065315a4ae1144961cce925de30ba21ec46f0bee1b2c3e6875b0d921f7c3b386c70fba1abc124843d013211241c185df121d10f61ff846f07a602ec0468ce7121e49042eb843c849319b42a380bb0cd6369466793090a6e0922673c0672585062e1e980bb0c42186c0c58d6119e606dc6738d65262716b496ec57f0bb22f9a673c46f0176023403384851ab60e245348c738db605a2534c7590eb61f7c3e687670d9610dc0678451051e17b661c92ef1a19062e1ff846f011a019c0da85ed06b2033c36386c90fba1f7c35786e92626062c06f80bb02c2058c03386710c4a186c96e813f05e2050c03e81a1007e29a20c5c08d036a019c06786c90fbe1ba406d80bb02c219ac673818b04424a7c12f84bf18e6076498e8c74a6271b2c3e6875b0d8e1f7435783ff08de4a0603392808bdb12140da846f01760234033866d0cde151c98980cf05220a542f68d0119d232d4977853708ca30bc2288b92a627121423786c90d961f7c3e686e90eb64b2c36d890ea5bf037c312861b25ba04fc0a582f0a5bb06d406d808d0cd600c407c810704be05d40b8830925b94b2e0da80bb011a004c1c48175061217b205dc51f01754a862fb8d6482cb033c8fb8132817702ec0b181650a594a0603e800707b948a60b0866b0356491c65f8c2d85d20d7a216c0990891059605d848702ca34b40b1866b185a02ec24392df02cb059469a81630cd630b40b28d5d02db0d6c1b68d4a82cb30b405d848b02da05941048d2482cb02ec245816d185a35940b282930906121c235808d00ce188430d85ad1a6210b4067816b2407177c914442d8d961f343ad920302d105b661680bb090610b40b68d5b1b4235220b6c16d185a02ec2458d6502ca0a4c06b808d0cd6170494085df16614a062bd81690eb20a843ef82610e22094a0b6c42d0176120c61681630cd6059c0b684f51ab60d7c1ad82c705d20d8466292bd190d10b661680bb02ca120c0b1866b085a4a046ad835b06da3522940c0bb0916186c24386210b5a30b46b281630cd61704598857f250110b661680bb091635940b28293090611ac046816300ce19ac0b580cf0d961f343ad87012596077c2bf8169046a4a846ad41658176122c6168165085a4ae41048d0c885b02ec2458165185a3594241848708d6188430d85ad085a05ac91492038afe33b2216c42d0d7b0a5c6764165985a059495c92031a19059661680bb0916) (ReplayFast.packedGroup 6 0x34940b6808d00ce4c0c0c54cdfa646062e0c580ce849334240b6c16302da4ae4124846b0bde337c2fb8d471aca11e44644d47a63202ec0b186b322ce35ea66fc5ef08d611d4464d2851b0d17be235846f08e611b48c38da3250a35da124c16d02c6351c124816d257202340b180670cd617bc464835f058e0ba48c585f70d32337c68a518b811a019c68a918b19bf0a4c06786cb0f9a1b7c03388a3191123262f7824902da4ae405d8ac10bee357466f88c895834cb4560918b1aba1a04359518b9b322b062448d7a8bdf02ec0b1866b15820d7c163918b0bee1a648f585ef0a5a4c028c5cac102da058c335835f05d20b1c12492b901760234033918b0d3247ac2f79301090634546c3829323bd47ae560816d02c619ac1af82e9049232228efc0cf2422111436445ef811a040c25f8bc90bde49528c5c08d0cda122c6d085471a2a32249548103097e2f241269254958309240b692b9011a019c56085f71942033c6ae92d504922b042fb8cde958309240b692b9011a019c5608da11942033c6ae86c90fbe1d9c1248da102da4ae405d808d23be4b4c2418d532422361a6d0c48b1b292b06124816d257202ec0338ac11aba092466f4ac1811a12146c38d5d1a2a0e241488309019e1b243ef86e90ece2b02124c16d02c609246a3c1b524511c1629b88f0849309240b681630cd60d7c17482c71b420cdc38292b923ea4a82124c70502da058c6a382490bee23246b091671ab1232695c80bb02c614b4359c66b1afe34646d2913b06121acc6c54249811a019c382816d1a8e47ac06786c90fbe1d9c95c80bb119209248c54d478e0a05b495c80bb011a058c0338d470bee328406786c90fbe1d9c96a8d0d1aca48449428d5aa5ab1b243ef876702da4ae40b1852d25a702ec0468da51a324bfc9088d8a9a8f1c140b692b900e602ec04680671192328406786c90fbe1d9c1248d0d1aca48446ad809925a9092628986810491232638285f68e771144464470582da4ae40b1866b0e0a0cdc1af8da124520b1c174873b1a8e1a648fac08d00ce342c14980cf0d961f3436f88a318f9351e2448d46a35f4adc0ea473b8e0a05b40b1866b06be0ba41ad8361066e48a46d092b90176023403391f50d321cec9808483235e0a4c06786c70d921f743ef86f10ece148c297921103aa3312908c38924ad47e61ee8013071204e464351af82da3684908473b87fe02ec04680670a261cec14980cf0d961f343ad91f9235d47d6382816d1b42122c6a6870502da058c335835f05d2122c3368547066e48a495c80bb011a019c39d91f5019e4aa412692cb97ba146c5e452a98cd62c9428d8b1ea3eb1214382816d02c619ac1af82e9066e48a403386cb0f9a1b7c6398c87020635d625f813298e71b2c3e6875b18e51cee3368547196e31dc29b84bf17851c1639d8705036a46242438d588e0b1cec0b692b90e0a328405d808d00ce033c36487df0ece35d48c5cd0d1ab2359489d93411ab535d60b692b90e0a32840468067019e1cec05d866b1aea1a0457383091ad317645944ae79a32121c688473b82da058c39d81b503662b9c63f473b82da4ae43828ca10176023403380cf23161b243ef87670e7635846b284831ab60e246b4473b82da4ae43828ca1011a019c06786cd0f6e1cec36587cd0eb61b243ef87110dd2462c06b80730176477c184817500260044487824f0af6098496951dfa572346424186cb0f9a1d6c95c9309264a344a8c5c3ff0e0a05b405d808d02c6019c06786cb0f9a1d6c8c58d6523be2b9e5738d44a3bf31fc25f91af979217a41f0518b811a019c06786c90fbe1ba436387dd0d5e0ffc05d918b0d024c22573c07305ba08e4018813e8e0b05b495c80bb011a019c2458485091246243828d591a2235dc1848291019e1b243ef86e90e221d9c5735189836a06dc6b042218cda14dc2a382208e0b1214245816d2572023403387050316033c6a5ccbf052232da382c16d257202ec04680670cda151c0c580cf044214dc6b082911a3108863358b2517ba09341a58d0c83171b6c36587cd0eb61b243ef86e902d2243c9658d5a82db058c0c5816d08d608842fb8699263211f491c422188d611bc296933682db05b4110818b02c614b419b870525410886110816d831619ac0b1816c8443352c0c582210d3219ac0b1835b06da1c148b38d468e0b4634336854723121c128c6c1630cd60d6c1b68cbca31302ec29b93349a97062c0b1866b06b60db46a581ab1979352e110818b0d3219ac0b1835b06da352c6784bdb996a19b42a38d010a6e2f742f48bda9a97058c0c5866b06be0b1c1ad836d06c2023403382970afe033c8c486c704821f7465e8cd90de24aa40e7422182c6062c335835b06da08846a55189a3ea033a110c18b091630dc244866b02c60d6c1b682211a8d30de0db81ab199908860c5866b02c60d6c1b68cf103161214335816306b60db40468221051e1b6c6a4838902d219ac0b1835b06da02ec04687590fbe1d9c21b84511a164bbc61b422182c619ac1af82c700ce033c36587cd0eb61c0436d890f002a08d20c5c18b044235728a9cd6519e6188430d83d3262508860b1822108d614b46c993191b4a11f423c91532665364e23585f6844308840c593270176188430d84870916354c996931319f908860c582210bee33826aad18d02e5))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c21a923d011e033c36387dd0ede126c29b8bc70bae333a5e3c51b178d1a7e05d85412442019c6d28d191a023234279c08f03be0b2c34f4435a4420ffc07780bb03f2019c21a8c55011e033c36386cb0fba1f343b7875b09364bcc28a8c8f09e6341262acd1d0afe33a221ad22101de019c988808f08691a5605d81f919621a5495c8c548d2b02ec658829907fe03bc23581f9192e15fc34a8c55a50e120c2f746958176019c94f92ef192a309c1208694963f02ec65885ef8d0232b221ac0cf0d8e1b2c3ee87cd0ede1d6c976433f8176058c338866b0a3e0cfc64f8d5d012a47040c18025021217bc05d89b5193e4a3c033846b090a122c2448d5b1ac235641c48d3e867f0cfc2fb434b8cde02540498099184e119439d8ca6867f10d428f80bb02c619ac06d846b090a122c2a08c63067e32a46d08d87043e060c0488c8901f212fc58f834b18a9318e05d848b0a82122423580df01b6147c0b180670cd62c2c652808f0522087c0c180cf190a03e436587cd0dbe04c466b82cb19f10cfe05d848b0a82121423580db086a147c0b1866b067e22546538d8b011e0a4410f8183190e03e425f8b1f18ab0d2492a433f98aa4ae405d848b0a8211ac06f80db0a3e058c033866b067e087c0c1803101f208ec2bd8169028a1d7414887b71a3231dc3708d74867f315495c80bb09161504235851f19320a4419f4c558176122c2a0848508d6036c28f81630cd6318c67d8895194e362c14a808f18a9318e05d848b0a8211ac06d81630cd6318c0c1803104be351c1488d69852a33a26a3c51f067d318e05d848b0a8211ac28f8c97052a0cfa21ac51f0176058c338866b086a327c6ae80952382060c01281090bde02ec4da8c9f251e07e4033846b090a122c2448d5b1ac2351c6ac4b0d812a47040c18025021217be6b480e2886b147c2fb80bb09161504244848508d6037c06d85ef0522023c0b180670cd6033c36587cd0dbe10d466b8c631952368410f8183161a322266bc0bb02c6019c3358ca5043e060c642803101f248540984c638176058c033866b067e329c6c5821f0306321c586c0f91ae910d62f7808f052202ec245854108d6019c06786c90fbe1a5c244848501b610d466b8b0d1b0d10d604780bb03f2058c033866b194a33e46bb818303be10d407c8109002e00f46314cd78176122c2a0848508d6036c0b1866b067e329c6c58cfb18ab087c0c18c8701f223261658d6e8bdf02ec0b186710cd6335c46492b91a2a32642f780952382060c0848c55265635a607a81a698ab02ec64c821f18ee19ac04a81630306042462a803d03f2019c242848b0912225468c8b0b1a8f10d469fc3ff097e01f41ee8cdfa39e1aba352c0bb02c619ac64f8d0d012a1a92464c5f719ae02ec06d8485091612244648b0b112a150414a8b0c99af039c0779328961b024423580bb00ce033c36587cd0eb60cfc6548da10db6087c9098c88961702ec0b1866b194a1a9468848c98176058c3358c970d4a33a244ac0bb02c619ac6538d130d4b482c0c14541837206f4646821f19590cfe36d814580ce02443528168817705140768cbb01760514076918c8177058c05d814501ce03bc19f85408ecf33cc6b286210c3616b46ac857f17cd15063358d351aba366499483090d022ca46ca85c11b0e120c464443ba3ba1d6219fc14501de039c07280bb02c619ac69a8d5d18864ca41848093112a038c2458da11376051405d866d0cd601e458592a909d2150219dc33f067509269038d4282db496c6824145828a05b469a4145828a11bc239846d266e2c348c3418b86120b2c55a4145828a05b40c5824904120a6c69686bd011a058c0338ced0876033c0db91671a7510ee0b180670cd61b2436587df0f9a1d9c380843b1a12025c12f835f19ae07641638241045910ee89d8d31017602342e0925708760e1c2498d291a7e103c5bd424982da062c0a28d251a5a350c66f93270491337e0b684870491062e0a2816d253a34b20a2c16d0176188430d83d303160514104829b0b5a4b74676414582da062c0a281630a5a34943abcd4304931a0469d418b8bee05160b680bb028a4ae40c582090cd64b1c6b48d42831705140b1866b0916062c8c48c2d23dd062e242848b028a4ae41ff816d0176058c033866b03160d7c16382d705d209243ab8b271792093458f475787fe023403380cf0d961f343ad86df23f235343ab92a6964f34ec25f8c7a84930f4c68c8d1318ee0e248dc84bf0dca1d841ee418b890a05b4046806719be051495c8248828b0ffc1e9816d0176188430d81450b5a1af40c581b5036e35946928ced1a762c9c2bf848317ce17046984b2780ce33b466b8d470afe0904351418b82da051435e808d02c6019c33580cf03161b2c3e68701164e0d7c14d82c724ce33b2593c16d028a1af40c5824701760f4c30d86210b5a19ac67692c71a8615fc59346bd86b21af414d418b82da05140468ced19ae350c0ed931c828b05b42458145036e34ea0a2c48b02da34ec0b68145031631ce1478cec8317058c335818b06b612148c98757811a019c63980ce828b19ac24280db07fe05b4684825f03b205b4046806719da34c466b8389007e090403f86af0fba1d5c34983dd002e12fc25b80fd18f634e40a28c589a8f058c335835f058e036c6768cd7048248220c5c48502da) (ReplayFast.packedGroup 6 0x315468a83df07fa052468b433f9a2a02ec5fd80f71932344c038816d0cda32dc07881630d9e038c2a38d1909f61c120b6c16d05220a3c679416d9ad234320b1c4892432122c23591e9019e058c0b691bc83f313ec6a6416d8cda122c2a380bb0ce20dec91a80bb02da051c60b416d817605b40a38c0482db02ec18481470a4e4aa20b1c6cd0f6e1e5436487df0dd211ac6868d131932344468a8d19196e13ec29b8521096e4b7c68b40bb8cd6058c0b6851f01760d6c1af8361058e0ba40fc833f248e176c2418b0c867f07e405d869d02d907e605d816d03f2058c8d141f983f205b405d81630cd60d7c17482c706b60d8495c8b0d0d2a176c245869883f305b405d81630cd60d7c17492b90a3e47c48ec8bc6817705b40b1866b0176026421a818300661124241835b06be0d8416385da8177058c3358435012a060c018825f086a0cfc05d81f90bd6225236cc7b70db11a5628f80bb03f249c42e092728bd705b40b1866b06b60d7c1b082c70d9e176e335809502c6060c07c91c1030a087c28f85db257a06ec66645db98e206c4646451f82da17ac28f85db0d2a1a7665582088d2b05b42f5851f0bb6058c335835f05d20b1c1ad83612572026447491c103061a74586818501f2121434a82930d3117ae28f816d0bd6058c335835f05d20b5c95c89eb0cd62c2c0b1816d06be01dc96b4b0b817607e45e38c99049a17dc6548c9318de19b4335848b091232b42a39321194927ae0b685eb02c619ac1af82d706b619c433688e907021a76335809502c6060c07c8031238206140b6835f05d20b1c1ad8361257201cc0338b0d0d2a035c235808f238a033c34e8c7091d305b42f581630cd60d7c16b80bb193917ae0b686250c36176c474821f0bd61f4e3e992fb06da0bd2474c0ed0176324a2edc16d02c6189430d866b0bb60d6c1af8361058e23a404a821f2382060c17a8185006203e41b6825f18e61a52474c66b02da058c1ad80bb2546326a2edc8e902da02ec0fc89eb0bb61a624f5cd9311d310d4335809502c6060c07c80312382061410f816d00ce0d6c1af825f06c20b1c34a808f019e1b1c36587dd0f9a1bc436f81cf026231c221ac435067f05b405d81630c4a186c335835b06be0db44f582f482db0cfc0b68d248eaf019c067869d80ce1a720b6c33f02da32ac04c81630cd610d40c180330892120c3ab46a58a5a362a0b6c6a502da4ae419f80bb112a07e20b6c16d067e02ec0b18435043e23a40dc854122ce3212474c33f02da48143528359067e10d412480910cd602540b1818301f217ac10f8067019e1b2c3e686df00ce31ec34fc69f19d905b6352833f017607e40b692b9112913ce2798c8e912b34c468485c11a8505b6352833f017610d444a854119ba05b45854895867e1a941ac84350cd602540b1818301f200c410f85eb112a14b43528359067e10d404a821f0bd619ac0b18183006203e444a83d30dfe019c47480cf0d961f3436f8b1f0d4a0cfc1ac8435043e19ac04a8163030603e42f583d30dfe3382474c61b07a618842d680911b22321c6c59241097e23a2670cd31223231ec593809124a92256335825f11291a9635285f699bb02ec0b1852d0a812c7e63a925302651a9619f84891a5a0cfc33580db02c610d40c1803104be318c08480bb0916150406f86a5047615ec58f4c63a646342258fcc631a691a9619f8d351a6211ac19f93030176122c2a08d46886b02ec64d433f817607e40b180670cd60cfc21a8c9f136a359404a8183251e00cc352808f052617046ad913b0892356423584830a3e35746b083ff0376463a352c6a5086b10d40b1852d163d335e2e08d14963f0cfc21a8163163e2c36338866b16192f1e05d929a8d2b31dc95e8cb6886b10d434a8b0b81b602ec0fc81630cd6354c2418ca91b0e060c2e0803104be345234ac33f19c210d623580df01b60cfc05d816300ce19ac0778435161615045e392b924421a5410f8183006203e411d8cd7085644ec9348c85011e033c34ec2390d960b1c34e4cd7a57202ec0fc848d0b2a346c6d385c11b1d2f1e05d84351616150419f8359178d2c2e06d80bb03f2058c66e916709062c2c2e08d76978f03bc23580db02c6019c3358695043e060c01880f904be2254215913b24d233e4642808f059647ca44ac46b017607e40338895011e033c36587cd0dbe2f1c2e08cfb0d3e321a5e3c067191e1a7c682489588d6036c033889519d231dc04882cb019e47dc930469581de11ac06d80bb03f2019c3358ca5196244ec9438ca7253e4bbc12d8091192a309c13080cf007e114491680a2886b037c06d833f017607e40b1866b0d2a087c0c180310212097c910816d047615ec21a8483178e318e1ff80ef08d6036c0338145112a3194047803d231d10d619f869502da037c33580db02c6060c018823b0af6097c91083ff01de11ac05d80670a8248f404780cf0d8e1b2c3ee87cd0d5e1d6c927416d8cd6036c0b181830062097c07c821f017607e421a848302da2f1e0dc8c8f190e13ce2e08c7682db4884077846b017607e403384f318aa023c06786cb0f9a1b7c0b680670afe323c34fc2cb026113ce077846b01b6019c0a28d9119f622542798c86886b087c30d83d30c4216b433580db02c6060c018825f244203e401983ff01de11ac05d81f900ce150424684470896)) (q (ReplayFast.packedGroup 6 0x2341ac866b012e097c0ec8d5907121a5463f81030366005c34b87df0d92033c0748cbe8d2b02ec34a8c048be302340c5866b02c6025c12f8027003e096c13092ef253e091c312861b036a17c41e991670d6603dc34a80e305f22b2c5688d8f0cde11943bf88c915a60b2c6814ad390ee175c92248c99a0a0b2c4644ad181ee009c00f8acd882e021a565c0f707d2021a464cd9925f245b42288acc8d6702ec2a08c0e8d2b058c04b866b0d2a097a2a0c0bb183a11e45fc806b0a8117c60da808d03160d640b192ef0c4a188430d866f0b5a17c417c84650d6633ec6438d9124820b2c577850315a11ace33792ef08ca025c94f866b04b6098412f808d0c3618842d686ff2432076412386b3119229a49618cfd19a211440758045245e32d2534c2cb1912308c1a48b1091934bbc123887713ca4b0c4648cfc90ef21dc57749e58afe35ec61f88c988a217a4569487795ee10c456846b3811a323c6cc92f9153a361408188768be3186c0c586ff243219ac0b1809704be00c4013825b04c24bbc94f86250be21aca44bc0bb183a22463408c16831719ac0b1809704be4bbc05d86250c3619bc23285f7091612240c58cad194a327c6538bf3192e32a4613869508a20be463782cb097e2b2a0c5c1630bee1224245866f25de1194335809704be091c05d818b180a356c6ae85ed1ac2356434a845109f631fc43fc4bf1721062e046818b02c6025c335825b04c2097c977929f2432476498286b30d2a21fc67d8c871aee361c6208d8b052a0b2c08184bf01d6495243fd1d90c36189417c85f701ae4864046866f25de1194335809704be0764013801f04b6098494f82470ce218843bf810310fe13ec19d85f3010e16a444892bb083a0b2c0d28c5319ea4b0c67e818d08ae2572448cae3097e12e428d8d7d09d22baa43fcd951afe338c62388778712011422880eb0146005c8db86be8eff19bc232866b23c632246118451161e0d2456646b38176150460746958062009c312861b0be3051c178813e8a8302ec5fc8c1117ee2fac14a804508a203ac1a5d2e70145058e310861b0cd6058c0c588e9036a46246ad8cf31a1a35948b385c10b5a35643b3857f02d62cc20c5c18b193e47642a0418ba3b246220b1c163031623a41a585f10d66356c6b285c10d2a14b439dc3d318761dfa359c6b31b221a048b38d8a8d670c241e986250c360be433586b30d2a1cec59484f30b820b2c682473b87a61acc296873a8d2b121c34a473b89f6478c1658d008d670c243358ab5157213ec2e092ab1b4917c61a5818b11d202ec2f88c051ab635942e0876709f635846a28153189917c630d818b0c4216b41a588e90c4a058c17c866b061217c467d8c871b2249041658ab68be30d2c0c588e90c4a186c0b182f902da47a42f846a58cd60b2c6428c8f09e6316a2f8c3090cd613d45948ab50b82341490c81df059632146388c89191e13cc2bf80f10be1147e05d866b17f22fc49988c1c8697062c47486250c36058c17c8d0d1a2633a463b8d1d05960cfc8b392ea867f188430d8d110b5a315427a8aee8317189430d816305f202ec337818b125a327c6538bf3192e31bc654806f01ee0b2c19f848901c6024c28f834a867f325c63782cb23b2329465684bf09e22b8a0c5c163067e1a9403a83d30912459c312861b05f219bc0c580f701c6024c23286b31ab630ec6ae873b18711ace335830910e6225c452889123c610c41658cfa8d4b189430d82f902da47a490c85f723b211ac3528d5b19e635646b08c7f1aba0e2425f84fb15c6279411483e3086a29a2352d1d90bee0c2423592190cda151c35991e30d4a040c67d8d771b16176c46446b38cd62ad49548d0105963232352c46b09f6478c6808ccd1b42040c16580f123e5062e312861b05f202ec3358bf917e23014293818a867f189430d82f9017619bc5fd8d0d1a2633a463b806f01ee0b2c19f848901c6024c446887f0a3f11942188876867f31dc8ec8d111a3212fc27d8ae282c70cfc0b188e90d66147c8b383d30d4a356c61d8ac19aca17043bfcd61197e19b42a38d5d0a6e2f72352d16707a623a43528ac10d021dfa560c3090cd64732352d16707a645b434ecda50cda1a7228fc61b0c4216b428f86710cd61a946ad8cf31ab235948a9857f0b822cc40b3922513111a965608d910d021a92560c52d13d70c244f585c10d024bf24f5c66d1b4a13ec34ec5470d3a3662474d25912591ace19f81630a3e1acc382c1471a911ace30d81630c4247a419f851f0d2a459c2d6851302da19ac3598cf31ab235942bf85c10ece2cc40b3922713111ace90c846b01ae19ac18486b309ea2ca42e08ccf01e2033c36487df0dd21c446aa46b3a3a248e234ac48d07a61a5433685470e0a358427a86b28e0b13ec560869d197e359429b85c117b91a7633583090d022c9429b8cce8d2b356c2f5d20f1b15147e05d86210c3619ac5fc8c05181e307418485c11652149c8b385ad18b630320b1c16d0a3e32a464980f102c617da28fc5f7067e05b42458163086a176c28f8ccd01e236822edcd8701e2331228fc3090cda151c224c4fb255110d66ae80f1197d10ce05d8bf501e2304219fc33f23d210cc296923c886732dc6898d1d08f233a4035816d0866033c0788d148867347423c8ce900d602ec5fd86cb0f9a1d6c2198ae70712) (q (ReplayFast.packedGroup 6 0x32fc95c85ed1aba10d46ac82210a6e01b406786cd0f6e1e5429084bf096e31fc0a48d5e82e7058c95c81731a260c246c58cc50cda19ac2a38d870a6e2c9428e8b2082e7058c0b9889701ee0a948c492b923d219c4336837b0a3e062a12ac28b0541062e224818b199a03c423682548893365434e8d1484ab19b42a392210cd611240c58da51a320c242e081dd114249ac12a418b8d3a4c420b9c163257205cc07b82a525721ba46c985ed0d9e062c2a046e98522352c68c8d1509f608820c5c66d0a8e4ae43748d9503163452374d2b901e232dc0c58ccc8d9f19b42a3866b00da34446bf8d7b19860c2429b88988bdb12246d14541a3124ae48f48541019d11263358cd319c632cc18484fb0891150636487df0e221b1c3ee876f0ce219b41bd851f01ee4ae48f480730cde17dc15080db04c20a2c04d804f010e4aec17d83f5034208e405b81d908961f8c9948cb71a3214dc24d451f80e60bec8be417381762fec18485ec82c705cc0b18c9a82e705cc0b18d24867f01bc029808684b70cf419f417382c634c40b981630a3e071c312861b05f219b4338837d09ea0cea0e5c5c11b4905ce0b18d3102c605cc367866d0ce20df498181b5011a02ec5ff8ced0492350c0e58d3b04b6013c079852d00d602ec5ff806f090e34d46968541071215fc36587cd0eb6021c1fa83de84b7025c338866f0cd6475412d41cb8c4a186c0e546cf82c605cc3358895258e44020b9c1631a62058c0b992770cde19c404b866b04b6097c0f3828d004e02ec367848b01c603cc5ff46cf8cda19c41be86b38cda19ac65d8d3b09f6151c69a853716a60cf45924173a4ee058c0b98d308d2b1b34067451f8cda19c40b1837d02ce189430d8d3b039713ec0e5833b049f051c17c417382e6058c67641cb8ce2189430d866d05e20de419d417382c6059c98181cb0d9e03cc03581b5011a342418481df0be21b243ef86e90e22093c130922b0a3e06140b9816f0206478a2f8cd350a8311b406780f11975147e0798671039b489491541cb8cda19c40b1837d0cde11940d186cf0ce219bc144866d0cd6151c68483090d2a13ec4a08b0f164a2bfc50b809d039a30aa0b3c0bb17fd058e335816301b206a40b38c9f194e325c048806b052a49dc4748cb1253e4bbc12d8479192a309c130804503960d2c0748c9283971144654416782c6036405d866b02ce147c60281cb1a1a1acc12f41cb82c6147c0b38cf31ab623246b285c10a82186c0e591b5252a0d648ff806b0176301404681a901c2035406e80d90c4219bc21a80cf0d921f7c388825104c217c402780b9159a11842d2838f08220fb22f8cd5d1ab619c43378c3908ca068c228818912c515060e3873a8a3f059c0b180d90176189430d866b1192147c6078cfb0a820be464382cb0be2344c12f8ad11b1d17c66c8866b0612176455c45418a3e02ec3828c0e8a3f19ac0b180d90a3e097c12d82610ce24bbc0d1929f048e189430d89e505f223240b3808d03521884337854108ca2b442d28da715a60d2437f82cb19fa2c44961451f82c617c4312861b13ca0be4464851f02cd17be03591d28a3f147c06a80dd0c42186c2f7804f159a16943b383092406369a2f8c5f113cb058c0e388c901aa19c43368897028e24c61bd82a48d3b13ec340869c919349dc0b1487782a62f4a3b3c0d501ba02ec3368bfb009e1ce629180870d4b13a42a445ef8ce219bc335846503461a94184833f0dfe0b2c67e8cb50bde30ba37fc66b18e232242f78c228d4b345465b8ce9186231dc2288189059624c234ac66b188e33346ca85ef8312114449d45ed8cda151c05d866b0a4e305c6088bf5089314dc592433f8cd62ae455a84311565062e184844882cf02340b181a901c248642fb86ff06b2062c6ad8cf31aca35648ff83890afe0cfc63f810302ce170468685ed253e336c02280170d2e1f7c3648759019e484c074920082cf186c67980e10bee35946ac857f0176301431085ad0ce219ac3b38b3102ce26246a2814d03410cfe67980e10bee35946ac857f0c3618842d6867102561ce465f84fb0ece170468685ed25de06240d1897e8317186c0b180e10bee18842d68625031633ec6c89241067e0be464382cb0bb22bda19fc1c72675062e0b180e10bee0d6430d86210b5a06a4312866b03160be42f7809b25de1a5419f86a525861dfe18491cc8d4b0b2c352830918ed0cfe335833f06124cba28fc0bb17f60c2428f46958c3618842d686ff011a02ec337866b183a34146478d991b0a333c97b82cb020603c455c8ab5156e495421883db1566369c558841d08c117be30d86210b5a1bfc90c86710cde11940d185ef0d2a33f46178cb508a22c440c4834912611a56337846514d2279443b45ef8cd634146478d99189217bc165845106122aca2f8c1cb02c5062e0b180e10bee0d6437f9219011a19c4312861b0cda071c44b89eb247a4a7c0a382f106f60cec27d8ce31b2a3334977818b188d17be0468d9925f22a74667818b88a203ac022922e82c7062c2f88c9f1962058c8b385ee82c7058c2f8818b1962325c6538c9f25de1894310861b0cde16b4652857f0d2a0be463782cb08ca21da34ac5f101762fcc0a38c9c8be319ac0b1809704be02ec2f88c050d2a1ace5688d628d2b058c12385f10bda4a7c66d804519e601ac0c592951ab6) (ReplayFast.packedGroup 6 0x13cc30d8625089e0bd40e291bb0b86058c30d8625089e0bd40e291bb09e603dc0718671034602443358d0b0b820a6c24482212432050493c8941049a47122e1c0f7186e024427d8d011a32311c035828f031203a48e244f382e6113e0b1866b06da4a941ad437981762fd4496867103462fac0c4898086b302ec5f98bf50a4e2fdc5f58103008a0624074809f02e2095635d82058fba1b9a0c1d1910469058e1ac81631a9105b6012844e82c70d646a2816302da0d640b981830bb601bc0b086250c36087c17982050cda19c41bc80950cde19ac12a92b90b8645ac0c080d5038608e40f282850172069c0a784f30be232f22e1c06f089f00c411c418382c6176c0378359043e19bc0c180d5010e170c946844f02b1170e33784648307058c2ed806f06b2087c04a86710cde19ac8e081830212069c0ac80f3010e113e20d846086b305b4692816d1a6205b41ac92b918c619b4338837d02c6059c0a6815309e601a40dc85c3038617c46278ccb199a03ec25c844e8be319b42a2866b1a7234ec25c8535169e0cf459045c382c605b433892b918c6059c27981b900d2025433591c10306069c07c80f30be2170c34f844f82661b843db86cd089d1a7e66584b9189a33322f8c07308d6038a2e1c16d02ce13cc0dc81630ce247040d380f30cd602540c180f9006202440b692b918c6087c69c85c3112a2f3c6268d3a8b8701cc2f680e3047234b424582c7164e34d4078925489e705b419d816286b305b4692816d1a62058c0b68167029a087c37f9303067606e4227835901f63162227c0910be10d660dc86cb0f9a1b7c34f433b843e31ea0bfc0fb026105b60b6816302fe356c6a281610176301403980f72572343421a8205047217040188d6524ee45aa0bfc16d257201cc0b1821f0ce2189430d866d0cde0cec1bd82f302fe45f496c433b82c605b40398359047200c48b581c3043e0584102833b01aa054c0d480e10cd602540c0866d0a8e113c6628c871b12362c29a84b915ca0d24590444f830a4ae410f85f7194213cc03482a506c2170c28f8091089e470a19dc16d257202ec6078bfb0676170460e435986b21b1e07b84348b8732dc2e08cce8397072c68c444fa33a03c466b435982da058c05d8c0f06760d6460e443585f60a921acc0bb25722fec23c8291043e2fc40348bf5035e024421980cf0d921f7c34b80bb043e2fc40348091012a19ac3408c170386459c0c18bd5181a03e40848bf707122fbc0ee8049002d0cee224818a84b719ac12f41738176300a0b6c16302e6356c05d8c05012a19c4335816d25de097c0188181034e05346a2416d817630142ed806f01ee021c1fa8091197e05844da81ad043e1bfc0b68d5d086a11b406786c70fba1dbc6a2846d017630140a98d5f0a76113c24d425584b60cea0b9c163043e189430d82f902e603dc04a86710cd60954977825f006206040d392bb054909560b1821f0c4a186c17c825506b219c433685c306f605cc2f5c0f70549176e02880950ce219ac96445c382e6053407b8161040a17ac2ed82a5029a087c18085c28bb719c40d385db2381170e02786db1b1e13cc0dc8d1b0b8231b48ce80fb0b851b6e07b806f010e184c310861b0cde2b3420e85ad0aee16da2f5c173029a03dc5ea92d10bb7070c0d48161040a087c04a86710cd608840d3818101f217ac2e1c6ff012213cc28f80cf0d961f3436f8131059633a42e08d0484ab058c10f86250c360be40b98161040a0254338866f0cd60954977825f08ca00c40c081a72576053419d8d4904b710c463e85c304b509560b1821f0c4a186c17c817301ee19c4336816d0dd2095449845c3859633c212dc25b157909560b980f7054a05cc0a9814d043e1bfc1b0825519f649cc66285db190e361c6328d89059603ec29d91af026109560b980f70db6058410285c304aa0a8407b806f009e021c1808153029a0584102821f0bee17cc0708c51238210742d880b30e021ce42188711059633f42268cf48e232bcc4d88a590e222bb239cc66d0a921ce41658cfd18a633fc67a84b1171614ec65a473994a626ac56a8acf0e2318d4382c20722251c063368549191231c46258c8b190214ec258844d171509560b980f70ce219bc12a46e98dd2058a37fc06900d631d2374d27717a91b6e10f8d1319d232dc9388c771a2a024403582cb08da03c406786cb0f9a1b7c380813100d603e4008916b046a1b3e0708d6c82e70584102821f012a02ec3358bf9181e2fd45f88295035e0b2c0b98c1d0b822fec12f803122d6070c4484173812201ac05d866b182210cc23680cf0d961f3438086db046a07640ef825f17f5058e0b98163257223a465784498b1e17ca0b9c1731a4a05cc2248d308d3b079410e454183ca086a28fc46d08f23662224c16302e6059c95c84491a120c2428f85410d3a1ace06a80d70a591a7695c866d0a8201cc39c45419a121a7469d451f8cde19ac028804f23da015493c846712822514218893a889305cc336867106fa17dc24586b282e7112405d8c050a8205ca224c173089202ec2a08c0e889311240b981630a3e150607b86710cda0a9443b837a8a3f4ae405d866b183a1dfc5fd4449a3b205ca110c221199203ac615422181e203a4621418b8176306a0b9c163257247a48c481731ab634346b084fb1582358423b80bb180a)))) (q (q (ReplayFast.packedGroup 6 0x2b2e1b6829c958315b42de4abd86e619fa55cc03b080a115c03e8ab7916a028255ac1c922452ace29d849a95630e141ee4a9d820e04fa534c0332265294e0e880a113d748fc37949e5891617e24dac48703f126c636b86be935730d424d49a7a4be07424bfc38f12c3121c899493b88ae0282498c2c706ad1b4e36986f1023e073c487c2bf22ba1d0c1b148e98a760742464c40f2265228e2c681f8914315b43e64899826646c411a48978ada19842de4895871e44ca448c409010121de388844b0765203e29a84b903a24adc0994139897e04e23f2c47f238d1f8e25881208fc307a410b47df830a04a23eec027042d1f5692e807e8fa71a6c3904287870a0f7a141c2870cfa0a0a3e6c38f0f97103c1e647c9877e17348a185708f8b15b41e6460f8eee183a3e0c10303561afc35d86c123f6081437b813102de073c163830506c20d5a3dbc38f07990e561ca83930c590a0602c828108be02e23d9c26101690bde03d91ad0e010bbe177861f05ed1c5638a930f069d1d5e03987568697022c1a5470380d61c0a3d6c0752259051623a81448d4701b435147ab835a479a3d4c08f0fc51e96077931e8f470244908479d88ee484a3cdc08b134d05fe0d6817e8f3301d45664797835a4bd23cac46f121d1e46045924c8f1b102489a407f80ce01fa03dc06700f501f6033807c8103019c040416f811a05ba116c06b0459028e04580a284a3023c1284171811a05c20bac08d02e90f7e03683de813f022c04f4439812210e21eec06d07b90f8e03683e287c301b41f0423180d608c211ac06b046908be035822e827301a409c413380d204ca09ac069026904de0348136826301a40984437812210da050c08b0141029604580a484a7023c129478b8faa1f22396c7d50e591e163ea87a28e331f8438c40178f9a005a3b2c7cd0f151b5e3e686d688ff1f7423f46938fba1a4a3a5c7dd0ec91d263a587488e6f1d2c39b47298e961ca238fc74b0e3d1c363a5870c8eff1e743cd47778f3a1e123b6c7c10f651d9e3e087aa8eb71f043d2469b8fca1a6a3aac7e50f591d3e3f287a88e7f1cfc3cc473d8e7e1e4239dc73f0eed1ce639f87548dfb1e5c37e471d8f6e1e3237bc7b70ded1a5e3ef86968e231f7c3a746fb8fbe1bea307c7cb0c1d1a6e3e2860e802f1a6c00b46978d2e005a349c693002d0e86076806707411c0608186ff80d2476a1bcc1ab06f11ba6317911e817b024c05e40b9812602e22b9c6310ae508e603982388887026422144478132111a11ec073047908ee039823a847f01cc11f425f812e097a12cc09704b1097604b825c864319ac19046638c5e198a1f6c07507d904fe038813e816f024c05b40b5812602d22b8c6310ae115e631885788aeb18c42ba45778c6215da043c06f010d199631786648cd318bc33446678c5e199a193c66b064d0c8e3358322863f19ac18f46e7812a44120bec09502f905ee04a817a830302540c043ef80ea0fba1f8c07507e1033e21580ce8dc30e5c89446df80a6447236dc0bb18391b4605d8c148d9b02ec60846cb8176303a364c0bb18191a7e05d8c088c2702ec5fd45f181762fe22edc0bb17ed149e05d8bf489eb02ec5f844f381762fba227c0bb17d50fce05d8bf28797173433f43a1a48601ea1bfc261042d0de604680fd030e05ba1bbc7270f821c721acc5d105090a6e14d8189030e396a14dce87031a3ba2126c1b5049a4adc0e7425b8ba21182126c1b500d60b2c45142218ada0f2a0fcc07507e507363cb873c83970dfc33b8376819f058c312861b019e087c3e940cf82c60244338866b019e0d7c8c1918501b203840d481c50392072c94f92ef2342096c0d18261003e17dc34c81cd03f20934110892c849b058c067866b06be03842fb8d0e839b02ec1ac8bf08397033c12681cd0396058c8a6866b06be2bc40b9804f039246148c189ef05361a640fc8be704522f6c67e41f98c42186c2d28acd0b59072e126892d02c619ac06781ca839b093449681630cd6033c1af81c9229a19c433681a306f207e44c09279039a053c2a292ca83f3058c335835f039207e21bcc0bb0a4e0de214dc1630cd64a0a126c0cf02c64534335835f01c2342c2e085f7053507366668189188d072e1af81c9229a07e2067c163066e19c430986250c3619b422782f509e6033c97781a3028249e40a48667189a072c49684f51301072e0e581f91939072e4c185d92215033e27981630c36189422782f5038a18840e580cf039a459c8ec85ad049a1a62110d2650441093649686710346050493c9265130108862ef8be6839b24b433881a3028249e40fc8980839703dc0b1861b0c4a0bd48dd8671039a058c0e280f70126038c02786710c4a188431182790282021c0fa81a1027600dc05b83e507720e82067c1630c36189422782f5038a19c4310866f0346033c8b391d90b5a1a6447485c119d232dc6188d11031215fc4bf843108ca2582067c671034613cc30d8625089e0bd4336866f019e324c6568c2708ca32a42a3853708a208844af40cf89e6186c312844f05ea033c33881a3039613ec4078221828249e20e5c0db0bee072a067c163186e13cc07b861b0c4a113c17a81c523760244071846b049a32d46668cb7185601ac14784fb0b820a6c24482211992330c067845107121b4421b85c38e7e1db2126c163186e) (ReplayFast.packedGroup 6 0x9047124d6186c2356a6afc34122a235761b187490fd930c61998c309ab7034c1524d5980e601bc71e90510482406a6aac8750452230a6a9c8e10a0e23326a6c8bf1a97141c45c4d4980ea01cc1ed904c9a8f220428388789a8b23ec28388d69a8701d40398d389a7f20b469dc507104d34e62a985a89a6301d40378e150482401a68ec019004e087268dc01f0471346635a875d07fe4a0268bc6a3045d34561598d0386560c8212ac0eb036e063427d893b04aa340a689c38507f20f72688c1db1a1f0a5c11747d589361f543b947698ea21da2686c48907d9342e2ca8cac9a1309c41504d058722110a681c0fd031a05c2680c1ef047133fe196867e82eb13ec0ba4cfd80d206ec9584cfb873e18b267cc28f046933d607980868eab1d543904c37865230da679c07100de055a674c073047600b40714ce38fa21e842af4ce18cd60ca433f4cdd8d1e44da66bc3ad199715342af4cbd8756157a65bccb70eb61584303860d0caa457c1614cb78e4e1f5c1618c178c12195240ac5531029237e2ec854d182e171244ec5d70aa2171243dc3330ba202cc144487387760f0c01b484f8f42210e3dd85fe9083408481b85c1208120863c287bc90331a3433248158b6215c2249c4930bf9204e4098e71089a39b2409c45108a63dba3fec28f08fd1fee016823886bf13ac333429b99c23374180881906be0a6c3fd884319920ac431d884d0ffa204c267884e9027210408e82c1100f1ca43ed86568ff71fec664887a8ff72084016823906da21cc664889d0ba2201c66587fa900f18ec4098807102a19542a687d10fae1e84354855f08aa181244ec32f0126006c04b802d043a0a2a439c82106ea0cbc423c6310b9e19fa3fdccd7196e0c243fd4821865e024c04b82890506173c65e48038eb61c9a14dc301103221cc31d829b0fa2195214dc35f108e338c66e8301103221cc6648803065e18ec0498097005a02543d08239104219543eb92cd0d520a6c0fb889d05120db41218cb70ff60b2c46f8187031a39a244ec5cf114a334444e429b9992200c04c8093012e0a0c1b68cd70ff6229414d85c10bfd338e6648cca99b70aa41604861812602540d2435f860220641af8873104218ec43081ff10030aa492547ff8692442a3fdc093012a336c65b435f86022064664835f10021fec3ff863b03fe492494b435f9992332c1af488da56619521afccd7049603641af888d196d335e04b8cd719c606240c68ee299c7335c04980971c9e061c73f4ce181b202641af816299bf16bc10e487b9002143c43d48df9d9239140c48eca9033332440c850f11bd33261988cc899b7336c1658ec91e7a06447334cdd81b200ac09f45858b0a18b266dc093012a3e3476a81911ce91cd63b6873499af024c04b80951cee3e3c0c88ed6911b0d244464cd18a9a158265ec01b005a087265bc093012a32f465b8ee5031a3a0a65eccbd1f25333e04980951f2239e40c88ed8999b1b7c1c04ccb8056006c09448b5807601f445a87909993024c04a81a2998b04744304cc38f161fa265fc0d1054132f676d81911cf532de0c381891ca932d60f5823a996746b40984caf80b602e2305c6070c16130a0f8c1f103e618b2656c1e5047532a603581db0d252b4e1c78ad2994315fc1f04c9f8206059264ec09108ee11fa64ac5350a7638ea107c24103b6083a649c0f504de02e2647c1c1063605ea646c63d0d09322e24483f0991309ac12ec1e704b9321e94487ce990b1594640d1110ca9158e2a6856298ff11442268e5698fb1aa43eb4b1196220f725e7c46f07fe2f3c1f04c7b807611440504c7783be027c94c82bc98eb06cc081816e98e703bc23681648fc7012c3f146d5880e12c436a807c98e303ec0818e468dab1b540904c6f822a45a2636c6970d610596034816496472c8c15e4c6580c2316e2b6821c98b3018401b4c558c9a18b2629c0d70bed31462bb85cd0b9e02f2627c0d70476007c0434c4d837e043c09f4c4b835a47f409b4c4983820c6c1ab4c4786360972621c5c718830cdc123831e987f181c3414c3b81ea02e261cc7250e8930de1a882b3063d30c605981a6985f152c2b0474f8b061d3c3cf4c2b8a9648da613c4eb0a89308e346867e983b17643424c1b8602199a60bc55f0f0a1ec21e8c60d0ac50f1e1e3802107a11ed63da871f04c9305602d845b18230e441e444fd8a3a13f2187c33d061d303e045808f04cd303631385730ae201841c983c88b9317642e44c098aae00da602c6350cad0f2e31883ca9807155c2aa803691e70cac33f48d991e6140446c4bff85560c425fcc091011e2fe25fdd2b30f612fe62a685ca97ef0c6c9484bf5803a085a5f9d1650662038c04981a297e30e3c206913297df073c4f5809e97d7016c05b4be787d610b41c8846897b7017410e4bd5a47e1d625e9c3df179f337c03f4bc785323a625c8c04300d203a4593817f1663281c35d4b278322027a590c63104392c7e02083fb07be2c4666f807c961f013c05b4b0d837e043c0bd4b0b8ba2119a57fc4e90a852bde04f89eb03a12bbe07b8aed80aa446a573c1b9059604c2051c0eb008e115c0514ae380a6107c043459d807e01fa2cbc033021604340fc839b8b2e1674316439987360e643164ad586d60a8a116c1db258a46ac1164ad3881e0fb2567c261053d2b3603881c501c5)) (q (ReplayFast.packedGroup 6 0x3c9c077888518c23ca40388ecf00e63be4279853d07ea034c01480190a7e3b9c0d687c50ad60f34778867f0aba00fc0ed8241258a1ac435a86fb0dee08440e881d504c206141b08335016a39640c482631dba0c5c77f4d69910a0fd4487c02900320f220c1c18307fe3cd40c1853d121e0fec1ff8f1d1ad234747794d6980e63bec5f6c2411059243e1fa818307f6317420083ff00de13cc29e80d300e601c401480191e663b4477d8f1d1e6214fc77580ed035a1f142b583cd1de619fc2ae803f03b6090496286b10d6a1bec37b821103a20754130818506c202d419a8e5d0312098c76f83171e011fce03780731b72034c14a8dbf25e236ea1c5c57f052e488c90d83e300260e341c59255059a0b2432987f18d361f3a0c1c06f1b6a01bc0398db91b9201c46d98bed1b7a13cc1fa807500ca00a400c81ad02ae13246a6853f09d6371c442890f08de0fdc07883cd0f8a15ac2b38db70cfe076c6c98dcd0afe0a5c6b485ad0c9a1fcc6df82cb0fe2060a6c9c0df0bed35a648288d711ce12f426084b50d56194a29ec06f0a5e125c29e8d691b8d36463ae921b225e488c00581329ad314bc1678d69092e14f40378e1902a214f403784971c71354e2a985729a7716f42dd85530aed1dfe06985bd0b9e0a8229ecd3b0a7a05446c8453d892e36542008d930a0e19643e887d922ba1dfc29e850b1aa607dc16288649b430a549834d5381a601cc0388f7f209e40640d6803f04820e841b08d529b27365420083fb1b2634ec24b82cf00e6009c82790d71b324064120883c9b3315b45ed4d95859e35a424b807521c5364e69d8d911b260b3c6b4807502a243a26c9c4011a76364424b815121ed34ee24b8d3b1e6916ae8ae82c48b4f16ac30e85a69a77125c03a8f25092e0fd41fd8f1d00e63bec3e28ef3048234ea62ec029003218c41e68c5c9b2301c40378d4d02b9363e85583fb214d1f1601480190f8906660128019033204a268ec56d1a3913860c884e09b17362c7ca818d1d09362e0c881871cf9361e50381309af718d43414d7785960a546254d6989ba13444764d558ba202cc2344d4d87ea327e16784ee936306cc64f47f381ba0da41ae47798e621f42305c20d0ac9138605089b102410d6e037808b01221fcc6d5845b1c2d0b3e167835b0c1613846a487789a970a947004d498cc2034c03a806f054a38041ff906697a701bc70f490f80de372a457c015000a2f4a3bec8fb07b63522270c2cf0ef222bc27047799ad20d6a305c3010c1622bc860460b86b613b46a6860b0b5e34fc08c82cf0efa1de424b88d08ef30d6c26482cf092e1de23bec2cf080a243a3bcc8e111f612748ab914b0969182e0148019059e0d6c69f84ed079a0464264806f1a9622fc46888f9075a238424e84b50efa1de43ad91490abe182c1ff8e129a9713b424b8d4a9a7f01bc0388154921f0b3c03a806f07ee3852442c075110a0ffc2028f1a910b01d40378dc307ee370243cc879104d217e1ff8405214920665ea80a08ad700a400c856b07991e3632582fd1031138603a806f21da0ffc721435b915e0d6a213d2c50d5e08ac23f435b884e0b3c039806f0032009c71f90531a7e090485d901d21fa0bfc1ad821c884f355403a807300e2109c3469155060222bc81e8667215e3d9c324890e884f109c038806f05fe0572213c07500de006401384e10f1a109c2da85b3043a217c442820701a60a9403a80711ffa3d24487c4bb1a892406154890e8f1b138416780d300ea01bc3c683fd08120a94703478d8f1a22a443188bf10ea230429d82a9040e0afc8ae874306cd1e3603a806f06b61e3443a8229118619246a1435b8b5e240424b835a89c301d403984e11aee22bc8254d7780ea01bc6bd84270b6a35dc43484cb10cd35de00c8027043a034c152807300e23d347f984bb1aed2c7e1c28b1e89c30b3c32880d300ea01cc0378019004e361c21385b5043a0a946f98d8908de3614039807101de362c7a384bb09c21c7468c4d8b80e601c401f8f4d00fa12ec35a871d09c1362603a8073204d361e16788b91b0b01d4039806f07fa10246fb42cf915e0b3a6bfc2071fe535f603990289af735ec45f84cd11c135ee26584d7117535de10388e49aab20b441384cb105524062d785b51aa9221644282291201217e42f822910dd35d640182be9aa70a948494881866e0be243cc8d7045221e21adc881045223ea167c2cf21ea01c41ad8f8087b7220447d822910590d6e03a835b097643921adc35b01ba354c6ba830105fe0d741ed887c9aeb0d6c180807106b603744568d7505fe0d7443e83411ed535d6456835b1aa60bfc415887d10ce09041658d638592243a6a9c0dd00e60c0417f88ad06ba21f41a090429a8b239c43e8229105522be06f80dd0a550f6e038806f1bb60b2c71142cf859e19841adc0df01ba14ac85b42cf81ba0d6c18082ff1a7e0d746a3806f07b622bc167886887b701bc28388ab10ca0b3e1a082ce86b70d6c6a38d6f06b6037406f852b09da358c6a2835d214235d46bb83db1aa535de1a088a89aeb0d044584d6f81be01d403986490bee16aa6a2c0dd01be14ac6b188190c92354c6b483db1a8935a62768d4c9ac701d4857435b81ba01cc03882ef0c960bd440c82b306b523ce33588f28e5b177c34142cf855219048a887e70fd2457439682bf059e) (q (ReplayFast.packedGroup 6 0x1c46ea81ad01f601cc6fb80dd00ca294c0e886f50de647ec8ee817f15ce0b1c710836906ae0c1418a83791bbd294e03a806f032236bc06e80d300ea01bc0128019030a061c60380b48efb064452944e1808603a4270465b80de01d470a80711baa2f4c7198de907ea00a400c8e3118ba14dc64e86610cb60bfc4d383cd1a861df264ec06f00ea01c46ea8bd3097a38ca62ec07500de01c46ea8bd31a9a38ca5e9c4b909a2135416788fe957b01d40378de71bd60fdc6f449a780ea01bc71a8e2d07ee38f2213cdb107ee36b218bce0507ee38220c1c427030601d403783171c2a384c1fb8e18910b01c40378dd307ee375a18bc183084e0c5c0a8806f110a371a279c9a700f5109e55e840509e62f4c21380751e492f4e55e8405030601d46c74abd80ea060c27990a5062e054478d47f38aa615c239fc7d70cb113ce1ff818300ea13cc6c7452198fa180a279c3f5062e060c1fd815118ba3c7c33084f31e090d6e290873f0dc9060e1fa802900320f241ad831702a2060a279c06f09e61aaa0c1c18306b60c5c79a806f09e60fd40cc86611e121aae3bf84999ab60dd61ba8abc8307060c355847b06b601bc1ff8dcb17a601bc64e856d1b6e12643f94c9d811602446d4845b1b891fce03780731b72076c3f980711b6606ec032922324c6327411a82cb1b761f7c6df4c9d81be01bc2bd85df0bf237325e9c6ab07fe0d6c0378dcb062e198469846ab86b6060c03a86ab1e4a125c03a8f2b07ea3b9c6b4807500e23b3c0378dc317a606ec07780731df201946d18e5908b63c8c64e86af0f8a4b147784da380ea01c4767806f1b862f4c0dd847101de019404586950dee07546b08f0697a701cc03a8ef9052a3c1c78c87df86da356a355c35b084f054418b43738d5619621adc06f03060fd4039807100ca1f7c23d835b1c323d9481c81bb097e42e43e290091f9e00fc12080ed00f61abc8e78a07026e1e5c0058013084e0f8a1adc1830fbe11ec1fa802900320f24225806f062e144c039807107fe2f4c6fa8dd106b606ec25f8de501e214dc6d185470cba13240328d7706e623b26d1c06f00e2376c6e847df830601d478990ab1f9a14dc03780751c2a1f7c7e64d798c72195a18bc18300de0c5c6d18e0b1b92144c03783fd096e150c6bc88e09b9301d4037851300e238c47198dd50a6612e42a188e09b4701d46d18dc90812421a6e4c0752111368e20083ff21252b568b0865487170374347835c86e70e2c8b94317862e0dcc56a4d798a6a37aa1b9c3731ab50c5e038806f062e05726b3c0711a9701bc0ae4ad580ea352c56a840107fe42d256ad0ad081242aa18bc183062e0dd46ad431787ea01d418b819915aa32541ff83fb0802435a64acd79080a359a18bcda30a2619fc2a28d5b07ea01bc1b68317192a37641fe83010efe37226ecc07100de37b471c8dd90a6e376e25f88e0992b11ec039807100ca0ffc2008fe5209e3dfc86580ed097e1fd46bb431787ea01d464a831706021dfa64ac51300ea01c40378de91c6632546ea84b911c137262008e3c9b6b077c3814d95841a0b1419ac8030ac9060e19a81831b2a36d42a44dc1851e48c2116c241045936f60128019025136d63478db500ea356c8438409211136d634783ff0802356c8494dab8e6618d42f291090d0536560c1833500ea01bc6ca85490d1e356c7034d959b2a1524037868f1ab6382a6cac06f07fa15243478d5b1c11352e03a806f1c2a386c1fe8e18980f377c600c32b02f52b5603a806f1826302c1fc8c0690bf01bc6d181668a7b492466d41998052006431883cc830706640c1806f0a7a054470e453d83060cd40cc885f0a7a0fd4069807300de14fc6ca83f702a205cc6fa8c011c2637946d2867f1a960a3c14a8dfb1c2238041368ad49a970fdc0378e1307ea00a400c83c908960d6c07880711ba206b423780d300ca11fc37881d506c2352a6d3c0d30541368e06f807300de00a421680cf819e1b2a6cac19900de060c0a88e1890bf06640c1807500de054470a41998306066420283a300ea05446c7419981760cd40c1853d07ea01d4039807100ca00a400c8d950a7e368c076815110be0f346d286310cfe06643ef90ab1eca3e8481c808d020642e43e29009007e076c96286af140e1a4c1ea87968fbf00641fa80ed00ea01cc038802507fe3d8c8589035035a1f1480392c50d6a1bdc3ef81d090bf217c8534da5805200641e685cd0791368e03a81511f9e0ffc7e64d999faa0ffc7eb4d9580ea36540a890ae9b2b0ffc0a890b6866b353419a4bed840e21a225ec3f509dd0cd619a853d059e23fc03788d109b62fb425e8e2b07ee38e225ec53d059e23fc46884db00de2fb40388dd9066a0e8c32c87d10ef612d425e88e097db14f416788ff11a2136c19a83f507fe365487b80730f8a413c5f690189b2b0fec1ff90d6866b14f416788ff00ea01bc19a88d109b6353471990cf080a438a698c3f50b790cd629e8183059e23fc03a806f004e234426d8d31066a15aa698c3f500ea01cc0a8903521621f14698882c9b271f446c2d15d19b5318616590c6866b38cc18b8d9917da0cd22b5c07500e641246c29046866b404c2049010862f439c20490e8830714f40c180751e4a0c5c03a806f1b863cac44280731df20fd43e28bed1de10c5e0c1807500de370c7928f2b0812) (ReplayFast.packedGroup 6 0xe9480d44bd81da0ffc06f80dd00e63a4474592c50d5e281c126852b1d7d12463558ffe87af064404581ad01da00f407d80650d5e1ac435a8491140e469c37b829502fe047c6b181ce874b022c1d243a787ea0fec1ff83a1007a03ec03a807300ca36647dc8fe9074e3a2404580e71a3a3ec41d2c1db074a4b141ea8c6c874f02ec487845f09323f121d2c1db0482022c07392c50d5e281c8ca8ca902660f5c064822e8717198425e412f89d614bc1fa83fb07fe04bc6ad803d01a601cc01480191f8a425483f902901da06b41e687c50aba3ffc12092c503b613cc358818503221bec74f87b3042104be1d080bb00e60bec097838b212a41fc81487c504823ffa1d0c1991ad50e2e1ba86ab1b4a4362097c361007a02ec40e88271056206c097811d0742331c7f486ab1f890da6253862c869f060c166c11919e509360dd8221897e04ca0f0d0d1080a439a0e6c1e1030601d41268fcd1f8607346d3827d00ea330403786c90931073603a80711e8603ec0398fb7007a0fd4032802900323a1404580e7039a088435f809f0142098422583691f5e4b140ed86b10d2e0e941e48fd4844301d474280e700e63edc1fa925d258a3ebc7f087c51faa10147ee41cd80ea3a1407380711e8603ec0398fb7007a03740698025030a362c0bd8305059a3f4c0dc829505962b9c98386e3048207347d7834f06c20a74130826b04423ef2166c02501ba05ec18280d300ea0db46478fbd2616088603980751f6e077c14780e701160fd4032802900320af4389871724ba005c36192c50f223ebc22583a51fc208847ea424d80ea01c4166824d071606b47ac438b80ea421c0f0818301da00f41fa8405092e074437a925d00f60e2c03a907d0f8a422a126c48f074e125c0f08409080a0934166818301da04641fa80d300ea019401480190a3206b4263836d03a21bd414e91fb186205fc16383c90606433c6a490d0898f0fd40c181e1059a0e9c202856b0812146407d8d61098d15ae03a806f0d920fd403987d90ad5146603a806f0d9201c46418f750f023dda263c03d00ea06b495e83a10596090486290c90f8a40321d3c2cd03c2060c03a807300e242ac8238f7301f6356c1b0836d18c24af2126c2cd03c2060c076811907ea01d4039807100de01943f7815502ae146426390471ee63e9c32d8c75060a0e9c1b0836d049a431a1d3c07100ea3dcc0399047007a037403285ef0d5e12445038295074e05fa2f7c07100ea3dcc039904701da037406992c520220a7413c8c8904c23ad4830809f0bde1f04863465b835a03ec076803d0dd6081492e86d723f64b1408f8ae702fe0aa436944c789921fbc0f0818301da00f41fa80650cb614bc27587771012203440b81b108e2127431c81d10ca61bd437887cf24ba47ec23f914900f6131c0bf82250fb914663f781e1030603b41fa80650a321f743c1865b0a5e1ddc0d884710fc91f7603a806f0d9201cc3ecccf70f0241323c1c2950fbe01d403786c91aae43243c0c6610d55146601280dd02f60c143f7807500e6411c28c8295051e431c64790608a3301c403a8f7300e6411c076803d0032009c24892c52022085c130827904d63ad463b9060892306b407d80ed00ca1abc35a8a0708fe1bdc3cb81d10a5e146464f42cd83c2060c07680dd01a601d40398025003206140c88187059a411c75a8fa7016a05ec130830509221ab4137901120c24b140ed828f1645124603a9086859b078403a806f0d920fd40388409059a320c7b18f751eee19843558f58859b01d403786c907ea01cc166856b19ee40d482686610d56409a166c183030a078420287810812064403a806f0d920fd41668ea71d7230f475b86610d563a72166c1e100de060c08c80d300e2006405b80b50ba20b340aa807500de1b241fa849103321262248c07500de1b2464a8498859b0b340698019016e101403a845b20f90b363c180dd004a05ec18280750fb2124416647d9812242123c1c075004a0a541479075191e4162166c0d3003202d413081ad01f603b401e807500ca11fc97091f30d5e48cc03d838b04460b3415e90588f03061c0c2807500de1b2406980191946362c7cf8fa5016e117c24c8f9a8eef13242758809101a205c24e86390f02130a32dc4971021123e0c181191a7d0e9e49890c68337037406980250032066c60080b4871701d46c482411ff90da600c87dc862b034c1ba829c83c301bc03a80711baa060c0f08de9035a03ec09991fb0dea38c4078849703a206140c88daf00de01d40698019016a098418a8dff04de381a18ac0f100de01d40388dd5035a03ec09991fb0dea1b7491980731bee0374012808f051e077c0b282bd091e0c140e8817b030e377a164c19105910b36069801904ea02d2164c0e9014107860c1811919e6132432d84eb0592078212ac04b04a90b260c1806f00ea196c7188de901e201c46ea81ad0a5e03ec0398df700ca0b340e886f523f605fc57382c705910b360c9818285930e2c71041e1830601bc03a8e150cb614bc6f48e3101e20c5460586c907ea034c00c85470cfe144c6d28e2703c206140c88daf016e174405a41e18306012c03780751c6203c40388dd5035a196c29780fb00e637dc03281d10dea1b5c8fd812102fe12741d382c9059a130c3c187770f8e1f640f086590ff2005a18ac06f00ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152e2a586372225343615486450d3532568ae87af192a0b02604c5790ae60f146044cfb840e263a67cc803058933de6ae8c5c99eb18a489e4cf3899e136c5b94ce38a9a0aa43208ca70e4e1c843ad869b0952158a1e8c2c5057e12cc1e84cc7841a1de63bc91029983195c3e887a122ba158c25982c49963109c3e24ca9841a329e15482be994b0e7467d4ca386520acc1a8832092bf257c651895b0a1225a2651c50b0a222e2a4afc50d0a0e143c4af4ca1967614444a44c9f89a6259264ec4cf1531201e4038cda99330d0456c4975899e25d23bcc2a90ef1325e06b842c992b18342e54c878bb214740cd4c838a362f1263bc12f118d22a609788a8987b038461e4c7582c22ffa636cb4d16863184633c4ff16893186317868b0cfd1a86350865698bb19041a08684873f0e7c21641cd8aa218dc0e64c4b873e0e442b841f383e6079c2b94c3d84be00d42164c2f8e5a269e4d387e896ef133c26d8b76985b0efc40a4c2385e6302e0df810f02f930062d7855318011fce2d787f28e5b18f43964c078a9a1eca600c6490b452fee2ef8bbe97df145c28d8b9e89bb134c26e8b6497a714746af4bcf804208725c2c6110cfd2de61038cb6964f18bc6114b23990e195a587c1e70aed2bde1df8576957b17648b943c1878211a255ccd9322051db63b687eb0d09294e1e282150aed269e959873292bb177c646493b878a11a2498c7d10e6524ae0348c4a90c704bc431415582b2106c0aa4805825e201248fc12f1171246624b8604922b07ac12f490f821204a226bc4d709b2132c5bc47d581de1f52485c0e915ed203e0d8880e8247012c091418381d2060a484c0ef1a3123860778bce8b2f12242cb414581de05120bac1b702e9083e01f820e91b311f4650488581d624ea42cc043164d13f625084fc902f03ac55c47a985221ea23d1c4750f451e76036879c8f3700ec3cd477f83da1dfa10dc06104351266236849887ab070c1ea4811838605f2164c043059120360e28c2c901307241ae417f80d205fa3ccc0f70f311fe605d91268fbb02340488ca7227632940478c992572325c6338cb10c42186c3ee47f58cd6060401991bf01c210b40e081628a33070c28c434f8b120d3a3f8c04f19e91fbe0e186e68fbf15fc36147dd8afe16b446c47d9890e2fc23e2c2b305e11ece10385608f2318fc34147838f5e210a091c4b102451e06018801d04391dfe169823c8efb2fec32b4777819a0f823a7c60518fa1962389d1ad00f91b4e029927a8beb12142fa46c3915e345a355c1df19f117be28085ee8cb742cc86185c120bd17be287850d12b907861ff81e08ad7177c2ec8b848a7f19342a985a28a5744e4135913c8a53213c2b24519822e45a2279c0f3161d086e135856d03ce086a263c0eb08e60d2a260c62d072a12f62ad8036833718d40cd4499870e113421b448f8b1a3432213c1eb04b10f662c7823e87ab120c29443a5874a0f5448c8207123d0f560ff820312550e964848915041a242a176c09900e20bb417381ef0c5a0e7c01b437f8a9630bc2ef874e869f187430a86210c4e07bc11d43178c6e152c6718654862b0c5446884d311990c5626c84cf11c107363f88654833315fc687412f869e04bc18b848f039a0c541fa819900e201bc27a8da50932373a18bc3f5039a04bc18a819900e201bc27a848f07fe3e0c33086ab1eb50c56038888507f60ffc7b7419ba2b21a0a0c1c0430ef904be1d08315025e026c1fa8029805200641e48da508c904be247834f025e0c541d0831707ea0664039806f030637e433086ab1be5060e247812f062a0e8418b83f5033201bc6d281830932378a0c1c3f5062a00a400c834f07aa0f240c181cd091e04bc1d083a51b4a1194275852f08de0c5c0cc84c901f601bc1ec84bf084e0dfc048808d1c6e378429f819b0cfd0dfe07881ad01f601941bf849183260742213c1cd030603ec1a784c9091e04bc18a83a1074a11bc1ea84eb07ea00a400c83c907b2130414b828f030645d408c85ff0f761c640c98267102e30c442c43d981e206b429780650fea23b409991fb1aee1bd40ea83d7a2b619621eac1cd091e0d3c097831507420e941fa849711c212fc64f43a788960f221d2c31707ea06640378e090f0238f21d0c02901be10b21c5c2170aed0c5e06e927502c50c560e6812f00de0c5418b437f8dea1bc48fd847f07b204ca18ac12f069e123c0e6818307ea01bc55e89a7035a19843bf8da71ab634ec130836104f2109c0218191044b03a45f7412f839a0ffc1fd818301760d3c24783f500e60e8409783a7044a0c5482886610d5635f218ac0ed07ea0fec1ff83a101760c541c5866107aa0e941bf43d581764b1424843a587ea0fec1ff83a1007a02ec07d86af140e1e5c48783d508be116c24c908f1ffe0244654438b81da0ffc1fd803d01f60fd403290d91ab2406c03d81db0d5e1ac44878a0708b61e5c87883d501221a5a18ac3f507f60ffc1d080bb01a60e2c86c8281212a09e418a438b87ea0fec1ff83a10176198468e837f8d5641fa112c3fb07fe0e2c1128eaf1a3a3b02112c3ff07f601cc11290511a3a4112112c191011607dc076803d07ea019400c802707ae01ec11286dd247e0dfc04f4225835a03b401e80fb02fe1e5c112822307aa0f648e4438b81da0ffc01e80fb00e6019425e838b20a2) (ReplayFast.packedGroup 6 0xf1401481e88c4f140456d88f1074223bc0f485d90c9d0dbe6dd81f311a2234c2ec8023065a0e840f485af06de0a7c3f085f3200907ce01181f30b231a3456d84d683e707cc26b438b8fe60eec25341f380460cb42e683a115b602542c8850117ba23bc5a985d90716193c2b88573077a07dc0f986271bc20c7c57583371201189e56d864f0c96189c26482ff0cd1193e2d7865f053e17cc8394627812a0e84477838b15b6189c2e681791aee15c41de84a68c4f16bc32e829f0be6426a2c8c32d176e2d142ec85ff0f72441c62e8d6b056616443dd87b90f5e441c34186890c0e310a2c8c2b3176e0cb42ec8ba909e217fc3dd87b90f5e441c2e48c411b99159e2ec86410d0514c624184428047008c26b451b83fe27ba28bc5530ae9135e5c984d689bb007c01a83c889af2e2c28484ff17111346318855318a90e2e2ab85551bc507a6196838b0b9a15c42b983bd03d2378a24bc6410d090e862e680af12750ae6971821705720c7a1b9c37309690e2e31485571b1d0aee28382ba86df28d40ff89db09fe277218cc5070a022d4a0e5c0d90a6100a6049809908c9008e1c583bf09de2b6c0e58de70b22008c1a8836f0631008e1e283bf077a1734196802303e60c7c1918de1032e0e8401443199ace0c6404a80d901b62fca18cc3c5077e0ef42e6832d03e637846f1913900623134604815d17a2325c19f41cb87160efc1a984ef15b6173431881cb190e145c34885230cd62dfc1ba909683970e2c1df835309de0f141de8adb065a379c5d085912242072c1b780231bee187c319831f0642091c0cb8318804702540118de486a7189c26b84dd09a10c6618c85cd0a0e125c23243198b2204642e684650856125c6e18c950fa2194c15dc50117bd072e1e283bd065a146c0e58c2d1b1e378c6268d4a83970cb415d912b0632072c577815d00e231346f2431986a60c6454e8d4b17e5146e2b68567078a0efc196802d057235a4327859303ea2da40e5851b15de05725b4c32d06a60c6c54e91451b4916462e6838b078a0cb42c881f31742379c56d8b6906de0c7c31482b9042e15ca5b4c32d1bd107ce0f9825890c343dc7f6853721f9164619688611742379c291838b078a0efc1de8adb1bda0dbc0d081a702ee02a460a8df70c3e193c2c58591063e12345b482589bef159c26085ba9bdb0e2c1968ba11bd30efc2778de8898333cc6f18025094e1302679c031094e35a25b4c02701c513063188d69098244ac03980750bee16b2313cb6919e6189a6f5c4ff176137a60d08c4d02b12e862e68de707160efc61b842719ea193412c85bb03e52da65d08bb909aa2da26f3c69115b530b604a802d1b1d2f462e6832d227a065c2324b7f8a46321c28b90ba8c4f2dfc2668bd08a3731348a3438b95b6146c34885cd07161484616864f0c4e0e8423046278b9a11a43138093015e35a46f144d1974e13445b74b0fa2de15da313c32d0c4e18ac253857702f244f228dc5cd0a360e2e01a80210aaa0e2a28dcadb0d2213bc2e684610b9a11a461680af01262b6c19683a1085a378c6f080e100622c3c09f831f22720dbc0cb87f102b5145e28d8517152d321e5508a991552321c555419b8bb2066a6f2c3210646025c6f04de3865a378401b81791b1d378615c82bb006d31ce0488c729bbf0a541164dd9824246a40e84d698c6219ac15c85570c5934860348d209a6317646bd4c8d8aa217a46218c8c99ef35743424cf586a235a264cc1ff057d1e4628e879098db15c467a8578985b2c3c61b4c018b52169444ec489226514c60e49146892f370c44e849709fe14c25dacad9193233da298d13b085630045d68bef1a61125e6e1889d085613fc5d885d90a62154c24b8b670b621484223803500420e4410b85748a4317346164497892e14843994adb8c62173467f489d865a19ac2ec8b8b0b9a3764593865118da227456d8c5d0682357244ed13b113a30045da489d8856227419b87c497172ea42818b8a9bb32ee46ebc5d91bab1a9c3994dd38a3a1a0a600ccab18011f1632582b3065a1f126e8c5d90c7e1a126e6c5d90b8a372e30386849b931d1c1b14dc7841a182c2598cb69b8b07fc65347c5863e109c3e24dc39b7636fe28384ff175d36ee5ee8bb6898319ac01b82b9098132c661b8351196136e610687318c6a1cc26dbc391088d36ce5aa8a4517c62bc46d8c20d12011cc639991130fa21834398460b841a321430586091ae936be02b80b49b5b0cdc3be4c838a2e320a3e2c2ff0f893696043815c9b47083410389929b33291c6548af29b27083410389989b1f096489c4d8b841a26426c4d1110ca527ce0ff89f299f333e42b14d7d8406268a44ec5e9113a46646464d778c5e19ac159864b0c592c3e58782589ad72b6427f8ada9ad30bec3e24a35946613fc51a4d6383fe09926b0c4a11461142e28584ff0a0a25a2285cba90a16259a3bed15b0ca914c631a8ba9175a34c444e85310ef935661068d5786822402640cc81199535362508ba69a6322748cc8d30931b0834103898c92f7143c4bd4d498a0214345434b0f8aae2c3a5eec5010a0e2f724bdc5010a0e25ea67fc66b19fd34c62f4863d0d052f3628e8bcc9a3b080c8894b938a0214342838b929a33184430a85a28eab1d5415f49df83fe277a68bc247186d343e1598c3706a2192c17e842705e1)) (q (ReplayFast.packedGroup 6 0x13545b344a1954228fc2a6878b0eaa128219ac335057d296e2a68cbc8b97091c2e54a3f95f22d7c1a08a3e8b9710ac2e54a5981aa0d7251fca51155e2be46d88b5e91a715342e247f3890a4832382c0230d1e0cb41a892ae8397072c3f982b3147e1c1452c850111a529662808a9294af357c52f4a3f8716072a506c5010a1a2e52382c7051545234e51c8cc715bd1fce0e588d3141a1fca51ec5011489283619686590fa21ebc2ec8abd18822342469c38b152636e451c47f38a022a8c6e38a448fcf18e43be47d38c9a16923cfc7d70c831aa416143af86820d8a1c5c5d90d4e3012161c5d90bfd07a61d78a3e8397072c1c582b3054e008c3e9879f03d22aa43208501148e2f2c10682c283d32e9c5e08bb103d214743f3479f8d1e2a545578a9f14c2153424e86470d361e7c66b86a515051f4e15982a70fa612843aa854d17ae2fa457c8bd316bd1f4e53e8a95155e2a7c530854d0bb2127431f8a568eab14045e5849d0ea912865d38a3b17822b845d884a10fa51e2e55285011529174e1068cfa8717008c30f8a5b07160acc2b1849f0a022d5457883411b65158e5a58a391526356456f449f8a022a8a1c5c0230c3e296c01182b3054e0e2c280854d093e2a642b18a3d141a174c24e878a8ac708342b1820d19c62b2224fca990a9a2a5c52c8a7f093a191c8d28cd68717153415982a70716234c3f9849f143a28c4505878b8f1617643f48c5c8fe715341c588d3041a15343f98cd115ae1e7c31f84a10d35234e5458a7114aa234c2ec84a114af330c62e45d38a0228822b1c3ad0ac5072e0e585d31485072e5508a5682ef0cb40bb81ca8fcf18fc2a68a950bb21a0c3f387e90f5e1e2c4688d1715c1295e52b8aab97822aa62808be894af2aa43dac5010d0b0cb45238bcb0c7e1764552820d14ae1a1419b831f048e1ed446846418c7e19045744aa9974e28ec31f8bb10a3a0d9410189e28cc719243314aa180462a7634584eb0a91198e34584e70b66198a54cc68b09ce152252dc68b09d6306a521ca430a02140c5c74a43976214345cb47d38a9a1f4a51fc3ad16c51d565798ba11b31174e19680230cd6174c630449f893e35820f4c49f1a99008e0f480230eaa1a245d947c5874610923aac1e90046200a382caf1198e291225ec55909790d962ec8a570d0507a61b281e90e0a292c10687310f891c160f483650f8a153431a87051b461d544ee436583d22aa40f48a0506ca18d44c989a286cb07a41b28aaa83d313fc0f44a0f934e34c24c9c54d1a3923c631a8b228e7f1cfc2b0484f8a0e276a0f4c7c50c6a07a4478820d1b7e153488945639aea158a3e9c20d05521f4a3e2c36505760d943adcdeb17711cfe3ad873e8f2314045754755998212b42578cf889e3194c8888cd086cb13c41b28023176613c41b280230d1314045ec44f186ca13c46dd4567909e3342278c4f11a1e15341b287550d12159c502468986ca13c4687854d0d122b9454c82a9041a0afc393875b0f66279a344c36509e2343c3aa863f0a3a2e2c1b284f11a1e1d546be86888eab2a845218bc315d6083431f82a917520b0e2a6849d0d361e7c390856309660b0a2b3ca3f0ace283a344ca9911a62a72278c4d706ca15343c887c5066e2d4c52d8ac309e228fc31f851d0d0e1f9c3d087b3132513c610685d914ae1a2434284f10c121d546e64ac39aba2b0a5a9ca2316a62d3c53a820d0c7e2a7628e8a9c9587374454c4a5b9542290c5e8820d0bb2295a3c8c54d15861e445028a43147e283c2ec84a118ba1e2c3f44791977e176452d820d14ae31743c88ae494af15343f387a10e321ebc2b1826914ae171252dca5b17a62a625dfcaa115d62efc6d84ac396a62d3c53a8ac30acf18fc250851d0acd2f466e88bc2977f0d0457547d38c8e1f4c6534bb58a02290a5d0c64705521f4a5c9c0af034d0d9601188031b7e0d940f485071a1e35ac51a8bef0c822e2e1068a9c96ff081c6c5478b8552191c3c54b6982c206822b3c2a91986159a54ec5d90d0648ec668465f987e171a1b2c65f09fe141c5f78dbf06ca18fc5cf4a5781360e8c215846286cb176434187eb0fda1aa43a486010a720d9419b83410f8a141c6b5493b89fe23c62838a3291df453c65348d38c7e190452b476d8eda23462a685c690432084668466785fe199a410c71f0f4d200e28384ff1755197e283865e8fe7329c4018cd08fc30aa43dcc20d0d2335d466846699042181232fc4ff168519162a886450bae08a42c1465d873207e2327c5df1ba9189e63e86048b23120c1f544c188560e8c230436fa34e1d62011c023005300a40f4c50709fe2a32014ca8f0a022a82011c0230b22189c0f4836f0052135a1c5cb430bb22ed215cc8730ae107a60f486270be6176414f909e83d336fc0f44029804619246a18553065a17341d080290ae605dc1ae82b886df008c3248553065a18c433582b31aee13041b781790c9e0e2c33a86650f8a129c16b83990b51193e2a98d770c92303433a82ff0cc9130619682b3185a154c2e683a10ae20ef4260462789ae008c56d865f0c4e16bc2f9829f0bb241ca313c1e90c4e14242838b8c8c4f07a401185af15b6197c28385f3053e2efc2ef90728aeb0f0c2ba41e9804616440f484d686df0acc3258d8f03e700d467941e9804607cc6dd862706dd00a62e6832d18da) (q (ReplayFast.packedGroup 6 0x18c434e4d17835a12ec09b4d0f81f62c22636c08f18d933ee03083ce916b039c45a4cf980ae04a2606c05b0c623032679c771088a10e2671c05f025130361c88c0c998f12240fc4b75899e2dd2662ccb5195a0a2a5fac05b17e9330e0b28af91983004c1ee4cbda01640fc1208e1e867326744c689c682df040c35f86bb0d8247ec10286f70e020ce40b74c9787fe0fdc7164c9581ee324602a8086990f00bc01584a698db0a445844c5d8ba2445a62ac02f03f1312e31885cf19b90c9604b809505660c923cec18903a10c8e04b809506520c8a21dc79d087605d2621c2a50505036e06d85f6981317346044c3f8b9a15c24a0cd89199524f64a085050a0224f24a0c9410a1e2c5a46fc46908ca0e8c21588de987319ac59447cd8c62349c3e68d2a954f03bc58f4a4981de34ca09ac0fb026908c60ed82410461200631d88009347268c5538203140927ce6d189f3149130b630682be985318c431785bc8f0f473c3c34c27a34a157a612c2971a81306e91f82c88e9b473c3a64c0d88b60f3a40cc0eb119e114440c4c0581de24225fac6310f6d2fce339854890d3012c4344bef8c9a0be25f6c20725d12f9e6258442904320845644bdf873a10b25e9c7b5006d07be31685ad03de0b8c11c4bd1840e1cc22b9c5cf0ae519a6334856497973834816824120052f0e237847321192efe07d81ad1bb11da61c384390ed20eca570c04f15c12a8e551839102c52ee61a482b1061515e62e685789753079417482388fbf11f43ef4af389762bca5d3c1af01e2485a0c6c18d19220644612418d831a061c6144ba1998a224a556c9f9135208344cc4a5d83fe080c55649fb93f629740ff8a1093f7081c10189fa93d703a40c882c913d6075a3fdc7fb01c52e5e01f807c9717040c0994b778662068a5b1c4d50c72194c8af8c9896bf1fd41f94b53871211d41ef4b39807601f2598c1ad235e04c239cc7390d892c8e029821d042e2c462e7857091d303c44744b0b8aa616bc2b94ab383d608e24aec481072e07e247fcd5d12b91c561fe8ab2860f0e4429842d180d201ac16841e3860e078c38a82bc8eff018455d423d8efe07e432e803505be08f247ec1bb09722aaa47dc47b1a2523e623784bb1a25233e23a838907b922fe07e81ab02e11b5601e86d4827306ec09c4869870a0fe4416c4b107611fde1648b3102fd13167ae84bf2111129607d84a509891a96032850709fe233a31ec11d19b50c36155830c8987127426145e191b6169e283806487f70fec86c43db8bbe3de2032c06510590dfe03a807300e219342d4862905f101962f0812f117e21a4032807500e2006401382cf062a16cc47c821d040e3d2c6ed9014862b154c03a80730d49019603280df0bf10196032831511fe0b3c09788bf0b4e23ec2ef807500e20dfc47c85b51f16376c877437f825e22fc2d388fb0bbe45ec4ae83370c7a0f6c5f6837e8c7b01cc03882fd05dd169e03a80730b66169a032c06500e601d42d3812f117e16cc2f0c8ff062b37542ec88fc80cb034c15287f711f618f42f08b0b11fe16ec31b86550fae1aa418a8064961701d403882cf0bbe42346ed8f608bc323ec06982a500e6177c8174065825e18f403a807100de01941138b0b2112381c7ac908d083217848438fc320fa03bc0d68041231d2c2e2bf85fe8c7b01d4039909f211615fc816437f8c7a0dfa554c0b3161525ee34785468a1725ec2854a538ba2294a345c68b184d216607488588aaf173c2ab464b8cd62aa21afc64b0d160bfc1af4b0980d247ca57cc0691b212bce0d68aaa92131014020807c8f2f24241ff912f0f2e004c0018b108c4f189c32a4af180be0f22575caf10a022b7a574c9390a1e2b7a572c25f05152b8607980b895af0cc40d345a98c9a16a22abc557042615ca440c8810ef90c3e125830e9593092c1324a3f947e133c26d8b38958f402c756826320bd2a166a48a8d0a062a1254fc1ff153d2aee04c8aba8a13141c2848b3a853b034c14e47238cfe1c8c0d14885808e2212561c1c122d12af60188bf495770e4401b4aaf888e15541c88576955703ec09942518b820942554c035006245a48d980e1154710b40b14aa1873a110a27cd2c10f8e13e418649b1897e26c254fc36318724a5a51ec64d14ae18b2477c8ef14792a0e01e807c950307fc1214a7f83fe4a5a53dc2f114af0ad415b803694ab04bc4114a3d960a0d245634a0b816611924d3c4db161123be1a0833d15751ed6085810d0c591a962d786490b511a16720879b1d89199e4778c5c8c1708a489f45ab867a25722b1c5ab0f7512864d38d7a82ef072c264817700460d96347854882ef072c0118365147a2a845558a5f0d4a2bfc33a81770a5a120c23083a30942182c24f44a18c162a4a1b2cdd70396128415983650ac61a142808a3a8ac713242b1436589422a8415987b50d0a2a545d3820d0c7e14741b2456380461a2c3258666887f11945f3843f2249128625081cb0ac6282c51eca3d1471282e53085d9143a2a0c50545638942072c0118a550ac6136c6dc8a571502144c57f4a5794ae29ea52aca610a9a18d453f8a7114aa2a5e2ec8a838682442a53fc20d2225298631a84ad190128b631c88ba945728ac26d84cf145928ae51884d51455297e5bb8b6d09aa2e9251fcb3709aa2d023aac75509b6133c5b84755973e) (ReplayFast.packedGroup 6 0x395414a92232436071c73080e107ea088472f84b711b30f8446c89b8827b397423780dd1c9a06a472480f1027a12fc73081c9038639547238c71052a0b2c4954221883e398a09ece5d1c9211bc07887971b52358472484bb1cba0ff423780f10a7604f4372873b0e7a126c28684de827b03747268d17027a08824dcc57b0bf23992173d1ad010108f65f88e5684670374726806b035247940468e47037e070411941f183e2097a119cd591ca908861658e54827b06a40e281c10392391463882211cc104b60e281c11afa391206ec23301ba36a46cc823c81bb03741198e4901da06fc72381c51caa04b406a807b0d5e1c3c7198d990465037611980dd01b2308460f803f0082392c72b81e5047608e432682e7027a31624d7cd8b1ca90f8e2ca823a846726bc7248e4507c608cc73243e39b5238941f1803f1a16392a1f1c12d07c603b40d489b900f6002c65949b980ce04b40d480ed07c60bdc8f28e470532070472a49af9c5608f60968ab3047207b46da8e59047a391472981531cbe12ec72489af07c649dc732423d9c9e07140df81c70292395472383271cc2397c18484b7137104b60968e450b1608f2096c12d1c5608f23d5c6e50ec20f82096c239006a08f40968ded1cc504b693b8e590472007c06a823d010e0fd411f857b03523994096847d1caa394c0a98e5f09760f843ae912f02661eac6384e2b9ca61b1c728423d9b5238ac656823f1c96376c7228e5305ae08f2715ce631b52019c0d480d50af6163c2ca85931cca396423e8e2b1c8a07140df8e551c8e392414c808d01da2c7c9708e57246638c4719c2391566076472787a904c20a847284e3181ba03646108c1f046e376c173813d18b2392a715c0d51ca20a947298e5106da08f611e8e489c4f44c409b4dff9bfe08ea119c2331cc538962398e5c9b6712fc1f047ab8d0236ca1f1c2c71566393c149808f04720794725801f047e06a406a8e5307c6021c6da815307ea396472f847d0976389466143e39b521eac731847d0b2a396211ece631b5203b472a81a900ce08f4163917f156608fc7258e4f0b2a163c72c8e6508fa29ec92e8b9707fe397211ece631b5203b472a80e11842307c72982331cca0f8c72c859504790f8e0d4829908fa0f8c25f8e610386391c638892b811a2c221f1caf91256023c0078e4f07c615ec65a4d0b9cc636a407681e51a1632b472c857b0b1e399423e8b1f18ca395a6d9c1c31cc12b4613582a095970b1c11c412d806a00b400f8087025a39646d983e9159a05645688acb1ca104b600f808707ea07ac7278e650526023c11b81e5006215ec23e812d07c2389c7108e449c4f39240d68af91c4b03c472e412d80623884722812d097e07247304d5d83d6393c04781e51c8a389425f8e61039215ec359812d9c96391425d8e5f097e39840ec802d004e038c2418e5d1cb604b434bcd5d1b5104b61c4806d007e05a40a28759025a1a5a712c1eb1c9e07947258035005a009c1498e651c462ad473084bf1cb2167c6634e23852639947288dff1b4138860e2813e886b10d45594e1d9566393a21ac0f7086a394a70cc1e518b5385e656823f1bb6392a70ac46d1c270e1c21c4e1187120f7a44cc1b900d20b2c006922324aa498c0088234801b002c00688989c1737a47284dff8b1e398a6fdd1ab00fd368672e8dfb01ca03dc6d48e5d1c9236847268e0b1cb237fc11d4e0b9c9203dc6d481ad011e019c72e80e507fe1e5c25f8b971cc21abc23f82931c0b27947324dff806a035c0fc4dfb88da11bc6fcce5b12ba39626d0c08f035a0a3c120822d0f56368416384711ca63954730880986da20226fbce531b36392a6f6c4170b2a313c1f64deb803602640688e5b1cc6021c72e84171ba239626f4c06f01ee038a6f3ce4901060b1c033807701ca057c16e82fb05b2393472a8295035e11fc116808f1c9637967278de384d60a7a53dc08f0522488a041c0831bc602160a58e52810739740a3807108de11b42398e591cb6399404c839712ba1b84042864d0b3e020c53d4de388d6308460f815f05c20b5472e8e6308de11cc72c8e650b1a1972385c70b1cb50216235809908de11c42398e591cc239941cb9133010a2ad26edc2411ca60b747264c59872a31626e8cddb1ca203c41c4846d00de03dc5778c7f1ba239846f181af035a06ac72a8e451c8e052404a8e5f156a1c54732877324360f7c2bf8c4d05d239326f1caef18fe03dc6b080f108da14ec38a87750dee10be21781d49ba32bbc63f80f108da14dc24d8773243637426edc3fd1ac1374646784bf096e39140a48e5e87b339740f580311c9209847278237060a076423780f107b239941498dd087b308dc1ec8e629bb30db47294dd180da023c15e923325c206b409f8e4495a307ac0f2828315a2398a6e3c4731cc936d66da801f010e36ee20b8e629b6b03dc7284db3882a36c689980d7010d3696077807e9b4706bc7244d9985ba394a68dcd1b010d36462418bde9b170b5c7294d7d8e02391a6bdc411192135de0478db49aeb0b1c6b4ce4f1892391a6b0ce5f1abb054c72947df87fe1f7a6acd3071c89353665a8e4e8803051c0a58da90802397a6a5ce4903563134723458b828e394a2c2c58b0b09123e207848e814f0ccc05381a69a93352479784531cb9352622b844d1cb51da622687689a3b)))) (q (q (ReplayFast.packedGroup 6 0x394c0b68e4d0afe01ac0878e47011a03140da922324ba486c0a384010d9e36a223cc47d08f237e22cdce650af614ae0878e47036a0cdc0b68e4d00d6044406280310626393c0ef852b0f52394c13081471b5238946bb8241157a392a295c08d018a48cc71292e08627097c681825882db36640b640c78b36168431640c5818a00c411c80c5018e399414c89ae818f03140188dfe818b393414b8e650bee39341478e4f0062097c14b8e65090a396c2448e590712122c73080251cba0a3c7278e51052a395406380c501f200cc00e802b060a378418d83131c8e13ec0ba86eb0dde170c24c8e570a56392c0ed8017007e36a45778e628f9706f46a582d91ca908ce0338471044208ca209c03503f2257466383ef08d6121c72d8e651cc21f2c72681eb1c9e17047318413082e103c72f8da91cae31fc299838719e61e923e5c4871cc211ac73183f50826105c2078e5f1b52395c63f8533070e01043d287d50ee209042228e4b0872079c2e08e4e8f3317540ec8035003e15ec2ad8899058e193411b85a51c9a1e6414b82351b5246543578e5d044224249628e571c9615b43e548998062037409f443583724974034822114f6393c35791cf0016004c23f82951c9a394421a8da9196a15ec2cf87951cb117b60dc80690442203c44b86af24ba473c50381310016004c39e8e650bda3964237879514f615ec6a648978442308460f89091cae0e5403e83f507fe3964731859507dd203e0dc8069044200040038003007e04c472586e523f632b43b0857b0f2a39642cf8e650e7b11cc14c92228e2701ac727808f0d5e11fc34bcda31ca917d623e857f07bd0bf62ef85370a2639642378e63083e397c2a184b70bce238c17e42ed813203742418de90132120c2fa8e651cb2395c06e8c21183e36a434b857b0afe3934656932b1c96018c65a823f0476393c0188da117be0bb4722469788de088458f45f59cb2395c06e84831bd236a4237822113ca15ec58f401b891203746f4801b0f32398a1a7c0ed00f904e609c834d8362392209cc3ff044211f40368293011e1a5423f9217225e1abc3b0834f069a15fc7268cad047e392c163803f00fe385c72284bf198204e21a6c08f052611f40368221242e1d8423f86af07fe0d321a7c06d0442485c3b0847f0d5e0ffc2bd834d99ce1e5217ec22100da2bbc7248e5703620fdc90f42538542098415285d5069e0f4c6108c1f09060b9c72d81690eb248cc22282fd0b2617d472782930b821e8c0a28253060a0d340b58e551c8e14640f745f58906396c0b487610d720ffc197822104d62acc0f582711c962b9401f835100fe39546ed82991c8a06e40a242fd996a08ec72781d904a30a4c12842e78af608f4726823f054a0a841978cc50b9e16dc17e8e52847b15ec2bf8e04838b2be41ee413d92c2398c01087991ca104b670580dd825a36a406e83f51cba035472981531cbe32442018e56825b037472e813d1cb203842048405047a397a06ece5d044204f472c80dd1c9a04b4239847108da39947308e5b038e07240e183971c8a395472382cb038a36a4380912f1cc61ad4247822b9212395a0e2ce5d025a11b472d813d1cb2071472f81d5882a1b820e2c0dd1c9a397409684711cc2072472a81c71c8a0b2c72481c318e2088429d8713166104b672e8221035239240968e55038a07040e48e4518e2398429b81d51cbe12e440781330dca1cf428784de83ab08ac34b412d9cba0884096822b1b520b9c72480dd1c9a01ac0d482950d2a1bdc2fa8e45038e398429b81d50e2703541b082a51ca117d606e8e4d00d6397411082e703520a549119263059608d40088b0885cf3974110813d1cb2037472680e1012202340628e5b1c8e0e5c0df81c10386391472a8e61113212e489984151cbd08ae72e822101ba3934115808d0002002c72381bf0382391472a871315cd08ae7318e491cba088409e8e5901ba3934070822b1cca16345698e5705ce0a5472a81c90bea39844848d490a6e26aa361c73b09350b9e070813d1cb208ac732858d15a6395c72e822101ba393403581a90467488c92e890884573974110813d1cb20374726806b0352038414b922324ba242472b8227871e2322110c0f11c9104b62bd813d1cb204b46d48dbb027a396407083f0825b088406e8e4d052a08ac1138e5505ce04b2110c57b027a396407082211cae2b4c73142219cba0374726806b0352010448482330d5e08a4503847f011a002c7238131037e391209ece5d01ba393403581a901c211bc09e8e45038a06fc0e38e551c8e39847248295011a03c4911921b044236a41ff88d90d8612dc72f88971cca35b41ef83851cc6106472b48979cba08846d483ff01ba3934035813d1c8a3924078846f037e391c04681a9038a395414a922324ba486c2bf86cf80fa001c1ef46c381ba393409e8e45038a395414a81a9037e391c0468e5d1c9203c403582211b520ffc2379223243624ac361857f0d9e3992361c6c307be09041c28e4b1ca6398c44b8e5691b30374726813d1c8a071472a8295035206fc723808d1cba3924078806b044236a41ff846f2446486c07088d8844304f47228221029224aa558c3f7156124ae72e813d1c8a39240e38e610a6e397c2a183fd096e2dca110ce5d08de04f472281bf1c8e02340d480dd1c9a01ac72480f1038a) (ReplayFast.packedGroup 6 0x5967298e5d044239440068075005e398c00d8da900ce0374727808f051e37048cd816501c611ac24392b11cc205ae3e58cfd1c8905967278099106a396c2c68e650b8220e2031cad11ca100360318e59005e037472e81751cb605947278097087a4cac726825300e2391400d8da9001a051414a819882cb3964017801b1b5239740ba8e5b02d21d7c8cd82a502ca393414786ab046605141638d4b1c89059615282471cb200bc00d8da91cba05d472d81690eb211140318e6301ba01cc3fd8165265630dc7328095052617043d18e47028a05ac45241759cba05d4152425381ba356c21e417580c6037404c932b1c9a39640ba85f71cc908ce237801b1b5208840338e5306da395434b82cb042329ec93186aa82eb11bc00d8da907fe08840178067052e05d41208e4b1ca60db47248e55035e2b44727871314f6486c36741999bb239520bac01b1b5208843ef4139956645fc14540639cb2018c150846b003636a4033800101ba098409c867d054a09c413d8e4f1c96023c0ee82411c9a394c1b68e49034e395407681af02ea0a44958823f04721c5c1ec87a9057904e61528c21183e0842031c02f1cb2006c6d48c21183e397409c82a1054a121472d81690ec21ae4031803f1c9609ec10841399cb2006c6d48e5d1842307c73281991cb6120c73081391c9e3424152821186ea394a0ccc46b1cb200bc00d8da91cba0ffc11088af0d4639940cc8e4d1cc610ac129848c80c70ffc6d2402f854a0a8416f8e4d0af6398c06e8e5d005e084472c807500c6393c047828f046639842438c5501c508ce2078e57003636a41a6823280c7398c20780750036000406e826b087a018c1f284132255084616f8e4d0af60842017c2df1c9a15ec0178e59042315fc2f98e64818709040ed803f1b4a084437e86b6805f15ec06e802f090e030c2448e64818739846ec80c2805f01d4071802f07d90b7e72e857b1cc632d472785f31cca0b7c72c801b1b5204e41738e6085bf08f472e4231846200fc6fd401b8036398a0e2ce5115a2392a09ec2a104c20942007c46f035a0ff425d813d001e330a00dc01b1ca104f61fe81c4825b105c2ca8c4f07e1006e7248deb003639940968e528037397472480dd00360b7c72c8dd11cb504b67248deb025a2bbc72e8e49082e396417e8dd11cc20bb472d412d95de395c2c58e4502a6397c09684bb0972396409e8e60825b397472f84031c9214ec5b98543027a39646e88e5b090604b216fc4851bd10af60bd8e46838b06b425d81c4850f11bc1fb8286847b398c20983e2844708fc0bace5d02db394c16382dd05ae0b7c1698e450bda39520b2c58f19d103161c7848e81871a0472a400181863964000802b88de3972000c47902da3914000800d835a3922000c02b02da39140008e4d02ca394c16381751caa030c72c800d1cc20c4c7238069018a03749709233047a0d741118e5106da31241ab8e4f060a2b3c15e435d800239341898e47018a35dc3818e4f03b60c6c7258c891ca105d60b68e4500023934165816582da391406280f9161200ae0068e61004a00ac06e80911cb6120c35980e2800300046d480311c5608e2000c16d1c8a397423c80c501f200c4000875703723954018835c8003030c72c83ff001a398401980dd0122000472d807d0906110c35c852508961cec297849a801b00c40068e4d15960034726816502da39140dd80c31cb212fc1898e47018a03e423c9255011e393c18d891482cb11e472a80c31cb203e40b68e4502ca06ec25f80c524aa0e6c3408e6482cb00340ba8e4c801b05b4722800d0596059472a400d818639642008e650afe05b472281bb097e031407c8479001a49520b2ce491ca2030c72c83131c8e05b472280c501f20b1c729836d1892393c047816501da17ac6d44165837612fc0b2440182da39140dd80c31cb212fc06280f908f205941cdc0330122396c242842c862739441898e4d02da39140d9808d0186396406280f908f239742378e5313622c2473082c70596202472a431380620c4c11d435d9b1608e2189c4791cc6163c0ba80c31cb2399423e816d1c8a02340d980f9018a2c22061c16d1c8a030c1898e4d1ca60b2c72a82c701ba39441b6835c862705d4061422b81ae44ca061c0c3090e39840b68e4508d606ec72e822101f203142408e5b01222c22061c033018644ca08ac07d000b001411a40c3873636a4189912f0d6a08ac72880c302290e6e72e8e51022a006c6e3422b9cc6103c1158e5c86270c4c06581151ca10c4e0b68e4501f204c208ac16d1c8a031407c8033004a00ac06e8c21183e038c6f480e51b5239240d68131161244bc04680010d6a391c03e8115022e0fd43d68e6282eb00c4565416d8056009406e817501c605b472a8e511ca60b641b68a5886130b64729417581ae05b472a8e511bb20a920b6c10f1c8e044407c8031066e10040b686ed0736122c2428e611cb605d418483128737100408981111842307c1cd85851cc50e6e2fc840082db100423c810f1c8e06d40b68e4d00d602340898111018a308460f86951cba11bc2368e591cb60e6c4ae4401880211e61108e5c86270c4c72744019cca166c0878e47011a03140da816d1c9a01ac23c92170b8600cc2008e610a5615fc72c8e6312ba0fbc72d840f1cba13ec24c8e56880311e401989b51cb2)) (q (ReplayFast.packedGroup 6 0x1d748978d170e023eaa060c3e11c2212ec87940a58182418c75c90e11f520a44228818921921f040524103835a11bc0078b0902063eaa38bc10d09a20872389c141029a3da2385c14d1fa11c0e439821c8d3b1c0c029869c8e0714fc20888148dfb004c1da417582ea058a377c05904391bb62428d048dd72f5405146b7812e448a2e2c44d0b891a9e0d881bb1e8914d629a8fe90a662182351c06f00a22f4a29ac53510c11a5e79d90fd21be3fc476390fb0a76115c4f5436ba2620daa34ac6750a9117b696782448b8f070c241916b006610b22e1c501130509ae103826a8b3718ec56a459397a227022c5c6370ca916162d88d528aeb0c0c0ac42b98aae0ae2295c6510605137603088a0893f18a415b82b8891f4a2c170448d852a0a4481041f18c3e18640f84111822238820f8c6250c5607c223cc34922a10e6e0d5839a887b11ec6d9400f81e2003a21bc1ad026d05de2ae8176839715740e54435889a3852209c46f156110060738b3887e313a45f943ed896e23ea1f2c187117d0f8e1978ae486b70d6c55543d98dc211921cdc0e90f390dae0d98b8a86bb152433a84608383070421e435786d60dc433f434d8b9a0efc2304335883a3552191c5d119fd0c4e2ae85b686130a5c11a42fd8ec20a1a0fac23703e90bde2ef917b0e590bb6353865485cf04645b442e1893e2a4a16fc5d111e50b560d881af11e10af6047926c85770ac43e3429b808e0ec439c80a0851f08343d0915d185a158213dcef51f663a347a59017203611443fb427188de1e5a136c1ad03a109ae155833484a70efc2bc423f90263db2018c031006a137460483cc847b1a3c67042338bb22342116c47b0a6a12dc1ee878709bd089e47491a90fc5088e2e38735061505f6084817c8443015c05b421b8ec61952108c5530b6215d20f6c333034107ae2138bee838b143c4ac400380063a8a0ccc68f06620dea0bad1d90d3105c6039817482db173c2bb416b93ba14044f6413d84962ee2092c125186103762e88022814f0aec3ad40858ba2282a041c45b1b6d00ae198837c803711c4075845109f605c437786ed0b861b0421b80070141003627d887e8007417413190028003000416380851c9a020c7228003001a45fc7258e231c39000672880851c9a000c0418e45001a037472a80011c9e388c6fb400181ba39540428e4d0056020c722801b1b520034072800103d6029c72382f7007200fc725826b042d03760068e5d010a393401580831c8a006c6d48003019a03240728299101e399403d86af086a361a053cc8f014e311a042ce530106391400d8da9001a03940428e4b007e000c14a8e551ca20db41478e4f0056000414f826d1cc6037416382f71c8e069c64740dd860619840ab408580060a5472a8e5106da0a3c6f2402b8006006c6d4802b1c9a0a5414782411ca239547278e4b1ca60db46f1402b8006033400d8da90056395472e816d02d500ae00180cd0109000e001802b1cb2003406b8e5d08e611b47328e5b072e228c731400381ba000c72680859b16020c722800d01ca006c6d48239047e398c2ca8e5d1c9239646ae87968007394400180dd0106391400680e5003636a472481ad0ed6394c163836d010a023c0468d68810b020c722800d1c9206b472e80e501ae006c6d4806708fe479435780410102224409e8e56800703740418e45001a039406b801b1b52019c1208e511cc6392c729836d1cba39240d6808508fe488c357921b1212066472b800700062c241148795044e3962042c0831c8a39240d6808f011a35d40424199801a039406b801b1b52242403e8e57081204f61ff8e5f17e2396206ec0831c8a003407280d7003636a40338e550372394472e813d1c9a0b2c1168e6301ba392a09ec13d1caa05ae00d8da922fe392c01f800d0446020c7228e5d0372039403382391566398c0f68e4f0b2629ec92e8896827b04f4726816b1cb905d60f28c5882d7006c0b68da8827b0b1c0418e451caa06e400680e501ae006c6d48067045a392c7318e511cba0376042847f24462c24357926300060044484807d046a395c1ff857b15a63962042c00d1cba020c72280e5003636a4047800b1c9e04c410d912f1cae1ad448440839ca2000406e813f01060c2472a4083801a021472c800101ba04fc04182c701ae04f4726816b0afe26e20b5c00d01ca006c6d48295045a392c72481af00ce2c7c72b8e6304360844727413d800203746cc813e810b021472e800101ba04fc00680d70036308460f813d1cca057c17082d50cba1634731416589a613645a0413d9ca2006c6d48e5f0812000406e813f001a039406b80d301a2308460f815f05c20b546f3865d07321abc3cc8037007201f2031c3f50dc100be0f28c64801b3944731800d1cba00bc7268595047900be72e8e51001a01d406e813d005e11b4385402f82ca04f40318e4f051e023c00d8da91ca639741108e51001a01d4017806701ba488c93186ab058e0a94071829b06da0c8a0b2ce531ca24bc434b413d80c6393c0ef828f003636a47298e5d04423944006806708d6121c24084891cc2396c732813d0f9606ec722413d811e4ac438b813c80c7006c6d4806304820712031ce5d044239440068075005e03747298165087a018c2358487090212247258e611cb639940ed80911a220a5c8cd816b0e05) (q (ReplayFast.packedGroup 6 0x32400680530112021c65681e5047215ec07286df0fe2014c066814f21363f1c7509081035a022c081c3f7056d0336163821d0aba03340008e811d36040c0bf40cd88de022c06d8fc11e0a06b468740c980a6022465681e5047203042bd86df0fe203340648f411cd63d6c7ae814f043a3b342b681911eae22145ea828681b7115c02383f7070a0a1c3a683b2819b03247ba81531ec5032604486df028e0524836400d8112079411c82c70dbe1fc400686d304c203240668f5902924222066d0891f863a740a781348193014c65681e50472030466f802f8112014c04384c906a61acc2a1400d8da603240298089195a079411c80c10af60b1c3f8826101b6003401780a5019a3fbc0a7821d1dda15b407d8fdb020604c2066c0890fe2014c0f28239058e09840528cad0af603340a6814f217d0336163821d0ada03345c8817f1d66040e17e86e4819b000479086eb050d029687c8feb1d86053c5c88f36805f033406482c7097604dc372876107c2344c1fe8c5b21b5003606d8053011232b40f28239018203242bd82c70dbe003425d80a507fa0fe4017907e801b036c0298089010e32b406881e504720304385827704e64ae413085890c9a0b1c06b80d50dbe1fc468e823f05c607bc081823b0d460e741c9843b08c60c6c296800c8207014c044808703ca32b411c80c10e164ae42c4864d1a3a07bc6cd80db025609dc139857b058e035c06a86df0fe2053c10e856d034e11a43738aa108760c14296843d01f6040a21ecf091e0a3c341fb843c847f0a645e38fbf20f22e440a78f0281b7022413080c90dbe1c4c14c80db047e2ea40a49078847f014c0448cad03ca08e406086df0fe23d747a08e6b029e087476685af00860644277852f1215036e389829900a602240438cad01a2079411c80c10e1609dc13992b904c203342c4864d0af61b7c3f88d1d09921c5c7aa8f5b09f6366c17181ef07fa0564351839d07060e4c21d823f0636036a38bc2990192022436f87f1175205045e390771f7e3c0c29d80430322242a389c0890dbe3d840a390728e17098404481e504720b1c36f87f10e261cb43858717028e052485f472d8e5a0a4c7dd8e9320b62e440a78efc8e5b426c7528fcb029e2e44788471781121b7c3858f608e2713240298089010e32b40f280d701aa08742d7852d0a860d4a385c0890dbe0a641498f511752415a381c4bb014910f60dd84bf1c4e10f2380c08d1a410e7604c862d073a1a8a376d0d308ae3aea007c00f21351a767d190a91fa23ab40d9869c8d8f44c468b400da112420484b909121263e74226800c8d3b011c0c482248b4711f41f0459986560c7a2acd079097641d215bc385056d08ee7508fc717223c2a007c00f1f950226656823b01110ade036847d243908ee0f282b704751506258804b07690ade02982b689f73d6c7a0853b1eb910ee48a828881b7036c07580f11cd1036e24d87730eea486c37b83df01b5022604481e5079f014c10e855316450d6e7b88f831ce63cfc7698f8904aa3df215bc1e5239508fe409823f1cde115c7bd4155835a04c209acb911e0d040e7a990671f3241a421d906e81e717bc4ad40dba1123f0c7cd8e9d0a760e6a06cc4cf09b2279a060c1e50a7e0872007c00f2119022620e8088814b11f43d581368113014c0f2821d0182036c1dd80c122fe079411d85990112036405280531a3a01bc4398f5f1752044c0b18a3c8183079406040d983ca32ac060c23903ca03cc11d4089a2fe022465680f322fe014c0f2821d077617ac17d8155027644ac2fb40a583ca08e4044841b08220fd402981e5058e029479a90f721ce12ec09a821d0dca0efc3b088cf21e21bb429f823a814b079411d80a508360fd42bd80c108de0364372876107c212ec7f640d981e6166416380890836014c68e81e500de1c0410e8103026a12ec6cf80d91f55040e63580d91dc1030607985990112106c20880531a3a07940378d831e5608741dd83bf01b23ea415b81b321c211b487480c10972040a060d0e921c20304081d1d921d903661dd809510e6045c51e40c189f614cc1ad40a58112106c20883f500a6347403781ad01b245fc16380a5257232d42bd80f30b32040c0bf86e523f61d8437a80c121d223a40c281911d7209d493f40c18af6025c23780c1087a0f841c884bb147a364487e41039e723cac2378d1709761eaa052c41b22fe04ac04480a50d8e0562052c3f50822106c06c917f195a15ec16380f1035a04ac044805302b2366c78780fb02fe1b943b080a502050ade24284428207030483190c921c211b463640c188de0302079c64d0822014c29f869d0b4615042e88559079d03661fa841121ce106c87b84bb01123cd457986e50ec2233c8788053014b079410e83bf1b6d0226044814d21710226044810901f21c2c38981ad22fe0b1c20d841107ea0794029813123f61bd405290e91f5214ec474839b030a3ae40798221077e0872052c0f9035a0b1c09886e50ec20adc02981e508de08ec2bd83e10976367c38b408980de07943bf871322fe0b1c385841b08220fd40298703012a32b42bd808921ce43c423a872c811302940448095029a1c4c8bf82c70e16106c20880f1020642c2052ccad0af603640498097012a1c4c8bf82c70e16106c20883f5019a1cb487380a50e6b0984369472d8182) (ReplayFast.packedGroup 6 0x18a4165829d03ee0afc39487db0b160bca14ec07300de2f2c2b9829c85e708fc069807300de235c4738639099e195c3e8915d057e0a940fb8bca85970094039807105060cdc17c82a7047e21bc0e6c86510ce12740e682e0850704dc11f828310de456c2c54283826e0d8c3a1915d026e0094069807300de0a94706902d0452090415f423f84560094326823f0b62350a11fc1e1004a08fc17f81370506240c3be863911c90a0e14181e1004a08fc17f8137059621c410383630e860b4e3d0915d185a1eca165c137050608fc5e887e710cd0a0e0f0802505fe20f411f910b0bb220da11fc025026e01cc038833717de0acc11f833d103d08fe03980250c9a01d4038833717de18a42d685d503c20bfc1418871047e219a141c073004a01d4038833717de009c00c81e104560dfc2d8821d01a60a9415982a705fe04dc35284e90506081c15f8ffd1e92400439484bb0fb61ccc4764283867a226a11fc63905d908ae0f0802505fe04bc03a807318ee208c431822b040e230411f864d0aa616b42ea8a2d05d908fe0f0802505fe31dc097882310c608ac2dd812f040e23040ff88490b9e07dc09b807300e215cc6a986290c3a230c17c86371b5908ae0f0802510c60bfc63b812f104608fc14188c30b1618dc3e887d722ba1d9c15f860d059616041158582859717a4462422b825e230c63b80df00e215fc11588bb0bf612fc7c54283825e19346a1827b97a2230211fc13703c2009443182ff18ee04bc2dd864d04520afc39487db145a1952114c07300e20a9c3048880804b0094097823f118e208c43a80d300e601bc114827b054a2f2a13dc12f10ea218c1548823026e006401381f7043a329c18a872111861cac305422990c604bc4118019004e22ec11481f7043a329c18a872711864b3487f422983c219840978823026e034c03a807300e20a9413d820711820c5411488c284f701cc0388f4912020b2c7f942738bae0bb2012c02503ee0a0c13981371aae219213bc2a90b3500960f0852b050609dc038806f004a006413d88da84ef0a0c03982d31b4e09dc17988651096209c43c81ff1fe50b4e11f828301a601cc43288db05a60bcc152882711aa21e46bf42f38b6635ba169c85f05a61a92174c3330166174414642d38666173c63042cf8a1a2092141c28303c2034c152830309da2a6403a807100ca0b3c26584c4850708fc139813701a601cc03788ed054a20ac4338283179635bc0fb88e70bbe199a141c867105601cc00c80270b6616d46a288e5043a35fa13dc4ed04f508a61148f4d204e12ec815427b8252055a139c27304ef0c0c0f042739a8e198c443887d09d2063606982a501be01d403885df0bf2063211fc52b03c31a940f084e91acd08ee0d881d0845715fc25041ef89d2169a0f0c12f123e140445e41bb8376136c26a88cc837722ec26788b8831b3d8484684bb2135060631d82ec82f701d4038818c826f1a9409b817b030222da0c6d0eb097e3e1a0c0cdd50bb222ca0bdc8a901be01d4038866309ce22c42fc85df115a43ac7c384bf05ed04de45480df00ea01c4456817b116e198c09b88b10bf212dc25c83da82f722b426788aa826f22a433182f7116104d65868cf5189904b60968e3d07f6439a096c1e1192e38d2066c5c50bf9032626c89fe818f27cc4d140a589e6096c93f40898b8241a2017c0890b420034017812d0fe2029411b80c701ee17ac150808706c20984197801d00a203240a4913301c2120424380cd06a2069c0bd869d06b50336197837b05e619d415983e281930224899812d0f1a0d8401784870d2e05642a1853505d20d4c87b90cd1fda3b1486e8f3908ae06f40c140c7825a022483840c19d5a06447e840a5a266035c68d40899b62007c11c8153028e053416382fb01121fc4006802f025a145c2f5828300061fc43709133090e427413d85430a6a27cc5024089814a185c04484270cee19f44798914811302946d8801f05f6465c3f88153029a030421386750fe20222060c9150c2e069c31583210fde151421382df12bd029637080a51b62007c8cb8163018e0b4c11c40a59b62007c8cb801d0fe20534006802f025a145c33c867b0c32069c052828b063e0604634818d074a3392052c7f115660bec213867b0cf2022600685eb0519014e1e683c90b9a354a017c0550822021c1c784110455003602981e50112021c06b8cad001a04b444a83ce801b014c044808718a6014c0f28239195a030410e85af005e0294006814d029e42b2006c0a501121fc40068eb702a63a9a006c0cd014a032400680530112021c0f28239058e039404581351dce3f8c07d8473161206ec3598fde826b033405280c900d2014c04487f103ca08e40438cad0182386400682c701ca06b409a8f2d1e3611cc22b80470e6a0d2a09ac1ad011603ec3fb8b0908e61bb2066c0a5019202240f28239058e1fc475a90e31fba053c792873517210296064805301121fc40f28239195a030470c82c7019a04d405281531fca3af4798821704c22e42052c053011232b40f2823901821fc470c80cd1d52014c0448087195a079411c80c101ca0b1c0068e190192033409a808b014a3bac7f580fb08fa2c240dd86b31fcd0296045808903ca014c11c82c7010e03943f8813708fa1cd40524137835a2c2407d8f14826b05340a790b4819b))))) (q (q (q (ReplayFast.packedGroup 6 0x37142c445098a1a2cf46188119157229d215dc2bb0a0e059431d86530fae1aa448c8b3685770aec31d81650ca61f3c2848b45169e12742868b3d0a422d6c2a88d0d14e9142615d863b02ca194c3eb87670a12141c29083e3969219144e042bb87c60aea295cb470a1a2cfa27dcb3b14b62cda15dc63b02ca194c3e887af0f422d145a78b590a1a12742a68ccb19a22cf415d83a303ee2c0427d81ca87c7059428483e30c76194c3e887af22ba0dec283852a8b43264c4ec459b94e6287c3f08b5085630aa4158458b840e329a2c4c9c50a0e27022c1cd55038a02122c0c9250a1e29c22b4c63b0ca61f443d08cd10f9e0aa410384a9138115562aa89c7144a371453b455599a215164c68339040627f229aca6f0a1a29c2158c2b114c514ae5a38a1d195229c2278cb8d0a062eba1bdc4f10a9a2504018c1f7074613ea016c02d00610a46078829084e303b4138418d85ca0632032c55b00c90b962aa837a82230b94088433b8356326c0d6833a82df06d40b74031803e00c2118c2410461006e0db801a852311bc38a41e38522078a27dc0750b962aa21aac35509b2327a058c0b100be11a2254c54d190212a434d44ed92ca14145cf44e789ce143c280893489cf2b642828932893f0dfc24f8bdd04960be224fc49f0496131658b84ff163112f66b585070f2112d64018bb2893f36fc5db449395ba143c49b443d9682143c4a5443b8a222e52218cad702122dda212c66f0c5a1ed4886427984f230ea079c5ef01e614442828b8885ef0bdc4b7850d12c50bde2878511171903ce2f782f701e50fee26c8c9c8687320c1a143e396b2141c5a343db95ea141c56f43cf9942143c2868946813b10c4125809d1d290e9626a89d8873b135426d8ba287270ccc423437f92762ed451a437b877a30fa02ec05900ba069a18ac68f222907be2e781ee81b3036418a435b8822003469c416582ca2d3c2678b4482b71ed40ad435592ea25a21a5cba30a022f121a1cbcd17b10c5e5bf89a083d70acc1a88ca3186e302c0f542f1819e059a127c24f05e10c564ec84d313b90c161aa80e285eb0bc456682f486030e3c44e42fd850a1bbc14442f98a02141c59242f78a06259a179c1c901c50b6e15983511846328a167c50f0a0225f2166c4e906c90b2e19e83d6846f08dc2d442c387d217da15cc4c906c90a7614e8dd705c22f444e8429d8e661f5c35482c31701034e1a080d285072dd45b5427b8666068e05981a284e71a3c0154253831e4afa05fc0bf12ae143c2828b66847f302c17c422ba2d22dda114ccdb03f304646184075866601d2007c00f0d6d07be00782b883d3003c24f41c1801e0702018c00f0061078600784bc83af003c51e41d3801e300a0e2c00f157506ee0078a568333003c6f0418d801e30220bdc00f10e504de0078ab481c7003c0714037801e00da097c2df02ed037e2868b3481a718ec3be40bf8a02071203ac5d101660a2a039cb6f03d22e0a038c2d7156501be32681f880cb08dc3e940258ca631f4249400f804a003c18081e0804b009441e8065004a206c6b3802500ca003c038806f05f620740ab863b0552046456a406580ca00940f7882680cb2954012c02518ee1a9401281bb001e04bc48f88bb1af21f448ae80651a7e36f408c886303324ab4447835105820aa443a40659af21f448ae812f001e1a3c42f82fb10c621d42878dc5100a2124198884704f5009601286a4804f075c05f81d2804b13a41b2800e803311bc1ee400f83c201d4037802505fe08ac11f800f004e006441e8831106616dc3e28316804f0bcc1154019804e00640f08025001e087411f82ff01a601cc03782a50b6e2f2a007c229047e037c11586a509d217e403a8071001e20cc4158c2f0bbe05ec25b84b91ef1003e114806504561a94274823f01be17e406982a50c6604dc03a80710caa1f5c354818d11ce1df42ef83430c06003c7b0418d8452019431981370caa1f6c3a487d122ba0784012822b0d4a13a406982a505b6187c11f807100de00640c6840b10de227c0ab8119058a07dc0ff88550b9e340c195890f032e0a32114c22b03c2009435284e9047e0bfc48288ed031b08fc0c64065847e078401282ff026e01cc0388065120a08a4390915d220e1d0c1b1833705f20acc2d588a68453019411581e1004a0bfc129822909d21782129c23f03c2009417f8905026e01cc03882a705f20cdc47f422983c2009417f806510e201c4037829d05810196141822b04a608fc012813700e601c4037806510de08a413987d10fb61d241b1833705f218a48ae82c10596046420c815685970afc64c81f702da2152139c6550c72239a0e6c63704e5019603281370b161f6c3a4802500e601c41b1833705f20a9c0e64065826e0a0c2c587d122ba18dc129822b004a01cc038806f04521df415f82c119320cdc0fb811905f2055c31484e9083205b4032850710950a0e115823f03c2009417f883d106618dc32a87d10ef6209c2d3828300ea01bc274882b093a0b3425a83a308410a7608c81568507133c415425384a608ac413807500de1a942748425077e0b3a129c2830596078401282ff0456236c129829c859708ac0378019004e085c165856908520bce27486a48597173c012828303c20bfc11588db0ae20efc14ec50d11950a0e012807300e20a0c19b82f9054e) (ReplayFast.packedGroup 6 0x1d4490d8385050e0ecc2bd8312844b089419c8a7703fe28921adc35b1029155e51b89df15210976011825c8a8b173457b44ff866212b634783ca88ab115425683b689b311b422687a488f7023c3fe43cd940e473c25f847b1982093200ec01d0799111e04b865b120d0b962d78664831b0cdc0b1412585ca04942ab8037042a06321e0c5cd0e450e961de83c503750d462db900285df0a7c2de900285b70d44177864d05b5047651d811d124505ae0b584ff109d0e7626b8dc306eb174405988de86e30b841038370862f0c5c5bf820314050dc6170820d132d0cd66528446863319d433e838085730cc415c40d986320362167c3a5099e136c4e7429d9696141c5ae42258aba15120e5c5d905c104f60e1852c8273176416740af815e0f0206ccc6716850326899848712f5021611480c90ba20f8c0598b77010a188430a80d917ee0d5c43d408587c608a406480b316ee30c42e883310ca2157406c8bf724fa21ec09c837106da0d5c04285b31a9e11a42ba85b681b30f8c11480c9186204640e586510aba04f406c8b79053902166558084827b30c4059826106c2061409e85bd066a0fd41ce86d1044a13642e8837510f60ba40f38bda89b3386c3cd8eaa873b10646aa422598261e6c622413d827a42f47e890a31d5a053c0d782250076387a09ec14d02a23fb48668ec51c8206bc1ce40c9839616ac1c5893107c6008c2ae87a12582334406380c909b204f22d9c61b17090ae60938b9283970f8c11481cb0166174421f897a83970ae41f183310b4e19643e8915d25820a3c0e585f905ce0d242d945f99bae28622fbc035179d0b9e95682e7061917a60e185468b570b846dc85aa8bc3278428789168baf2f441ed43e38e661e7c17083e30a1e2f444f043e392720b8439987d122ba0f8a0fac55b03e90d6e20e835a856b06cc38041e9856a07a22e5c035047117166eb89e08b87171428685c2819b176406645c59bae2e622e1cdd7177503260638203040e0322168c2d1099e269a2ddc33105f60e02177cc37194632d460582ee83eb0ad40fa4431955e058a115c431045516ce6eb8a128453375c11445ab9472141c52545a79bae0b821d2c3a51399145e2d88516898f0a5c263459f8386038a11fc23f1a05166e6eb8b1a827b26b44c789b7027a278217bcdd705ed15562e685548b17025c04980d118850aee1de82ba8b0326dc28089ba84f3016413c457993aa140c4ed45758b7a103c2d643db87b6141428789da8ad326144b884cb12f115561b48576875b007c05a4073875a01ca1b4c39506d115462a8850f0a0a28ca2a8c91b0a02247229ecb010a0e2bf229ac1c508c914ae280850f12e514262ec8bfa875b14241d68bbc8947128c5d8850512e10ebe06f83ae875b0ea41d68b9a8a130eac1d68b8e87d719bc0b18aa307d50fce2de818a843f06ac0d683f3043e13d227dc4fb0a12101c2018e3c8a1338b420490d8879b00cc1e644fba1ba43dc2028e4089a7134c6fa44f1a17242a422b8eac89a740d41ff9038899b167c6454089a0aa022483944c194be2f5c5e084cd170d0fae23483ea800300f401d8000896b37f471785c11c5112a6366869f07ee1b22251c50f0b8510f650b850114290fee1fd89290a02249a1fdc50f0a0a2a321edc9130a0224421d7c9490a0a2d0a167c7a10f5e332c26088d283c30b3c5d5850512d5034e0f081d6804b00946eb8ae9004a375c1d786350a5e0614444888b158a1ccc3eb87db0d521d242ff860506ce179c2f280d2875f375c01283da81a703c43be81af0fc9009631d86550fb61d241d7802505c20aa431d86550fa245740698a2719322722114ca0d09e1034e069822887c7162c48b4229845200944a9863b05c20aa43978ad48453009431d86550fa245741f1822905c10f8e01283e3141a2e321f1c0250a0614345d743cf8fe237d206fc50f01bd00c62a68c81006233421cec03b04490dee25a88030d110b4658384d516290ac63f88aef0519009654b8024853b0fec54584d3151d0a0e1ce828282cb29942838a6681bf14044a6402582ca009431d86550fa245743eb876701be0ac429083ce81bf037c14e863d07c50596012863b0caa1f443d0915d05a2059421e837b14e110f651f856885a329dc4a7863d168d05961fa863b0caa1f44640816505a212cc53842d18c76320432a87d10f42334402687af17f215343e7872b055207f416887c7087a0f3c25481010946112c8a041659b0a160206fc90d0c8a2542012c16501be0094158ca3f07150096012863b0ca2154432a81190fa21f5c8ae876719b614345378521053b26743228a78804b18ec14e8a71056228fc0128a1d09f61de2012cc31167628fc59b85d9004913ee0ff89c0856318ec08c8a71147e201a14ec63b0ca214242a840df853a059415886510aa218ec51f86530fa21e8406f8c310aa9037e2958cd701bd0ac608c82b086f7335c53642b18c7619543e8915d06f6336c2cd8a77099e12742a681cb05621f1a1bdc63b22ba1ebc66d8a7714e614d4267837a853b059429e863b0ca2154427d859b0aea135414e45758c7614f4328855109f6194c3e887a10aab45742aa44fb986228fc6c484fb168d15462748575189a068433b85488a7b18ec284c1190a7a29c215dc5cd1a7615e20b2c1650c76194c3e8915d05762d142848a2314ea)) (q (ReplayFast.packedGroup 6 0x19741cc851901a5032e7da8095008e061400d852f01aa0a7405086bb0d821d2c37b81d1019606c40d7903d2062121c22081c1026e40dc4208e12853b115c81c429b830a0a6c360888520710a6e0c2801b0a5e1bdc1368fb4851710040738ab684e3041c67c426988a23a3a133c5eb204509768e78a0707ba004c099424b81e20354110844b08b640dc236849b0ee649745cb824a82d703c401d84010d6248fc0508c7b089605aa127c0f10ee649742008b971d1e092e7fa82498d5a408a111c48703861492086cdf524ba10040408e8f021a41c210fc36b082505f606a844b08ae0884747410da4de32f2085c10d02160e3c6778cf102f9085606a82a12045084e25c89612079082606a8403081240cc6fa805f010d074e3709036838b053c6fa41898bc641020bec58707dd059622b829a824b01440944105835e06b481881111e9d039625d827081ab03540be40d988da40da06acfb5020a37d401d8165024a40e41a786b1247e0714819818901ca035416480d9014107160828df5007604941a786b1247e40e406a8457110a0b2406c41b7897606960a08f4e8313112c228816b860e40da0b2d039207a059429b8fb482cb40f40b58e8f02ca40e4238812501ca06243b9845909350626092925d080105f6747816b81ea408a092d03901ae0fd4092903b08060ff481988952069036606c8ef6824b049406b816b17e240ca0b5d039080a05960828df4824b134c082c0f7204503760a48f4e81b306140c4817d1f2d02ae23780ef09361dcc90d925d0d9d029e2898d5e805345bc55e84a68037142c26b80d904c2008c014844b02d6006c29e80a70bb217fc08181648037142c06c8029030a02ac2c4833d06c61d0c3a387410e324b043d786a9220e037412585d9061e373409282670cbe1804082801a815702ac0d280d9067a2a7c17041a581b205b612585d9067a04943048cf6815703640b68355015505b6014829c815700a405540cf83fe1f4406787da82c7092c092c5d9038903764fa850713c1029e28580d904c2008c58d8507165900a601480dd02d500a60b5802901b2098428581ff024a058c053412581b209840b6821909ae142c198868d164e0494011825d093e0e8430986df0b7616ca0b6c02901b207fc285833104c205b40538b270046127c8cf8cd282db00a406c81ff04c2142c0b1d2e90046058a06ec4d701b2142c2e680dd1b860dec0b182031041049634685b50f9103661bf850b09ae0364092839d06f5059e0d2824718e90586956872124a20aac1998075048e0c440b081a281b3142c26b837f01b20384199837b02ce05b419b8341097a0acc18f8dc3048e08cc3d887850052301c0b5416d9b8619046e4416781b20dfc28584d702c60cf4070837b066602cc2e88dc30bb2059c123828b03ee159a0b3c54d0eda1824111416385f21312081c1ff0f761f0c067c71922ba1d241348c99058a0d8c1b382af035e13842838182815729c42838a748107188407085cf010615cc2b883bf01561ab43f88166815719c40c58c9523ad020e2e78083015615b413a8468815719ac041891501c219c431286210c36188c22585cf04c20bc41df83bd05622d7c2ed85f100d602ac146844f019e011462f87f90d9a1b6c0db84c6815709bc0b340838c42294c338866b01c2173c13080ab051631441ac808315de058c06786130d96176c21981d3066e203422481dd0a3e359427a85c1052601a415e40ab8b9e15b4234867101c21ab42e7816d0156040c1be856d08c2082410981670c4a186c33587f1049e14842da80250be623bc6b242139956003436d42098d5a318c2b6846122761fd43ee85d502ce34b469a8cbb1a520924692800d00da0e141fb8ba719da1d842fa41038ada118489d86ad0fea1f743f9869904121af46968d3519760cec6948ced0afe03c408141d3843e149a0b6c0e102da1ab428580d50a922b8c0b3416d8ada173c23440e18c620ccc0598c31034604240b6832318ba0f0456180e107d505b66188333034604240b68075042a084a0b6c2b90cda30c419981a302120254318816d06720ef45548ca5063a30f4637416d98620ccc0d18109012a049417483a103a605b41de803704ae16aa15cc2b90666068c04a8c3102121874529846502da0ef401b825705d204942d5d2a522d1119615c8c310666068c084809506720ef45548465187a45a2232cc310666068c08485ab057318745298c310666068c08480750427084c2c14125857204942b68d548573332405983330b9e01d461881a302120ae40e98577077a00dc12b9169187a1192092ccc9024902be2e880af0b0515ae31f85d91ba50c2e07687e485e318c42bb866f0c5908e62908be6842f275c54481ff145d00d601a8aac80bb017410b4035806a29746c98a08838b0c2c39b87ed1b96088a01ac9f914ba293a019c5cb047200842d98033006a0bc4067913b038a12a2178c0210b66059a11cc0210b6600d411c866b05e24a0c93b8c530fe6058a178c6210c361b6c2b585ad072e0bc22d9c66b0fe2021c06b918107d50aee32882bb045116ae12b83a10b050b9632482e48aeb0a3c421456996ca14045b84377840e099438d87250f0a326430687b286ab07fc564837714fd00061ff80008673085410980368003000403e432786aa15a20ccc199064d0c4e22b83f70d7e) (q (ReplayFast.packedGroup 6 0x105402986e10ad240dc231849916c2255428a819f044640f2045c8850d7e1d4490d86bb08ae022c036838508260a1c1d986930c8607f41568c2a81bb001c77b80fb01b9042644286bf0dae03ac021816500260482083c8850d7e1b5c07584b10fc6004c0b240e7881a1b82069c0071dee064429b816a81970fb41b787e2818b03ec126405f896e12fc06e903a80a7014c1c7814f2266121c06a902312f60a9202bc0071dee071c0e18f4f1f6a3e5c0c3826c80a714bc81c80071dee40cc02980570352017c6fa8c0501de1ad437b80c508e240f40e18fb51f2e061c0e840c5a07237d460286b90e7614bc04490370f4a112c220405f835240cc2979039000e3bdc20a86e1206e0244236844d1f6a052407881831e9e3a3c03480a5030a09b43f286f3088a10d42ee92772081015e81980071dee12cc81c8fb501e2014c0038ef72066012c297805f207a06c402b8df5082a1b8481b844d03063a3c0a48f4f177e061405240578a5e015a02fc053206614bc81c805f1e9e05246fa80578112015c81b4089980a30d426c405f890e40e47da80f1000e3bdc819804b01aa2efc0c38ccf01c5014e0038ef7206640e481d80531e9e03ec7da8543035a121c1138187027a3e5a029c543090e071c296404781ce255a003c047000e40cc0298f4f020e40e40be81411bea017c0624053a072014c6fa80cb011240d4003903319de33c406984730b2e4102029c0cb011240d402980e7882e40fa029c089206a006c0298543090e29a2065c12b008e032c0928df48197014c03b815c818b33e474740ab80820d3a044c04701123a3c05582711e9d02ae023801b00a640ec003903307f212ec2b49039043e3e5c084881115fd022681c80532076001c81983f9008e006c297846f02fa03ac069849b1bea1dcc0a0921b11f23d3a003d039000e40d4029903b008e035423783fd01561dcc3b7925d011240dc0628e8f080237d40a08f4f1f6a12ec0d6825c818b116c11040ab800e40d4062805320760ff4237801b0a5e032c6fa80ef032e02ac24d8e8f206e112c20086b50e3a08a427184b70a6240f2065c05300360d9413340c580a640ec1fe846f008e03541c8903701121dcc0558df519220ee47da8beb04d20a42055c01b0a5e03bc0cb826909350226029903b07fa011c00d852f2436497446781b71bea10047da824b1d1d001e029903b071e001c6fa841102823d3c1099039041215a2003d039000e3a3c055805f089611440ce405f80a640ec20484010d721cec35a86f701ce011c00d852f093611c481e881101963e5a003c0532076011c06a8daf0442116c2259039206e11b402f8df501de10240cb87730ee249742228b9700fa3fd400386ad04ea10e483880c50111017e02f80d50822021a055c38f00a640ec06a80f9020e04247a78f97036602ac747814f042604cc372873b032e32446fa4197808e40e406a822100a640ec00d852f01de102406c40ab871e02ac0a7c40f207d042e24380e28157041c7a781091f2e06cc07c80532076006c2978213026647ec37a80ca80a702ac0298127021640cc02f838f0f6e2bc42e683d8821740e409380ab029e37d4069846d03a5014e00d80d5008e08846d780ab00a6096c02bc4e90dc1014e0cb804700ae02ac1c7840d19c645c40858052832f011c12440ab81aa006c023814f1bea14bc6789035024e40e4269846f01de034c8198197089602ac24d857b0ee649740868401172e3a3c7fa8daf08be15b413f8c610b71065e069903301de011c00d852f01aa2fac5788e8f0722100481b86b908a21b0a093c4e90035034e023801b0a5e05f46028c350f49011e00d852f030a011c74781971f6a3e5c0d580d3206640e407881d10dea49746028df5024e053c81d41278036011c747812701a640cc81c8fb5032e3e5c0d5852f030a03c40e886f524ba30146fa86f90e76486c20181a3206a06dc20941a38346110424d844d206d068e236819d888240da093c0d3206640e40238e8f1f6a065c7cb81ab003614bc0c280f103a21be439d844b024e40ec1ae8403093611cc6559040824f034c8199039008e3a3c7da81971f2e06ac00d852f030a03c40e886f524ba30140e240d3808e3a3c7da81971f2e06ac0c2801b0a5e40e407881d10dea1be492e873b01a6049c6fa84d3172e03647fa82792045049e81c80d3206a11bc7da801b0a5e0614078814f20760ff409340d381aa034c6bd8df481a7011c7478fb5032e3e5c0d5801b0a5e061481c80f103a21be439d86f524ba067406a8cf101a62e5c7fa828118c2036413c9071081e2b0206cc44b08b6036424d40d3871e011c7478197033a0fd457881a30429011e00d81850a5e026c023903301a637d47da903902d60fd40d284d30cea0e3c1ec8af082d7039c200816b0d6a40f437b823a834b15242a387d909a5034e7da90390036011c81980d3029e40ec0c2852f0a86044481a83fd08de049e0d281ad04da12ec12e86f0822310444bf4047808e034e0748fb4808f011c81d814f030a37d440b9038808f0a6c7a7804701a63e5c00d852f080e100435a86f701970e6c7da404785363d3c0c280cb206a0fe414e80470516034e0a08df481973ed404a829b1e9e041c0238185003614bc06a8cef19e2032c22580a10d821bdc0e881b1035e40f48188487189a04441758305024e) (ReplayFast.packedGroup 6 0x14ec7478093026e41040298df5007a0224204834f20661abc35c805b0e1e1cec81180d90172324c13c826120423fd4031c1dd04a1014e0848e8f008640ec81c903d000240dc0038ef700a640d40319033089a034c0374063a07e1074031406f889a21a2031c10900c5014e06a80930392042a023d03b07ea100c1fe903312fe40d2021d03d0086011c029810909a6018e3f88e8e80a7001c77b903d00c637d401e80ed00fa1abc1028a07000240dc021903508ea01b404881091d1e014c7a780fb035a04c423f806f038607247cb9031068e0de2029d03d00a60424747805b0126011c2b48043206a000481b84750712001c77b80631bea00f4076807d0d5e473c1ef864300da132404880d519de33c40e3806f035604140d78f972062043c626813705d641041ca857d006e076434980ff0202183c252406f8126000481b84750712473c1ef806d0122035423f80e309160622031c053008e035464840538a4640cc0009037008640d423a80071dee14bc81c80f1089a022424d8df50ee21dd491f86f705923a3c0528185029209b47a740478a46011c8198001206e14bc81c80891bea107c81f404380a6148a000c0071dee3ed400080eb1d1d00067da808b207a06c481c808b00de061405090391f6a022c81e853708e2000481a80f10896010c03186e1093610541278df481170004073903480df3ed4078903d011614dc0e840019f6a40e40038ef7016e3e5c04681ab030e032c000806f016a026406a80e3039240c4246902304de0eb412c4001800e3bdc7da80b71f2e061c0d5808d00de02d405090390002026406a8d5503420cb406580e3039240c48cf848c819711bc03680f10a721f9205bc0b5027a01be0509039000240cc1fb846f1f6a03c4225903d011606c429b81d1093606143b9824f243601bc6fa40b5814240e4000903307ee11bc7da80f10896001c77b8483207a022c0d8853703a2126c0c281870ede3e5c1e68c0b1e9d02862c88fb5207203c40038ef7207a06c429b84910117000481980430dea49746028df50116075481a408b800240cc37a925d180a37d490d903d00df017c2094063800240cc1fa83f70dc240d2000c0071dee018c747808b0001018e0218c15008f106481f4043823e3a3c021804f00c6011c819845b08223042023c12b00c6047c7478043009e011c81e806f1f2e40ec0038ef701aa02dc22d90392066100c29984b101421394328805302460c9a050c0071dee03f43c491a702461f8a031c11f1d1e010c0278047207a40ec0038ef701aa40d425b8063016e112c22d90392066104c3a6886880c7011c81e903b206a12dc02180071dee01bc7cb80fd030a032c819903900c602842b44047800e3bdc0378f9701fa047c747903b024a116c81c9033008e37d407781230da9011e092811f1d1e116c8199039089640ec0038ef7008e40d443487510ee60372023c125023e3a3c05a80b3000e3bdc81d845b206612c481c840300de3e5c02380071dee048e0c38fb4816b001c08f8e8f024a116c81980d51dee01bc7cb80fd089640e409180b5025706140958fb48247001c77b903b0962012c201804f00b237d47fa8c050d621c448d383b70ba6048a092c483023e3a3c06a8125026602e2092c483024a04ce0108442824b01bc08f8e8f01aa049405b412b800e3bdc81d806f1f2e03f40d582272071049600381ec80df026406a806f207a120c2cf40d38ea21dcc148406fa07240ec21580071dee14cc0378fb5036203c40e886f523f61d9447e8f4f037e018c069809901aa038a037c11f1d1e40e4021804f207614cc2388099000e3bdc06a818509e6112c22d9033009612c4201812509361dcc90d87510eca0fb41d883b709ca40d41c183e3090201bc0dd82f4824b40e40788fb4823f3ed4084c0071dee03ae0c8800081cf121c1cb842c81a714cc81b80071dee120481a84b7095e137a045c1911f69010e003815e800340fc000808b01aa2bb2000d02301ce37d40038ef7000203ec7a780fd1f2e022c04d879b07ea134c1c783ef226631343269317237a04d419981a6800340e4000903b01a6018c0218df50f36039e13082148087022c06a8d7b01a6022c1c88043089601541e480a1883a40fa021d039206a000481d80eb000e3bdc02180a10d8a1cec06ec2911f69018e1fe80632069034e000903b011640e407580071dee010c06a903708a2028435f86d70242034c6fa80dd07ea324206ec08b000e3bdc0219039207640dc22880d31bea03ac05086c50e7611b406a849b099620646bd903481a710241454001811640e407580071dee010c06e8df5000240dc2288c7b05161afc1fa84d324ba1b5c1c787d9207e01ec08f903d00a613741f784ef1fea16bc1038342800303746fa808b207203ac0038ef70086026c073903509a6000435786b1040a469c0908fb52072001c77b808b01a605ac81e852f07aa14041f28f9681bb022c81c80071dee015420d8fb502923d3c06e9037072204240d683a70305042604c903901d614bc29b903d09060f547cb8495000e3bdc02180d5014205bc179903081bb06b422885390305022e81c80071dee010c8198817110a37d435f86d70116100c81d80dd09660482045d0392066221435d874b0d7e1b5c40b8df508ae001c77b80430136041c81d81090956037408f808b206a)))) (q (q (ReplayFast.packedGroup 6 0x14ec2398297018e0ad457f813d1bb9002e0a183f50af60d3c11886af0d6249745038711001601340258595204a1154814404d88fa345c58f8f5680970d3c35887110d5e281c83e8f59086e055426786fc8017281c2bd83f50462019c0a184c9081e012c81390871eb20b5c0d6843702aa1564005873c8097473c2bd804a800315ec10c8ff71c0200fc076834f04621abc00091cf0b1e165483990670097016c2d1404989920864163863b060619547fb815f1c021f5c3ed82250232019c01f80ed069e1aa43a4827724ba0d8c43681af05da1cf43024047808616f41fa85b70af6086414f841d082e012418182c7008d01267fb906520d6419c02680db050e0e1474b875910ee2b82023c0430b7a107400c8219053e05340a380471e923b347ab84b10aad011e14f80430b7a105c0a6841d0b6e15ec00c8219008e05fc372876100923fec7ff82871ff901260bf86dd234e03ec00c80490095011e7828f071e121b1c14340438032001410c829f200641c418182c7008e010c0298f5f00ae05340278f0e80af086483880531ebe400c1008e0d01da0b1c10c900300ae01f43578a07086e016e267855680af102484a405385ba051c5e5404f840203ec0bf86dd234e012e257804a80870b1c8388219200613244ca89a50416010c706814d028e3c3c7af80fb02fe1b748d389e9099e012e0c9812080870b1c838807701da010c03d81571ebe1abc08c81ad140e10dc0988639055e2b52023c29f1f91010e16382dd05b240b46ef907a80330a7c00c907120da049c2de4019800a19643ed8749003208941b3829f06060b1c02185bd213205440a581531e1e3d7c706817f01da47ec37a874f032614e4136404387ea19643ed874906ce0f5c0d787d70d524b343e887190e9e17fc29c84730532011c607804300d621ac540882e808703c4021404781e221444298043808e485a00cc219053e0bbc0939000800b0a7c10c803505de0d4400d8011053e3fdc18182c707ea15ec00c8a09133228a442d885705a61c243a187bb048a090c1b383630bfe18140768295035e179439e808b24c6001200cc29f1fee0c0c16383f50af600644e58a7d051e010c38487bb232a091430286af01de30145418d94803314bc1fa8019107626a441f828f0aea1d0c3dd836706c618142f385e5035e03c45d380478fca1cec288849a803313a4800852f058e0fd42bd80190a1e13943c7919b152a010e14783770e121aac12140198a5e1e2c14783770e1209140478067051e15d41bb87090e861eec149824506ce0d8c30280ef035e11cc3f24011977a14045f2400f836a29ea004c1d71a01000e0498097197e000c42e400785420c62000cfb502123a3c021800100ce0f3a000c009207214dc0788001206e11dc0d88091000e3bdc00781930fc9003e02390330086012c7a78053001e0c04820804f2045003e81c90350022134c1fe800e8023000481b838924ba486c81c80f1000e3bdc00c8011150637d2029c009207214dc07881b1000e3bdc37a80a103a1012e00490390a6e03c40d880d52046013c820804b23f61bd4217404b800e3bdc07d80472066010c0258008809f042474780472066016c06a8cef19e20a6414990312042324c137845f06ae0a8a025c24d060240d2023c04302123a3c00490390a6e000481b8089079d010e00490390a6e03c4000903708ee001c77b83f5008640d4023903300960e1c2268089093637d43b984150ea220b481d40478086053c81a404387ea04247478009207214dc07881b1000240dc06a8389008e40cc021903b096e00643ae921b0dee1dcc03788e8808f000481b8389001240e429b80f108ee1134044849b1bea1dcc008921b0031010e1fa81091d1e002481c853701e206c406a841b0832043437a877300de0742008c05f0011003e0a4903a8013000481b800908da40e2004c043207a011c008904100a640c40d78043207640f400090370122001c77b80d5001237d401e80ed069e022c35a848d0dee003c02b853b20710026008904100a640c4021903d000e0354027800901321234055800e8013010c81d903d000240dc0038ef700d200240368f4f206a40e408890330962113405240ab838e056204cd03d0022410424580532062010c81d80071dee03540848e8f012602640c3859f1f2d02660d78001206e024423f86f111d240e2045c0670115004600881091d1d0046021903d0022011e02390388023014c8188299035e000481b8091000e3bdc0088df500ce00f4076808ba3c20d3a008c0112066014c8188299008640ec81e8111206a01b481c81af000240dc04880d501e214ec5d387e50e7601be0c280d917d500460299031053206bc021903b000240dc04880071dee12c40378df5002201a40048f4f01323a3c04580a5089a40e2052c001206e0e1c0038ef700960ec43a986d9024202860c2818718163e5a04cc45309c1004600090370122010c81d8053206206bc14c806f1bea001c77b801101163a3c074845318364b82045c3f50fe10046021903b00a640c4008804f81e240e2008c001206e02440d7829900de37d41c380071dee12c4025922325c21b5c3a892330762112c2298e8f009e13cc570818504c21f8c811801119260944810406f80ce101c07691e10155014e021903b207a000481b80071dee035481c810901e2) (q (ReplayFast.packedGroup 6 0x1ef43a282bf0c12195494b800f1bae2c0a007c7d7259a0afc30492970a5e033c422821b06c60d9c2ff8627048a0a5c1a28473001d017e19883150342192c02e40578e4a4acc60b82be801f0234185400d811a1f92004c08d056d000e2d885210aa618c43268d5101b2019402f85a90012031c28b8585042215cc1dd867d084e000c0bd81bb03ae045c3da80571b1e3c5c05e8335011e2b1c08e40098aa616c403285a9001a42c4004800f08450196161800981b216c4326853f00ca16c485c83e70aa61694290844100da1034208800880db16c485985210aa62c442b890a9084e19d4226865b05ca2e72004c5530b6216946a886310dd210a41e18447001205ec089815a801f16c40068e1f0ade42e400790b3090a08e2007c0ef08de16c403683f50af62d4c3ae921b225e036c15981e903e20b8c04a905f2146003c7d140db8b6235442a986310c9a13441b482c701f2044c08b8f690dfe3e8a06cc0d90baa375206cc553016a16c429083f50aba193486185a50a7e00341f483e71c3e42e42398075217a103458890a9084e110c020865b0ed242ca06ac363075d034e2ec8a508197173c0258430818f0b9433a8b0a818b2eac287897c81832f8c5e889ee80a301444c140bf84d627c2028c50f1761013666a82631a0d005e00b80f720e1005e3f88ead010e324402890a91e2e005c86080bf2162013435f86f5018a42f40a486a71fa203040748859039e4c3483840c5870a12c41fc822d1fa102fe00b90c1010e014478b8c912152008400f87f11d5a030489986e1017e42cc85c82551f45005e3f8808700a2005c0608f16802f021c01080c5002e44cc85840c5890e42c400bc0172171013690d91fb07da42f40a480c51ed1005e0468c9121520e14036808700a23c5c19f900b00721fc47568457110a0fdc35f804d020e1d4485e83b302923da40fd80fb002d02fe23590a91d5a120424484872166430c86090b909e20e1c44286bb0e9610e432d825f06361a0485140b58a8a08a204ec68f16ee17a4115409181662b5a005c1190015023e1708a89125e2a94535809d1411023605a808d0caa18d405a408d811e1f443c9808d012223d427e88ea811f024404785c90bb21e0a05ac08b11ee022c05a40b78cd618b41908ca5022e129a05ac50111b902ae2ae8651000102960b99177010d028e8b1838081430c4c051409983ca1bba04bc5630bfd022e54e801a80eb132400d80750116025c3aa82290d2a2bfc21f80b301320d2c2678baa81330efc1a68483224a0e7c58740978116375c281850100ea006c3288bbb09822e945c6863901c20b344f082e10caa28e40678b4a811701d400d8651011613041708db9012e14042818a39171a1744059843f15fd025e5e484cf175d022e530808b150a2f442bc408b80ea0dd40458a310c6a1682045c6390caa1f3c883808b1b7215ac546408b8ad628ca03ac0750bae0fea03ac075010714ac276407580ea133c26a80830a22141405f81e1171214840e68bac8107259c28180bf03c2256c29081cd12d901d603a84cf00f72ebc282896e80eb25dc2828bc880df3344170406b8692125a034c35b0b09019e035847a80bf156c11b405b8c62155202bc67d0849014e0a68ccc809f13ac1b2404d80362a744e98dd713a1012e336808280930d7c00d40478692058a021c1ff0bda326201ec2b3047d006651f833d05a100564fd899b131608344d94013839214b2005c3330166059c03a4005867a176431f8cf680030a7c10c8015003200140008db91fee0c0c16382ef07ea400c1a8854b001615947fd8c850a5219a43d3840f083a18e4239870d1ffa37bc4cf83e101de090c3af8761052e466c35c8114801736e4005854f2226158431c87a70e1a1c7c4cf824303be0992005cff706060b1c80180130c0e18e42b087a70f421c343dd85ff0c0a002c01e40139fee0c0c16390030caa0bb431387d70026002c966803d848a267a00cc0050002005439880190432001400a829f13fe40042678a008033005400080050432132439f8607190a0a7c39889ff09663fdc0a88eee802b00140008dd706e1004e32a87d10f423fdc801856522260c0c2a782c7001637bc0a98417028e40047fe84bb1e91002e2bd847301de2c7c6028ffd0d5e16548ca83091fe5000610c829f00023eb40028019000208941b387430e8a4acc32a86090c72002c2578556801745741608a9a8003010c2de83f50b6e15ec00c800504320a7c023804900020c0c0058def007a0d3c35786b1239e465438880131e920b740a182d91fe63bbc7fc8295046a00542a08ffb081e3ffc3ca8ffc80270fd41a786b10e221abc50381551a2e10dc0098ffd099e103c1da8ffa807b010401e8ffb1dde103c0a18fff1ffa03947a4400b801608044ca820b1349002e1fa80010af61324005815705ba0b6402580ed069e08c435c873b20520fd4026404b87ea37cc70181db052a08d4383873b00963824026c53b018e2bfc1148513089636ac24d404b81e23822005c00b01e203b4704400b87ea00040a1857b0016012c0268dcf1c1e381c2c78d17097637cc37186e503b6466c3b08777046901362bd834f04621abc503804d0b1e423468b8f60809b3d3468b9026809715ec2c685951c1e08c4817400b87ea00040a1857b0016373c0d687031c0e16541f48e091be6) (ReplayFast.packedGroup 6 0x2cc0b481290ec2315c35c8a82807315ec00e8041007234ac2378b1e80730fd431887810af600742c68d4108e601f4357919500ce1aac0d482c7027e31e40d68cb8805f0074318802f0432079c9728261164201846998bfd1866349c22b8405116900be017801d19aa002467581db17fa00fc5248d330c5e013402a857b0c6216f401c83f504c2167411880c30d5e1ac48e791950df608bc688820f184a0604154858d13c634ac47082870f2a191c24e838d184d013600e8bfd19aa0904675403980aa15ec318862f0b7a0fd4004801d17fa33546758a490462167401a863b0d5e0bb48ca8d1080130074318862f001216dc69e40098af6007433d86791a7a34cc5fe85950b1e03bc6958d4107fe00e40268c3300c60a145598d1f00e20b746918c79053206e4004814500da349a031c01d0af62ff469e85951a56163c6a08d33009a30cc01c8cd5178618c431780350452112c03b8aa71a4e30346978169084e1d64683923300c501de00e8bfd007e34cc69583ff007a03bc2bd80770832349c1c282870eb21d8438886b90766080c03f4077803a34cc5fe8d2b07fe00f42bd8421181a34bc0b483890eb211146eb8438809b007469e8d33007233541ff86310cf619cc317867901360a3400080350452112c45a804d01462aca01cc01d0c6218bc03b8d1d01320864693803918660984050407780c23472036cc0d1a5d01a62de8d3c80bb17645e04055803a34f4318862f0b6d00be00e8d3c805b347c00ec05d0c6218bc2de805d005e00b42668055003900b602a805d0c2a1844034802d18023064010911c80d300bc02a805d0c6218bc64585b9003b360460c87f10dbe0072017c05500ba00f4318862f005e16e460c80f7192a021c6b8802107de36041fc8d9d02a6353a017c02d00aa017430a86110b4a346460c80f7010e0084017405580ba01a4370867900da01541ec406d805a017403486e100ee00f4318862f078e13ec277852f1b1a365c0448d7080d30174318862f00d216f46c0406980ba00f4318862f07fe16f46cb405597ea1182016c05d1851007601e86310cf2365c60c83f71ae20f1c00e802d00aa14d2032c5490035017e2ec8b3280bb0fc400d405b88960b2202bc01b014e1a2a01ec08b007a375c5bd850116d9010e025868f072609cc13c80ca807b2dbc2808b7c806f32042a680cc805300a401e8b4d0092010c5a48057006e2d1a02bca71007a164c5a6404980ae01245a38a1d0052270414f820304320bfc7fb405780922d1c50e8b4d1b7229c2024c043169200a40248003169901260148043169216bc14f82ff20e1010e2ef80291baa01245a6403d809200a655f8b410c8e00a43df87eb0d0614745a140298bb22d2a007d15d127a15441fd8a7f07b5000e114864d001e010c130803d0006173433586310aa60acc31680290aee0aec1e2805705661ccc3ed8749190e129c08b913903320cb419b80d480af003c02182610c9a07cc12c4029801e010c1308028808700dc11485510c9a003c33586310aa60acc316832d03e6443c02e805a807b0bec65840378c9a154c00786310656173c03a866b0e661f6c3a4822901c2006c2568043006e0c94195866b056618b405b8d030b3200f408b92e502e2119a021c0e1056619ac318862d0e661f6c3a4805b022e345401bc337010623c4885851d0032143c1b1894c803317645d7400f80ea00642d385530e661f448ae82290b9a003c94b81f70aee006c021803703fe015c16589c280af1f6c3a485010816270201bc7330fa2169c00c8229001e17342a9915d252e07dc2bb801b008603843ed8749006e14042058a1c806f1ccc3e885a7003208a400785cd0aa6457494b81f70aee006c01b8043a2ba4ab408c92c1066212b456b845b031a0b9a01bc2290e66003c00c80e10fb61d242058a20801f08a400c80e1087a003c2d381ff0b01003e2d3801904520384399800f006e2852007c7330fa245741628119003603842e68631001e0cc402f84ad05f6336201bc01b08961f5c96689b7019e091457e80bb09fd006611480030b4e1ccc3ed87490ca2015c01b8353059e07fc515804b147e00641b140378b4e1ccc3e88057000617342a981f70aee010c8ae83c500ca0aec01b404b8096312a01bc5cd0aa607dc2bb83a5078a18c439987db0e92006c2cd8037122207fc48d804b19ba102c4a440378a0a193439987d1258245749568193031e0c345ff8337048e07d401b86350d4204ec95a8b4280cb07dc318809301a2224c414880b010e4ab40ff8195109a006c2278cdd0b15010e287850100ca01a42d382ab008601b404140438176012c2a88043122501b600d85a70556000c625855112b22d8c48940698e661f6c3a4840b01bd01962e6855300ae07dc2bb83a30a1e24fc24e83731bae123a02bc5a70e661f448ae92971279000e03280570aa602d400185210b4e01a4014c66b056600a426840698e661f448ae81f705f64a5c57e850d15f5019603285a680af169c02b8065803613a432685cf00d2098439987d122ba154c05a81f7058a046415f82a7252e16c41fa807500ca024c1928ba10d0901962d8864d0b9e01a40c584d10aa614840f7811703da03ca02bc07506c216c414f801b09d24262007c01b252e0b1408c850d095e06140078c311bae2c4a007d297001e0e2c4de400f80ae))) (q (ReplayFast.packedGroup 6 0x1160008a94808700045e04041800228ea01fc001145100ee0008a1a8073000458e4037800226fa019c00113ad00be0008a40804b00044cc40198002272a006c00113c5002e000817715b60042001c0d30003006c001868f0002003400c8033001e1ccc3e791070fa24574282800b22f234c2000c00d000219ac19484ad05ed0066000803f000700040068025000600642878dd70c9e262200cc5091ba9003611487330fa24574000803308960384007800d1bae0b846e28a7f0a02033c5758b1b0e0a0122006c00101c2003c6eb85011471002e49082e114fe2512000c0011bae00644c380190a1e2eea000c0330002002c00d87330fa2457400b8705006e375c00c82e114fe2932005c001001a0b3400d40018ca200042d380390e661f44960915d001600dc01d802f02f209ea01dcc31007100be2e8811901620b140fb802f04ae160a01cc0190b8500de00c8dd7165d00ce00785010b8900c6280800e803308a401b87330fa245743d0803100320e8c2af860d05820464618803a803300c401c8033006e1cc40fb801900820ba4007850100f5010601885d104de11a200cc5d1003600640174039807200ce39980330fa100e601b87310e661f445e892c122ba00c42f0800b007100ee39987d10062174401d81390bc100ee5e880368073081c4de40378e661f4417080338062174409c40318156021439987cf220e1f443d782c706c200c4019854d0c6a17645078233183a234c0de81e30d3613dc00740338156021417d83710aba02ac04282190062194480585b70c9a32c44cb82e117da2862018cdd50e661f4414781ca805b0ea401e40278036005e02782cd006200b400b822900e5005e01882cd005a0f1c347804f0a5e0984198818506c216f47ec8d73004e005c379923f00662b5c75880e9013e011401d900f00a638b2019c27d210500c6166803d0b9e312c0708019013a010c05687f1006200cc1e480c9095100c617d80a4805f0cac96d400ba52e4ab40fb800a8013002418a4019801208f200bc00919b90056004867e801b009404282830032169c0068015055218ec04286570fa245740cd8a4d193227da00ac51312f6006a006c0850926006411485a70ca200f42de801707e6021439987d10e3218d410c8185005e220c508801515ba26cc6b182ed1be23ecc26d80790526179416a8507001900be00480850e661f3c8a491070c6a0cc440082770aae046408d84db034e02a400d831508be001c22e836512f604b4259814b0a260f4c86a8e2d21b23dc47ec84a10d0e130c0d6829918e5006600d8019045200b6004868f065e174401c809118ba02cc13d80b10c96087457240198b4e0064282800e8033021449b898705521ccc3e887cf220e08a496086350d1e00e44a1800f0ffe11e41a48bb90b7e13e200bc7f1004a005c0a3814d02a601d41b08ec51f0a3ce47f6819101d206b40e786f3045248fc02d400f81160064007802f009a006401680190c6a010439987d70d521f443d78031008e00dc543404780820b82018c0190c6a010401787330fa21ebc3d0800f00620b82020c0190182375c00c402f8082006439987d122ba012c94b8dd7003200bc01287330fb61d243e88719001e2d545228b2906c6099419682b31881010602580191bae146c522402f803200bc0208047132236e44d04047803200bc007805113dd010600c802f0c6a003c023803d008201441708207196e321408c83ab18622e52028c3750451011e00c802f008e010639987d10f42157418b8cd1008201ba023c0470096006401787330fa21e846038bed1651011e00c802f010a003c61b8ca304ae05e40578228805f00bc02380190e661f448ae80511bae27bc5228a7f05c1011e0178019001e006c02385cd0451014600c800f009b0384114404b8b4e0062023c009062a375c61c402f803200b66eb8be28033290c004800f00322f9407085cd005a19ac011831516ae2fa42ec8a47089617fc552810313e100b65238be9165600b45524019801e00bc6aa80191656291c55282ab0f722fa2017c3a300322cac05f8aa48033003c00c80b302ed006600c867511be2fa200fc1f902c10066004800f025e2b6c5f2400f8032128c00d835f09ce015c00740198032375c4c040198a1e375c5d7400f875e006c00c800f07f6007c2a883db06aa24f200cc047001e1a3c00f8019005e128c39987cf220e1f443d7866b05660ca461b81eb0796091c1198c8d17c1011e01782290945003e007843b1301003e00480470b9a08f400f802f09461ccc00787d0808f0fec00f802f094601065228db917c500e600482de803f006400f82fb05b5007e00f8038807f012c1144039818a002400d802f09461ccc3e882290ba204e466e82e113022ca43fa8253125900be00d835f003100b61aa89f08033022c0288019005a007e00d804b003d0066004802d0c6a006c2a883fb09ce007c15485cd111a08f43f4893d008e01ac00c850f130100b61f180c4803f17bc5c4851112cd00761ba817680130024264867300c900260168009003a054c69b400980120074318862f00aa15ec017801f17fa341c6758a491b824654357808107ea01a200fc02f0cf2007433d86310012013410c82fd003e0a242fb878100aa15ec3178d3317fa341c6758a491a7a16f41fa80391a4e1f346068cfb1a5e) (q (ReplayFast.packedGroup 4 0x66021835500a9003e00c816d0049002e000804d008e002c01d8053089617fc0818036801703840088001008e00e4005800f0f76014c2ff400f8f4245741e8400b81c20044000800f008d00060058000802b00342868032801f081c01b4001801e1404000400b8cea00540054009801e005428080408003003c00a8041001a19ac00d80090052140c0228103000217fa00bc023002b003c281850100860054008801d0095004e009800e802b003c07080138a0614040254007800e022c02740078d1e151c08c8ad7000e1a3c07a802b01ae004a003c119066206841b28ad700ae2a74274801706621a3c3f8805b0012001c1b685bb17ee005422e8590802b005c02c87f1199204dc021805d002a173405c8caf00420324802803500a200b401e84b4802b16f400a405d801e1404000405ba526171c0ba86130d9617040214059843201642e680b880af005c347833105420df201ed0db007a434a01ac045008207fc0064015806a407a003c381002a03d413e8006807b0ffc01e4049809e010c02b8011008a14341ba804880af015c024850d0089015e070804e80ab00c40224043801e1404021400180020172008c0010021014e000805e806b000401a40518002085a027c001094501360008b04809700045c7404980022a22023c00114d5) (ReplayFast.packedGroup 2 0x458055009e00040138004800300140018017000200240218007002a07fc2ec80968007002c021800d001e000c00c8052801b00c4006400f801e0d540188040801f00ec0ff809680170014003801a800b013c009800b0086001402480e10556004434881f7003d0016021800b001e006401f8005005d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38060 : (runProg 6 (evenMask 217) (s38060,get4 s38060 0) p38060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h76 h80 h84 h87 h90 h104 h106 h107 h109 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38060 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4064,(R Z7518 u24 24),(R u1 Z4 1)⟩,⟨Z876,(R (R Z5199 u90 90) u107 107),Z876,Z876⟩,⟨Z1827,(R Z5990 u28 28),Z1827,Z1827⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R Z6829 u24 24) u28 28),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z166 u12 12),Z4342,(R Z7708 u24 24),(R Z166 u12 12)⟩,⟨Z1121,(R (R Z5359 u90 90) u117 117),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z6204,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z3231 63),(R (R Z6935 u24 24) u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z396 1),Z4674,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u76 Z1439 76),Z5514,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6440,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3501,(R Z7113 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5032 u109 109) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1658 u80 80),(R Z5694 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2634 u52 52),(R Z6646 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,(R Z7284 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4136 u84 84),(R Z7568 u28 28),(R u65 Z23 65)⟩,⟨Z917,(R Z5239 u109 109),Z917,Z917⟩,⟨(R Z1866 u104 104),Z6032,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2958 121),Z6849,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z269,(R Z4405 u117 117),(R Z7738 u28 28),Z269⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5390 u90 90) u109 109),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2095 57),Z6264,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,(R Z6988 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R Z462 u12 12),(R Z4933 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1496,(R Z5552 u107 107),Z1496,Z1496⟩,⟨Z2423,(R (R Z6496 u24 24) u28 28),Z2423,Z2423⟩,⟨Z3563,Z7151,Z3563,Z3563⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R Z5080 u84 84) u90 90) u109 109),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1706,(R (R Z5754 u106 106) u107 107),Z1706,Z1706⟩,⟨Z2659,Z6700,Z2659,Z2659⟩,⟨Z3776,(R (R Z7357 u28 28) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4192 u90 90),(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨Z973,(R Z5283 u107 107),Z973,Z973⟩,⟨(R Z1919 u109 109),Z6080,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6879 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4490,(R (R Z7766 u28 28) u52 52),(R u7 Z305 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5435 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2209,(R Z6322 u80 80),Z2209,Z2209⟩,⟨Z3376,(R (R Z7029 u52 52) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),(R Z4971 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1560 63),(R (R Z5608 u106 106) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6530 u24 24),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3614,(R (R Z7191 u24 24) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5117 u84 84) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R (R Z5784 u106 106) u117 117),Z1751,Z1751⟩,⟨Z2735,Z6740,Z2735,Z2735⟩,⟨Z3830,(R (R Z7436 u24 24) u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4260 u90 90),(R Z7668 u104 104),(R u65 Z71 65)⟩,⟨Z1076,(R Z5325 u90 90),Z1076,Z1076⟩,⟨(R (R Z1971 u104 104) u110 110),Z6142,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3117,Z6898,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z331 71),(R Z4594 u107 107),(R Z7821 u52 52),(R u71 Z331 71)⟩,⟨Z1377,(R Z5471 u106 106),Z1377,Z1377⟩,⟨(R Z2266 u12 12),Z6380,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3427,(R Z7066 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z599,Z5007,Z599,Z599⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6592,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R Z7247 u24 24),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1790,(R Z5823 u109 109),Z1790,Z1790⟩,⟨(R u56 Z2831 56),Z6773,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3875,(R (R Z7472 u52 52) u80 80),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4082 u106 106),(R (R Z7526 u28 28) u104 104),(R u1 Z9 1)⟩,⟨Z880,(R Z5206 u90 90),Z880,Z880⟩,⟨Z1836,Z6000,Z1836,Z1836⟩,⟨(R u57 Z2941 57),(R (R Z6834 u24 24) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z194,(R Z4353 u117 117),(R Z7714 u24 24),Z194⟩,⟨Z1126,(R Z5371 u90 90),Z1126,Z1126⟩,⟨(R u71 Z2022 71),(R Z6216 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6941 u80 80) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4904 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z5523 u107 107),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6452 u24 24),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3509,(R (R Z7123 u24 24) u104 104),Z3509,Z3509⟩⟩,⟨⟨Z654,(R Z5047 u117 117),Z654,Z654⟩,⟨(R u1 Z1672 1),(R (R Z5709 u106 106) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z6660,Z2643,Z2643⟩,⟨Z3726,(R Z7290 u52 52),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4152 u84 84) u106 106),(R (R Z7583 u24 24) u104 104),(R u65 Z27 65)⟩,⟨Z926,Z5245,Z926,Z926⟩,⟨(R Z1870 u104 104),(R Z6042 u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2962 121),Z6857,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z288,Z4422,(R (R Z7746 u28 28) u52 52),Z288⟩,⟨(R u57 Z1239 57),(R (R Z5399 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2141 46),(R Z6276 u104 104),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3335,(R (R Z6996 u28 28) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4944 u90 90) u109 109),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R Z5562 u109 109) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6504 u24 24),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3570,Z7155,Z3570,Z3570⟩⟩,⟨⟨Z705,(R (R Z5086 u84 84) u90 90),Z705,Z705⟩,⟨Z1723,(R (R Z5761 u106 106) u109 109),Z1723,Z1723⟩,⟨Z2663,Z6713,Z2663,Z2663⟩,⟨Z3784,(R Z7381 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4206,Z7614,(R u1 Z43 1)⟩,⟨Z1027,Z5292,Z1027,Z1027⟩,⟨(R (R Z1923 u109 109) u117 117),Z6100,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3046 121),(R Z6886 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4524 u109 109),(R Z7780 u52 52),(R u7 Z314 7)⟩,⟨Z1355,(R Z5446 u109 109),Z1355,Z1355⟩,⟨Z2242,(R (R Z6332 u80 80) u104 104),Z2242,Z2242⟩,⟨Z3384,Z7037,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z581 76),(R Z4981 u106 106),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 Z1566 63),(R Z5612 u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z6548 u28 28),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3619,(R Z7204 u24 24),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5123 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1760 u106 106),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6745,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3837,(R (R (R Z7442 u24 24) u52 52) u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4286 u90 90),(R (R Z7691 u24 24) u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5336 u90 90) u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6162 u52 52),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3121,(R Z6902 u80 80),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z336 7),(R Z4603 u107 107),(R Z7828 u52 52),(R u7 Z336 7)⟩,⟨Z1384,(R Z5479 u107 107),Z1384,Z1384⟩,⟨(R u76 Z2286 76),Z6404,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3443,(R Z7076 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z612,(R Z5014 u106 106),Z612,Z612⟩,⟨Z1633,(R Z5665 u106 106),Z1633,Z1633⟩,⟨Z2596,Z6604,Z2596,Z2596⟩,⟨Z3665,(R (R Z7255 u28 28) u52 52),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5159 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R (R Z5833 u109 109) u117 117),Z1797,Z1797⟩,⟨(R u63 Z2836 63),(R Z6786 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3883,(R (R (R Z7481 u52 52) u80 80) u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4094,(R Z7547 u104 104),(R u1 Z15 1)⟩,⟨Z887,Z5216,Z887,Z887⟩,⟨Z1848,(R Z6012 u104 104),Z1848,Z1848⟩,⟨(R u121 Z2949 121),(R Z6839 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4380,(R Z7719 u24 24),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5376 u90 90) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2036 56),(R Z6234 u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6966 u104 104),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4911 u84 84) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5537,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6468,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3519,(R Z7127 u24 24),Z3519,Z3519⟩⟩,⟨⟨Z663,(R (R Z5065 u84 84) u109 109),Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R Z5717 u107 107) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z6672,Z2647,Z2647⟩,⟨Z3732,(R (R Z7297 u28 28) u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4166 u84 84),(R Z7588 u28 28),(R u65 Z31 65)⟩,⟨Z941,(R (R Z5268 u106 106) u107 107),Z941,Z941⟩,⟨Z1879,Z6056,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6864 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z292,Z4450,(R (R Z7752 u28 28) u52 52),Z292⟩,⟨(R u57 Z1248 57),Z5419,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z6292,Z2151,Z2151⟩,⟨Z3352,(R Z7014 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R Z514 u12 12),Z4955,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1542 126),(R Z5577 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u46 Z2455 46),(R Z6512 u24 24),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3591,(R Z7163 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5094 u84 84) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,(R (R Z5766 u106 106) u109 109),Z1734,Z1734⟩,⟨Z2695,(R Z6726 u104 104),Z2695,Z2695⟩,⟨Z3805,(R (R Z7406 u80 80) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4229,(R (R Z7625 u52 52) u104 104),(R u65 Z63 65)⟩,⟨Z1046,(R Z5308 u117 117),Z1046,Z1046⟩,⟨Z1928,Z6116,Z1928,Z1928⟩,⟨Z3071,(R Z6890 u24 24),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R Z4562 u106 106),(R Z7801 u52 52),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),Z5459,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2247,Z6352,Z2247,Z2247⟩,⟨Z3390,(R Z7048 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z588 76),Z4986,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1580,(R Z5619 u107 107),Z1580,Z1580⟩,⟨(R u57 Z2518 57),(R (R Z6564 u28 28) u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z7227 u24 24),Z3635,Z3635⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5134 u84 84) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1764 u106 106),(R Z5800 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2818 126),(R Z6754 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4306 u90 90),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R (R Z5342 u90 90) u106 106),Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R Z6176 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3199 126),(R Z6912 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4624 u109 109),(R (R Z7835 u52 52) u104 104),(R u7 Z343 7)⟩,⟨Z1389,(R (R Z5484 u109 109) u117 117),Z1389,Z1389⟩,⟨(R u46 Z2297 46),(R Z6412 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3469,Z7088,Z3469,Z3469⟩⟩,⟨⟨Z621,(R Z5019 u106 106),Z621,Z621⟩,⟨Z1641,(R (R Z5672 u107 107) u109 109),Z1641,Z1641⟩,⟨Z2607,(R Z6622 u52 52),Z2607,Z2607⟩,⟨Z3690,(R Z7270 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5170 u84 84) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),Z5964,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2842 63),(R Z6804 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3915,(R (R Z7486 u52 52) u80 80),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R Z7557 u104 104),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5231 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1858,(R Z6022 u52 52),Z1858,Z1858⟩,⟨(R u121 Z2953 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4393,(R (R Z7728 u24 24) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2049 56),Z6248,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3320,(R Z6983 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z440,(R Z4921 u90 90),Z440,Z440⟩,⟨Z1485,(R Z5544 u106 106),Z1485,Z1485⟩,⟨Z2406,Z6484,Z2406,Z2406⟩,⟨Z3528,Z7138,Z3528,Z3528⟩⟩,⟨⟨Z684,(R Z5071 u84 84),Z684,Z684⟩,⟨(R u65 Z1700 65),(R Z5739 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,(R Z6688 u104 104),Z2652,Z2652⟩,⟨Z3757,(R (R Z7343 u24 24) u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4176 u84 84) u117 117),(R (R Z7592 u28 28) u104 104),Z35⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5273 u106 106) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1894,Z6068,Z1894,Z1894⟩,⟨(R u57 Z3021 57),(R Z6874 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R Z4474 u106 106),(R (R (R Z7761 u28 28) u52 52) u104 104),Z296⟩,⟨(R u121 Z1279 121),(R Z5427 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R (R Z6306 u24 24) u80 80),Z2196,Z2196⟩,⟨Z3359,(R Z7020 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z519,(R Z4962 u117 117),Z519,Z519⟩,⟨Z1554,(R Z5589 u107 107),Z1554,Z1554⟩,⟨(R u46 Z2469 46),(R Z6520 u24 24),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3609,(R Z7168 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5106 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,(R Z5772 u106 106),Z1739,Z1739⟩,⟨(R Z2716 u84 84),Z6735,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3826,(R (R Z7418 u80 80) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4246,(R Z7636 u24 24),(R u65 Z67 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5319 u90 90) u109 109),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u46 Z1939 46),(R Z6128 u24 24),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6894,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4571 u106 106),(R (R Z7810 u52 52) u104 104),(R u71 Z324 71)⟩,⟨Z1373,(R (R Z5465 u106 106) u109 109),Z1373,Z1373⟩,⟨Z2254,(R Z6364 u28 28),Z2254,Z2254⟩,⟨Z3417,(R Z7058 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4994 u109 109),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5632,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u121 Z2547 121),Z6576,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7241 u24 24),Z3644,Z3644⟩⟩,⟨⟨Z811,(R (R (R Z5148 u84 84) u106 106) u107 107),Z811,Z811⟩,⟨Z1770,(R Z5817 u109 109),Z1770,Z1770⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6760,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3863,(R (R Z7466 u52 52) u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z160,(R Z4330 u106 106),(R Z7701 u24 24),Z160⟩,⟨Z1114,(R Z5347 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z6190 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),(R Z6922 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z387,Z4650,(R Z7845 u104 104),Z387⟩,⟨Z1393,(R Z5504 u117 117),Z1393,Z1393⟩,⟨Z2308,Z6424,Z2308,Z2308⟩,⟨Z3475,Z7100,Z3475,Z3475⟩⟩,⟨⟨Z631,(R Z5027 u107 107),Z631,Z631⟩,⟨Z1654,(R Z5678 u107 107),Z1654,Z1654⟩,⟨Z2612,(R Z6634 u104 104),Z2612,Z2612⟩,⟨Z3707,Z7277,Z3707,Z3707⟩⟩,⟨⟨Z866,(R Z5181 u84 84),Z866,Z866⟩,⟨Z1820,Z5980,Z1820,Z1820⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6816 u52 52),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3967,(R Z7513 u24 24),Z3967,Z3967⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4068,(R (R Z7520 u24 24) u52 52),(R u1 Z5 1)⟩,⟨Z877,(R (R Z5200 u90 90) u109 109),Z877,Z877⟩,⟨Z1829,(R Z5992 u28 28),Z1829,Z1829⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z6830 u24 24),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),Z4345,(R (R Z7710 u24 24) u52 52),(R u76 Z182 76)⟩,⟨Z1123,(R Z5361 u90 90),Z1123,Z1123⟩,⟨(R u71 Z2018 71),Z6206,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6937 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5517 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6444 u52 52),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3503,(R Z7119 u24 24),Z3503,Z3503⟩⟩,⟨⟨(R Z651 u109 109),(R Z5034 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R Z6648 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3718,(R (R Z7285 u52 52) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4142 u84 84),(R (R Z7578 u24 24) u28 28),(R u65 Z24 65)⟩,⟨Z919,Z5240,Z919,Z919⟩,⟨(R Z1867 u104 104),Z6036,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2959 121),Z6853,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z270,(R Z4407 u117 117),(R (R Z7739 u28 28) u52 52),Z270⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u57 Z2097 57),Z6266,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3326,(R (R Z6990 u24 24) u52 52),Z3326,Z3326⟩⟩,⟨⟨(R Z464 u12 12),Z4935,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1497,(R (R Z5555 u107 107) u117 117),Z1497,Z1497⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6498 u24 24),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3564,Z7152,Z3564,Z3564⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5081 u84 84) u90 90),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1712,(R (R Z5755 u106 106) u107 107),Z1712,Z1712⟩,⟨Z2660,(R Z6704 u52 52),Z2660,Z2660⟩,⟨Z3778,(R (R Z7360 u28 28) u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,Z7602,(R u1 Z40 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5285 u109 109),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R Z1920 u117 117),(R Z6084 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3032 57),(R Z6881 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4494,(R (R Z7768 u28 28) u52 52),(R u7 Z306 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5436,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2210,(R Z6324 u80 80),Z2210,Z2210⟩,⟨Z3378,(R Z7030 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z575 76),Z4973,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 Z1562 63),(R (R Z5609 u106 106) u109 109),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6532 u24 24),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3615,(R Z7195 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5119 u84 84) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R (R Z5789 u107 107) u109 109),Z1754,Z1754⟩,⟨Z2738,Z6741,Z2738,Z2738⟩,⟨Z3832,(R (R Z7437 u24 24) u80 80),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z87,(R Z4266 u90 90),(R Z7671 u52 52),Z87⟩,⟨Z1082,(R Z5327 u90 90),Z1082,Z1082⟩,⟨(R (R Z1972 u104 104) u110 110),Z6144,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3118,(R Z6899 u52 52),Z3118,Z3118⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4595 u107 107),(R Z7823 u104 104),(R (R u71 Z333 71) u87 87)⟩,⟨Z1378,(R (R Z5473 u107 107) u109 109),Z1378,Z1378⟩,⟨(R Z2267 u12 12),Z6392,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3428,(R Z7070 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z605,(R Z5008 u117 117),Z605,Z605⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5661,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6596 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3656,(R Z7250 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5155 u84 84) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,(R (R Z5824 u109 109) u117 117),Z1791,Z1791⟩,⟨(R u56 Z2832 56),(R (R Z6782 u24 24) u80 80),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3880,(R Z7473 u80 80),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4084 u106 106),(R (R Z7529 u28 28) u52 52),(R u1 Z12 1)⟩,⟨Z881,(R Z5212 u106 106),Z881,Z881⟩,⟨(R Z1839 u52 52),Z6002,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2945 57),(R Z6835 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4355 u117 117),(R (R Z7716 u24 24) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1127,Z1127⟩,⟨(R u71 Z2023 71),Z6220,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3302 126),(R Z6954 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4905 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5524 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6456 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3512,(R Z7124 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R u46 Z656 46),(R Z5058 u84 84),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u1 Z1674 1),(R Z5710 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2644,Z6664,Z2644,Z2644⟩,⟨Z3727,(R Z7292 u52 52),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4154 u84 84) u107 107),(R Z7584 u24 24),(R u65 Z28 65)⟩,⟨Z935,(R Z5248 u106 106),Z935,Z935⟩,⟨Z1871,(R Z6044 u80 80),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6859,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,(R Z4430 u106 106),(R (R Z7749 u28 28) u104 104),Z289⟩,⟨(R u57 Z1242 57),(R Z5401 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z6280,Z2145,Z2145⟩,⟨Z3337,(R Z6997 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4946 u90 90),Z493,Z493⟩,⟨(R u126 Z1535 126),(R Z5564 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6506 u24 24),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3572,(R Z7156 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R Z5091 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R (R Z5762 u106 106) u109 109),Z1724,Z1724⟩,⟨Z2664,(R Z6721 u28 28),Z2664,Z2664⟩,⟨Z3789,(R Z7393 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4214 u106 106),Z7615,(R u1 Z44 1)⟩,⟨Z1032,(R Z5294 u117 117),Z1032,Z1032⟩,⟨Z1924,Z6104,Z1924,Z1924⟩,⟨(R u121 Z3048 121),Z6887,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4546,(R Z7787 u104 104),(R u7 Z315 7)⟩,⟨Z1358,(R Z5455 u107 107),Z1358,Z1358⟩,⟨Z2243,(R Z6336 u80 80),Z2243,Z2243⟩,⟨Z3385,(R Z7038 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z582 76),(R Z4982 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u63 Z1568 63),(R (R Z5613 u106 106) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2509 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7213 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R Z754 u80 80),(R Z5125 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1761,(R (R Z5794 u107 107) u109 109),Z1761,Z1761⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6746 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3840,(R (R Z7443 u24 24) u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4289 u90 90),(R (R (R Z7692 u24 24) u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5338 u90 90),Z1103,Z1103⟩,⟨Z1977,(R Z6164 u52 52),Z1977,Z1977⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6906 u24 24),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4607 u107 107) u117 117),Z7829,(R u7 Z338 7)⟩,⟨Z1386,(R Z5481 u109 109),Z1386,Z1386⟩,⟨(R u76 Z2287 76),(R Z6406 u24 24),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3445,(R (R Z7077 u80 80) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z615,(R Z5015 u106 106),Z615,Z615⟩,⟨Z1634,(R Z5666 u106 106),Z1634,Z1634⟩,⟨Z2598,(R Z6610 u104 104),Z2598,Z2598⟩,⟨Z3666,Z7262,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),Z5956,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2837,(R (R Z6788 u80 80) u104 104),Z2837,Z2837⟩,⟨Z3884,(R (R Z7482 u80 80) u104 104),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4100,Z7548,(R u1 Z16 1)⟩,⟨Z897,(R Z5218 u117 117),Z897,Z897⟩,⟨Z1852,Z6014,Z1852,Z1852⟩,⟨(R u121 Z2950 121),(R Z6840 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4384 u106 106),(R (R Z7723 u24 24) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2042 56),(R Z6236 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3317,(R Z6971 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4913 u84 84) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,(R Z5538 u117 117),Z1475,Z1475⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,⟨Z3521,(R Z7130 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u46 Z665 46),(R Z5066 u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1694 65),(R Z5725 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,(R Z6676 u104 104),Z2648,Z2648⟩,⟨Z3735,(R Z7298 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u84 84),(R Z7589 u28 28),(R u65 Z32 65)⟩,⟨Z942,(R (R Z5269 u106 106) u109 109),Z942,Z942⟩,⟨Z1885,(R Z6058 u24 24),Z1885,Z1885⟩,⟨Z3018,Z6865,Z3018,Z3018⟩⟩,⟨⟨Z293,(R Z4454 u117 117),(R (R Z7757 u28 28) u52 52),Z293⟩,⟨(R u121 Z1274 121),Z5420,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2154 46),(R Z6296 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3353,Z7015,Z3353,Z3353⟩⟩,⟨⟨(R Z515 u12 12),(R Z4956 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1546 126),(R Z5582 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,(R (R Z6514 u24 24) u104 104),Z2459,Z2459⟩,⟨Z3593,(R Z7164 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),(R Z5096 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,(R Z5768 u106 106),Z1735,Z1735⟩,⟨Z2700,Z6731,Z2700,Z2700⟩,⟨Z3806,(R (R Z7409 u52 52) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4231,Z7627,(R u65 Z64 65)⟩,⟨Z1047,(R Z5316 u90 90),Z1047,Z1047⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4564 u106 106),Z7802,(R u71 Z319 71)⟩,⟨Z1369,(R Z5460 u117 117),Z1369,Z1369⟩,⟨Z2248,Z6356,Z2248,Z2248⟩,⟨Z3412,(R Z7051 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z592 76),(R Z4987 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1582,(R Z5625 u109 109),Z1582,Z1582⟩,⟨(R u121 Z2535 121),(R Z6568 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3637,(R (R Z7238 u24 24) u28 28),Z3637,Z3637⟩⟩,⟨⟨(R Z781 u12 12),(R Z5136 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1765,(R (R Z5803 u107 107) u117 117),Z1765,Z1765⟩,⟨(R (R Z2821 u117 117) u120 120),Z6756,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3860,(R Z7454 u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4316,(R (R Z7696 u24 24) u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R (R Z5343 u90 90) u107 107),Z1107,Z1107⟩,⟨(R u7 Z1987 7),Z6180,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3200 126),(R Z6915 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4631 u109 109),(R Z7838 u52 52),(R u71 Z361 71)⟩,⟨Z1390,(R Z5486 u109 109),Z1390,Z1390⟩,⟨(R u46 Z2299 46),Z6416,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3470,(R Z7090 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z623,(R (R Z5021 u107 107) u109 109),Z623,Z623⟩,⟨Z1643,(R Z5673 u107 107),Z1643,Z1643⟩,⟨Z2608,(R Z6624 u52 52),Z2608,Z2608⟩,⟨Z3691,(R Z7273 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),(R Z5172 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z5968,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6807 u24 24),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3931,(R Z7490 u24 24),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4126 u84 84) u90 90),(R (R Z7559 u52 52) u104 104),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),Z5233,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1859,(R Z6024 u52 52),Z1859,Z1859⟩,⟨(R u121 Z2954 121),(R Z6844 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z247,Z4398,(R Z7729 u24 24),Z247⟩,⟨Z1222,(R (R Z5384 u90 90) u107 107),Z1222,Z1222⟩,⟨Z2052,(R Z6252 u24 24),Z2052,Z2052⟩,⟨Z3321,(R Z6984 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z450,(R Z4927 u106 106),Z450,Z450⟩,⟨Z1487,(R (R Z5547 u106 106) u117 117),Z1487,Z1487⟩,⟨(R u63 Z2407 63),(R Z6488 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3530,Z7145,Z3530,Z3530⟩⟩,⟨⟨Z686,(R (R Z5073 u84 84) u90 90),Z686,Z686⟩,⟨(R u65 Z1701 65),Z5741,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,Z6692,Z2655,Z2655⟩,⟨Z3762,(R Z7346 u24 24),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4181 u84 84),(R Z7593 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5275 u106 106),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1895,Z6072,Z1895,Z1895⟩,⟨(R u57 Z3022 57),(R Z6875 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z297,(R Z4478 u107 107),(R Z7763 u28 28),Z297⟩,⟨(R u121 Z1280 121),Z5429,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R (R Z6308 u24 24) u80 80),Z2198,Z2198⟩,⟨Z3372,Z7021,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z522 76),Z4968,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1555,(R Z5598 u106 106),Z1555,Z1555⟩,⟨Z2472,(R Z6524 u24 24),Z2472,Z2472⟩,⟨Z3610,(R Z7170 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5107 u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R (R Z5775 u106 106) u117 117),Z1741,Z1741⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6737 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3827,(R (R Z7423 u24 24) u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R Z7639 u24 24),(R u65 Z68 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5320 u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1957,Z6136,Z1957,Z1957⟩,⟨Z3107,Z6895,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z326 71),(R Z4582 u106 106),(R Z7811 u104 104),(R u71 Z326 71)⟩,⟨Z1374,(R Z5466 u106 106),Z1374,Z1374⟩,⟨Z2256,Z6368,Z2256,Z2256⟩,⟨Z3422,Z7059,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z596 76),(R Z5002 u106 106),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5633,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),Z6580,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R (R Z7243 u24 24) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5149 u84 84) u106 106) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5818 u109 109),Z1773,Z1773⟩,⟨(R u56 Z2828 56),Z6761,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3864,(R Z7467 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4332 u106 106),(R (R Z7703 u24 24) u52 52),(R Z162 u12 12)⟩,⟨Z1115,(R (R Z5348 u90 90) u117 117),Z1115,Z1115⟩,⟨(R u7 Z1995 7),(R Z6192 u24 24),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3206 126),Z6923,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4654,(R (R Z7846 u52 52) u104 104),(R u1 Z389 1)⟩,⟨(R u76 Z1426 76),Z5510,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2310,Z6428,Z2310,Z2310⟩,⟨Z3489,(R Z7102 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z646,(R Z5029 u109 109),Z646,Z646⟩,⟨(R Z1655 u80 80),(R (R Z5683 u109 109) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2613,(R Z6636 u104 104),Z2613,Z2613⟩,⟨Z3708,(R Z7278 u104 104),Z3708,Z3708⟩⟩,⟨⟨Z868,(R Z5193 u90 90),Z868,Z868⟩,⟨Z1822,Z5984,Z1822,Z1822⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6819 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4052 u84 84),(R Z7514 u24 24),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4074,(R Z7521 u24 24),(R u1 Z6 1)⟩,⟨Z878,(R Z5201 u90 90),Z878,Z878⟩,⟨Z1831,Z5996,Z1831,Z1831⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z6831 u24 24),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z185 76),Z4346,(R Z7712 u24 24),(R u76 Z185 76)⟩,⟨Z1124,(R (R Z5363 u90 90) u106 106),Z1124,Z1124⟩,⟨(R u71 Z2019 71),Z6208,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6939 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4702,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1447,Z5519,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6448,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3505,(R Z7120 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z652,Z5040,Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5698 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,Z6652,Z2640,Z2640⟩,⟨Z3722,(R Z7288 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4146 u84 84),(R Z7580 u24 24),(R u65 Z25 65)⟩,⟨Z922,Z5241,Z922,Z922⟩,⟨Z1868,Z6038,Z1868,Z1868⟩,⟨(R u121 Z2960 121),(R Z6854 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z271,(R Z4408 u117 117),(R Z7741 u28 28),Z271⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5395 u90 90) u109 109),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2099 57),Z6268,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,(R Z6991 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z467 76),(R Z4939 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1498,(R Z5559 u109 109),Z1498,Z1498⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6500 u24 24),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3566,(R Z7153 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5082 u84 84) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1713,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1713,Z1713⟩,⟨Z2661,Z6708,Z2661,Z2661⟩,⟨Z3780,Z7370,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4197,(R Z7607 u104 104),(R u1 Z41 1)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R Z5288 u109 109) u117 117),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6086,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3033 57),Z6884,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4498 u117 117),Z7769,(R u7 Z309 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5439 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2212,(R Z6328 u80 80),Z2212,Z2212⟩,⟨Z3380,(R Z7032 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z576 76),(R Z4975 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1563 63),(R Z5610 u106 106),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6536 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3616,(R (R Z7200 u52 52) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z748 71),(R Z5120 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,(R (R Z5790 u107 107) u109 109),Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),Z6742,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3833,(R (R (R Z7439 u24 24) u80 80) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4274 u90 90) u106 106),(R (R Z7689 u24 24) u28 28),Z88⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5330 u90 90) u106 106),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6148,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3119,Z6900,Z3119,Z3119⟩⟩,⟨⟨Z334,(R Z4598 u107 107),(R Z7824 u104 104),Z334⟩,⟨Z1379,(R Z5474 u107 107),Z1379,Z1379⟩,⟨(R Z2268 u12 12),(R Z6394 u52 52),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3430,(R Z7073 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z606,(R (R Z5012 u106 106) u107 107),Z606,Z606⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z5663 u106 106) u107 107),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6600,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3661,(R (R Z7252 u28 28) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,(R Z5826 u109 109),Z1792,Z1792⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6783 u28 28) u80 80),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3881,(R (R Z7479 u80 80) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4086 u107 107),Z7532,(R u1 Z13 1)⟩,⟨Z882,(R Z5214 u109 109),Z882,Z882⟩,⟨Z1846,Z6004,Z1846,Z1846⟩,⟨(R u57 Z2946 57),(R (R Z6837 u24 24) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4356 u117 117),(R Z7717 u24 24),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1128,Z1128⟩,⟨(R Z2024 u104 104),Z6224,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3303 126),(R Z6957 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4908 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5528 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6460,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3515,(R Z7125 u24 24),Z3515,Z3515⟩⟩,⟨⟨Z657,(R Z5060 u84 84),Z657,Z657⟩,⟨(R u1 Z1675 1),(R (R Z5713 u106 106) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2645,(R Z6666 u52 52),Z2645,Z2645⟩,⟨Z3729,(R Z7294 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4162 u84 84),(R (R Z7586 u24 24) u52 52),(R u65 Z29 65)⟩,⟨Z938,(R Z5249 u107 107),Z938,Z938⟩,⟨Z1876,Z6048,Z1876,Z1876⟩,⟨(R u121 Z2964 121),(R Z6861 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z290,(R Z4434 u107 107),(R Z7750 u28 28),Z290⟩,⟨(R u57 Z1244 57),(R Z5406 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2147 46),Z6284,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3341,(R (R Z6999 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨Z506,(R (R Z4948 u90 90) u117 117),Z506,Z506⟩,⟨(R u126 Z1536 126),(R Z5568 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6508 u24 24),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3575,Z7157,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5092 u84 84) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R (R Z5763 u106 106) u109 109),Z1726,Z1726⟩,⟨Z2665,Z6723,Z2665,Z2665⟩,⟨Z3801,(R (R Z7400 u24 24) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4216 u106 106),(R Z7616 u52 52),(R u1 Z45 1)⟩,⟨Z1038,(R Z5299 u117 117),Z1038,Z1038⟩,⟨Z1925,Z6108,Z1925,Z1925⟩,⟨(R u121 Z3059 121),Z6888,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4554 u106 106) u107 107),(R Z7792 u52 52),(R u7 Z316 7)⟩,⟨Z1361,(R Z5456 u109 109),Z1361,Z1361⟩,⟨Z2244,(R Z6340 u80 80),Z2244,Z2244⟩,⟨Z3386,(R Z7042 u24 24),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z586 76),(R Z4983 u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u63 Z1569 63),(R Z5615 u106 106),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2512 57),(R Z6560 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,(R Z7216 u24 24),Z3632,Z3632⟩⟩,⟨⟨Z774,(R (R Z5128 u84 84) u106 106),Z774,Z774⟩,⟨(R Z1762 u106 106),(R Z5796 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2815 126),Z6747,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,(R (R Z7446 u28 28) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4291 u90 90),(R (R Z7693 u24 24) u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,(R Z5340 u90 90),Z1104,Z1104⟩,⟨(R u7 Z1981 7),Z6168,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3195 126),Z6909,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4614 u107 107),(R Z7830 u52 52),(R u7 Z339 7)⟩,⟨Z1387,(R Z5482 u109 109),Z1387,Z1387⟩,⟨(R u76 Z2288 76),(R Z6408 u24 24),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3446,(R Z7081 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z618,(R Z5016 u106 106),Z618,Z618⟩,⟨Z1637,(R (R Z5668 u106 106) u117 117),Z1637,Z1637⟩,⟨Z2602,(R Z6612 u104 104),Z2602,Z2602⟩,⟨Z3670,Z7266,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5165 u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5958,Z1814,Z1814⟩,⟨(R u63 Z2839 63),(R Z6789 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3886,(R (R Z7484 u52 52) u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4108 u117 117),(R Z7550 u52 52),(R u1 Z17 1)⟩,⟨Z909,(R Z5225 u106 106),Z909,Z909⟩,⟨Z1853,Z6016,Z1853,Z1853⟩,⟨(R u121 Z2951 121),(R Z6841 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4390 u109 109),(R (R (R Z7725 u24 24) u52 52) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5380 u90 90) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2044 56),Z6240,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3318,Z6976,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z4915 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R (R Z5542 u106 106) u107 107),Z1476,Z1476⟩,⟨Z2402,(R Z6476 u104 104),Z2402,Z2402⟩,⟨Z3522,(R (R Z7132 u28 28) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u46 Z670 46),(R Z5067 u84 84),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1695 65),(R (R Z5728 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,(R Z6680 u104 104),Z2649,Z2649⟩,⟨Z3754,(R Z7300 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4172 u84 84),(R Z7590 u28 28),(R u65 Z33 65)⟩,⟨Z943,(R Z5270 u106 106),Z943,Z943⟩,⟨Z1888,(R Z6060 u24 24),Z1888,Z1888⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6867 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z294,(R Z4455 u117 117),(R (R Z7759 u28 28) u104 104),Z294⟩,⟨(R u121 Z1276 121),(R Z5423 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),(R Z6300 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3355,(R Z7017 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z517 u12 12),(R Z4958 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1547 u90 90),Z5587,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2461,(R (R Z6516 u24 24) u104 104),Z2461,Z2461⟩,⟨Z3594,(R (R Z7165 u52 52) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5098 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1736,(R Z5769 u106 106),Z1736,Z1736⟩,⟨Z2706,(R Z6733 u80 80),Z2706,Z2706⟩,⟨Z3809,(R (R Z7413 u28 28) u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4234,(R (R Z7633 u24 24) u28 28),(R u65 Z65 65)⟩,⟨Z1049,(R (R Z5317 u90 90) u106 106),Z1049,Z1049⟩,⟨(R u46 Z1935 46),Z6124,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6892,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4566 u106 106),(R Z7806 u52 52),(R u71 Z320 71)⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨Z2250,(R Z6358 u24 24),Z2250,Z2250⟩,⟨Z3413,Z7055,Z3413,Z3413⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4991,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1591,(R (R Z5628 u109 109) u117 117),Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z6572,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,(R Z7239 u24 24),Z3641,Z3641⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5138 u84 84) u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1767,(R (R Z5807 u107 107) u117 117),Z1767,Z1767⟩,⟨Z2825,Z6757,Z2825,Z2825⟩,⟨Z3861,(R Z7461 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,(R Z7698 u24 24),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5345 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6184,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3201 126),Z6919,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4635 u109 109) u117 117),(R Z7843 u104 104),(R u71 Z363 71)⟩,⟨Z1391,(R Z5490 u117 117),Z1391,Z1391⟩,⟨(R u46 Z2304 46),Z6420,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3471,(R Z7093 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z625,(R Z5022 u107 107),Z625,Z625⟩,⟨Z1650,(R Z5674 u107 107),Z1650,Z1650⟩,⟨Z2610,Z6628,Z2610,Z2610⟩,⟨Z3692,Z7274,Z3692,Z3692⟩⟩,⟨⟨Z859,(R (R Z5174 u84 84) u117 117),Z859,Z859⟩,⟨Z1818,(R Z5972 u80 80),Z1818,Z1818⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6808 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨(R Z3939 u107 107),(R Z7491 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u84 84),Z7561,(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5237 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1860,Z6028,Z1860,Z1860⟩,⟨(R u121 Z2955 121),(R Z6845 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,Z4400,(R (R Z7730 u24 24) u52 52),Z267⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u57 Z2086 57),(R Z6256 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,(R Z6985 u24 24),Z3322,Z3322⟩⟩,⟨⟨Z459,(R Z4929 u109 109),Z459,Z459⟩,⟨Z1490,(R Z5549 u106 106),Z1490,Z1490⟩,⟨(R u63 Z2413 63),Z6492,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3531,(R Z7147 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z695,(R (R Z5075 u84 84) u90 90),Z695,Z695⟩,⟨(R u65 Z1703 65),(R Z5748 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z6694 u52 52),Z2656,Z2656⟩,⟨Z3763,(R Z7349 u24 24),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4182 u84 84),(R Z7594 u28 28),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R Z5277 u107 107) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z6074,Z1897,Z1897⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6876 u52 52) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z298,(R Z4482 u109 109),(R (R Z7764 u28 28) u52 52),Z298⟩,⟨Z1296,Z5432,Z1296,Z1296⟩,⟨Z2204,(R (R Z6312 u28 28) u80 80),Z2204,Z2204⟩,⟨Z3373,(R Z7027 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z531,(R Z4969 u106 106),Z531,Z531⟩,⟨(R u63 Z1557 63),Z5601,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2479 u64 64),(R (R Z6526 u24 24) u52 52),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3611,(R Z7173 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5111 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R Z5777 u106 106),Z1744,Z1744⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6738 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3828,(R Z7427 u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R (R Z7641 u24 24) u52 52),(R u65 Z69 65)⟩,⟨(R Z1074 u117 117),(R Z5321 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1960,Z6138,Z1960,Z1960⟩,⟨Z3114,(R Z6896 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z327 71),(R Z4583 u106 106),(R Z7813 u52 52),(R u71 Z327 71)⟩,⟨Z1375,(R Z5467 u106 106),Z1375,Z1375⟩,⟨Z2259,Z6372,Z2259,Z2259⟩,⟨Z3424,Z7061,Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5004 u109 109),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5634 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2560,(R Z6584 u104 104),Z2560,Z2560⟩,⟨Z3647,(R Z7244 u24 24),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5150 u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R (R Z5819 u109 109) u117 117),Z1787,Z1787⟩,⟨(R u56 Z2829 56),(R Z6768 u24 24),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3866,(R (R Z7469 u80 80) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4334 u107 107),(R Z7705 u24 24),(R Z163 u12 12)⟩,⟨Z1118,(R Z5350 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R Z6196 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),Z6925,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4658 u117 117),(R Z7849 u52 52),(R u1 Z392 1)⟩,⟨Z1427,(R Z5511 u106 106),Z1427,Z1427⟩,⟨(R Z2321 u61 61),(R Z6432 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3495,(R Z7107 u24 24),Z3495,Z3495⟩⟩,⟨⟨(R Z647 u109 109),(R Z5030 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1656 u80 80),(R Z5685 u109 109),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2625,Z6640,Z2625,Z2625⟩,⟨Z3712,(R Z7281 u52 52),Z3712,Z3712⟩⟩,⟨⟨Z873,(R Z5195 u90 90),Z873,Z873⟩,⟨Z1823,(R Z5986 u24 24),Z1823,Z1823⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6821,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z4056,(R Z7515 u24 24),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4080,(R Z7524 u28 28),(R u1 Z7 1)⟩,⟨Z879,(R Z5202 u90 90),Z879,Z879⟩,⟨Z1833,Z5998,Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R Z6832 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4350,(R (R Z7713 u24 24) u104 104),(R Z190 u84 84)⟩,⟨Z1125,(R (R Z5365 u90 90) u109 109),Z1125,Z1125⟩,⟨(R u71 Z2021 71),Z6212,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6940 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4716 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1458,(R Z5522 u106 106),Z1458,Z1458⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6450 u24 24),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3506,(R Z7121 u24 24),Z3506,Z3506⟩⟩,⟨⟨Z653,(R Z5043 u117 117),Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z5703 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,(R Z6656 u104 104),Z2642,Z2642⟩,⟨Z3725,Z7289,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4150 u84 84) u106 106),(R Z7581 u24 24),(R u65 Z26 65)⟩,⟨Z924,(R Z5243 u117 117),Z924,Z924⟩,⟨(R Z1869 u104 104),Z6040,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2961 121),Z6856,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,Z4414,(R (R Z7743 u28 28) u104 104),Z287⟩,⟨Z1235,(R Z5397 u90 90),Z1235,Z1235⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z6272,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3333,(R Z6994 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4942 u90 90) u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1499,(R Z5561 u109 109),Z1499,Z1499⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6502 u24 24),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3568,Z7154,Z3568,Z3568⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1714,(R (R Z5759 u106 106) u107 107),Z1714,Z1714⟩,⟨Z2662,(R Z6712 u52 52),Z2662,Z2662⟩,⟨Z3783,(R Z7378 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4200,(R Z7613 u104 104),(R u1 Z42 1)⟩,⟨Z1023,(R Z5290 u109 109),Z1023,Z1023⟩,⟨(R (R Z1922 u109 109) u117 117),Z6092,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3034 57),Z6885,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4506,(R Z7777 u104 104),(R u7 Z312 7)⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨Z2213,(R (R Z6330 u80 80) u104 104),Z2213,Z2213⟩,⟨Z3382,(R Z7034 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z580 76),Z4980,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1564,(R Z5611 u106 106),Z1564,Z1564⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6544 u28 28),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3617,Z7202,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z749 71),(R Z5121 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u106 106),(R (R Z5791 u107 107) u109 109),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6743 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3835,(R (R Z7440 u24 24) u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4278 u90 90) u107 107),(R (R Z7690 u24 24) u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5333 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R Z1975 u110 110),Z6160,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3120,Z6901,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z335 7),(R Z4602 u107 107),(R (R Z7825 u52 52) u104 104),(R u7 Z335 7)⟩,⟨Z1381,(R (R Z5477 u107 107) u117 117),Z1381,Z1381⟩,⟨Z2285,Z6400,Z2285,Z2285⟩,⟨Z3441,(R Z7075 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z609,(R (R Z5013 u106 106) u109 109),Z609,Z609⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5664 u106 106) u109 109),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2589,Z6602,Z2589,Z2589⟩,⟨Z3663,(R Z7254 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5158 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,(R (R Z5828 u109 109) u117 117),Z1794,Z1794⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6785 u80 80),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3882,(R (R Z7480 u80 80) u104 104),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4092 u109 109),(R Z7544 u52 52),(R u1 Z14 1)⟩,⟨Z885,Z5215,Z885,Z885⟩,⟨Z1847,Z6008,Z1847,Z1847⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6838 u24 24),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4374,(R (R Z7718 u24 24) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5375 u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,Z6232,Z2035,Z2035⟩,⟨(R u126 Z3306 126),(R Z6961 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4910 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5534 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6464,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3517,(R (R Z7126 u24 24) u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z5063 u84 84) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1689 65),(R Z5715 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R Z6668 u52 52),Z2646,Z2646⟩,⟨Z3730,(R Z7295 u80 80),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4165 u84 84),(R Z7587 u24 24),(R u65 Z30 65)⟩,⟨Z940,Z5266,Z940,Z940⟩,⟨Z1877,Z6052,Z1877,Z1877⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6862,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z291,Z4442,(R Z7751 u28 28),Z291⟩,⟨(R u57 Z1245 57),(R (R Z5413 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2149 46),(R Z6288 u52 52),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3351,(R Z7011 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z512,(R Z4950 u90 90),Z512,Z512⟩,⟨(R u126 Z1541 126),(R Z5573 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,(R Z6510 u24 24),Z2454,Z2454⟩,⟨Z3589,(R Z7158 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5093 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R (R (R Z5764 u106 106) u109 109) u117 117),Z1729,Z1729⟩,⟨Z2694,Z6724,Z2694,Z2694⟩,⟨Z3803,(R Z7404 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4220 u107 107),(R Z7623 u104 104),(R u65 Z62 65)⟩,⟨Z1044,Z5301,Z1044,Z1044⟩,⟨(R u46 Z1926 46),(R Z6112 u80 80),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6889,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4558 u106 106) u109 109),Z7799,(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),Z5458,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,(R Z6348 u80 80),Z2245,Z2245⟩,⟨Z3388,Z7046,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z587 76),Z4985,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1574,(R Z5618 u107 107),Z1574,Z1574⟩,⟨(R u57 Z2516 57),(R (R Z6562 u28 28) u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,(R Z7217 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5129 u84 84) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1763 u106 106),(R (R Z5798 u107 107) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2816 126),(R Z6753 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4294 u90 90),(R (R Z7694 u24 24) u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5341 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6172,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3197 126),Z6911,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4622 u109 109),(R Z7832 u52 52),(R u7 Z341 7)⟩,⟨Z1388,(R Z5483 u109 109),Z1388,Z1388⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6410 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3449,(R Z7084 u24 24),Z3449,Z3449⟩⟩,⟨⟨Z620,(R (R Z5017 u106 106) u117 117),Z620,Z620⟩,⟨Z1639,(R Z5670 u106 106),Z1639,Z1639⟩,⟨Z2605,Z6620,Z2605,Z2605⟩,⟨Z3689,(R Z7267 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),Z5960,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2840 63),(R Z6795 u24 24),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3899,(R Z7485 u80 80),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4114,(R Z7555 u52 52),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5227 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1854,Z6020,Z1854,Z1854⟩,⟨(R u121 Z2952 121),(R Z6842 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4392 u109 109),(R Z7727 u24 24),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),Z6244,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3319,(R (R Z6982 u24 24) u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4917 u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,(R (R Z5543 u106 106) u109 109),Z1481,Z1481⟩,⟨(R u63 Z2404 63),Z6480,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3524,(R (R Z7135 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨Z683,(R (R Z5069 u84 84) u117 117),Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5730 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R (R Z6682 u52 52) u104 104),Z2651,Z2651⟩,⟨Z3756,(R Z7322 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4174 u84 84) u117 117),(R Z7591 u28 28),(R u65 Z34 65)⟩,⟨Z958,(R Z5271 u106 106),Z958,Z958⟩,⟨Z1893,(R Z6064 u28 28),Z1893,Z1893⟩,⟨(R u57 Z3020 57),Z6871,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,Z4462,(R (R Z7760 u28 28) u104 104),Z295⟩,⟨(R u121 Z1277 121),Z5426,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R Z6304 u80 80),Z2194,Z2194⟩,⟨Z3357,Z7018,Z3357,Z3357⟩⟩,⟨⟨(R Z518 u12 12),Z4960,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1553,(R Z5588 u106 106),Z1553,Z1553⟩,⟨Z2463,(R Z6518 u24 24),Z2463,Z2463⟩,⟨Z3596,(R Z7166 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5105 u84 84) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1738,(R (R Z5770 u106 106) u117 117),Z1738,Z1738⟩,⟨(R (R Z2714 u84 84) u120 120),Z6734,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3823,(R Z7416 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4245,(R Z7634 u24 24),(R u65 Z66 65)⟩,⟨Z1054,(R (R Z5318 u90 90) u107 107),Z1054,Z1054⟩,⟨Z1937,(R Z6126 u24 24),Z1937,Z1937⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6893,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4570 u106 106),(R Z7808 u104 104),(R u71 Z322 71)⟩,⟨Z1372,(R (R Z5464 u106 106) u107 107),Z1372,Z1372⟩,⟨Z2253,(R Z6360 u24 24),Z2253,Z2253⟩,⟨Z3415,Z7056,Z3415,Z3415⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4992 u106 106),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1600 u87 87),(R Z5630 u109 109),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u121 Z2542 121),Z6574,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z7240 u24 24),Z3642,Z3642⟩⟩,⟨⟨(R Z784 u12 12),(R Z5146 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1768,(R (R Z5812 u107 107) u117 117),Z1768,Z1768⟩,⟨(R u56 Z2826 56),(R Z6759 u104 104),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3862,(R (R Z7463 u80 80) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,Z4328,(R (R Z7700 u24 24) u104 104),Z141⟩,⟨Z1109,(R Z5346 u90 90),Z1109,Z1109⟩,⟨(R u7 Z1992 7),Z6188,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),Z6920,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4643 u109 109),(R (R Z7844 u52 52) u104 104),(R u71 Z366 71)⟩,⟨Z1392,(R Z5499 u117 117),Z1392,Z1392⟩,⟨Z2306,Z6422,Z2306,Z2306⟩,⟨Z3472,(R Z7097 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z628,(R (R Z5025 u107 107) u117 117),Z628,Z628⟩,⟨(R Z1653 u80 80),(R (R Z5676 u107 107) u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2611,Z6632,Z2611,Z2611⟩,⟨Z3696,(R Z7276 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z864,(R (R Z5179 u84 84) u117 117),Z864,Z864⟩,⟨Z1819,Z5976,Z1819,Z1819⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6811,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3947,(R (R Z7512 u24 24) u28 28),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4134 u84 84),(R Z7566 u52 52),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5238 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1864,Z6030,Z1864,Z1864⟩,⟨(R u121 Z2957 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z268,Z4402,(R (R Z7732 u24 24) u52 52),Z268⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5388 u90 90) u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),Z6260,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3324,(R (R Z6987 u24 24) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R Z461 u12 12),Z4931,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1495,(R (R Z5551 u107 107) u109 109),Z1495,Z1495⟩,⟨(R u63 Z2415 63),(R (R Z6494 u24 24) u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3534,(R Z7150 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z6696 u52 52),Z2658,Z2658⟩,⟨Z3775,(R Z7355 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4183 u84 84),(R (R Z7595 u28 28) u52 52),(R u1 Z38 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5278 u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1898,Z6076,Z1898,Z1898⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6878,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4486,(R Z7765 u28 28),(R u7 Z304 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5433 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z6316 u80 80),Z2207,Z2207⟩,⟨Z3375,(R Z7028 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z545 u107 107),(R Z4970 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1558,Z5602,Z1558,Z1558⟩,⟨Z2486,(R (R Z6528 u24 24) u52 52),Z2486,Z2486⟩,⟨Z3613,(R Z7186 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R Z5113 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R (R Z5779 u106 106) u117 117),Z1750,Z1750⟩,⟨Z2732,Z6739,Z2732,Z2732⟩,⟨Z3829,(R (R Z7435 u24 24) u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4254 u90 90),(R (R Z7650 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5323 u90 90) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1969,Z6140,Z1969,Z1969⟩,⟨Z3115,Z6897,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z329 71),(R Z4584 u106 106),(R Z7815 u52 52),(R u71 Z329 71)⟩,⟨Z1376,(R (R Z5469 u106 106) u117 117),Z1376,Z1376⟩,⟨(R Z2264 u12 12),Z6376,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3425,(R Z7063 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5005,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5648 u117 117),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6588,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R (R Z7246 u24 24) u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5151 u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5821 u109 109),Z1788,Z1788⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6772,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3868,(R Z7471 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z164,(R Z4340 u109 109),(R (R Z7707 u24 24) u104 104),Z164⟩,⟨Z1119,(R (R Z5355 u90 90) u109 109),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z6200,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6934 u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4666,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u76 Z1430 76),(R Z5513 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6436,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,Z7111,Z3498,Z3498⟩⟩,⟨⟨(R Z649 u109 109),(R Z5031 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1657 u80 80),Z5691,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2632,Z6644,Z2632,Z2632⟩,⟨Z3713,(R Z7283 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z875,(R (R Z5198 u90 90) u106 106),Z875,Z875⟩,⟨Z1825,(R Z5988 u24 24),Z1825,Z1825⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),Z6822,(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4060 u90 90),(R (R Z7517 u24 24) u104 104),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38060 ok38060)
