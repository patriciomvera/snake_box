import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060401163) (lf 909828291610361904) (lf 57349)) (node (lf 15235063971) (lf 109963645616186) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 837769590141796404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994799) (lf 7453160220494521352200) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 352267) (lf 102263909990440) (lf 1044953874765119568) (lf 352267)) (node (lf 1351106279510409228) (lf 819740897712635932) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 941365585509941392) (lf 7527172402059630149686) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16510730462) (lf 1044943974328483848) (lf 16510730462) (lf 16510730462))) (node (node (lf 14027071633) (lf 1053942377691824182) (lf 14027071633) (lf 14027071633)) (node (lf 1107986675685179542) (lf 8634103132980131954716) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690001999) (lf 1053947873974894656) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309867) (lf 891794094777991188) (lf 3309867) (lf 3309867))) (node (node (lf 10478164982626875817996) (lf 10469408796) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55530505183301) (lf 1053962166686400552) (lf 55530505183301) (lf 55530505183301)) (node (lf 127558718603428) (lf 1053967665184194660) (lf 127558718603428) (lf 127558718603428)) (node (lf 3391835) (lf 7969885240535582031904) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 425995) (lf 118759604551742) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 12885884992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323595) (lf 918839882200645684) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007715) (lf 1044923083607244808) (lf 1007715) (lf 1007715))) (node (node (lf 81000834017453136196747268) (lf 109960223064108) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040452267) (lf 85767678754844) (lf 16040452267) (lf 16040452267)) (node (lf 14497235092) (lf 1053942375477067830) (lf 14497235092) (lf 14497235092)) (node (lf 3260681) (lf 7305631306099873546252) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 1035933474257109003) (lf 14161240211) (lf 14161240211)) (node (lf 103366643761306) (lf 105557411659816) (lf 103366643761306) (lf 103366643761306)) (node (lf 53332689952801) (lf 8412724213885960978504) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 828753600967917590) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 12482723880) (lf 2214846491) (lf 2214846491)) (node (lf 127007486189767) (lf 900819985864507436) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 101165808181280) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375461) (lf 909828290805055524) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 14630871130) (lf 972891881070067792) (lf 2483200005)) (node (lf 1035927981061849222) (lf 14630469718) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 981896874993221684) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 828755799051681800) (lf 958517) (lf 958517))) (node (node (lf 1302673) (lf 109960491499572) (lf 1302673) (lf 1302673)) (node (lf 11879694480) (lf 8412553052910864777244) (lf 11879694480) (lf 11879694480)) (node (lf 66526426882121) (lf 8043681238323460374586) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 101164465553420) (lf 3195157) (lf 3195157))) (node (node (lf 100066162565254) (lf 119855827861590) (lf 100066162565254) (lf 100066162565254)) (node (lf 175926223028272) (lf 900822184887795752) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709622460577) (lf 1008918474770874444) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227973) (lf 999881586957123606) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 13690830892) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 900825483422728236) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 972891876976427088) (lf 1925227) (lf 1925227)) (node (lf 3375473) (lf 891813892429758502) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1368199) (lf 819740903416971292) (lf 127556636950596) (lf 1368199)) (node (lf 102816082649251) (lf 15301804132) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223439) (lf 1035951066443415604) (lf 6510223439) (lf 6510223439)) (node (lf 1007707) (lf 972878683709308936) (lf 1007707) (lf 1007707))) (node (node (lf 3288473613) (lf 837769595577647158) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703204) (lf 8412634117704157593628) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 8634085135074296856634) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 7674521155976508391444) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 1026943869403299936) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1008916274136809512) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 126451891093590) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 747685503637438496) (lf 3391821) (lf 3391821))) (node (node (lf 864779649745649808) (lf 15301640244) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1044953874296258696) (lf 112158239719468) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1062978719843958954) (lf 6051198663690790535176) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3539321) (lf 1044953871946547238) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548869) (lf 10469212167) (lf 891809487940730928) (lf 548869)) (node (lf 12013887651) (lf 123157785346106) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 981884780365135924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 1044917586049024008) (lf 16040911023) (lf 16040911023))) (node (node (lf 1400971) (lf 119855827861544) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 918820090991181852) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 8486403093894271664182) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 8191264170624869285896) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 1008908580172857402) (lf 1812111379) (lf 1812111379)) (node (lf 1515702) (lf 102258474057768) (lf 1515702) (lf 1515702)) (node (lf 12913153249393488019486) (lf 918844283200045128) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522861) (lf 7969885233938512265236) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397517) (lf 109961632350236) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953832472922519257092) (lf 100059182432300) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029808365639) (lf 909801899371872264) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178845) (lf 7305658340891777351716) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597579) (lf 12214255627) (lf 111063023042628) (lf 1597579)) (node (lf 125355399856260) (lf 123158724870216) (lf 125355399856260) (lf 125355399856260)) (node (lf 129756332400842) (lf 1026926274868150324) (lf 129756332400842) (lf 129756332400842)) (node (lf 811059) (lf 7305649318299359805448) (lf 811059) (lf 811059))) (node (node (lf 702640716170477700) (lf 9060401196) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622125) (lf 1035913683047710748) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775720983) (lf 8634058111277509328950) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 7969732107153134878732) (lf 3195149) (lf 3195149))) (node (node (lf 1243008891726479364) (lf 109960491614280) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12685107357) (lf 123151745187880) (lf 12685107357) (lf 12685107357)) (node (lf 53332287299617) (lf 1026930674257133640) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 828759098526138390) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 704552) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177416278150) (lf 1008906378532012076) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870068535266394310) (lf 101166210785318) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506533) (lf 936838887815807012) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000343173) (lf 15435874311) (lf 127558248497246) (lf 10000343173)) (node (lf 22542605918217) (lf 15704342614) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 112158239719476) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 828759097586614280) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 5771788299) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 8412580074508629049372) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 8043699252721969889338) (lf 15101272265) (lf 15101272265)) (node (lf 3211543) (lf 127555697999884) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 125351037157387) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557171361) (lf 1053944574500093992) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564909216) (lf 1026940568519524438) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211591) (lf 7969930271034297679894) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293649) (lf 15301640236) (lf 53330676293649) (lf 53330676293649)) (node (lf 119311039013063) (lf 1008911876090232876) (lf 119311039013063) (lf 119311039013063)) (node (lf 13355992209000575352874) (lf 5682227753418909384712) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3482023) (lf 999900283486847014) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 85770967367708) (lf 999917870841004100) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 85765396955164) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436416017) (lf 125352379449396) (lf 5436416017) (lf 5436416017)) (node (lf 2105581) (lf 891787497708175368) (lf 2105581) (lf 2105581))) (node (node (lf 5435957257) (lf 100064618528822) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 1008892084881113116) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 8412616123096857378880) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244321) (lf 828753600833699860) (lf 3244321) (lf 3244321))) (node (node (lf 8043618171440365453450) (lf 123154362990688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6644342851) (lf 1026932871938015272) (lf 6644342851) (lf 6644342851)) (node (lf 15772442819) (lf 8634085152666482901082) (lf 15772442819) (lf 15772442819)) (node (lf 3539277) (lf 7305676353091263610912) (lf 3539277) (lf 3539277))) (node (node (lf 1008911880453079184) (lf 102266795671606) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 50032947060803) (lf 126450683002924) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 7305577260705321746440) (lf 15906676941) (lf 15906676941)) (node (lf 3391869) (lf 1044931881982099498) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 327687) (lf 7674737344151785357360) (lf 548883)) (node (lf 29140078338083) (lf 12483231802) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535388921869) (lf 900822184887795764) (lf 44535388921869) (lf 44535388921869)) (node (lf 24696963120) (lf 6125039683181291503624) (lf 24696963120) (lf 24696963120))) (node (node (lf 42333143965709) (lf 128649974317067) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468971) (lf 1026906483658686492) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 8043699250522946633782) (lf 1794259) (lf 1794259)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 1053944576446644282) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 5771722792) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 1035937872303800392) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 828747003898052630) (lf 3391797) (lf 3391797))) (node (node (lf 88521223348365) (lf 123155772080156) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834058006599) (lf 112155286732844) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012121219142) (lf 738667312957390860) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277151) (lf 1044928583044513828) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 13422878792) (lf 15570763844) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 13422755912) (lf 56628540153895) (lf 56628540153895)) (node (lf 129756332400780) (lf 918844280247222324) (lf 129756332400780) (lf 129756332400780)) (node (lf 2023635) (lf 6494001586253917896712) (lf 2023635) (lf 2023635))) (node (node (lf 918820095354028164) (lf 126450682658827) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737416605737) (lf 819740899860201500) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 8634085132875273601078) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 1044926382410612748) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 109960491892808) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 918834384642424872) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738332016672) (lf 8265123241897275113548) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408193) (lf 101165136642070) (lf 3408193) (lf 3408193))) (node (node (lf 6375596055) (lf 15435874344) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 900822184887795756) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 108864000188486) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359083) (lf 1044953871812329508) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074183301) (lf 1106040) (lf 122052099473470) (lf 11074183301)) (node (lf 1333091880732491784) (lf 126458467762266) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13893198023) (lf 126450683002932) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 7969786148149640167432) (lf 2023655) (lf 2023655))) (node (node (lf 1695879) (lf 123154362794036) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 8043681221830785957916) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 8633995063081749282874) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 972854491232108556) (lf 3326231) (lf 3326231))) (node (node (lf 85232590831888008332066826) (lf 128652189450326) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695649) (lf 1008911876090232872) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 1026943867054456918) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 828753601236353050) (lf 3457353) (lf 3457353))) (node (node (lf 10625756967207516225552) (lf 12214255668) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119310502125705) (lf 109956934729772) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307900137643) (lf 630578719186059272) (lf 130307900137643) (lf 130307900137643)) (node (lf 3424627) (lf 891803990382641190) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79174032212100) (lf 1035913683047514123) (lf 7969930297422576746566) (lf 79174032212100)) (node (lf 26941055131685) (lf 918820090991149084) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573325) (lf 7527109351664846848054) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249001711) (lf 936823494653018120) (lf 17249001711) (lf 17249001711))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 8412697168098940895260) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869901) (lf 1026926274868330560) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 7305703368091958116372) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236557) (lf 125353386246244) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 119852807929896) (lf 13624729795) (lf 13624729795)) (node (lf 1603345245797105732) (lf 1026940569861783642) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3260753) (lf 891813892027105312) (lf 3260753) (lf 3260753))) (node (node (lf 2885984291) (lf 12214517814) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 1035947767908483116) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960527) (lf 5682272789415183171592) (lf 7449960527) (lf 7449960527)) (node (lf 3506557) (lf 936842186350690346) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 360459) (lf 7969930285327948841008) (lf 1204357)) (node (lf 55528357437477) (lf 123158187999296) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 1026922976333217844) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007735) (lf 7305631303900850290696) (lf 1007735) (lf 1007735))) (node (node (lf 80999653353768227677749252) (lf 102263641554988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 837755296490618908) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 981884780365398070) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 7305586270103599759372) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 105562176667712) (lf 10403111059) (lf 10403111059)) (node (lf 103916399583387) (lf 126450682658856) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 8412697192288196706376) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 1044923084546768918) (lf 3359031) (lf 3359031))) (node (node (lf 846764701413228684) (lf 10469965852) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98531217785703672605851654) (lf 125351036878892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726957799) (lf 936830094608564244) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440993) (lf 1044931881579446308) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 1106006) (lf 127556637884486) (lf 4630585349)) (node (lf 127005875298467) (lf 125358016593996) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 1026930672914726964) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 7674593206973476683784) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 100064618266676) (lf 647199) (lf 647199)) (node (lf 4362477585) (lf 7379535384781250838556) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151126) (lf 1053942376416755766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 792710504794947596) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 981896878281670732) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732417495893935505438) (lf 1026920777309929512) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025179297) (lf 981896877006602316) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522881) (lf 127555698081814) (lf 3522881) (lf 3522881))) (node (node (lf 14966595743) (lf 12214255660) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 1008908577555300396) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638249700) (lf 15570763899) (lf 15638249700) (lf 15638249700)) (node (lf 3506539) (lf 1044931881713664038) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 85765396856839) (lf 127557845057598) (lf 319495)) (node (lf 58826892337187) (lf 126458870415456) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714439) (lf 1035947767908483124) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161204) (lf 101164197117960) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7600842271574581133446) (lf 126450682724363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 900805695434719260) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 8412697184591615311930) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277083) (lf 1044943974596919308) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 1035947770123173978) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620096901280) (lf 105561169854504) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 6913024035) (lf 1035953265466703958) (lf 6913024035) (lf 6913024035)) (node (lf 3244363) (lf 1044953871141240858) (lf 3244363) (lf 3244363))) (node (node (lf 106113677893777) (lf 13690830900) (lf 106113677893777) (lf 106113677893777)) (node (lf 128107132035209) (lf 112155958018092) (lf 128107132035209) (lf 128107132035209)) (node (lf 129207851638955) (lf 8190984947447971807240) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424633) (lf 7674737338654227218470) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960827576454) (lf 9060057128) (lf 1044953874094030918) (lf 109960827576454)) (node (lf 11068262641749675245580) (lf 1026906483658653724) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085556881) (lf 8412553067204515938358) (lf 123709085556881) (lf 123709085556881)) (node (lf 140753999085790) (lf 7453376393276635529224) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 10805715081) (lf 1035927978913873974) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 8412724189696705167388) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 8634058116775067467840) (lf 6241755165) (lf 6241755165)) (node (lf 3424553) (lf 127555698065428) (lf 3424553) (lf 3424553))) (node (node (lf 51129505521685) (lf 128651921129578) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235375299) (lf 8053768232) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681061) (lf 8634103170363527299168) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178841) (lf 891800691847757856) (lf 3178841) (lf 3178841))) (node (node (lf 6644097059) (lf 126456051843126) (lf 6644097059) (lf 6644097059)) (node (lf 129206375243971) (lf 1035951066443415596) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076833839) (lf 6493929528659879837704) (lf 61030076833839) (lf 61030076833839)) (node (lf 85770966892555) (lf 1044953872214982698) (lf 85770966892555) (lf 85770966892555)))))) (node (node (node (node (node (lf 90117) (lf 123154362793995) (lf 972878686393663536) (lf 90117)) (node (lf 11476983971) (lf 112162668904506) (lf 11476983971) (lf 11476983971)) (node (lf 8634004080183119200394) (lf 864791188308672564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 7674521149379438624776) (lf 16040943823) (lf 16040943823))) (node (node (lf 614411) (lf 105562176487464) (lf 1044957173836922968) (lf 614411)) (node (lf 1433647) (lf 837755296490553372) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 900819986804178998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105569) (lf 8781541966586139164680) (lf 2105569) (lf 2105569))) (node (node (lf 14027202705) (lf 900822189384204346) (lf 14027202705) (lf 14027202705)) (node (lf 1107986125593821334) (lf 1053928082765594652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690001951) (lf 8043699260418551283784) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391789) (lf 936830091722784788) (lf 3391789) (lf 3391789))) (node (node (lf 10478164980977407000588) (lf 100066027552796) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55530236715013) (lf 119854821228584) (lf 55530236715013) (lf 55530236715013)) (node (lf 129757741858980) (lf 1053968764695822438) (lf 129757741858980) (lf 129757741858980)) (node (lf 3440987) (lf 1044943975939096608) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 1138740) (lf 15570763838) (lf 1597575)) (node (lf 11074289796) (lf 112163608428616) (lf 11074289796) (lf 11074289796)) (node (lf 114912724082829) (lf 105558888153140) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007699) (lf 6272631650169745866760) (lf 1007699) (lf 1007699))) (node (node (lf 112709673787525) (lf 109960491499564) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452263) (lf 981870486713958428) (lf 16040452263) (lf 16040452263)) (node (lf 1720468) (lf 100063611895862) (lf 1720468) (lf 1720468)) (node (lf 3293449) (lf 828752500785184780) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 918844284475113544) (lf 1220629) (lf 1220629)) (node (lf 846779546229620890) (lf 112155286732840) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555800657) (lf 1008916275747618888) (lf 53332555800657) (lf 53332555800657)) (node (lf 3473723) (lf 747680006079299606) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 12885426216) (lf 2214846487) (lf 2214846487)) (node (lf 927851487757353094) (lf 918834384642424876) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526599) (lf 101166076616740) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 972878685588357156) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 15033491552) (lf 127557308973136) (lf 4630683653)) (node (lf 1035927981531652230) (lf 15033172054) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 1008918473160097844) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 765686708007419912) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 112159246352436) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 7527136358968959959068) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769417) (lf 8265042167208377647162) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227925) (lf 891813890684928012) (lf 3227925) (lf 3227925))) (node (node (lf 819742003734659206) (lf 119856096297046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028256) (lf 102260353220648) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345441441) (lf 1026932873280389196) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293509) (lf 7674737329858134196246) (lf 3293509) (lf 3293509))) (node (node (lf 35736342749213) (lf 704556) (lf 35736342749213) (lf 35736342749213)) (node (lf 12101460473106039095364) (lf 918839882200645676) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030076604459) (lf 127557845344344) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408241) (lf 909828290939273254) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1630343) (lf 837755301658050588) (lf 972888576092618820) (lf 1630343)) (node (lf 129205167055019) (lf 15436021862) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436448841) (lf 1053965465221333044) (lf 5436448841) (lf 5436448841)) (node (lf 1007675) (lf 999900281473581064) (lf 1007675) (lf 1007675))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461703188) (lf 8486421093999130017820) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 8634103149472806371386) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 7969669061156398088212) (lf 3522845) (lf 3522845))) (node (node (lf 6862900449933387776138) (lf 1035951068658057312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4765294659) (lf 109959216431144) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 128650914381910) (lf 15772475619) (lf 15772475619)) (node (lf 3440973) (lf 7305658338692754096160) (lf 3440973) (lf 3440973))) (node (node (lf 1008894837821505680) (lf 15435874356) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044953874766045320) (lf 119852807929900) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1071985919098699946) (lf 6124985639985762959368) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3187075) (lf 1071984265803972646) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548871) (lf 10470088732) (lf 891809487940780080) (lf 548871)) (node (lf 15235113123) (lf 125356808634426) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 1008906378532012084) (lf 1679437) (lf 1679437)) (node (lf 1076488969238724782) (lf 693629113969360904) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1663115) (lf 123154362794024) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 85767678689308) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 8633977046484216512566) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 7969930263337716285448) (lf 3195139) (lf 3195139))) (node (node (lf 3422724115) (lf 1026922978682372154) (lf 3422724115) (lf 3422724115)) (node (lf 12886417590) (lf 105557411594280) (lf 12886417590) (lf 12886417590)) (node (lf 123710025195727) (lf 981894675970048072) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211569) (lf 8191246162823429537812) (lf 3211569) (lf 3211569))) (node (node (lf 86322065875085) (lf 112160655638556) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 102258474123308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 56631493189671) (lf 909801899774525448) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342685) (lf 1044926384021225508) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1335443) (lf 12214951990) (lf 114361557975108) (lf 1335443)) (node (lf 15302172804) (lf 125357748158536) (lf 15302172804) (lf 15302172804)) (node (lf 114362968260748) (lf 1035933474257109044) (lf 114362968260748) (lf 114362968260748)) (node (lf 679987) (lf 7969732104954111623176) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 5771722763) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622121) (lf 6863008536317934354460) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106488855) (lf 981884782378696758) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 1044925282898968588) (lf 3244301) (lf 3244301))) (node (node (lf 10537312403) (lf 1008916276754251848) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 125351036878888) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 1035937873511891016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 792716002353086486) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 14630469672) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 1026920777309929516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 101166210834470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539301) (lf 7674737337554715590692) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074084997) (lf 15436144742) (lf 130857454469230) (lf 11074084997)) (node (lf 26940786663433) (lf 983126) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 119852807929908) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 792708305771692040) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 119852807651335) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 8633941003393546321948) (lf 3691421747) (lf 3691421747)) (node (lf 15034163400) (lf 8265060181606887161914) (lf 15034163400) (lf 15034163400)) (node (lf 3227927) (lf 891789696731430924) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 125353654517846) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557105825) (lf 918839882200645672) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564843680) (lf 1035947767908483158) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227975) (lf 1044953870872805398) (lf 3227975) (lf 3227975))) (node (node (lf 10625612834976808796176) (lf 15435874348) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128107132035271) (lf 1026926274868150316) (lf 128107132035271) (lf 128107132035271)) (node (lf 13355992207350703931434) (lf 6051162634893771505672) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3539313) (lf 127555698212902) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79791760605864921497911300) (lf 981870489734168604) (lf 127557845057604) (lf 79791760605864921497911300)) (node (lf 1053944579064422538) (lf 819740897712603164) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6510223377) (lf 1053968763756265524) (lf 6510223377) (lf 6510223377)) (node (lf 2105533) (lf 972852292208803848) (lf 2105533) (lf 2105533))) (node (node (lf 3288604689) (lf 100061329932299) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680279) (lf 1026906483659030556) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410617757850) (lf 900825486644019264) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 7305658332095684329492) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539877081226) (lf 123154631426144) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 1035940071326973992) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 1008926171352268890) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 792721499911225376) (lf 3178833) (lf 3178833))) (node (node (lf 1008911880453062800) (lf 105565330604086) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979623499) (lf 8053768236) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307833233612) (lf 7674512142180183867400) (lf 130307833233612) (lf 130307833233612)) (node (lf 3416479) (lf 909828291207708714) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105960) (lf 7969885249331675054128) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 109964048269376) (lf 55528357404707) (lf 55528357404707)) (node (lf 51132458688581) (lf 102260353220660) (lf 51132458688581) (lf 51132458688581)) (node (lf 202317522141232) (lf 6493974564656153624584) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 42334217707533) (lf 3490021387) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243495) (lf 1035913683047645212) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 8265060179407863906358) (lf 1728707) (lf 1728707)) (node (lf 3326211) (lf 1044953869933281288) (lf 3326211) (lf 3326211))) (node (node (lf 10403094675) (lf 1053944576715079738) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 119852807585832) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967070927) (lf 1053952271081717832) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 693636810550755350) (lf 3424565) (lf 3424565))) (node (node (lf 103914654638229) (lf 125354795368476) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687899719) (lf 5771788332) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 936825696562053132) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 828759099465662500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 13422911560) (lf 936857586492899398) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 13690912844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 109956934729780) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 828753600028393480) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 128649974349835) (lf 253969) (lf 253969)) (node (lf 3288703017) (lf 8043600157037493141532) (lf 3288703017) (lf 3288703017)) (node (lf 65427317907479) (lf 1008906380142968886) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162383) (lf 828755799320117260) (lf 3162383) (lf 3162383))) (node (node (lf 10256632915856606773254) (lf 112159246434380) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211743) (lf 100061329932328) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944727638820388896) (lf 8412697194487219961932) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440961) (lf 891813891356016662) (lf 3440961) (lf 3440961))) (node (node (lf 6375858207) (lf 15704342568) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 918836583665713196) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 114361558327376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 828755801064947750) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 983051) (lf 972886377069330494) (lf 1105927)) (node (lf 1400875) (lf 128657491050586) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 8053768244) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 8191147077034557440008) (lf 2023607) (lf 2023607))) (node (node (lf 1433759) (lf 123154631229492) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 8265042150715703230492) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 981886979388653626) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 7674737324360576057356) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 9060679766) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197630113) (lf 1026926274868150312) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 1035951066443415638) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 8191102050933888303130) (lf 3490121) (lf 3490121))) (node (node (lf 106113677910173) (lf 12482723892) (lf 106113677910173) (lf 106113677910173)) (node (lf 128106595147913) (lf 981894675969933356) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411962059) (lf 7305541231908302716936) (lf 131407411962059) (lf 131407411962059)) (node (lf 3252619) (lf 936839987327434790) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 1053928083772227612) (lf 1044949476047454278) (lf 900799099506311300)) (node (lf 26941055131661) (lf 85767678656540) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 837769592020877366) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249001695) (lf 972852292208853000) (lf 17249001695) (lf 17249001695))) (node (node (lf 10805715085) (lf 1008906381149601846) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 8486484144393913319452) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 1035933474257289280) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 101165002424340) (lf 3227943) (lf 3227943))) (node (node (lf 51129505521691) (lf 125353654681700) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161600707) (lf 125351037157416) (lf 14161600707) (lf 14161600707)) (node (lf 1603345245797105700) (lf 8634112174264247173210) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3342673) (lf 972878685319921696) (lf 3342673) (lf 3342673))) (node (node (lf 3422855203) (lf 119858981978166) (lf 3422855203) (lf 3422855203)) (node (lf 120410416455883) (lf 1053962166686400556) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960495) (lf 5903633718300100444168) (lf 7449960495) (lf 7449960495)) (node (lf 3539325) (lf 972870983906525226) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 1138732) (lf 1044953872617635888) (lf 1335429)) (node (lf 55528894308389) (lf 125357211287616) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132727140365) (lf 1035930175722176564) (lf 51132727140365) (lf 51132727140365)) (node (lf 974947) (lf 7674566185375712411656) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 102258474057739) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 864776894657495068) (lf 11879702695) (lf 11879702695)) (node (lf 14564352149) (lf 1008906378532274230) (lf 14564352149) (lf 14564352149)) (node (lf 3178761) (lf 6125012663782550487052) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 105558888153099) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 8053424168) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690051153) (lf 8486484168583169130568) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522871) (lf 828752501456273430) (lf 3522871) (lf 3522871))) (node (node (lf 846763051944411276) (lf 360488) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 126450682724396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 101165137092630) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473761) (lf 101166076117028) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409392645) (lf 1138774) (lf 936859785516154954) (lf 1409392645)) (node (lf 127005875364007) (lf 126457528238156) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 1035937872303685684) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 7969741112153366380552) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 81605370723245044590002182) (lf 102263641554996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 7527109337371195686940) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 7379562422871689527354) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 7305703363693911605260) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 1008918476045942860) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732412989545260630046) (lf 1035927976698888232) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490641) (lf 8412724216084984234060) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 891795194289618966) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 12482723884) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 1026922976333217836) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 114357464334404) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539307) (lf 8781442903887011250214) (lf 3539307) (lf 3539307)))) (node (node (node (lf 581639) (lf 85770967089180) (lf 936857579513495620) (lf 581639)) (node (lf 58827831877675) (lf 128657893703776) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 1053962166686400564) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 891813890416492552) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 9060679732) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 918820091662532636) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 8634058113476532584506) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391773) (lf 1044953870201716748) (lf 3391773) (lf 3391773))) (node (node (lf 120407060603027) (lf 1035947767908483083) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620096835744) (lf 918844280247222312) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15504023779) (lf 1053967664244621398) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 828752502127362080) (lf 3260747) (lf 3260747))) (node (node (lf 123705863938193) (lf 704564) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107668906121) (lf 981896874993221676) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071986469458690250) (lf 1044912088490803208) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3449251) (lf 7969885243834116915238) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 9328492584) (lf 8191291228506517274698) (lf 1138699)) (node (lf 1351106279510458404) (lf 1035913683047612444) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709085524113) (lf 8486340043499488362550) (lf 123709085524113) (lf 123709085524113)) (node (lf 17181884654) (lf 7674737322161552801800) (lf 17181884654) (lf 17181884654))) (node (node (lf 11879456905) (lf 1035927976698888203) (lf 11879456905) (lf 11879456905)) (node (lf 828762948696850582) (lf 8486511165991677591580) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12839366271999406604316) (lf 981890279936835648) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3457321) (lf 891794094777942036) (lf 3457321) (lf 3457321))) (node (node (lf 51129505521677) (lf 128652189565034) (lf 51129505521677) (lf 51129505521677)) (node (lf 1017928978064261315) (lf 1008926169741606952) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 130307766132901) (lf 1026943868396666976) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277145) (lf 936836688792551456) (lf 3277145) (lf 3277145))) (node (node (lf 11208532131) (lf 128655075131446) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 1053965465221333036) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503516619794991923246) (lf 828744803935240200) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9060024331) (lf 101166881423408) (lf 9060024331) (lf 9060024331)))))) (node (node (node (node (node (lf 155653) (lf 126452897726475) (lf 127555698294832) (lf 155653)) (node (lf 12013854883) (lf 12482953274) (lf 12013854883) (lf 12013854883)) (node (lf 8634058124478226456714) (lf 918834384642424884) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943791) (lf 7969669054559328321544) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155211) (lf 105557411561483) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 864776894657429532) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 8043681236124437119030) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105537) (lf 7674755336560062316552) (lf 2105537) (lf 2105537))) (node (node (lf 1204243) (lf 918836587625283642) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 3490021416) (lf 12886417590) (lf 12886417590)) (node (lf 105784551419033653416149022) (lf 8265060189303468556360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440941) (lf 999880487445495828) (lf 3440941) (lf 3440941))) (node (node (lf 10478164982626875768844) (lf 102265050841116) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 55530505150469) (lf 1026943867054456872) (lf 55530505150469) (lf 55530505150469)) (node (lf 129757943210148) (lf 891787500862357512) (lf 129757943210148) (lf 129757943210148)) (node (lf 3473755) (lf 7969930276531855818784) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 12214255623) (lf 130854232637502) (lf 1204363)) (node (lf 15302172834) (lf 13422477384) (lf 15302172834) (lf 15302172834)) (node (lf 130305886871693) (lf 981890277923356724) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007667) (lf 828752500516749320) (lf 1007667) (lf 1007667))) (node (node (lf 112710479126669) (lf 112159246352428) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 1008892084880834588) (lf 1450033) (lf 1450033)) (node (lf 1769620) (lf 8265123229802647207990) (lf 1769620) (lf 1769620)) (node (lf 3326217) (lf 7453223273088327909388) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465171) (lf 109956934729735) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816283967642) (lf 5771788328) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332555800609) (lf 8486529204579442917448) (lf 53332555800609) (lf 53332555800609)) (node (lf 3506491) (lf 7305658333195195957270) (lf 3506491) (lf 3506491))) (node (node (lf 4228128799) (lf 13422362664) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 100061329932332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 127554355683364) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424613) (lf 127555698196516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 15033524320) (lf 127557845844056) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 15301640278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1026932871938015284) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 7305676339897124077576) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 5771788295) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 8043645193033766928412) (lf 105564995960976) (lf 105564995960976)) (node (lf 1549291054346977352) (lf 8412616119798322495546) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3277077) (lf 909828289194442764) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 123154362794070) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 981886979388424232) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564909264) (lf 1053954471044661324) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3342661) (lf 7969885235038023893014) (lf 3342661) (lf 3342661))) (node (node (lf 35736342732817) (lf 14630469676) (lf 35736342732817) (lf 35736342732817)) (node (lf 12101460469257547055112) (lf 105558888153132) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13355992209000575549514) (lf 5460866824533992112136) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3441009) (lf 936849888703545382) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1122313) (lf 918820094950866972) (lf 972891874627551300) (lf 1122313)) (node (lf 129205167022243) (lf 15704457322) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510223437) (lf 123153356161076) (lf 6510223437) (lf 6510223437)) (node (lf 1007709) (lf 127555697967112) (lf 1007709) (lf 1007709))) (node (node (lf 2214731785) (lf 918834388602028086) (lf 2214731785) (lf 2214731785)) (node (lf 11363716796102272647188) (lf 8633995046589074866204) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122060489244874) (lf 7527172407557188288576) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178785) (lf 7305631310497920057364) (lf 3178785) (lf 3178785))) (node (node (lf 8043492070650799079562) (lf 1035951066443415563) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 981896874993221672) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 8412724223781565628506) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 7674593220167616217120) (lf 3457357) (lf 3457357))) (node (node (lf 1008911880453079196) (lf 15704342580) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1663051) (lf 123151745466412) (lf 1663051) (lf 1663051)) (node (lf 15906726117) (lf 828743704423596040) (lf 15906726117) (lf 15906726117)) (node (lf 3219847) (lf 828759099868315690) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 10469212171) (lf 936845484885573680) (lf 286731)) (node (lf 8338730055520019054755) (lf 126456320278586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 1026920777309929524) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 7305604282303086018568) (lf 7449747505) (lf 7449747505))) (node (node (lf 1155085) (lf 125351036780555) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 981870486713892892) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 900819989085880374) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 8191291192222633558024) (lf 3227907) (lf 3227907))) (node (node (lf 5570207763) (lf 1035930177937129530) (lf 5570207763) (lf 5570207763)) (node (lf 1573049) (lf 109955994976296) (lf 1573049) (lf 1573049)) (node (lf 15101321435) (lf 1008916274136924232) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 1044943975133790228) (lf 3309873) (lf 3309873))) (node (node (lf 103914386186389) (lf 10469687324) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 105557411659820) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 127552476585992) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162463) (lf 828755800930730020) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597587) (lf 12483354682) (lf 118759604551748) (lf 1597587)) (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697804) (lf 1053947873035026484) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111830139851395718072385586) (lf 1044925282630533128) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918813498284261508) (lf 123154362794028) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719401) (lf 7379517370382741323804) (lf 3288719401) (lf 3288719401)) (node (lf 52232641470487) (lf 8412724203990356328502) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260685) (lf 828753600296828940) (lf 3260685) (lf 3260685))) (node (node (lf 10537312389) (lf 1035937872303685643) (lf 10537312389) (lf 10537312389)) (node (lf 105565801365660) (lf 126450682724392) (lf 105565801365660) (lf 105565801365660)) (node (lf 12986944728738600517664) (lf 981896874993303628) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309887) (lf 7305703369191469744150) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 15033172008) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1053942375476805676) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 127554489901094) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359079) (lf 7969885242734605287460) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 15704580202) (lf 108856349327422) (lf 10000375941)) (node (lf 26940786647049) (lf 123159932829786) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 123151745466420) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 7305703361494888349704) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 119855827861556) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 7527172387765978988572) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 8412634134196832010298) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 891789696731480076) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 126450683002891) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288670369) (lf 105558888153128) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214162190496) (lf 1053962166686400598) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3260743) (lf 828752501724708890) (lf 3260743) (lf 3260743))) (node (node (lf 10625756950164884652048) (lf 15704342572) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912455614601) (lf 105561169854508) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407546245323) (lf 6272523563778688778248) (lf 131407546245323) (lf 131407546245323)) (node (lf 3359091) (lf 1071957877524906022) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205152082650513412) (lf 981870490002604060) (lf 7674755370644922777670) (lf 9740205152082650513412)) (node (lf 1053944578863022218) (lf 864776894657396764) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 101553310987325458780586000) (lf 128650914381876) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941693) (lf 891787497708224520) (lf 1941693) (lf 1941693))) (node (node (lf 5436088337) (lf 100064886964278) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 1035913683047989276) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 8043699256020504772672) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227941) (lf 7674593213570546450452) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 1035953265466703883) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 1053954470104891432) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 8486529214475047567450) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 7305703374689027883040) (lf 3211601) (lf 3211601))) (node (node (lf 1335331) (lf 109963377180726) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1008926169741606956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7969660047360073564168) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 972878685991010346) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 327691) (lf 1044943977012838448) (lf 1106053)) (node (lf 55528894275619) (lf 112163071557696) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 981886979388424244) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696717360) (lf 828750301493461000) (lf 24696717360) (lf 24696717360))) (node (node (lf 42334217674757) (lf 100064618266668) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449468967) (lf 1053928081825562652) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 8412634131997808754742) (lf 1728659) (lf 1728659)) (node (lf 3449251) (lf 5682272791614206427148) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 918839882200645639) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 123151745122344) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070879) (lf 109959216545864) (lf 14967070879) (lf 14967070879)) (node (lf 3473717) (lf 7305604289999667413014) (lf 3473717) (lf 3473717))) (node (node (lf 103914386137229) (lf 126454307012636) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687883331) (lf 119852807651372) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 127552745070604) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342687) (lf 7305703376888051138596) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 13690830855) (lf 972886383511928902) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 119860458373196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 981894675969933364) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 747672309497905160) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 9060679724) (lf 385041) (lf 385041)) (node (lf 4362477613) (lf 8264961085922410414108) (lf 4362477613) (lf 4362477613)) (node (lf 65426780905495) (lf 8486529194683838267446) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211535) (lf 7969759128750899150860) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044682629126) (lf 112159514869836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576148527) (lf 981884780365135912) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179345) (lf 8486484170782192386124) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473729) (lf 972878684648833046) (lf 3473729) (lf 3473729))) (node (node (lf 10805829787) (lf 983080) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 102260353220652) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608659657) (lf 118759604838488) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441003) (lf 828759099599880230) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 1138808) (lf 127556636950590) (lf 73735)) (node (lf 32438747504683) (lf 14630715482) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 1008926169741606964) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 1044931879700398088) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695903) (lf 125351036878855) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 8412616103305648078876) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961290) (lf 1035930175722405946) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195163) (lf 7969885229540465754124) (lf 3195163) (lf 3195163))) (node (node (lf 102815008792731) (lf 1008926169741606919) (lf 102815008792731) (lf 102815008792731)) (node (lf 869298094524989600) (lf 1035933474257109032) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6778806339) (lf 1053965465221333078) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 828755800259641370) (lf 3162443) (lf 3162443))) (node (node (lf 123705863954589) (lf 12885426228) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107668971721) (lf 1008916274136809516) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407411962027) (lf 7674476113383164837896) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375481) (lf 972868784883269670) (lf 3375481) (lf 3375481)))) (node (node (node (lf 900799099506311300) (lf 1053928084040663068) (lf 8781587036667273412678) (lf 900799099506311300)) (node (lf 24741897609229) (lf 981870486713860124) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556937) (lf 8043618185729653817398) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936159) (lf 999873890375729160) (lf 17248936159) (lf 17248936159))) (node (node (lf 11879456909) (lf 1008906381418037302) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 8634058096983858167836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 8265123235300205346880) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 891813891221798932) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 1053968763756265483) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 126450683002920) (lf 15235342531) (lf 15235342531)) (node (lf 13134604253569890156580) (lf 1035947769116541018) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277139) (lf 127555698163744) (lf 3277139) (lf 3277139))) (node (node (lf 2886000675) (lf 123157516910646) (lf 2886000675) (lf 2886000675)) (node (lf 129206509478091) (lf 119854821228588) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449927759) (lf 6051207670890045292552) (lf 7449927759) (lf 7449927759)) (node (lf 3383707) (lf 7674737340853250474026) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 425991) (lf 1071984266475061296) (lf 1597573)) (node (lf 55528894341157) (lf 126456722931776) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249052440094493458444) (lf 1053944574500094004) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 974931) (lf 7969714090555602108424) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 102263909990444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 900805692213329948) (lf 16040468655) (lf 16040468655)) (node (lf 1769682) (lf 1026920777310191670) (lf 1769682) (lf 1769682)) (node (lf 3211529) (lf 828747003226963980) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 981890281211904064) (lf 14161207443) (lf 14161207443)) (node (lf 103366643826858) (lf 100059182432296) (lf 103366643826858) (lf 103366643826858)) (node (lf 53332690018385) (lf 8634058121173113978952) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 738672806824542230) (lf 3359035) (lf 3359035))) (node (node (lf 846764701413179532) (lf 426024) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 98531217821735768159698950) (lf 128649974415404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 765696606900404250) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 101166076166180) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 14630469639) (lf 972888582535184458) (lf 2483134469)) (node (lf 819750800901554310) (lf 128656551526476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 109959216431156) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 8191102041038283653128) (lf 991349) (lf 991349))) (node (node (lf 1187979) (lf 105557411659787) (lf 1187979) (lf 1187979)) (node (lf 105564995960976) (lf 8043618171436002656284) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287348809) (lf 8043645209526441345082) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 7969786150348663422988) (lf 3326223) (lf 3326223))) (node (node (lf 86871553228934) (lf 1035940071326973963) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 1053942375476805672) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 8486511192379956658252) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178821) (lf 936831191234412566) (lf 3178821) (lf 3178821))) (node (node (lf 14966579355) (lf 12885426220) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 1035930175722176556) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638249672) (lf 122053643190340) (lf 15638249672) (lf 15638249672)) (node (lf 3285391) (lf 101166210334758) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 85765396856843) (lf 972886377069330500) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 15033368672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 119854821228596) (lf 1712209) (lf 1712209)) (node (lf 206716307144792) (lf 909828288926007304) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1140957193) (lf 9329115188) (lf 1140957193) (lf 1140957193)) (node (lf 837769598262853778) (lf 8043699236229295472668) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825607806998102042) (lf 981886981401952314) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3440925) (lf 675621312529612820) (lf 3440925) (lf 3440925))) (node (node (lf 120409073885339) (lf 1053962168901124186) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027619828400288) (lf 109956934729768) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772459235) (lf 125352379449430) (lf 15772459235) (lf 15772459235)) (node (lf 3342667) (lf 7305649331493499338784) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454621) (lf 14630469684) (lf 123708011454621) (lf 123708011454621)) (node (lf 972891882211819656) (lf 1008918473160097836) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1071986469458690218) (lf 5534689829625983565832) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3473785) (lf 1044943976341749798) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 3489988619) (lf 1044953874362466378) (lf 106507)) (node (lf 1351106279510458380) (lf 1053928081825529884) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1008921229322191048) (lf 8633913996089433210934) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17181884638) (lf 7969885227341442498568) (lf 17181884638) (lf 17181884638))) (node (node (lf 14026940553) (lf 1053942377423388726) (lf 14026940553) (lf 14026940553)) (node (lf 1107986675685277862) (lf 8634085118581622439964) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826911) (lf 8412724209487914467392) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 936830091722735636) (lf 3195179) (lf 3195179))) (node (node (lf 51129237020685) (lf 10469310492) (lf 51129237020685) (lf 51129237020685)) (node (lf 55530236715075) (lf 1026940568519524392) (lf 55530236715075) (lf 55530236715075)) (node (lf 129757943210210) (lf 8634112177562782056544) (lf 129757943210210) (lf 129757943210210)) (node (lf 3342681) (lf 972865486348386336) (lf 3342681) (lf 3342681))) (node (node (lf 11476967587) (lf 12214796342) (lf 11476967587) (lf 11476967587)) (node (lf 129207314800843) (lf 123153356161068) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 675614715459846152) (lf 16040943847) (lf 16040943847)) (node (lf 9060122635) (lf 101166881472560) (lf 9060122635) (lf 9060122635)))))) (node (node (node (node (node (lf 286725) (lf 9329115143) (lf 1071957878195994672) (lf 286725)) (node (lf 15235080355) (lf 119859250413626) (lf 15235080355) (lf 15235080355)) (node (lf 8634058123378647646346) (lf 100061329932340) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 8191029983444245594120) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 9060401192) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 900805692213264412) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229187940496) (lf 8265042165009354391606) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248821441) (lf 7969903241739952013320) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 102263641784378) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 100059182366760) (lf 12886417590) (lf 12886417590)) (node (lf 12913153249393756454942) (lf 8412634141893413404744) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 7674737328758622568468) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397525) (lf 105563585773596) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953940561512800755778) (lf 1053965465221333032) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892455) (lf 891787501265010696) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 828753601907441700) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 12214919222) (lf 108863999754308) (lf 1335435)) (node (lf 125355399856260) (lf 119860189937736) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323533) (lf 1008911876090232884) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 738665110243147784) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 112159514787884) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189365801) (lf 1026906483658752028) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232775721031) (lf 8412697182392592056374) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 7674584201973245181964) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931262867980292) (lf 109956934729739) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559227) (lf 119852807651368) (lf 12953559227) (lf 12953559227)) (node (lf 53332555735073) (lf 8634103157169387765832) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522875) (lf 828755799991205910) (lf 3522875) (lf 3522875))) (node (node (lf 6375612447) (lf 13690830888) (lf 6375612447) (lf 6375612447)) (node (lf 1035937878814244998) (lf 981884780365135916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 792724802137096230) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 891802890871013412) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9463472261) (lf 15301927012) (lf 1071975470918910040) (lf 9463472261)) (node (lf 26940786663461) (lf 15435874390) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 1035940071326974004) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 8191120055436793167880) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 9060401204) (lf 1302667) (lf 1302667)) (node (lf 12886352016) (lf 8265006121918684200988) (lf 12886352016) (lf 12886352016)) (node (lf 1549304248486510664) (lf 900822188109135930) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162391) (lf 936849886958714892) (lf 3162391) (lf 3162391))) (node (node (lf 50029725442067) (lf 125353386082390) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115557171377) (lf 1026922976333217832) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976446263456) (lf 1008926169741606998) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293661) (lf 15033172012) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460473106039095304) (lf 981890277923356716) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13355992209000575549482) (lf 5534653800828964536328) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3457393) (lf 972878685722574886) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740061023700435124228) (lf 918820095219302428) (lf 999913472794427460) (lf 9740061023700435124228)) (node (lf 837765199679471754) (lf 85764860084252) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223433) (lf 1053967664244621364) (lf 6510223433) (lf 6510223433)) (node (lf 208915397509212) (lf 1071957875511640072) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 3288473609) (lf 918834388870463542) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461588500) (lf 981870486714236956) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122060489244826) (lf 900825484362317888) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211553) (lf 7674566191972782178324) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539944263818) (lf 1053965467167572064) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5570601027) (lf 1008918473160097832) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 8486511200076538052698) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 1044926383752790048) (lf 3490125) (lf 3490125))) (node (node (lf 8265006124671624773776) (lf 983092) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 50033081294923) (lf 125351037157420) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726093) (lf 666607516205088776) (lf 15906726093) (lf 15906726093)) (node (lf 3375485) (lf 7969786166841337839658) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 10470121500) (lf 972874282441408560) (lf 286739)) (node (lf 1351717) (lf 128655343566906) (lf 1351717) (lf 1351717)) (node (lf 51132727140427) (lf 864793387331960884) (lf 51132727140427) (lf 51132727140427)) (node (lf 24696963152) (lf 7453178234893030866952) (lf 24696963152) (lf 24696963152))) (node (node (lf 24740957921293) (lf 126450682626059) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243499) (lf 1008892084880769052) (lf 4228243499) (lf 4228243499)) (node (lf 12470404365078690807826) (lf 918834385313693750) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3260675) (lf 1044949471886704648) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 1035930175722176523) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 112155286667304) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 1026930672914841672) (lf 15101321423) (lf 15101321423)) (node (lf 3375413) (lf 7969930269934786052116) (lf 3375413) (lf 3375413))) (node (node (lf 103914386186381) (lf 119857237147676) (lf 103914386186381) (lf 103914386186381)) (node (lf 47833655337027) (lf 109955995041836) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 127552476635144) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211615) (lf 7969759141945038684196) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597603) (lf 12886007872) (lf 122058139484228) (lf 1597603)) (node (lf 56628003282983) (lf 128656283091016) (lf 56628003282983) (lf 56628003282983)) (node (lf 129756131049612) (lf 105561169854516) (lf 129756131049612) (lf 129756131049612)) (node (lf 2023651) (lf 6272640657369000624136) (lf 2023651) (lf 2023651))) (node (node (lf 918820095555379338) (lf 125351036813323) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4362477615) (lf 7527091322972686172188) (lf 4362477615) (lf 4362477615)) (node (lf 47834326425623) (lf 8486511180285328752694) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 7305658327697637818380) (lf 3293453) (lf 3293453))) (node (node (lf 85771907383428) (lf 109960223457352) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244535) (lf 900819985864507432) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600452128) (lf 1035940071327055948) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 101165136592918) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 15301640232) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 100063611633708) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 936845487771353136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457383) (lf 1044943976207532068) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 983047) (lf 118753161936958) (lf 11074117765)) (node (lf 1333091880732508196) (lf 125358956118106) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040730831) (lf 125351037157428) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 7674638242969750470664) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 119852807651339) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 900805693153017884) (lf 3557187603) (lf 3557187603)) (node (lf 51133398212635) (lf 8486421110491804434490) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 936825693676273676) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 128651921014870) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 981890277923356712) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 119854821228630) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 1044925283838492698) (lf 3342663) (lf 3342663))) (node (node (lf 87046201075363972919820304) (lf 983084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128107668906183) (lf 918844280247222316) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407546245291) (lf 828739306377019400) (lf 131407546245291) (lf 131407546245291)) (node (lf 3391859) (lf 127554489401382) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205152083120300038) (lf 1035913685262712860) (lf 8191264204709729747014) (lf 9740205152083120300038)) (node (lf 8633913991695749628042) (lf 900805692213231644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858317001) (lf 7379535399074901999670) (lf 114912858317001) (lf 114912858317001)) (node (lf 17181802684) (lf 909801896486141960) (lf 17181802684) (lf 17181802684))) (node (node (lf 5436219409) (lf 981884783385329718) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 8265123215508996046876) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321755) (lf 8265060184905422045248) (lf 6510321755) (lf 6510321755)) (node (lf 3162407) (lf 7969741118750436147220) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236565) (lf 1053967664244621323) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644359235) (lf 112158239719464) (lf 6644359235) (lf 6644359235)) (node (lf 55531981545509) (lf 8634103167064992415834) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244369) (lf 101165807730720) (lf 3244369) (lf 3244369))) (node (node (lf 2617548835) (lf 112162400469046) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 1026940568519524396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960551) (lf 8191020976244990836744) (lf 7449960551) (lf 7449960551)) (node (lf 3473789) (lf 127555698245674) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 1105964) (lf 8781541988576371720240) (lf 1138821)) (node (lf 29140078370853) (lf 119859653066816) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140421) (lf 1008908577555300404) (lf 51132727140421) (lf 51132727140421)) (node (lf 958563) (lf 720650711733633032) (lf 958563) (lf 958563))) (node (node (lf 42334217805837) (lf 100059182366731) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 819740897712701468) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 918834387595395126) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 675616914483101708) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 918839886160166976) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 125351036813352) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008928926708908190) (lf 8265123239698251857992) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 720658408315027478) (lf 3522869) (lf 3522869))) (node (node (lf 846764701413228692) (lf 128653330300956) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98530627489893313900199942) (lf 123151745187884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 936830094205911060) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408225) (lf 7969786163542802956324) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 13691314252) (lf 999907981276201030) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 123158993305676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1008916274136809524) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7305658325498614562824) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 9329115180) (lf 385055) (lf 385055)) (node (lf 4362477609) (lf 8412535038512355262492) (lf 4362477609) (lf 4362477609)) (node (lf 103367511432038939215151174) (lf 1035927977907241014) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 1044928581433901068) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044239291965446) (lf 981896878013235276) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576148511) (lf 1008906378532012072) (lf 34638576148511) (lf 34638576148511)) (node (lf 141302345490649) (lf 8634058123372137234508) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506497) (lf 999900282413105174) (lf 3506497) (lf 3506497))) (node (node (lf 10805829783) (lf 426028) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 981886979388424236) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 122058139721822) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457387) (lf 7305703377987562766374) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 85770967023644) (lf 972891874627551294) (lf 188423)) (node (lf 32438613270563) (lf 125359358771296) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966972615) (lf 1026940568519524404) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583256) (lf 101164197068808) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695919) (lf 125351036878859) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 8633977032190565351452) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 8265123232001670463546) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 8191246158425383026700) (lf 3244315) (lf 3244315))) (node (node (lf 120407194837147) (lf 1008926172627337306) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620096901296) (lf 1053947873035026472) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181492323) (lf 123153356161110) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 127555698114586) (lf 3195211) (lf 3195211))) (node (node (lf 123708011454623) (lf 13422362676) (lf 123708011454623) (lf 123708011454623)) (node (lf 119311039013001) (lf 109959216431148) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407411765419) (lf 7969624018563054534664) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408249) (lf 999890383050145830) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109960357789828) (lf 85771236081692) (lf 8191327255104513048646) (lf 109960357789828)) (node (lf 26941055082509) (lf 1008892084880736284) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724066449) (lf 8264979114614571089974) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577847519) (lf 127552476184584) (lf 16577847519) (lf 16577847519))) (node (node (lf 14026940557) (lf 1026920779659116598) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 981870488727535644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321693) (lf 8412697187890150195264) (lf 6510321693) (lf 6510321693)) (node (lf 3408169) (lf 936849887495585812) (lf 3408169) (lf 3408169))) (node (node (lf 18143888187405) (lf 126451891093515) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 128649974693928) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 1053962167626055770) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359063) (lf 127554086748192) (lf 3359063) (lf 3359063))) (node (node (lf 3422871587) (lf 125356540198966) (lf 3422871587) (lf 3422871587)) (node (lf 120410282221763) (lf 1026943867054456876) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449927727) (lf 6124994647185017716744) (lf 7449927727) (lf 7449927727)) (node (lf 1105931) (lf 1044943976610185258) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 1204359) (lf 1105972) (lf 108863999754302) (lf 1204359)) (node (lf 55528894275589) (lf 128655746220096) (lf 55528894275589) (lf 55528894275589)) (node (lf 12249052438445024641036) (lf 900825483422728244) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 974899) (lf 8191075019440519381000) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136398098442) (lf 105557411594251) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 918820090991247388) (lf 11745452199) (lf 11745452199)) (node (lf 14497235092) (lf 1035927976699150390) (lf 14497235092) (lf 14497235092)) (node (lf 3227913) (lf 693631312589963276) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 1008911878707740736) (lf 12013756563) (lf 12013756563)) (node (lf 103366643826842) (lf 102258474123304) (lf 103366643826842) (lf 103366643826842)) (node (lf 53332690018337) (lf 981894677983346760) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 6494001593950499291158) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 12214255656) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 8053489708) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805324288199) (lf 909811795379175450) (lf 135805324288199) (lf 135805324288199)) (node (lf 3514795) (lf 891813892295540772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 14630838362) (lf 127556906319946) (lf 4630618117)) (node (lf 1035923583015338118) (lf 13691191372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 112155958018100) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 1044926382142177288) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 109960223064116) (lf 1187975) (lf 1187975)) (node (lf 12886352046) (lf 8264979100320919928860) (lf 12886352046) (lf 12886352046)) (node (lf 66526963769431) (lf 900822185827434554) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 1044931879968833548) (lf 3178773) (lf 3178773))) (node (node (lf 100065692762246) (lf 112159515148364) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356162593) (lf 864793387331960872) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345441489) (lf 8634085144969901506636) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195205) (lf 972859988790247446) (lf 3195205) (lf 3195205))) (node (node (lf 14966579351) (lf 13422362668) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 1053944574500093996) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638233288) (lf 122054045843524) (lf 15638233288) (lf 15638233288)) (node (lf 3342703) (lf 101166210383910) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1237127) (lf 819740903148535836) (lf 999907975236206660) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 128658162139236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465225) (lf 1026943867054456884) (lf 5436465225) (lf 5436465225)) (node (lf 1007723) (lf 936849886690279432) (lf 1007723) (lf 1007723))) (node (node (lf 2214731789) (lf 837769595309211702) (lf 2214731789) (lf 2214731789)) (node (lf 29140480991253) (lf 8265060165114212745244) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066955) (lf 8486511182484352008250) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473693) (lf 7305586274501646270484) (lf 3473693) (lf 3473693))) (node (node (lf 120409073901723) (lf 119856096542810) (lf 120409073901723) (lf 120409073901723)) (node (lf 9445602263833815416992) (lf 981894675969933352) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789635) (lf 1053968763756265558) (lf 15369789635) (lf 15369789635)) (node (lf 3375437) (lf 828753601639006240) (lf 3375437) (lf 3375437))) (node (node (lf 123708011454609) (lf 15033172020) (lf 123708011454609) (lf 123708011454609)) (node (lf 1044949476249747592) (lf 1026932871938015276) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071986469458493610) (lf 5903624711100845686792) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3506553) (lf 7969930279830390702118) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221195) (lf 102258474024971) (lf 8191327260602071187536) (lf 221195)) (node (lf 1351104630041640972) (lf 85765396987932) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8265082710607389065360) (lf 8043645207327418089526) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17181819102) (lf 8191246156226359771144) (lf 17181819102) (lf 17181819102))) (node (node (lf 11879587985) (lf 1053942375476805643) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685277846) (lf 8486529180390187106332) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332690034775) (lf 8634085138372831739968) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 972858889278570516) (lf 3244331) (lf 3244331))) (node (node (lf 10478164982626875818004) (lf 10469343260) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 55530505150531) (lf 1035947767908483112) (lf 55530505150531) (lf 55530505150531)) (node (lf 1062977070778040484) (lf 1053965466160939104) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359067) (lf 999887084515262496) (lf 3359067) (lf 3359067))) (node (node (lf 12013838499) (lf 105565599039546) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 128650914381868) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 7305586267904576503816) (lf 131407411994831) (lf 131407411994831)) (node (lf 102263641554955) (lf 891813893100847152) (lf 102263641554955) (lf 102263641554955)))))))
set_option maxRecDepth 524288 in
private def p33857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53a8a9c56900611e4e38a87078f921c1a385c0e722a50d461a8866f0e0317a4113414180be050237ec0f30153021405446af84be1bf438087e50f261c2c35782bb01320cf48dc50c58a7a43128e7c04701e21e328bbd17706754476026812e8e5b06e429c81e28757018c1d5435d8f261cb21aac35d0cd60d523aec72f0eb9438602590e08da71f8c36946f5850e038488e82730de9473603e80e104ee00f404c51cb820e04ca8e4c21b2135428604490a0a38f0174025807489a7134c26790a48d73115c2d940bb8d7202ea8e2c103089a03628e1c4b11a5945268a4809ca3830a7416246c58f7a1b128dfc0f7033946f63a3869aa3771f2c39d8739068946e60b681e0a36f102c24047578fca1d5a8dac08905320362202c08b080944e605d9139026910260458408a367018414d80d8a3630ef423651ad835601fc8d651af818a035c160512385de448a8d6c10f05de45628d5c64f214946968d28408a35300cc04e51a780aa0edc1cc51a5804603628d1c54109091af635e80baa343015409a519f8182034c16051998d3e1dba359c6b3017508ae1158234a2ef466405d47cf8fd61f3c31646f5813245dc37a519d80a204ba8cdc055049200dc033514181ca092c143912380aa45043c986f50466003c0039122a283015435186cf2281466635c872b8f7a1caa893c0bb224e07428cbc6cb0dad44b600980bb225a1a2a8cac111232504fe02f813ea327017c0df813ca323017c08891908e831f4c3a05191836e04f23a7c72f0e9d45268a480baa31f013c8c6c1fd04451ad635a80baa25f0c4405d912f029d457e01a805501ca05bc034915f024d462e8ba8344a313456c0e5518780aa037404c8069230b1a7c355518389de122c27f84d6a24b034c892425d810209728c0c24f0df61f728bfc113033945f615883448e3f1fac38f46c78d8e1f8c35f8128a2f71dcc39786b0a2f31c048bbc7930d5d451604280f5228945d63ec8732a2e719648b8c6670fae1fac3f4516f8e2a1bee3e486faa23702ec88d8068a2db03040668070a2d7017c088813ea2d3121c29647818fd61e028b3c3cb09011f663ed87d88d771aec05d51658c820b34171516383ba0d6a8b0c2cd05c144660799118a2bf1b043f2869ca2bb113c06c514781e2451a86fc04b21bd1bce3e986f2a2b71ba434fc7d30d3d454e02c824b22a5456602b80bb227204e238ec7f50e39455e080854103d1455632082e1221619628a9c03500cd1aa63f286a8a14b18b433390a50f99451602780a88de3020402c81f5228a097c37887e50df945460ee835ea29f01648a2514d834205c48a5c0bb0136452635987e30d4d451e042804701512a4e5498aa9043a2bfa35bc6b701751d2e3e9874aa28b07d411a5143821e1c328a0c067000a04ca038c04900e144fe045913d8892036289dd13901751c3638680ba8d971f4c36551398d961f4c35b470d8d721b3409946918d221c3288cc0850322446289bc7e30d8d44d603391338176446e88d869a8db31ef436c5131835204ca377c7e30ddd1b563f286d48e8f1f8c3a3512f8daa44b63f286b48eb71b643de875aa2571b940e6512981d6072c05d9127a2361b920b3c08702cd449606082bc8277044409d51238266019c36387e30d3544863f286c0a193022c864511f8d221bd23d9c7eb0f6508ae37a80bb0d221aea112c225003608aa0b5c08702d544760fa823282d704640b5511b8fc61aca88cc04d015101de02e80768f8f184434bc6970f8d445e00e9115805e088a3f3c7e70ccd444e4e184c1137d43fe22e84288e37021c0b546998d321c6a103d0ff0e39081610282070c7543be19590eea2230294218510f8c8a195a886c14902fd43f687e871ca2171f5c388c7eb0e214426248849c8d2b1f6434a87330681441e3258393096d4416248849ea207433401847198fea1c62880c1c7068543fe3fa870ea19f0b8c389c667219e1c4a3e8c7d10c591dfe3fa877ea1fb1fd43ea50fb83ba153287cc62d0f061f6c3e847778fea1dda87bc31f06420b6413450f58dba43ce3ed8712a1e3082c1508268a1df07640528198a1db0a7c13450eb8bd210a2874c5e707f610a23ccc6570a56121e3ec87db0f3111f623e80c5090d439e0ff81fd064543960fe8266a1c7115c86150e180ba03ec03850df80ba0f6c03b50b386e242ca86ec08b08a20dc420450db8182031428b50d9837e145a1d1c063074501ce02e80f900e5435e3a686cd8f7a1b3286ac3a50b2f165c2cf863aa1a7032c0688030a1a3199c3d290cf8fb61fb2866c1ff040218ea865c06308a20e8a864c4530811431e02e810107ae01ca862c44d218706e428b50c181f21e3602e807083d71f8c3c641e583d603040f250bf8a7a42f62268484a17703fc85cc34d058942de23687470fc61daa85ac6510b6d42ce0458451080142c629d866ea15f199c1a087e90fd61cc2856c32b0cdd42ae278866107d642a626a90a78cce1dfc852c7f50fcd428e2e790a1854209aa84fc20304cd427633083eb0b91426e31e86590ae642663eb87a38fd61e8a84bc27b212b199c38387c90fdd424e33084f107d6136a239c47308f60362848c12102c9196e31e86490cb5423e24984950061423615a8614a117198c168832f06254226101829f0489421e277866109fe122c26a5085856a09ea32bc63d0cad) (ReplayFast.packedGroup 6 0x49be30b926d864e19ba935c64111b149a63b28784a4cf243c46c9263859a0c5a3ddc1fd04d1185e3dd92630c2e498449e85e70bd225d4932896ca4c3020c03e92588c2f020c040876524c225b42f289750cbe172c30b8788a4c31da4384807d0102498445852658106020492852638f76020c03e87b90f621d9c92d85e70bd225d44b6865f0c7e1e223ddc08300fa020427a893d0bce17a4458897512da154c2e587bb0e12498613f8219111d497e3ec87b4a4bb45c432b525b927a4966232841ca4af01fc03e8180a4ab0ca492a84f710e1495603f807d065221c40c0c1c70301494e8c187830fb2195a928c5530b95003635b800d0469493e04280f301b1493616e924b8032088a877d0ef065603640428198a49319b421446ed82021bb2923c177013149162b185daa487038420a803f0139490601c83b3073246f4034523fa01e404c1df900aa01f0ecc1dc900ea47b011c055523b853a113c3055239837604640b1523789c242428fdc09923f6073291ac1af05de04ca919c113036a061c0b1523181c600fc20c809ca3eb17948fa522f8582035c24045438a8619ba8a9c3d700f141ee08182c0a0df15ac8a945a58b4a10e4221906c8b4b41ec21b906e8b4700b408a81170756168c2d2863aa25f1244275437586ea0dcc31d435381020a3c897434b858e0d4c1a5866ea45b43040db8019027948ae0b680a8a45306dc09e522787a201d2912c1030589488e0b881caa44310e4359521f80a248763d2802b025d486e1a3866ea43300cc1de841900d2485e8c2809aa42b179c2f052138c0619e2908c0fb21a9483e00c878ca41b15742be520b89de1dd2904c29d0581481e1888338a40b0f3403a520381a60782376c53d03cd097e18881ab029d08860f8825f0dda0882900c52908d947fe1b18396a3fb073404d91fb8d521b9a8fcc457075547de22b83a8a3eb15742f051f3a2b607328f8c457074545e613a9178a3df00cc03351ed859a0c4a8f5c419013547a622583a2a3cf0b843888731068147962cd83aaa3c7112c23f51e18e3a1f9a8efc5870b7908062f38200827312c409c512b8d6644aa873d0e70445457e8af81cca32f04d48cb8150a3bb1b1434751db8042088a357c0e7050a020413980330d5d476602680a8a3af0c3c0a751d5a19a08a28e5c69f00d51b0601a86c0a36318b438751ad86c60e62100c223040217828d4c76b08d9469e2f3866ea2bf457c37451a18d8201a28bcc03d03e202648bc825ea30f1aac8afc6c3025145363338739068545260d686b28ddb1bb437f514181f24356024878c8feb1f343ce852a8fe71d9c3e647f1822204f2180c3ad09950bee17d863306011ca634f87288deb01f437a47ef80fa4522115c05904551fb606f914c8fd7018c86a47e981d246c23f2c29323591f8e084915e8fb701f48c347d38346472a3e8c1a323411f260d191408f7f10dc8d347b780fa46a2378c28d0de11e96028822280d70154035406780aa019a036c05500d901a602a806880df015403745c98cbe17222e5c65f0b95171e32f85c68b8b197c2e244dd8cc2137226cc66109b1135633084d48aeb18fc2ba414f80fe053a119c0590465027603e809c814301f4050425f8102097a0a8c07f02a1054e03f81528737016c1cd439980b60e6204cc07d01310fbe04183ee872f016c1cb439d80b60e7211bc059046d08d602c82348273015c09c413580ae04d209bc057026d04ce02b813287db020c1f6409b80fa026a04fc07d013d0b9632082e485c7190417142e78c820b9a170c64105c1196631e86588627198c18944db8cc2136a26bc66109ad0c5e3318316862b198c18a465d8c7a19722b8c63f0ae115ce31f857280e3017c038479f8fb61f4237cc7db0df11e2e3ed87a48ec31fac3c547558fd61d82381c7eb0e051b6e3f586da8d1b1f4c34646ed8fa61bb2361c7d30d851ace3f186b28d131f8c344473b8fc61d5239cc73b0e711c9e39d87268e2f1cec38b47098e761c22371c73b0dc51e763cf879c8f0f1e7c3c347678f3e1d9a3a9c79f0ea51b863cf86e08f631f243db47af8f921eba3b2c7c90ec91d463e487508f4f1f243d3462d8fea18b23d6c7f50f611cbe3fa87ac8d271cbc34947bd8e5e1efa3cac72f0f291df6397877c8ee71cbc3b947458e5e1d12247c7bd091d1e463de87908ef71ef43bd46eb8f7a1baa345c7e50d151cfe3f2873e8ccf1fcc33347cd8fe2199a3c5c7e90ccd1e263f786668eeb1fb4333462d8f9a18b227dc78909f51a4e3c584fa891f1dd424740138d26004a347c68f00251a3634680128d171a2c00946898d12004a898c10f00ae44c28dcc1a1237145863209160a30719848c150f1811243c2876c08921d9439604490e4a17f040485f440181161002058c085016102b604280ac847b018411e44038116100a203c08b080d0916030824484830184120423f80c208fa121c061048509be044826e84cf02241334269811209a2135c08904d5427e044909e84db022413650a38112428a1d2c0630749050e02f814280f3017403c40ab810a02aa057c085015d04f602f813c80eb017403a5091810e42420b2c08702c9058e043816282d3021c0b443a780c60e9a1d4c0630751432e1b890caa113018484451d38d0619ba360c69d0fca1b0409451d18bd219ba09dc05f027546e603f810902de)) (q (ReplayFast.packedGroup 6 0x23e31e84f70cc6023c3f3877f02da146496c831312ba4b1c8c189508627198c3f387ad05a2032c063825b0aa60c4c6ce85c7029217b448e83358a2e19fa047c64909ee18f4331808b010a01ec04480870f9a1d843ce87d70cae12fc047895123ea252a047c2d109ee096c1898f551e4e3acc7f58337066a023c0b892b3086a10fc29753018fae1c448b252ff85c64bf638b87e10cad4bee264849ca5f315cc97bc7a70e294bd616582e2a5e70214043819aa5c70cac042808725c53a7e16591549d374b6442043e9a1e645821f3c3e707d244b274ace951d360bbc74f52f18e264582977c5e70d0a19ba976c7d70e224582975c25b1b394ba632492e78c7a45ca972c08b010e143427452c7a58e21d2971c1dd03314b862a98572a5bf0fac26a52dd8246066a96dc95f25b3022c043912ea5af02140438198a5ab005c0138222a5a7122c84952d1818e00940a152cf8d0a19f2966c64111b947863c486970c1d36763318089010e0c5c6ce91e08f8f1f1c3c452cb8f121e9c2b852c9a4f2171a963c14912b94af633187608627198c18942f58c920bd234cc71725790bd617a86570d321f8248ec32f0d0a2472962c03300d246143db52c3819202f416052c18d2e1e2295fc7a30ec218842b952bd8fc2196295dc29f040608fa95cc61b0c4e12da189c25b0fce1c74189420b8412082c31d52b78cd60b6431d820b06454ad60fd823ea567043c89c52b1810610fc35952afa55e14742948f7ea55f41a42908f7ca55b03fc955c1b901b14aa622c83a8a54f0a6416052a5889612021cac10f0352015c35a86b722b21a2c3798395046d4a8e84c8658a543154c2ba529fa2e2196a94ec61125371a5c3ee52998bc6179c20052978eba004a94ac4d107d9053e0d4810f029d4a4e3ce87cca523010c094528fa1ba42cc946c5e70bb946861df91a0a517109c4ad5289823e1c6a89cc05722714a1e3418678a50b1594941c6550c7544ee0dd8119028504de0d1913b026d49f6129831c858f03d405642bf858e030c15f526ba1e61cca933c2d30639496e2a885729b3f044c0b149778db61e5a4bac6350af925b615090e492cb1e2434b861492b703dc056494d85961c5c170493d8922128a490d0f322c9243e27e84e691b315742ed487183ba0d62402c3fb09c91da63cb852a8e47057427346df8e7e1db230bc6170d062594041807d0dbe1c8c3b2876924b61da430b868512421a0c4b286df0e4a1b8492b88710e3a25dc31e87e700fe020c33086630cbe256c487897507f605746cf47698c2e1a0c4b284ef12b6124436f87210fb243cc4bb84a3093a048c25d88d924d60b8a36fd2670fae1c4436f896d24fa18e416484a302460b8c46c46df8c2e1a14490868312ca499c3eb86db24ae21c43ef879d0f661d544bb86df0ed2256c4a684bf0cea13f49328975100a14ac930845d21d224f2402c6170d062594334880500f613d449e83fb092213ac2ed815b0ad215ac0189281825a128a93ec6170d0a2484341896524ce1f5c36d925710e21da44ad86df0ce6201403d8491094618ec096812b24f715842af8030a4af13dc92b52678c2e25dc4a686470d06259447dc4bf0cad1da630b86df09fa25dc31e868312ca01fc041866109de429c26c46df8dbe256c30b89770d06259447d87d70ed212fc4a648fb8c2e1a0c4b2807f0f02460c4a647698dbe256c3b486170d062594277866112ee18f4335865b11f6194c933863b24f6243c340831d0bda17544ba9279125949ee03f8081062e49ae30f8656a4cf01fc04082c905a649aa3b4c6170d062594277866112ee18f403f80830912429c26d46dfa4ce25d4248927b0c2e25dc31e868312ca1a14490808300fa139427383fb127a119420e87690eca1b8c3c492570cc61b7a93dc6170d06259427a893d07f649de24884e4a4cf185c341896500fe020493b84f710e21244273815d24cd49de30b865f12ee18f434189650d0a248403f808301021f343f386e10f5a495c2e588710c520c5c487926f82ba22c624884e6911f18c427246179162185c3c2870700fa020413e82b3111d24b604180810b91076e8ba834283ab076c0ea80d88dbf243c0ae88708c2f185c4b2927b00fe020436f927724de256c93e893d09f221c424884e702ba243c49686df0c2e259493d927724de256c93e893d0922139427c88710e421c8c3ec870725024a0c33785cd0cf14a0e321865912ed4a0603e808106562484458927f856a09f293ec3fb24e61392937c07f00fa020427984f110e224f42f3926ea4f701fc04184fd0a1a256c4a6848b09b949de4ba867d12ee190c32c87d70f6649da496c31705a219f432988fa8dbf1b7c496895aa4e718c433e492d8c2e2594286849109ca49cc32189770cb21f5c3aa892d127a18f430b89650a1a0fec4ba865f24ee49e63d88788a4ef020c04085c90bda19fa496c08300fa107422e84630a8a132449652738c2e2594286867c8dbf01fc04184db0916253230bc61700fe01f404086df09ee21c4937c66f06522364458890f059a0c5c9398722a4d70c5c48746df8c2e49bc490926b121e1b7c33752758dba1b8c3ec92558cce186432b46df80fa020492a86df11622364939c70704fe085c447526ba4d6198c03f808124e549be03f808124de243c33188d90c8249c2939c8d924e31f9c166871d062d) (q (ReplayFast.packedGroup 6 0x36fe7bc83b71ef536f66de8dbf076e3bde83385411efd36fe031905e9b7b018c82f80e50976018402f805310721fdc4288f411b7a36fc8178fd707260e4432384af0cae1f540fb823705264142777c4811ddb17a42df4ee7a05614d48174ee384362342770c61f05c537be3eb871125e9366603180611fb64c647ec4843a616210a1b7c36f00c636649928f069b330174031836f1bd23c2c6cb85351e120efc7804d97875a3e821b7c36f075a365c7d083b3076e3c0a6cbc36f07660ee41db930b1e0a37bc78785391dce03946cb8d9900c23bb477b805f1dc2014c41c87f710a20e4c25784b50722195c3ea81f7046e0a4c77e4def80c2017c29a8eef1dc6127c31886391dfe0c0c9594deb81a202fc240436f80ba37bc1d6836f261a132c6f6436f80ba017c6ee934d1bda14d41b6d3251bd508de0d180bb0d761bac88f81a3046e0ba4185833d03a107de0fc81f70c590bc62c782950d6e1d2c1ce801106de0db48ac82f105da4d4632b934f8c5a1f529a6c4ab10714c2e28c930aa69719bc9a0c32b025d4c2e9859340a68b4d14337534188ce4d041d680d1017e017424284cb1d154d262ad857e9cab395471f47538ea61f7a9a3c5bf0b7a156c2c147ed80fe1fb29a2c12f26870cac186534186024d041dc83b308ce0eb406880bf090a41929a0d30b08ce0eb406880bf00c6121483845b18e220b9a2d6c5b10c5e16b299fc0cd017e07a299ec3b320554cee0ca80a8a30f05dc8c3533990a220e4323865d0fae1f543888777103e0b8c31584b6a66f0fec2ed413785de0a4c09b533586d60fb2999c32b060d4cc63eb932f8e220b82980d3010cb9461e8c3809aa65b4c8c72d52eb86524baa995c03900d24ca61c5873f0d394c9e1de8f3aa64b018c99283b7077a3c02992c06300ba37a41d78de6a6470edc1de9026a643091c409531f88ce210a8f3c2cb23cd4c7615b8344a4830d8c920531b80c6018402e8e371f1209347db531980c6018402e83b5078238da98bc21b262b496c989d2f705c14c461b18388a61f0d8c983530d908620c4985c4bd10714c268848516a60f1a7439f8388a60b23cc4b1823111154c0e2f3860aa5e3018c02f805d1d22381c2558e7e9cab091c72a4701802a008438052eb82ba065a96dc71105c53dde1778f76a5a3033c05f82c4a59b0c9c1ad52c780c2017c1698302a5670bbc41351cb909620c41c98838a2e7092c1248f92a2c7092c4094ffb80c601842ad85ae9fd7018c02e8e5b04923e7a7d0c0d1017e12127c6c0cf017e0b027aac3db00f108ae143822a9e9f06ec09e4f4d86c60ec41cb4f2788da472c3b74f11808e2572759c7410eb10e9622c83a49d47194c33d4e9d8516038435b44e189c21c6a74dc0a91b3b0ca4337496d86f218ea4b5c4e32165257e0c58d9e92bb03c403a495180a2160a4a1c199033a044c38d491d88aa174c1bc8402920307542a548fb8f121ec42e247858f621e1247ac145062923c6193926691cf018411f802701b123863eb87a30ae123763288678913b012403b48818c520b9243bc5530ae121d632992ce90db0e042b8486790ce1e9c2b9861b0c52196488582e490cf1c543ee82e510c3187c32c48418cda19a48b1482b8cda06640cb804d0159206e4b685da900f0fec21747a98ab6206a216c7670f510f9e2f785570b89095e32092f084ab38cc7df83b31f8105367d98fc30b863f320a5d0f305c101ee03d830911c2227496880c9017a009c44082b3047a0b047948fb505de3fea04ac4fd0a5d024e7f78ec904e64012047c777097101ee03d92e31056023c18488b710ee024c96d88b725c621dc168814909e60254975897a812b22dc0458085002e0224013808723ea179c4b9842d0bc211d42b185b711ba08a410e8f4e81270214043893f012e4b64433895e80f720ac168808f0612022c04488b725b2257c430893f00f621044bd407b811e0c2441582d110c224fc96c895f116e201c045808500f6005c0448027010e47d44b988dd045208747a68ea31f423e340a5814d012a024c12a825707cd219e0a48e9c90c325ac045808510c225ec2f3842e90c34b644af84ef116e4b3412d92d912be198c3c48d9d0e0e1a140a48877065619bc1ab85e9054a23744b9821d04f5206e2da857c901f118c307472785ba18ea100d2930a59023e184881b011e203c393886125b223c40a4808b010a005c04480871eaa3a7412d809704ea240447382011e991c9e96883091036023c40788671d3618f40648027010e13cc0a482d10cc63c443338727062a0bbc11e8f5090cf4b6443688f50c9218f4331830910ea219c278917290eb18f4331808b0112021c2f3887504b619647aa8feb0fae133c3b048f5a5b221b4045808511da13c4217886691db1924469c63d0cc645ca407d2e3101e23d2420c25b07d63faa407c64925c60cac04280870336048c46983138d324592122c68523a1023e047880f25b218f43318085010e0cac0cd8123108213bc333871722ca208a047c63d0cc613dc04787e725b21dfc4788149230623b2047d2d90c7a13dc33187610fae192404781490489023e96c863d09ee198c3b087d70c92023c122c8fb1285023e96c92d10612206c04784f70c7a198c3f3877f0a32032c06480c7011602140448027010e460c28b86850cfa18bc32885e1048a179c74a80971269) (ReplayFast.packedGroup 6 0x14ee1a8806300c214ec7ed83bf1fa114ee1a8806300be14ec7a283bf1e7514ee09b835100c648fc14383510496039c11b81b1224614ec6eb4ded8cb237ae88582e29baf018c8294dbb81ce092c14386b322721a6c0028066923312c4400c24b110d14ee254888686a3018c02f805d0a76365c4008137046e13f41d680d1019e02fc031805f00ba00540108deb1b76394473e8e05096212048e986690bce109c2a48919115209a41a88dd69b7708dc400813709fa37ac1d680d1019e02fc031805f00ba005401084811b7639346ff84a91bda19bc2a485e7084e22a448c826906a2374a6ddc0bf075a034424084fd1bd6017425383b11c9636ec6f6c687123136ee02e80cf002a008433785490bce109c454891904d237441a8c3511b7537ae33588790a912006031805d1bd237b41d88de6826f08dc031805f00ba04dc29d806300be200481a8f33110712a441c480180be0ee479a8613896220e21cac39507720edc8204395a06a0f048194137846e04dc1a792d0826f13f41b78549075a3e841ca8137261a017c02e8e1d1d16381429084b1128904de221806100be014c1db83b91f0a3f7c7a4905701ca12c44008136872b0eb47d08063261a4c7c838436f819e02fc85c42379f1a0dbc4218237072a220c30983b90766018402f88791efa3cfc7ea900f01ca068c12582872246413a3f2c3ad1bd5184e3418e8707720ecc1d680d1019e02fc030805f00a6008433790691e7e3f54807853d0c26039c1438f7d0902418c0d1840b0bce109c21e82691da21f947f94e8787720ecc1db9064910708dc1ca8063110639bc739c3bf0782416a737c0631ca741c41de905c91070e5411b80631ca6210c1b788830a7a3e0407280611fb64c2c0108e6f23361e947d64e6f80be018c7a2853d1f02068c07280cf0d421bac0e8833d244a404c19f90529ca70e541df8843046e220c29e80cf017e018c7bc8e53058248fa729c06300be3cec0308fd10f920bbc82647e580661f92723c2a504964c6a441c06320ee0efc82f4395846e018c02e8395110639f473d8e2b877639b2441c05d1106388e74583af1ce5220e02e83b5076239c243cc01f002a064c0974395846e018c02f805d072a14ee72d8dfb269a39821cac3ad01a202fc240884306de08dc1ca930b0a7516ee05f8015267514ee717840b0a7a14ec1d680cf017e018c02f805d00a600842dd8e7d1c0a38747158e730346011443c866f0c26179c2138e87058209a46eb843d1ca2388c06f8dbb0fdd21e602e8e2b00c238ec0678e6f1ca2091c7238883056a21e2723c01f002a4d022ddce2f0a7a14ec067806300ba16ec7148e472162394c7268e6f868e4892729c06100c601749908e369c8f01740318e2900c238dc06780bf0042179c21382c104d2374c7268dbb048e21e22ddc3ad019e02fc030805f00ba0ec471a8dfd1c2e389c73b81ef0346391c33786130bd2109c73785bb05823744041843d0b0e392c06f82470455391e02e805f1bfa068c71380cf017e0084721816d032a0cac19482c304ce374472580df1b7600f48fd4e43803e00540974e2f80421e92711c06100ba0a1c1428e2e9b97033c02e802104ce36ec6e582711b991a6634c92f49b7709cc13b8e22923336ec48c4dd98bfa19ea6ddc2b511510e569788838846f210c1b783ad00ba08dc1ca85350a8214fc7318e1f00ba36ec7c68e529b77017c02e8e070346034405f801f002a03ac18684811cea4d2c205805d00c238f414380631cfe033c02980210c26179c2138e8904d2376421e8e47007e1f9613987ee872b08dc02e87e5072a3a341d78e74872b0dbc42182370fca0eb429c85371b760ebc02e8e43072a3962721c06100ba38d21cac3951c863a1600f80152689390e05f805d002a39dc2df85e90af602b4713803d1ba10e5602f805d072a39dc6fe8e17034603b4705c43700ba014c7428e4301020a3435986a71c1616fc06880bf00ba008c00a85e90af602b42018e271ba239bc13a841101393a16067802104d2382e2f285be872b19bc1ca80cf00ba007c00a8021025e0ca41338e42872b0e547c68e84872b10dc07781f5051a020402f805d003e0054097866f1bfa06349998e0b05d20e52742c05d1c9536ee421853706de08dc02e801f002a397c9a2823700ba3a3c1d68eed108614346dd4e6985a60c7a6ddc23700ba39c441b805d01a2008c2008e85017e005420a80ad1ba91f9611b806300ba39ec3f28dbb0976214432386570faa1ddc25b848b107d383632992c69b7b4ae42c847e59b7608dc02e8063108639fc0308e3700be37fc3f282ef1cd11f9602e80631cd2017403185391c3203b429b80611c6e017c6ff80cf019a007c01088e91d46194c96389070e3638343f28311086a391473c85d704dd36ee11b805d00c6210c2868e7e846f08dc1d984bb2671184e06880bf0842120211bc843261636f429a8063046e4c8c815423786de210c9858dbd0a6a14e429b8efd0976007c00a883910a2191c11b866f103e04bc194882d052b4bf48b2423790a218f432387f701ca018c030805f00a63b3c82d8f3d1fa636ec1c98391095e195c3ee87d50d2e07dc11b8295050e184a767c64700c60edc83086570fae1f543d18777257215c4423857b019e02fc00a80210bd2179441b80ad102e09a42318ecf1fe209d47d44efd80c6)))) (q (q (ReplayFast.packedGroup 6 0x3b6429a88168787017c0318e99216219bc76b853f11063b520fbc1f710710a360bb828c86d302fc00a80a8851b037c04d41f780ba018c1e18e7b03ee38ac73e42378d861b5a0fbc4bb00ba018c1e18e7b046e017c6ff85a50a7239fc0d884b3095a10e442887f7051a01740318e7b026e017c6ff810700c238dc6c38d851cb6033c02980430cae42ec3ea8e4d03ee0a1c07786b70e1a1a3417683690c59169625d805d00c63864428864700c601746c38d85026e0a3432b85a50fae05e43b045a5826e010c02e8063078639ec076805f1bfe068c11b8519020e457a284c0bf002a48aa1e3c17723f90f0e09b8123078612921e2c03b01be461a1e1c45d09761d441e3436d8afa0bc631a84a2851b195c3a983c4846f017403183ad1f424c7c73d41ef9cb20ebc72f4137826e07bc1804235875e38e20f7c1ef026e08dc067806300be01740298021046a0a34178836d1cda38646ff8de90a820f0c0d88e7b223210e46e9803f01c6106485d8e4d050e1fbc30682731d0639142e7826886db0eb402f805d06da379c6fe8e17036215041e18e71223239dc6e880e31c1600f4713857b0b7d0db627e83ad00ba0db42a08e210a12384c9688817069d142602e805f06da15046f984b11bbe388429f83ad0a1219bc71785bb0e0222a2284c4fd102d0db61d784430a32033c02e805306da21e470d81b1096244646ea90bb1c9e142403e828701c21af2178c28d03de04dc031805d1cb6396470a83af0a82397a146c2350a3207bc09b8237075a018c02e81a7051a379472d8e5908860ebc72f82f10b4a373c2dd87a48b4b0174029807d01be1af41498e5685e301740318e5b00be37ec25884430a110a3611a81ef026e08dc1d680cf00c60174029802105e239b46f48e810b4a374c01f828d1c5e390c7c68e2902da0ca49998e4d04ce0ba412386f51c890a36031805d1cda16946e9803f01be069c0e084fd114a14fc146866e914b01740318dd31cda152c73d86690d0e106421892d1122e393415a88a48b4b070427e85bb0f4a152c33485a48f4b14fc4a9866e851b034406780bf00c6017402980210902102c2f3842104d239e4722843f051a1fbc13982c11c990bc61d681ef046e1e9427e81c10cd2152c4a981a700be01744a38e091bb6037c178495381a202fc2138480928f08dc27e81c10f4a0eb440b487980be01746fe83af1c051e960f782370f4a474a1b6c05d06d9205e3348ed10a950bc603e813703de08dc2588443046a12ec02e80531b1a363c73b83af12a60bc4409c65d2536183a3e4c3ad00be01746fe83af1c06382429f87c88f4b017c02e87a51bba4d0c72147a58f4a1fee00a91da8f4b12c433683ad268e19b402e8e2d0b0a22a4463821d128d1c0602e8dcb0652390c6f082771b8908d60f78137046e0eb4031806100be017400f80151c6e37dc6f18e3509620ebc71c8e3f0a7e1f24717812f0b763e3419488a91b9638c20f7c137075a018c0308701046a0ef40f78eeb1fb23f74265853f0f4a1f26768866e8f4b01840318e2f0b763e3440b8f891d5e09dc7db41ef846a00e43808137046e018c0f787a50f9214642a0853f0ff6069c4098ef51c86039400a802102da07d41118fea902714fc031805f1d0a3b7c409834f1de2150c77d481380c6017c76f8e6f01ca033c9128ef10496448c77d47fb819e018c029801f002a00847728f711c5e19bc7ae8249025e16ec7c6816d06524ccc7508f6d04ce0ba437a8f688f93365c3d2c1ef046a0ef438083ad00c63c1c83985a59c5e4d1a2a1c2ef0f910f0e43c854283eb47cc03341ef846a0ef438083ad00c600842d283c303ea07bc3fd8ed10f4a3eaa3fdc0cf00c600540108ff71f5e09a42f282288b4b018c7838ed11e190f0e38083c3019e02fc031881304960b0480a43c3826e08d41de8701046e13f41d680d100c6017c0118f8d1da23d0c8088ecf0362039c12583c30ff616fc2c3822b0bd2179421f84030b493b4606880bf1ddd3b3e33484fd0a96132a747c27701391abe2a08fa08787034406780cd017e018c0118015004216dc2f485e50902100c3058269015a41b483a8ff50d5e3b4a11ac701026e08dc1d6806300be3c0479d81b10786416c074843920c20c047478f791da2018c0308fd11f1a402c12582871d9e477c11a4ed180c601847e8802103de1e947d34ecf80c601847e8828700a61bcc35b807d22323b32357c5c30d5d3a3e27e81c10d06152a1e1c701026e117425d83c30ea31d444288e8d8fba1972380c237075a04dc1d983b71d1a184c25d80d1017e018402f801f002a3cf476e8f2310a2121432e85190a8214fc3eb8f170e2203940d3812f103e05b48b281cd105a1ba4194869f0cde466c3808f1c9d1b0edc1d98237075a034405f805f107212c42408f3c9d17017c02e81a7036237ca1a7c34f24353a260f782329cdf01840318eeb05263bea6ebc25b21153666066801f0e362466194816490031c5c17345098f2a142229dc53b1cb60efc813453b87720ec472c43518c8e195a09bc23700ba04dc1a8853b1002388c40084a710712006031805d00be39f44418dfe8a77018c02f853b1b3239bc1e08f43202212a4400453b80c2017c1dc83b71fbe3d2448c901886a3017c1a8853b07660ee479f82370a7604dc1a883b30772375c743c4b11002403a6ebc0611fa9) (ReplayFast.packedGroup 6 0xf644ae44b587ae3c42259c0f12479089e0fe8226895b06f46cf43c789e644321e1c56700610e961b2840d07d90e3e2cd83a486df080c87643198bce15a41fc85da86030c0418c8a7f04362a4218cc21704322a9a180ca6714f2087453441f987121b7c236413781f63d52085c6450aa2238432c400f81a2033c981400d8216003400781370772017c1d98f3e826f017c02e8e05076237f2085c10b108504ce0bb8132821700340078137075a042c0fc83b3060200d429a85410a32017c06880bf0f4a3c5c7a08e9701ca069c8db83c686030ecc29a854100be0c0418c81a71e810c6602f8f1686030ecc2a0805f1e2e0ecc29a806100be014c07283011e823c8c74b84431f1a0f0c7958f13050e1c2c03f91328603039401a8519078e102c3f241f9821614d42a0805f00ba003400781371be6381c74581f90b4a0dbc18c83011b8d0dbe221805f00ba00544ad83c31bfa102c2118df106c63804084816f09a20fb43ad81508603017c02e800d0216003c2a085351c0e3a2c2218df3026e00ec06f817700ba017c0308df700a63e346fc82870d6a1aa409987fb1be907e633687c882170034007805f10f20ecc1db8f3c801b003c031810b03f20ecc1db836f060200346df853909663bda006c00f03f20ecc1db836f00c23f4c09b8053001a3e3480643018602042a1b7c10b075a1abc08583ad099604dc0fc87f7001e0ecc0858107019e018402985190a6a0e3c07284b31fae0034256836e8967184c007438f80c2014c7bf8f610362110c2588f8d1b763daa11ac189015507e608583ad0996214428c87f7021612ec007813702460eb4068806300c20174011883923960e3c25884b50946195c318863509221f742d986970bda17f4204860f0c2211741d78463046a39d40fc85391c2d0e46273840883f310dc1db8107050e1b041c984b1096a12bc0fc434f80760f1a176c50d0a9508ae1a7830c83f303b40d18437020e017402986bb072212cc386911f0eae07440e682ed0c1a0adc0b781790456453c0fc87011b12362c852470187da0fbc26b87850b8d1bd694985328ddf138c0b246c1834603ac89c45a58a7e19ba18cc07f00fa0204067805d004216946e48dcd0632099a2d2c07f0106017400a83c312b6108c70743918d920e4435a44b38dd21b9436586b307230e4409a423580c2017411a8e3486df068c083836f0d961ba40e681d102ee0cf49128eb8895b14640d180e5017e00541b786cb0dd248ac0e6436f83ee48d4828400d83460394083870b04960a1c34d869f226e1bbc3e8839307220032085c5a5001e12cc1db83b9095a042c341854d0d820dbc80c46c180c2458c7ef44ad907204dc259800f0d821fdc1d983b900c2014c1c88fd51f1a3df480780e5034612b2360c5a50a7a12cc00783b3077201847ea90691f1a3a1a2d2c3ad01a202fc242800f09660edc1dc8137024603440668839096241fc8828516896712cc9a6800e8967003c2598391107112ce02e8137096638740308e3b0b4a0bbc73545bb8d0615322d2c7f70346017408380cf017e014c2d2870d01d60b0472845a580c2017471d82931cd512ce007805d1c46003c1d680d1017e12cc2424509868a14cc3ce87368967017429e86131d210af609184a483df18c431c83028217042c02e800f057a07ba1cac3af1cb10af61d680d1017e121402e805f021637ec007934d1072398425885351cc5042e09b810b001e0ecc06780bf00c23efc38582c11ff907de0d884b10269042e34d9137001e0edc1d983b9026e017c816902b1e62041c08585411dce3dbc25887d08217003c1d983b71b2e40aa007c3ad01a202fc03181f7001e042c15e9323234640ca17ad1750cb90af60fb805f00c6042c799800f075a0e5481a8fa10a7a220c81b413384ee0262085c00f03ee04dc1d68063057a042c26581f700c604dc00782bd0216214425d812302660774405863d0946124441c883f0c8e1984279925c8267003c0fb8063026e0af408582f510a2041c25d80350246033405f81e102da19743ea87770252128c35f8489107244dc32384b7036204cc174830686d30ad41a242f580c6017c9938f42857b048c1d686af0949042e7398e52801f018c007810b1f1a3db2085c1f7001e018c03091631ec5003e09b81f7006a018c030805f057a0da47c684b3016e068c0d28f251e863cb41e0870b04961a6c34e86ef224204a4007810b04660bd442844b383ee04dc031806100be14247ec8f43202212cc385450983ee04dc072803500c6018402f8467039a1ba434f86c30b4a1c2c2848f248b4b018c02f8f2d0a13041c09444b3820e1b021b4c13702ee05b403180bf00be00541b480a91d310da60b6813702ee018c05f8061002a0da40548eae86d3068c09b816d03ee05dc072806306d23e3475d84b30496448c76544b380c60a1c1499008895b1c2c1439132878702fc00a818f01510af61d680d1017e018c02f82bd034606840d38f151e8e0f0c6cc850d09090f0e15e81a300be018c0d38f47026e048c1d68d9721620f0c4a9819d10150af61d680d1017e12140fb813701ca00d415e86e90d3e019c06780bf00c6005401082c10446391c98d919b1f290af628c81f7026e039406780bf00c607340e88177067a1424765833f057a3aea1e1c063026e07dc2848177075a0f0c76683bf1daa)) (q (ReplayFast.packedGroup 6 0x35562f484490862035c0628f030c6a18e42c1804f1d3619ac18e44a1894235527a2d09b0fae18a49974d5597f635e410e8867024635526bec61f2625355625284bb1aaa389c3238629213512866b486610c8235f47a28405080e34fc06b802f06ee13c4134877511e243cc65882cb0c920b8c92e8123097612827a2c5e91d0f1a149364d7d9ad219846be84071a7e0ddc2788ee09afb2fec67f82b50bd23a1c2188d7d011a1154204837706f212742c184bb041e197414087030fad3a1e22e8e8709761c2a6bec5e91ad210c46be840906f23eac2c14d7d8bd2198406b8f031f56160c31a855b1dc235f427986451e8a2bf27d5c08d17f633fc15a820f05021c148798e371dae32c27d4c12309763e9e70d865c9f4313d42778d369f2b13dc2778af49e0f1f9c3bf8f068dc7190436e86e321e6199c31282e29b0736045ff8d831972087476b92f724b505fe27b817e92ef13dc4bb4f89891613527a0c21d1e81350610e821b162934e669c84f109de350269ccd6b09ea34e27c2c18b06413e061848358929b08744a64f7f8caa159c31d4d7b9ae213bc6bd4f7d988613c462a4f7b86de0c727bcc0a708613dae218818b09453da662b84ef18bd3d8e7b18aa509e631527b1c4ef09ee2a8a702c63d1c093d8665684ef194d3d7610e8b129eab13bc53a4ac7958a13bc5634f498cae128c3eb8f4782464b6a7a2c329093a128c25d81230316195c19187d705924b6a7a1c63d24b93b8631e877521e6127425184bb02463b8474e4f418eea3cf68798d8705c92bee27a8afa9c0b3a743ba861f1c093cee31786430b06195c1078e1a9e67155c2c84f31842e2e12795d2f905cd34ee69d84f509ee2b82793c123220933be7938cef09f22b1a793c4f509ee2b0a792c4f914ed34ee69d84f915f13c8e7918c4309f22a92791c4f509ee2a7a78ecc4509f22a9a78bc4911e2b0144251494d8c822532789d0f31dad3c0e78182689e1f04f41814e9789de3a5a34ac6950cb13c3616983249e174a8c43b4f09843a2eb2783cd7f1ac6421c6bb4f05843a086c5854e819d02195a781c5611c1d3bf638b8efc9e030b2c9a84eff8432426a77ec61f05c13bee01582688b230e4c260859082bf057c93984e68b23164432b4ef78e5e1f522c8c7dd0f5e1642778c5510c8a426a777c2cb0c9a18b2776c637063d3bae6598ed917f93b9e10e8e8b9d16196a772c21d05964cc432b4575838e277a216c41f085a15d276fc6790bda171276ec6450cb13b6610e8ed785960b824b6c37712d920064008666929b25343334ed5864e39a2769c63109cd3b461658eca9d9f11242a24ecd81ee02aa765c20f05c13aee24c816109cd3ae63198dc49d5f11242014ea18ca619f274ec64124b93a661b884510805254e4a9867c9d2f0b2c24590a49d23197c2a98e8fa1a215ca745c2cb266123ee32f855311f53a1e224849d092612442044e85898228aa741c4c10cad3a063eb8781210d39fe8b282e3059631e273ec1c714ad39ee6b48e79897e353273bc3d5099539d6847849c9ce7442c32e4e71881211242184e6f94ae130c515467188aa19c44b684089cdb19846bb4e6b822604ba72dd2330a9124be006892e9cb34d1c2c248db8c7a190446d4e57825e128a6f4c6471bd11da63c087689ca7048c1714e5188ee0362721c45d0e15008e0118e429c8f462c32b47c18f5a1f02722c6490cb1390e06884089c7f0de42044e3b8d06237271cc6850cf138de32986809c6b19442ad85b2924324843da44db8f0a136a718c6510b651d4e322875307cd38be0dd811902c938ae10785829c5304042424e27a6621972711c7610eea1f5c8798ee10cb138862a988169c3b43cc17342f585ea0d1270dc5b10fad385e0da835a9bf71a146fd44878a66121c32e4207a4c6081c8b04e1387261642707c1fd0b05382e0678030826304c425c4e0988ee10c26f7cdef0cb537ae6f5865a9c0b43cc1714e03836a0362700c20f05cd22fe00688be9bff0f9c32f927882ff071c0bf4977838e14cc4bb817e9bfb080c14f826e9bf719fc33e86510dbd37e61e585b30b7137d633192709be345c432e4c1d8cc6197c60e4de9897e49726f3c1c70de907d607281f49bc703a47934de18c7a49d26efc0df23f50d4e0d58352826703ac099434f81be0d3a6eec07d1d39375607281cc8b4711642d147a58c6e1e926e9c03d1d1d374607191ea9b9b00ec9234dcb81c648623edc0330fb50e9621a83a49b9306f4377428d80760a326e3c1191e9d1bb60dc86ec8fa7015c3e947b781ba1eda6e2c327063d36fe3428ea291b3179446c4121837a04826ddc1bd246d17562ea90f09b2f0a7c84f4d8d9b1a365c0564d99927a10126cbc01b003a09a406b84029b1f01fc04092629b1b030c0628269005e100a6c5c45b054203626c4c4650a55361e09184a29b0b059408984a292bb1904331878892a718cc18e4947854a0d6a48bc21d04fd238625188a982460b9a452c4c90a89220e3ec865890f307742a5484385a60bf240bc21b0ae51fee26491088fef194433d47e58bda3a8a3e8c21924b51f2614d82428f4b43c4192475b880247d23a9d25f0cad1d462ae85e50afd1cde94c85dc8e17185494d865c8e0303dc05746df88aa0a842eb860a8d831a0c33e46afa07e412c2e18fee89c319542ad85a8824304842704613808e) (q (ReplayFast.packedGroup 6 0x8c6bc906d20e23d0a85cd0712171312683f89e68ed331b462e8c490ed2314a867c5570bde171a85ccf7d18ca326c7a150718cc2197c62d4d798c92191c6034671a17219c48388feb1f5e1a1425090b90bd2008c31a90710b0615f4252820f07aa10a41f28d7913ce276c32386570fae1e0484389dc9af3008c5cb8c651936309c32b87d91af142e685c90bb8996127285cd071214b132c252509f819e09a283fc9df20ef12fc4ed507586520c7a839c63d1be141c62f483290c72124c18f818b1c1d41b627a84ef1881419e18f8321011218aa831c4fd192d418604380890641417e22d90c2a0b712fc2618a24a0af02f406381e925ad414e19490518c5600c40ac831e9ddb0ca473481591dd93cee51484c114853bb61948e691e76055409e4d55856a390a315c2d905b600c2011c3290046124496c926f02ba145425184eb025604b4339831f0c6635543154ee189ea362274dc4f524b1363627a8e0a8c570ca487b8321018636340f48198804718ac74d80229d730c8418f80890c663552315ceed0c553a6e31583291d364142705c641219d34e6330865f14a518ae8298e0b004712843158022992f3ae4967462b8946048c24e84bb0c56190417190570e2e43cc30c87e10eea34e432d8e708c571904312862b059639c47708c96a0af190417192ff21e634e48138774a0a7382c828c49d0ce2132a827c467211919c62f484a3025a12741948670a09b13d42778a348ed311943b450278cc2197c6bb4c979956328c64b8cb909fe42aa3b4c3eb0ed14066330865f195140263f092549fbf19743ec8e270c4a1dd2738c4f509de3242707ce71085d128619482d30ca639a418e81551fbe09a410584a11c1d3f7e169831d01ae0a8428b8e368047008c52e4f03856a0d0273bc29904d1382e19486310c7239dc34040238652008c248815d093a128c73484bb02460c7c1648c9b25fd355634290f7064232be150867a9937191c3248c9a8ce705741948faf07ee19cc95b8e0b21ed0fc61bd803080470ca40118f03093a128c25d812b23263cec6578f0309460ca424e812d024612ec2f483f11aaa10bc31b818b063d3cee16986531ef60c0a781c0231ddb0ca474dc6390c620c7418f81bd0a2e035c22d8f031bd719a433d44a1892a18e431883291cd20c740de84a080470ca40118e9b093a12ec7ef8caf9dda197c2518123093a12ec79d8caf1bd63eb27efc2d31c6e194c2eac31d0baa18ea74dc32900463f7c80484a50246296c74d900f859619246f6500986523f7c31a84890046190425d8eed0cbe3a6c65786490cae49743eb84cb0e221f3c1708557041e16042da8d6709e234f27efc6391c6e39de18e82a11ced3dae3f3877f21253bb63208d3f1ad232c433084f1253d383e31c86351d4219a4707831c9d3732947d68fdf192539de31c86310cfa0c743348f02995f190430f82cb1f5a4972011c3290bd2008c24e84a32502132c338c3f121d610bc1ea818b1dd90fc62f48f6b1d36160c88a8408804717a419486350c7215f418f802321d610bc0c58e770949008e31c83290bd218d42c1831f010e083c24a849307ca4374011867107e2102422484551ef210c4018818b03f6129471a84bb0cba1f5c3d98e270c520b2c2e285ef195d3fde23284f50fe91da627f8769210d3fd60918e049fe7015c8a14ff183b20d6a7f5c4bb0949394e244862b1ca53f7e32f86410fce1dfc79d84890c72424c7eec145063d3c3e1698f0e9fb7085c1704eed9dda15f27ecc261211d3f5e244849c9c0312940918e009fab11641d14fd381a643da7e8c5e90f513ebe2f48d9c9ca7394c2514fad994a13c46494f07a19a088a721c3290e0a1ccc1a281c1063a0674129808d04f935e66bc8d918c72128a6bcc3290e0a49f484242e58c821dd43c490f30e0e0b9413f808d25b919c61698e371d421154338837708113406129926699ff085c76b4b038c923a72565c7610e620d12433c465012e1072250c36f1e1d0fc61f8849124de139c67f84a110cd25de04b8d9090cf37ec0a284a30246219c27b86e302fe287a433ca95160208744338b0289430fc467f8dfb24de124427381450946127409184bb094239b46bc8acb1a02351423289769af33cec58144a18922127425d84a3024637ec93784e7028a3aec04583f70bd212845658d0112ee1174218804d1cad2b2e27b8f3a894317a40918873152a2c0c56582b5094133fe2488bfb19fe35fc6bc821d1b0e219a67fcbfb1bf633fc15a926f15fa124427381450946048c7218d3f09f2025c37181829c87124424e84bb0946048c4b38ebb01160fdc2f48d7f09431284018804d1c8610c2736c4f709ea2b92250c5e90ac235521f8c3f107ca35fc6bb84ef1cda190478343f189420fc47d64dfb864e37ec34289529f5b3eb4251849d024612ec7d784ef1c093ebe5f98d6f043a219a74dc4a30116035c06284490862013474d80a90cd6062c87b4fad8c62124c20484550d013eae25f8a489f43191c74e4f6b894617a431b8379063e102408980d508923dac0b243f189420fc42038fa106ee3cee251849d024612ec702ce050c32189497f4d559aaa160a1f8c5e907e210241bb8379094612742c18123097635561078fa687e317a4224843107e20314011808b1aaa128c24e8123009a12ec79d8e9b015204ac0c592b70061) (ReplayFast.packedGroup 6 0x15945fe422985ca18e4114867189761272114c2e50ce2326411488e185a60b2431c84a302464bfc3238649194108a664c867117fe0b9431c8229204e35dc27788e0845319c45ff821d12f225ec17282d305b218e4011832902ba4be475c84a31a8a04b427a83070452368c4704c998ce227925f0c4bb1966127a338c2e50c6619c44a6d333116922de25f8c98916b1a1445b467197c222d432f82e505a60b2431c8671129a13bc6548fa11ac712fc4e14ca98c7e3d02338cbe1116a0b9416989b7195213bc3388c251ac63022654cbe1116a0b941698e9120ee32a25f0c2e5059218e4194815d09d60f94251812317c20b8c38a87b124a2094c1904be185ca0b4c45a8d7920fe2f8427a89d917d74b6440f92f897c322d43c2c65f1e8513662e2878509b122de1948eb9259e495433d48b593ce154c32f82e505a618fc6be8baf17d6193c45a8e9717e922d645b88b5059218e497c84a317c2048c6c64d7d93ce159617282c925a10b96172856514b5355e32f84f11ed532ce0918e0a8fa335f42b9456599661f4417285530aca2f9432391c9162915963e8821d1966154c1728eed1936426a1e1c565078532ce172927d1ad61f442a9865f1aae122c7768cb28fa339ec83f87d0a14f19247724e7b85ca39ec6314eff89fa19fa73dc7d105ca2e5c6268647265d1f4663282e585ca3bfc25f8e7b0fa213bc33089c3097618fc10e877521e60af41734fdd9fba460a77fce7b0fa20b9427783291dfe3e84277863f1cd205148bb8b1104363f7a7d0c6611f422c0c5d24eff8c7e4d4a775d31b23053a363238e8d1b893b962a98efe9d1b05149294e7b85ca41dc77687d105ca32a66bc84ef0cc2497262dce8d0ae51f4693e82e526b60b9473d927d0fa205649ae8c5b17e63b946544c5b8aa647247758b128fa319c462d8b9506521a140ac831d1812094c32d87d70f461ecc98185ed0cf619443e88c589cf73bb473d408f811e1f52748c67126a139ee74882e524fa25364a6866526ba18fc73d8bf3174e2f8c2a982cb097e3c0497f84891b0d39ee9ae821d1cf6154c84d4f13a6264a8273dd35d195239ec772494da6ba253496d8be3097e3a724a6d351097e39ec64c865f12993a46172927d172a19c46128c0926a2358e32d87dd0fc21a5c39c8cb9856a4234293834491c318fc10e877521e62382172ceed26be279c65c814505c932e62778661099a18fc6b18cb9043a2fac24591b09ac7189c2a990a71ac532e62778661099a18fc3ba8f1325450b969af89e709de198431f83290646094c17285531d2208745d791ab17d50b965ff82e519713a462778e90a6c33d7462e535fa0ea057452a5177897e45da9aec6470c9232629adc4bf14814d665818c4ea53f18f432f929f181a3e8464e53578652065a9aad17b08d94d4631f935126a708747ef5351a0e24a7c604534f8c7e1f329a6c73b0d4d3a363d38e8c9c871f647215341a68219729a1c4fd0bda1a02997d32f26853c063248f00a14f409c31f91b10aa6429c6bb51b18eea1f343cf8787230632aa775c21d268532ce31f8cb323623baa9a5c4bf16054d1631f8df0a687195c9a0d09925c1497631f925ca54732e465192a319554cee1f29250a673113428b52f982ba124483a84eb25024be2999c32902ba3ae2998c02314ad4cbe10e89dea64f2d9c2788b7aa363193c16591b0a64b029c0ce5321843a4b828d2c08b23494c7e3c5925a9ebb086c7ae42e5843a0b2c172479f8596193c3cf531b828a065a09fd13b027e0b6c18f47d18fa22c9a98cc5510f9d4c3623286f4a6171d843988368a607154c2e352dd84364b7297ec7090f554be61fb862aa5ef08644ce52f18e22394c3e752dd9dae4bdc97052db8cc2197c5f952d1843a4c4c97052c78eea43cc3c592b985c218a42b951bba376185295bc6610cbe35ba853d0a723054ace2ab864d0bde08c42c952a3a3061e1c9395299881210aa949c4530a2d4a0e22a896d081139462378e50a25f0574897527d82ba41d28d5c2cb091646aa93ccbc704322d3a93ac37507553a4631f8e90a1a3191c86852738cbe1f32938c4670e15498e34b8734a2ef191c92950af8c7a1d843e18731056a4b9c8be89650c2242bc32481a5087603b42f99176a4bf035c1508334a4b30adc385525582aa491e22d8516866b1a1419a523f823a04fa87fc3e521fd48f694d8614a46f0ad41598b4ea46b0acc308522b8892101290dc46524330acc38544d78efe135a8fec6610cbe34da8fdc2b7162547ce15a8610a3d70ad41598b50a3bf114c20151db8fba1ebc2c94edf89fa3b7a8e5c21717051bfe151823c84bb0b2c70541f183e21a3437f825ca33707f473b51878ab616020acc3291cd205540ac9186a317065c0cd80f30159461e478836f0ca63c3a8bac6610cbe35a28b1c55b2505456615a8694a29f18f43228557269e443a8a1c5e91ef1448e2f4801d014e383a88ac2b312c94436159827aa1e30b2c32482f2a1db0ac41a04fd3818e3f4a868c5570bde1642418c00d106142e6315831ca13f427c8294d89810e0c7a624c13d05f51da62328467186119ce25f8c328ce3317425f8c4a894304ac25140238652008c250849125b249bc0ae84a309fa13ac7348c49025604b433989df13ce35e44ec84f50cae1f7c3ce8d88894319c42508023189242e483687690942))))) (q (q (q (ReplayFast.packedGroup 6 0x12403a4f6b899215227adc6510c1219ea7a3d23d0cb13d0634185489e7748ec33f43c7878e43d48b241db83b6196278dc29d25593c26341867b053a2102776c32706b13af60e384f70a593ad62ee8d970b653aa6042808b085d3a5e07880ac9d2741b47be4e918daa1a72746c32b03ba067273dc6550b5d39ce27a88d69cd3124424a871a9c9f06d438d4e4385ae1c6a709cfb11d2609247f04e0b89ea2c8a6fac25b04f537a67d28ec904ea3fba6e8c2710681368e24984a29b23364466b84f11995364627784f5199136366c68fe71d7a09d47cb4d8d9b1a09c413b8eb49b1b3aa41398f8e9b13155c12d85ca9b070a641354d8185320a742ee4d7fa28646326bec03f1ba135ee0fe826c9adf00ac9254d6d820e04d26aec377080118ae31c86370c55356e730900304963f1a6aace4f201a0ecc8084d438932056c6a191df09d5350e27284e70806056c8694cb382ae139a658c4b11a1932be32a8c2d0c7532a601a806892f725ec71291731f0d328682d8f3a9937085c1274c99842e4582636c11d0c7531a68018fa304e23fb2616c2d518d125ee616897a98d30b5c0184c67889a11fa632c2a3047d31267fc905906223d62616c24d048e38ca5f5ce65200a2f9e1258fca97c318e417e4b9f8c8237d25ced02120060cfc7b9497b9f6a45cc724494d822a045c31d48e385ae0bf245fc2cd059631da45ac30d1891228619791e6908f0a7433d42e5a212211a0acc13f09762f8209fc13f02b2008c0fac68703ba0ca47c0413f827e18e424e8023027e0b2417283290d0619bc2f581f51b223d1c3eb865c83eb008c34182d30c6635e46c886570cfa19ec3eb85350bda1ecc4f28329173d04fe011832903ea04fc4bd484788ea127425284930d0615342a281910a974324215413f80460ca40fa8eed0a9604fc172894d00461324450927d0652362418f831d17d6128c01186830c62124c33e909f04c222d22a5ceed05ca04fc6bc86570fb2152c6168d551739152e09f802305ca35e432b87d7094618c43d983290d060c7433d82530bda4c0a09fc023065204fc0fac5eb23a504fe776812305ca04fc4f28e7305c60b9c1658f08827f0ca4011813f05ca0c1c24d812d099214640b6854b108e190c85a90311e72195c3eb87a325c2011410d9075030e3dd40d181f500ee3992450c00d11c63b9c450454b8046132417288bf1af2154c1948d890cae1f5c3d99075030e062c2a58535063a10ac1298be6908f008c3418329108d318e0ae84ea98a7400c820860d208d30be249849c97fb29542788a3e97d7006c00e80a704d2067406b915725312f9e1f285ca85cb0b9401183290d0619bc2f58be197ce25ee0118683065236244a6831d12f60a8433d8631093925ee4bd8be097cf18e424e4be18d0608a4470c5450a9a143c0ea462b86f618aa172c02306521a0c33785eb05ca0b243198d91024619f433d85350bda29944708b9f925e4c0c1f282531f0a10aa497c5530b8923863da87b321e61f0c1718c2f23e62e7a26ec45523490b964a683291b12008c341866f0bd6132449784dd063e0c74470819d014e10942518fd905c9238629c86c10a8718c425144dd8046132444e849b057e089493e83291b121a0c33785eb1dda0c1c497813f063e0c744238145030e062c129836f0ca22f842a193610a9613f429a842b07ca49443da87b921e61e1c26e848b1ca6314a2a5c94d0d060ca447082290a95150e7128f1b1f0e3e4c7cd85431eb52f866c18c6c92f7008413449798a1a1c8a4b9c5ef1c2525c619481551fa5135e26b87e6929b0ca40aa831e91c30c74150867e916b0b942878408908f175433d4565995e0c72172c683045210ac0c480a50a96143c06c422988f211c406c402384524cc4114802305ca360445a884709de15946b748b5897e356a423c02304520b946ad802304520b946c0864718ce159495b8e9c8acb008c11482e51b02319c470927c85cb1594172863312990b962b2822924fa008c42384ef05ca056465342e585ca211c11480230aca49f432484ef1a9212fc32b87d70f6608a40118329116a0c743288253219e35b2423c56502b2008c2b2927d05ca08a446a865f108e3a349ac8c9c91ab12fc52248478cbe329c5818c568acb0b9411480230aca211c16982c90c7223547b48f6109de19246a484bf1e91235632f88d511ae25c464e48d591aa313a423ceed108d25c61658be11605211e0118229108e1594172865f12e22fbc5d58be709de4d2a4b8c84705ca008c114856512e23d842778649059633dc6a484bf056a4bfc32d81231c8525c617280230452197c52288d78c7a37a246ac4bf253d211e2b282e50cbe08a4011830f1732235446b8c291ed242bc59545658cbe08a4011849124fa4b6416484a30246159470584f5108e4be451c45658652057473482e50452008c83b8beb253e13d462242e5804608a46ae85650c72008c1148c690cbe0b946bd82c91c16048c24f84bb0c821f9c3bf8d7109fe460c100814503824d5a2b2c2290046197c1728d7b1ae231a4194865f0c821f9c3bf8fdd1ab90b96011822918d225c44b9849124fa0b2425192f9024636346a1422985ca0b2416982290aca318c6bf8bfb1962087417087170fc239122b2c2e50c7219c42b2822905ca0b4c16486391936128c09192ff0452277a2b2c22918ca) (ReplayFast.packedGroup 6 0x1f8439c8345056e00142808886800b195c3f08739068a0ae415b8343051206cc3eb8711001a014c05d872b000a459497f82cb0675001602981b30d661a6c35d911f01761b34030805f00ba04e40028007008200d476b870d046637da09cc1b300c6018402f805d00d64cfc6f98e191c220bbc08381388b13495c3fc40ef85e613f411786430c62014c3fe86531172196c3eb87df0fc21b6c38f879d0e72231c28184ff0a0223342c48331065e22ec391885b038e13dc2998e4701de1ad43548ed3028a06040bf803b0ffe102c1b4809c8fff119446145898b121c8c45d84e705a223d22c4d10110b514c6031805f1e5e12c480f41c98fc21ce43ef879d039214c407783448973041c24684b885e720e432985890c8608bc00786570fbe1e743ea8719060e18cc0318651103e20bc425882705e63af433b880b24fa20b419782eb204a163c80f4589801e033406885170ca2194c183881f05e718f4031806100be36dc79b90371f9212bc42588270b163c02067c5d70805003e3ff881f10a208bc06880cd0d0a19c4007851705e6033c2c486331b8a190c32886530cae1f5c3d9863d0c62200c27583e507f6215c27b87610cc6197c488485790c621bc4398d8910ad200e32b87df0f3a02fc00a80ab100614ac296888b05964bfc495846510c9033e3368685001e08bc3218851103e194432986710cae1f7c3ce87ff019a034428b82f3019e247c401c4f709ea2192067c66d0c8618cc31880cf019a007c01085e704d20c740b184eb07ca200c1658f48900723e43a988fc85e7190c32886530cae1f7c3ce87d70f461a14195866f05e623e444a8ee111ca17a447b821d24b50bce19586850cde19dc32186510cae1f5c388862f0c6618c41798c63100618f4067802104ce22642f18ee71222242c32f85e90ec213d448248038e2218c46c3916485e70cac05f801507ca138c6e282f322ca048c0cd842501590bce179890c801f2144117881f0ca219c434287ff0c62234400784e509ce22242c442f38ea624442f288991dce242a007c6430ca6195c3eb8781017e0054007832b01520bcc47488ef11be217c0a4918285e7003432186570fbe1e74401852d0a5603b4066801f0e361f543bb833d05963a2c97f804105e60694495886b10d2122c25c82ef121124ae030805f02de05dc74a480389de13dc43542f38c86194432986570faa1c64179866109de3d0a179c8ef12b20b2c40182f2801f1a14328867f125613bc27a866f001e24da495c6850c86195c3ef879d123f14b40e08f8d06b52426030805d1c7a3d4c034816f231123463428651064e254c33f80d1019e49b42e7860a8fff08bc46888508ff31fe46c787230ffd19c6318867091a3234425f883891a318c44688015003e395a479c8f31071234627e86850c86194432b87d7065623443d988f3128213bc4848907192e254c2c4867f04a6173c2f6800f129e427449949098c86198c7a148f389fe20fa468c6510c6213943378889911219fa456c2cd0629222e23288e49113034406785cd0c15200e1188888811f023c1a847ab81ca072c8ad80688b5f11741ee45ad8ca60c222c4c0cd003e49b4337832b02c5153e3888663059a394c316422f845e222a175c2d1065e0bca117c2eb11a2003449589690b12153c2da8961043608bc4b3855325c247243d586490e2e23cc8b08e0d121108be17585fd045d162632882ea8a9f25a446882eb00c601842d78ffb0a9e258410d880318b50bae4b48963045e17b432286590fba1a5c175891f056e1842175c22f01a2033c30589630c8a19643ee87af0bda1f5c3888589260a164c2a889610bca1a1446882eb24da24222c4ce0d12122344175cc99115908be4b4822f01a20334030863d0b5a258c32286590fae1f743ea87af0e3236fc34288f3260a38d42f7896705d60bcc16482d11212371419a8fcf0cfe138c46c85b885d708bc6df88f3128a033c05f806300c2017c16088ad05663edc78f8da70b1212bc17587ce9c6b36fc982868512c6034406780cd00c200847f185930b72153c2ab896711b2179433d83350cfe177431984e31b8a099a715c2f10b0516b6006892b00c2018c2d685b512c208bc7188dbf0a9e23cc3248fd8845f0184031822f1c6a38c44b0896910063f7477188f2900718d4338422f923e0adc05f80cf058a200c06880cd12c63fb4715930512d216f432286590fba1a5c11784bb0ca64c243404e2b92d2258c05f80cf058a018448f82b71f7617bc4b380631f6e017c78f8e2b09562512715c91f12c6191432c87dd0d2e1bec006892b017e033c16282b710063f9c4b0855d0bca08bc715824e845f003415b8fed00c6017c02e8053045e3fe48098e4d1e5a405c1ea933f0bea40447b6900b01d2068c01c911a9ff3163c3084fed80c6018480e90150b1e3ee27f3c06300ba15b42dc925908ba0f7a7eec91f056e02fc06782c50ada01841748fdd12ce3f9c98285b91f713f9e03180610ac638c27eec6490aa63f668e488d09dc7018c030805f0caa3b8c2d9863706053b8e2fe89670aa63b8c62d4133807604ca776c6851dd921e634388789fa717a42c14dd381c2374a403c5e7100d373606f8dcc9f4313d4930470d80ae1c321a5c0f706953e6e0d18d6c9f2f0ef401c80689f1f18fc3b04f858c7e4afa7bec4f10ee90bb634182ec9ee7)) (q (ReplayFast.packedGroup 6 0x14226edc011072d09267d28fcb0492399217ccebf05f2376a78ccf191eee3d9a7ddc9ad1346071c4be4fb9823e058a7dbc0fd1ee53e5e5908f0516a53e5627a930c9227198c32f89129f1b119429949578bd23aa232dc65b21fa422a49dc4c9094924e64ab893b09de24e24abc4f109ea255a7c5c4fd10e923ee31f88fa9edb0c9c03d4acb89ee198c0e38aca9bcf13dc6f34f53817a005c3c64f4d8112021c7864f4982e207327a2c089010e3cde19383208b5319442b185a885bb00bc01682dc9b4f156c6d342f185e23f4a79ac65f09f21d8255fcabf19ae13dc55e4abf89e613bc55f4ac7958e13dc2798cf49e630fcc28584e49e5f13d427c8abe9e5b022404591f49e4f3e5457e84f31ad10496167812505c53c7e27b87609e370fd42144f0194ba119451f4ee387ca24ba769d09924b53b3e07492409d67138c8614e9f8c923a7a6a0cb2918be08645cb4bf79a823cc45fb4eb18c520b8274bc7470ef13a560ae8ed494b308bc52c4e91a37a018272ad1711db938f60ee85489c6b069c1a74e2d8e8e1cf270fc1af1ad938660748f9683b719240ed462793ce087453044db8caa0c0a26cc4d907d6427431384da89b30fac27884d89c230b34706c25b062d381e2b185dc85df3f2c79c82ef204538068b78c9a9bef0c6c6dd85d49be717f42ee4dd59bea4bf4970422f845e29726d3c23d0b65362610c92e086ef0ddc26f840898d72534018422f93be08bc52b8d410ce1318e27584ad09c9316e10e8670983717b433d4be18ca237622d4c5fd0b51258e2f68dbe92c30134058494f809a00c409580b09267086c338422f845e24cc4a2c55b108b17a42be422f94ba26b44ef822f13ea253c16587d70e222512117ca5d045e211451b89330ab619445f0896312c218ec25182d705aa1604028911700612f8632f8db914b625a618689678bfa36fa4b1d2e70c8e290a4b0c4f1092229324acd1611411253e72289f4928b3f6c4e3493781f2078a499c9ad126629742da8ca10cba1f7434b8a29126e28dc4a0c4630c2924de52e855b0b6a328432e87d70e22277c7e984cb1c0124ce15989c69257116c78d491f8ca217f42d549119222395471649119222092c1248f9892233e2c1268fb8921b2e6c60d825b18d5242e29081ce9213015407382850175241e3368198804300bc013802100360ca485c490589221f423ccc64709fe1e6247ec1070346457a47cc36507de3acc1c548f7808e3a5a47ac04f12b523ce5dd8b8b04362c22477c48b25bd23a62f4858491cb044c08b84e691bf18c45f048db80720d9420a932911a3037403548cd834a03b435e48c78c16116c33e48c3854209ba45dc44b075122e67d29005048e3f2a44cc5450202152244ad1e9003a01d2445c88b181a085c5d5488b843608645c442f984963ac201bc03700d10816121823f05f20812444c0330131221e061848090e7043c09a486f929a04ba435c10f02a121a6195819890cb082c1334863899a141a15dc273050a0aea42fc289224d216e25584c490af0dac21e8398909b00cc034484b8c92191c641482f81820354240482d87ca1392413c097139d0c561688314903f46d44788308901706fc0a048038e8a1ac23ffc0fd22a50a7e0258222847b080c14f823c8ffb006403a47f988a20dc41d547d3876a480217bc447087614aa007c5e5001d016602b805905ed1f461fd84ea8e57143427347238546090a386c50b1d9e1392338c6710d8b186c3e846719e8a19622c7c4f704010de631a84e709d60de48ef458b88a610022c4c50502a21b543c7453189a23d42280c58f207112e61318022896f06d4043810122790d0e102824085e700d4084816f01ca07260a88e9100d103be2218f4c81a310dc2558f4c819b0dc486e928f0ac60eaa030c43d06d60e5a02fc1090342054200fc51f034e375200ac0352341003e2ae85dc800b001441c400d82464baa002c22f001a007c00a800500c2003c7e382ef2041007e25f8850802b001400682e900be0c2479a40058976003432782e911b6207c42882cb000a0c1c417822f25fe048c1a887d50eee1f5c3c0871101a20334030805d1ca6128c2488517107e198427f90870f9e072481784b71cc63f2421e858b2481001625d885106a21f5c3d9800d0c9e0054342800501a2033428b867c802b1244342881f000a007c00a80ef094620b4097832724da318c0ae867b07ca173419085ed109a094c2e442b981ce01aa006c00d019a034428b82f3104e08bc706881f10a20ae441642f3801a03340688517103e209c4288e0d0c8e03bc41641398c8e0a52006c22f001a13fc40f8827107e3834416813910a20ae625f86471e4e0a5209cc22f104e3834416800d09fe20fc40f88510c8e03be25d80bf852a014e091893c801b003411780cd017e017c02e8851103e209c25f864706a221d470687d70faa1f7c0f4882f105a1c443bb879d03920a548b08ebd0972010409486bf0d8a44dc35080691c3e1f4c703400f85d20c22002c67110a2003c41782f3045e23cc321822f01de195c3eb871f05e613f431884e7028a00140e381390572014c19788ac8573003c179863109fa001411781c702720ba4183880b0e4620b419785308273194c41340058c620bcc27e822f01de190c32b87d70db61c7c2c4800f0009014e4348723120d001611786430cae) (q (ReplayFast.packedGroup 6 0x157c88b85828aff15840fd857e9a8310443db4bf797ee3502800c5c32001380e0438e02a743106401f83af06c64264716838aa73f3ca43404ff380fe3fca26fc4df08a6357248cce4312321c6a8d4c52123513e462068f90a2f710d4208846d22f602729ced08f09452d665ac90029e533ca428b539b8d063d6a24cc499092e00c29ccc64725cd4e5e0fd829ea72b125431d4f298d0619ea5accfff09563ca258dcb1b056a2d629c9c54d03721512792c4f51e494e46286867e9233246419240cf88aa033a6c5c0891b15452603f9148a71f12a443951a9886a03b483691a8a71b030406a8484a5db4bb432b538b864e0c729c4d193060531ae02e804918d5341e68384f915a9435e86b887280cf00d40728066a70f020414286b6a70b328451853838d0a3fa26ccceb71b314e0622e82ec90db1544436537f8ca64df628686c0a6f70dd42d95379892a04ba9bbc49d0c6a3f4a9bac5bd24194dce330866318294dc63368430a6df06f40b3536d88ca1852110c03d0441388e31e8e22a6d717f492253498b6a4d229b4cfa32006091c7e34de788ce379a9b3c455080147be012812e913303748f741e1913207842a4514d865e4532665cccb09ee2aea9b2c0df01390c561978314a6c718dc17f4c2998be2a9c0e38c28a6c30a4c1478fb2a6bf2474272490f828a243a87bd06121ed3d260d08f48a5f3158c97c51b1a58e008a16bc2d723610bce0d082f2803f00e400f42bb81c20aea7f8c32b1fe123be27888ee9213020448440cd88a203326a1c02b1a854d6e2f4843082b315b40ac413f8ada04fa172c4c905c9497e069925e830313dc0c05335887a4cd27fcc40d1ff14c1608193049c7b1a1c71e5017886e405a7f6c5a71fd9470608191c0923f158c48f484d81ba2132468c03311a103be25380ee80bf05bc02f52998d064a62913c191244d4d661eb8fb6a47b061c91e520d8bca48320b5c1bb02d537e66fc85be9fbf19047ef50098c7a4022433c4f710cd164632385909a8700646a1479f8c821e7a7bfd35b14a9057e28a815e9c130b547bf40a3814638229abc63d0c82317211ac0f3046946262719188a20701448814f4981be3d229a9c29b255921ce0d48872911309cc44453518542175c3dd532d8a0e07ac3725033a65a40ca9a5c5e908ea10a299fc52b21fe135299bc6451e850abe15785f70c2114260e385089f1b13d47c653338d2e46f275cc3271d7145a68b48350826312240989172a66308e410644d789e6052426b532f8bda4ca694e8658a637156c7e95313913212042a2530d9dba1f5c2a787d4a613087498a5305889e121297ec51509ca18c43405095812e13e484a8280a5f317f46cb85e2a5d7194c17e426f8ac6159c13752df856e4012963c5e71b394a5694a92cea0ef179483b52c584364aaa95fc685064e0d5a95cc66305a21f3a04ac5ed0c1a02543404803807e0e24401809aa55719049634881843a2202953c21d0f461c4495c52a3897e0d42950c3d508f90fc609683f0a53f068c0e6513d89220fec63184a2a24f157489e85e920ee201c0fe804f224d1c8e2ce8722a533194428786070cf136f632587770e5e36f294ac68506b20d5c495867a86eb0dd41d152038186480a949c0f3015d4a3e343926c9d2f110c28f84a7072e3a5c262515b8ca219f2282c43f0a3e141200fc3bf003e456c81040158212005293ec43f252949860cc804d032d4976028804f0335495612d90ce8c431dd43108570a4a715f4906855f1c1d492e08981649d9b0134766523d822606d40b2522781e6488602680aa9e57086c79552018bce4cda8f3c02f04ce09b41508318a393012c03b51c3a4f616028dec4650c1d22063d18711110215ca8d8ced511e2046495d8302a303196415b9180a35b188484d51ab89f21dd2188d0231fde0c447ab51a586de136a8d0c6471481246648c831c9d7f191c3228d4a9d6f00b400e812e9d57022c22992aa84eb09d475f8eab04e23ada8cbc475086146260de9292a2ef06f438d4e4385a6390a8b9c6310c720bfa632cc650bb921c6343832b10e145c62b1855d0b6d45be6e382fe84f309e43c982e0a2bf17bc307515d8bda003a8abc1230529454e0879196a27b0fec90a51278152030c07b90e904d1446e2f38022a1fb03dc05450f58c6e18bc17e50d3887206cc359509d81d642727f4c32b06b53e6602492269f2313448e142759f223fa413a8f989f2309dc1398f90a19303b49105051810a0ca482850bd81ea4a9a828c0a720a142be1fa85e724893ace29c8eb280d700e41de806aa13f14d485e509d85161ada1c7c3d3071e007403b5099886e0ebc8d650778aba160a83ac29d20f541b60d392b0a04b040c8124eb388a63aca82dc68511b90ae622685350a2d08ce24a84a2800f092c15c80070465416633b863aa08f0dbc1925041879647a2162c29d01b20b1422d88748573092c15c50278b361fe2812c29d22b940860728068a03f0f44865501d8ee611b280bc3af23fd404e368877d098940462b185d70b5516862d0823ea01b0dcc2514ffb8792432a7fcc43506ca0fba7f6c2a308b2182a636c11b18d93f9e0d282890d653f8e040828f0d6d01ce00c807280d703a4035437788a60dda378c24704e21bc27eec4e321b93f6632f86610cc6336a7e7c40d11f13dde06e92c49ecf11641d5450989ee) (ReplayFast.packedGroup 6 0x14449448869058e2102425ccc51a5230e442582948cf34b8c19586850cde3c2433c850f118119e633c93d30c0646fa460c51127c122d6184915080eb01d46748ceb1782316c60f407580ea25e401188b5179e4e1451588c114612f3e1fd912e916b4e1451588b5146125e6341897917634194515497992f20ca44a38a27145618fc4eb8bcf176234225e7cc5b137d2ec65eb84f10fee199c87987091db125e6248897896831f948f947c184b617bc86787c123e524c61fd93cc925331bc5d88ee7182101d65158075125228c49c28491118124a603a90ba8f3313bc3cc49039096195a460c9470cba41cc3eb88c1254e2f542778bd2918330dc2778c34916b251c83988b518b62f3c27a8bd4916b30dc27a8c309143228c3388cc71a560b3498a4353a7be30f2188c5bf208901d634188a12092144409580751d460c4415188b4862341244508123118201d42df850d0a2204ac38d813d0a1e0c3417d90231b2e240c1888cba80eb228409188c120921434288812b0e3604f4096850f02da0c1c2df90231e723d5c02b8a13021e240c061939b00ea47dc73290391252412c222893121120a6c7f7900501ce0d4a498c2ef1f9614046444929853a0a8c1508beb06222d02481c1d51eea0cfc15f90049183240c498892911820b343238dec914730f47788c3a914328ac45185bf0d06228475190490a1e28ac1868225057e408c7d2900519160cfc7ba853903aa127c15188de99173c1460f48a1a09214640b68307101616fc6458631093e14e429a8f75114203b48214c8b8d060c1c82485bf27c6202c33d8ef90c0a0a8c15082ef1fde31bc645825b17414f8e04380890622240a77cd049060e16fc40585110a1e14640b681d501b2036c450cef91e72408c7ba8a1311fa0cfc50089d713da0104450537b8c6a18e49bd48a39262230462d88a2a7c34bcc25181d51cd2065a9efc21d17ad4126341915b0cfa19fc2db92a90c62194c1839023209240e49ef8f3922d6128a9efca13096232fc1978c82a37f24040ea91bf01b10b5e9eb86531daa21d416b851102c94f7634292cf248e19ea9edc6851c7a47142a6850f110d2ab656c8a9d155a3b9c54345d583be153216dcdbb02ca0b6c2ea53d98d0a42f407a938b058218cc6d651c59c7a238428891c4a7af14349df539d81ea02ba002c0052739362e0028d8a9c0700147014499800a12629d3c005274d440e0029102a6a700149a95295800a4a521f8c00507e1470e00291c29d5700147554901800a24021e1c005078541460029050a27f001489f5025800a4092162c005058932be0028caea4f7001493d481f800a207a4a7c005129d39d60028e74a173001485c44b7800a12da495c0051255414e00290528c5700143154229800a08a2616c005185939460028e50a36b00148da52ad800a4ab2927c005249d075600281d4a1df001487751c5800a471206cc00501b111ce002847280630014018508f800a423a9eac1c706d14e060e3931c9db3087476c9381210945a627f9168a703340464652af86d242340e09380a0d3143440248e1800a1a0c4705065a58e056282ed0cb0b653cfe22e908c99633cfc832906920ba4abc65853d3800a03544178900a7a330dc4998b608e1b14349be93130c621c329e7c651259d3ad62b18eb49be7179c6f953cd8bce4daa9e5c6471a1d4f2615b8b62a78f16a448f90b325f1484e3188d5d09be484a2f1c5630bfa178a9e2c6510bfa37ac9b553c38c8a4b9a9e0c4d11a15419e002832902ba44bc1ff9066a777254425140b181624a1e02684a292a7143431a862f09ca174c6e145cf8b9e19fa4a3c953128e24f26dbd06f0c7536c60e38f8c9b370b6c09749478246254c24889472776199494390cb2782143434189790e56057c7508dc703c212ec1838db11b6e366c2588d151c0a30ca9e0d26312a54a1e4a992770a1a498e2659108a0df00148374dc38a1a4a1a6d6c6050cf5346e1b4926323e5254e3308a26928f00149dd865f0c32198434283271e8a254c6e1850d0a22143c68e8d1f1a3619ec2f6860501b24ca40ef89469a37254c6e1850d0cc24eec31986530ca24e2c6428d1b21122d7c2de82311b593a1e0028f45274e4afc7768633255a3766131938a9b874f0434284cb270a370c74385e50b6e42d46ec4e879d0e4eea8aec25322b94f0632f8a2e92a74eec342867f064e254c32f866124da173c68e93bf9bf649da9dec5fd11b93d062868f40a777198c50053b98ac617f42ee93b78cd223729dace4f033942a633090a8a537195c94d880e98db31b409e49738aae25ca9d9c2cb2763048c6f651518d0e0cac8a84e399dc246f427e85ed1c71453e0f183091dd93df60ee8fe89d6319849734dd189f24b9a428c6491e8d20fe2f791f290730cbc6e8908a9063191441848378f461c447588816906317bc99447f78cc23df2059c65f229d018e059806880bb1a0c3fb40059062018c02e8851000a132441c864707ba442423a883f106e19849d7c4f125cd476e2a891daa75b13cc95e53ab8ac617f471853a9a40218d4402432384ca0c8a91cc49121213c3e91c8119227606ec78748658c760c6c43253a7864e418494a51718ca245c42fe88dd23e216ca9d2c4f71e852cee322864916754e8e2ed85e1054221926d7cdaf12c90db62f4836c88bf17c422f860e8abf)))) (q (q (ReplayFast.packedGroup 6 0x34be31a850d26be370a695c6470c8a3142694c95b120d349e00791f50c061002692c6451a5d348e329938910e934860278051033934663298a2b0cf60a8c1814d17825604b48e14d0d9a5e13d42788d530ff6352a685c687215920b627e882c9a13160431a849c86db21141b6823f8c5e18dc17f8111027a034c11f4d07853641ea682cc6f0b01319627984f91a69158695d8c64847f158411f90f492eb25d424e4205853608125e0c65324ce0dbc5e04d038ca6144433e4ceb897e291a56cc66315b133a6458845319c712446314cc786560672662cf5d164d330e1698023196132ee1698cb19daa23c471791a4992f124431d4c8d8292355a645c39f1913423c6574c6fa72e0f7a61ac2d3186930ee26089a8986b45bc82347a59b8e1e92608c3e524ed175623985d501b1238694c939b03aa23825ebc87508b636fa189c4ef06252f0634182d31d420c0c2888dc7027a3bec19248e18d0623842a4851108e52ec66e3830296bf182430380d895b3197c6714ad582f60a0255ccbd715722b42569c2a515592b2e184904482e705cc0ed4aad8d0e3df254ed2bd0fad18062ff860101b129be82e9244920736648ef420b841609b22c7c4ff0b1d207e8488d84862f13dc9734313897e45a20f0c5510c8a18f4986409584b64c0a03ac81f03c201d45378313103e01d404a81e1153a29bc51884f909e60ba45138491221212ec48187d70e3e0c5c77389be862f1cac0a293d71862304483482d1062e2e3c12d89e4953b207c0f0809500ea2a741898a6e953b27b443a850d16be29ba543c1231fd528ae463867a92e31e843d6930283c3025403a8ad51a52078427b84f31a0e348468c93d7092214348349277183e349c1f284bb279e1d4c69241e19a52251c9e592e6812b01d404a898914560784189c4f727a2348a0f0d3851559025603a8095150e07845e08313103f30ec51841e18d06057c28681e0812b0254509431389e6289a04ac075150e207c515863f012a331c6918bb115b102565158a8700ea207c54e809512e213dc2798d0d1a2e191c8828123062630da04ac63f128e37c497387610c3a190c3238797197e343456581c72212342c04a84d70a3a478254ecad3159e12fc54e481f983e01d46378a6f103e2d7e2798d1f186a24cc5af481f8c7e1a0c4a387750fce1f6438e8c89198e345468f81490916135c18a84fd103e3232644c63f128e3b74973861d0c8e468465f8d1109ae13f48ad4c6f983e01d44a38ad51a52343c68c8647187b13cc9734c3b928e30e69738a258c8e289260fc68309224414395850d1cb52f5e27984f91a052a1e5438a1296834a5c1f64a8789962a1c25d8a2b155a13e42798b410cba28c25a0c7dd0fc21a5c39c8a231682070451389bf1e7e0bb25a0c68300ea0da45e9850d09223cc439590691d421b048ad867f0c1644ec5d090b524060a8c78c4aad8c7e251c6f88a30950f01d451584cb15b212ec32e87dd0d2e2a1c5564acd9d6e3aba543c68316822a1a55cc4f115992a7655c863f128e2b645698df109de2b442488a9d1b0e4c025e0c075145629be56c8a9d126629ba5d8d3c915952ae631f8947198e25c46f8497989ee41ca4b8cab909ee330a2d4c5fd0b5124a649484f909ee34124afc46523c124a656984f5159916a618c83a30b51228e94184288c57179c315481f8ca61b02315c32d23a516b6335867a82af19442fe868080eb01d40ab862b11464e0c77686850b5a46c49638e3d0a9a25c42878479103d16b603a81570c56228c9c18eed1e8a44249ed84a5025a0b1c43481550b5a4f72451d1090d0a07740ec81d31146061c64b8dc51e6e18cc6c5867a9147127c31893dc8c5701d40ab8685176201d40ab8f4506561a1433785eb1252228c776819d025604b424d906f0b5a3d1434292cf0cf618ec2fe85cd23ee18aa494c8a327b24e0a451c1dd0995212e16692d08cf319e4386c70d08221034760470da052106476246799d8e40ec20a902a82af01d419586850cde055c2f388a30e1a18c433c8631259e0ddc85f842a8e1b01d40ab870d0256212c85d48a380ea055c386812b10960cac3429119014a42ec318867b24120d6a425c32b0d0a19bc2f381dd105621a4450871b109614448ad48a18a1a0bb4210927690971c6c420c0d301aa1444417c60b0cfd20ae97180a5084e21e4287851101b23c242d688708e1b0cac342866f0e1a4292401d3b503351c3619581dd1d1a065c21384a3024221e20abc07502ae0cac342866f0bd6429423e816d09964e1438686310c7212442499213105620bc2db83a7210241e4835907d1db610341b180e3100520be9e392f922e120ae9c284cb025a04ac03a832b0d0a19bc2f5847d0316489c05680c1018a04f41ba8517277a32c42db90811e9641e483e8f591f22420a386c157217519e643485d1824219f21a9c67d20be19ea0abc07506561a1433781dd0bd619e431886430ca6194485a84a3024604ac096882b0a1a1c3439582ed02ae49dc25d895f089217442408103109620bc4508353052a24a2417cb8f1146083c13a482b83ba20bc43c85110e36210443480f5105520be417895b11831c6c434467986561a1433785eb03ba19e4095812d12f21b0428888c10e36126c434895b0a992306971906f06561a1433788c10c7525e62868dc30b9a49da460c1dd0d82) (ReplayFast.packedGroup 6 0xbde23291bd1f1a3b8430a82f70516069c8944ac59e2238ca497c20f1d3d0a4627c84f1158907c6932892f24a20a440f848c38c66230c33d4d478cda38aa69bcd6509e62be25b6c4f515dd2ba672e8e670b863902487ca9f09e22a8a0bfcebd121e05fa50cc48b1ddd076e197831502de076a4f9c651211218ea4dcc4f925d1268e3fc83dc9053143471d462d8cbe154c7eb862c901b197c78f45f1a68e23a2009c0130be227ea2a5c683094a442424e8475092615142a691190a9517c600985f1149212fc52d8d37145e192432c87d70e22279497a81231275004e009865f0be212ec4f88647221227cc4068c3d1305203600985f113e213044f684bf13ea12ec88489f30c8e197c17293af13dd0d9e15e8e22802717c41b380130c9217c425d863d101a19643eb87d90e2220a425d88251d3e4bd4107812326ee441431e89a3098228cc3fb8a409347288c3fb8a26905324ec172812322124bd44ee87f713b1004e2f8801306cd123e2478f3509e628d2247c98f0fee262a1b3c6490cb21f5c388865f09764ba4252910902464bd479f898080270d9c2f8880d091e0b9400985719d0a2912009c6490cb21f5c38f801302b215c2247c6490cb21f5c38887d9097618f424789e114724bd43fb8123220a293a247c6490cb21f6425d863d002627643fb910913b90d9e4de8a1b214e268a086cae909e6351a009c6490cb21f5c38892f51d3e01043ea8719059601643d9865f0c7a154c9328f0b042a043497487cf024a42e427983670d1e004c247874509820e22412c9d70982276a40aca330982288a408c98d09822622086c0410cb21f5c3d9865f0c7a154c9328f0b042a1f3c086836723ba4a42406d07f0f0b192432c87d70e2212ec15e92f48be317c44fd85f10c92195c3eb871113661e144e6422780a2089a404cb6d0fee2e023c2ccff13c9196e10d8ed68be3197c2f889eb133e19743eb87e10e061ce44dc82b122fa41cc32d898302f60a0410b89d08cb717c44f5899f0cba1f8439c89b921da45f40d2865f20e61f7434b8829104a05b492c91f301da149c8e145f18be2203432486570fc21ce43ea87190fba1a5c3d787d70e22197c32d878512f2202440882b72566184487a85ed00b920464cd899d06d205e497a480d8c92195c3ee86970f5e1f6432f863d130e268c4de92b305661dd450c8a1d0c2213cc32885ed1b86285a404c9df135a4bd40bc931c8cb7192432f8981101a25f4404931d21e23a7415b92590a4e03b41998331237e18422f8c6490cae1f7434b87af061647d415f865b056e4acc92c92df0c22400c2f685f11022205402e85bc902b0f6c1e78e491ffe3b3c7fe48118c92195c3f0873900461e141a08345065e149c504465b82da192432b87e10e721f7434b88150cb620444cd802306d20ad48f9908d0a320d0407685f30be20ccc89551f58c92195c3eb8711134626f467f89d4a1e3192476b8695048e43c28efc2b31789470e2f991bf8be244aa8d6c12d025649ea32dc9a10cb6266a8d2c6310d8145c632f907294334e9450c516f8bde46f2207c3e7081e457a7dbcfb722d30ecc73251518aae3bba2bac575130144d61948e5aa1f7034c9e950f58c7a278c4e587611bde43260bc83689e7f13cc4ee4add9e7e2b7273ec9931cfa286a85fc373093924069728900a173190479a488981ba222285ac61923591e6625f87988fa703b43e9490b81da242a844c63326f9420e34390faa103197c4f24d43805a350a681c6831a0541f6277933e8a9f19042a743f189360fc272ac6411ca941ee33184d6a0f3197c96446218c7e1882835c055226916260d685889fcf17a49294505834e1412003c287000d03ae0758fe6a0c3069c86444d989e213624a7c085129d3bbe3208eee8fa710dc3e9490b834e242a12bc66304ad375e83090b892e7192c4b94571936e375c4e9455586fa15542b8505f86d22e4282ec683205131062798c40a09340c481c83af2085411e318937a9a6f13045244ce9a19610a2572cd3715c9338e671840301aa367c6744939927241ca81dc4ef09ee2bc2815cab709e6329a814c7dd0d2e306c8f94cada5d232b27f5ca8109ee2ea27c8c4c3045d39b669b8af509e22b9269bc4f309f234da69fd2e70c8e19244f84afd9cda2bf427c8d3e9efb307c7ec4f5983ba3a3408988689eaf198c32f8c7c91ab235452b4e0b9c162ca27a5c6511e953a8659184f1164d240628692990d0638ec30489009a673a8427c8d329e9718242d54f458ca24df24bac5e912e93cfe2778ade9e7713f44774f3994f213e45b44f37992a13e455b4f319e760d6a792d3cf0a224e6c2394c9d8c8e192464e4f19932613e451c4f0580a2129265ac6490c8a32d277cc3c906f52d26331865f1691327e3228c9e894318d4250927a976b12fc5da4b6b96d613dc27c8c9294e33c945b384f714e13b9e02880309db700740544b6b955e13d455a4afd9cda2bf253ecb6d09f229f253dca7b09f22daa57dc4f915f5327e3238649193d359e27884f51acd3b6627c8a3a9a5f18bc6974ec7842e2d72762c309274d3abe184887085b70c9c34386511d724f5c967867b037a0b6a648c4f909e63242750caf109e22b82699c4f31a65396e2f491d29be3085c745465b84b6196a6e2c1dd0045366661384f518413616331865f177d352e6e38e430605)) (q (ReplayFast.packedGroup 6 0x4a3c46c4c319886130c6184b6d8fb21fdc3eb865f1e6a2db43b04d4d95b6130455c4ad195a213045734c8f8fb21f5c31e87f71e6a34742608d4c95f747f4878876095e7103c57d42718bde433c7338611187e2f6464782711d152b9632b87d91e862ae45798ae515c6434456d4af38c7a13e43fb929b15e617bc57a4673a6be130c3394abd8cc62af29afcc4d098230da9aec5bd0ea14d1e4a3892920e54cce55792f5121d4c9e30c8882a57741dc0094f2f856e20c2667d2bb0639332e27c8a6c979b16f42c04b1b976613e454148e79e5e332a43dcccf1006013c7b740cb979a2c6a063c0c7011202f406480cb11ce1e3443d408f8c8e023a43dc08510f5136612d84d8a48b491431d482f809220ba972d2e504d94c660e3822ea56717a4707487b84ea244443d49a393464922949c65301a628aa922c20d211d48466b189cea3bb30ec4d245e3a772137c2f1518b8bfa003a85ecf2d0c05424629a86c0a0374a4c380854ca02329541f58a3ea013113c226867e9bf746246fd4e0d935a26d2537c56314dd2f3615b8bcc87eb0fd406c4ce1961e46f458a497192e24b8266fc31f23ba4242545ca8f151a1e645454cd184c60362667d25d2315180e302860301b1236632885e50bfa4dac46c90cb1d6931ee1688e0c977b31ec66f8cd11dee2ef490d8cce99a32efc90d8cd099bf338466f4c1b84b6306c83c5001a5c6077434288791e4a11ec7988aad0cfe18141604ce19dee33825b2cb65264d1cde287862f155a42f4163801d0e6d3d6e3248e45267a1f745dc9333176513660a484d898fb1a147ad4c7b98fa31dc638916f18f52f361598bcc93e7071c23384c30a6507c62488d2f13e5051e0a381f0996f0dfc0f84ab1996e282226bc63d0c3a191c324935d18e6135c5584fe58c8e2d0a3e3c63d0f8d236600788d90b6a08f48084cd7a0e6402439c8cd69fc316d47f2454b8992152a33cc39f0cf13bde7228ef725653bfe239854c9ac311943cc4cb7897e2812327c48b263119363268ca30c9632da326c64d0c9e358269ac93d1a6939362f28241200215fa709cf41248a4df2296c68503823bfc2964d9f92f23d0c27a8a889ac7358c4e349ad935a12fc4d44d819fc23ec470982472422406a121c7c91c9a090a5b2c4ef09ea2d92417d1411b021e32256c6851b3e12b4417458f838e163a99fc6610cc62eda99ec2b326513936726835aa07713fc85448418d0a210269bd03b1a6d20be06980d5105d4c8e34290c30cf94c7e7d686610cc62d12725d25f21c935566f5891e876f35541db8e4aa0934c7c3ba4fb7a07240c47db9048a61b006c0544ebd9d7a01d21bdc37b00614c0e33086631979206e40d85e09d9b489c766854ca5f3428433d52e584ce034c06b8605273d4b460b381bd0cf94b3e508832f13f940ce30c8964a03b407481952c99c1e013487e80a90852031471f44998cee162c2ed437b89320dea349c09b0d261ac26acc6470c8a3562963c63d24b147d696c91f49d1f186c7475297a2be43fc3a9528988ba43a292cc7d90eea19843318cbd20522eda929c9a30851491631892330e5537ae2b185fd0ca2365c6f585dc99af198c3308bb7197a2af49ea8cd6a45f19843318a06a34b2714279897ea0d314348d29068a37f19448df45cf8b9e0c7290ac5e723a548264e384f712fd480e18f91dd249547d68378c96a3cf266427b8a5ca3bb034c134831ca387013489451bf8ac64a346cb85aaa1eb169429a842109c93dc687a89989b0311ec2a642c39b020b0a7b7d1bf1005385670a8f711edd34a62a08d28a37f02b4060871a87ff15a48f3892286f70ffc1bd512988ea179c21850f594ba071c5104f7187663dc2878c4f31a6313dc6984e8f8c7e3a3a7fec6610cc6337266cc6610cc63362491c3f9242919e61d085630e6d0fde1fb84ea8497022c042867912450536125814c9d7b16dc75e4c819ffa32022a4c54d0a92040c2268480a017025c14043b7877a0edc80550ed88ce118c5b350a7936a130c4d6423f8ab608fa81ac44b090940ce5118465145140762338463146d401e86592a911b1400611e8723001d3ff62328c869d9f3ff47194d679ace4e1261dcc3b1369359e6508ece8a7714ec6b34fffa1960e527fecfc1076e3f127f2d0cb0b3623627ebc2a104cd2ba62ee85df011641ba125cfd704962ba27ebcfe52002401a7d6cc9f1e85167e2cf83749c9b030c06981e29c97392c1d78e4c9e6703940e84eef820648ba72fd0431cca0ef48184395a0660e5499e8e5e9d9f297425e8a4a9d7b399482183b72071359e6b3902c872b4c8c1ca4e85853a182a6b3ce61076640d241dc83b098220ca69ec12d127912864ab84a095b734b42798ada9a6b3a141784c659ace34d42778d3c95c731945714aef89ea13c427c8aee9d0b17a46d18e0f009e02a406280f7081243aa666c9d909e22772620c4c11489243e48784f91881332666484f909e22a32664ca8909e62f6a55dcabb09f213c455e4abb999213cc55d4ac38c8e468427984f115b50a461488ced09e62b0a560cccd09f22b0256ad17d0562085c56a4adf89e613c456f44fb89f61cec1f64e7194ee13cc5bd4cf38c8a191c6794e678c8e3cca557cc91155e13c45594e5d8ff210a2724cab509e63292720d01d119938ee7388fac9c57119484646218cb21f5c3ec87a30c41) (q (ReplayFast.packedGroup 6 0xc0e1818097015e1a1432a907711722f5c72c88c10cda214246cd2d9122624e2181c097015e156c342865510ea36fc6818c6d0caa461c72c859d0cda0c0c1ad86390a721272460cce3127909ae16a9330841719541b7826b2142082c06b937a9173195416988f11daa0dbc78784da815f02bc83b80970d0a194c51588b5819216f413acbcd0c6a345c25140afa0ee025c2de86850ca636fc515865d0bda030c15182a10fba02bc03c82750d2e2444586880f161d2146991835a8f0b238c8c982fa8b5f07747ac88c086cf194c94a40bf966e13d45984097817e41dc04b85af00463d5c3c28e3b20e612ec1b3907e8f0b02fc83b80970b5e008c7ab878524c6161469f9109127a327c42884bb22ad214663884f518ed174631885d0901b13d44b24785980a30046058c070cc639ca3b4c6610cc631d205fc5af017e025c83b87690c92008c7ec8b6525cd135e26b84f509de2f6a3b4c09720ee16bc05f80230c922d2432c92e70fae1c4449e812325ea382a2a4c1dd0d0e15245564751828a31ea121c32923a502fe1218785017e16bc04b90770486192432b87d91be218f40118d8509ae1d445ed84ef25cd1d4627a92e6817f090c32480bf09764ecc88240bf812e41dc2d782430c92195c3ef879d0fba1a5c6f88013004602fc5d98bb9177a3d6c77085ed09fa416a05fc649017d16be04b9077091d135e5f687f717b9103e195840f0a1a4002121d07709ae41fc83b84d713ca090c5c88c4324323bdc3b48585188d090e324907709ae27940098ef7048616143a8921b1735090e32b87df0f3a1f7434b8243243638e43288b9a89af025c247ceaf0025103e0ee82ed1dde22d21a1c6852159090e26b8c36844335e497340978486088404b90770686161425d910920322dac64f92e686870d0c12184bb221241dc110840f0c9219643eb871119fe332496d92e6881f192425d910920ee3c8c83892e68687025c2c2907704422cec32c87d70fba16bc34b8343091e41dc20747519dee3182247cb3114d642e459e4343964627948b78b2c8487088404b9077091e192432b87d7081e1c441a1866d0cd2161495d88510ea220344948242901b442466492db20e5090e184824311b222e22c2c5b5230d123e31e865d0fae1c442c2848f101a1d445d68a8121722e8a406ca97101a27922c2cb3714d6203459e4343812e4d242c186350c5e0d0c2c290770442192432b87d7081e240c494c2a50c92195c3ee86970fae1c4424788510ea2185423289c092072364184936891b30f6c184897a90a33c8c404d17113c9123e388863d091e1d445fd8a8f21722f72247caa518863cd44f2440f8e22192431e8a71081e4bd497381230cc2197c24745af965229dc5b390b9170d140632486590fba0d7e34b936c812f088428085af054a18f404b84c3128e24a41af8c8112c90d7e2618929128e4ba204bc22108fa0d7c28085af273a0a9440488511752324c55a8c87042e118c04b8ea690a312ec32486590fae1c4467f8b02901330c460588d910a114061108a7b06be140423e8809120529ee280835f044229ea280c2210a012cbe32c87d70e2233fc7ed8b6b14fb18949734a7b8cba442c3a845af86be08842d78a7b120629f4581cb030986251c49492e917412c0e5478ba917ba13e4324869925d2048c330910517d929f6159821706123e4a481c47d0cba1f5c388875114fa4d1c2338dc1120641ca53eca8f17522f545ee84f91606118c6e04a7b88fa18f47918501186223646d782b3171e130c5cb48d988c61da461b45af844211f41af84bb0cba1f5c38885af0ea2202640484bb0cba1f5c3888751268e119c46c866512072dac3248d9e91b312ec83983091b65202625d865d0fae088431e8a8f17ba3cd483b8bfa8ea3085c67f8b6b1fbd16be25d85019e4641cc32f907713c9135e5cb8c4308c64862247c93d17010d7e110835e881f2ca4840840e86bf29c4184835f214e251c9748b2e881f3c7c534435f88fa29c4839934721da36ca138cc4b02922a82136c5411ee909067d18e61049a400a110c2410976088449d907725f6342488481230c6a18e424a85b50b0604bc64f866d0036480c7be86590fae1c4499992e68443090425d830925761a1c2b6901b04da4b0c8d78eef262615349c981df26a64ab449591b500f20a0c0078903044231f42de42219d923e9435782491bd208847f7426d84824aec34384bb20360c241af875104da3d1495f8651245e1b0427e88151022135c647865884db0c242de8ec91f4a40147328277049a266a120c30925761a1c138893b099241dc97d8ecd1a12442431886350c7212542da8583025e327c336801b0092195c66f826d04821f7434b840f054a46bc30a92750b5d103e6c68d5b19924c7a138c56d061209c48d7939d054a1c2c32e87dd0d2e1844207875106121974152870b235e1f643eb939d03e234e4202870d147a18f42479072881f16f43e48ec91f960ea481c8501274240c2138c8d90cba1f643eb875106124aec343835f04e24aec0f882db1a721c4431e907319922aec64c848f101109c632e87dd0d2e1f5c3d985bd1b723e948028e65049a3eb453e8a7b081e09c45ad48d98ea2420473388d886bf01e444e80f91a8e0d7a671ceb719c5399e0f8890f20e523666bc875121022b946978bcc8ea34aec3a885e50b7a) (ReplayFast.packedGroup 6 0x3742460c0970b72140426c881104320c247d2483b921e4b9a408c63d17122e2c5c88a7f1c8a13e454e47c7a5ce0b74331821911e51e9662d92e70cc22c4a2cec90f1d622c9a280c70d1022168464f82a5265e204438691af0d0a19fc1848e8689b3025c31e859d1a7614046df85ed0b8a13645c28b4716d2173e331895e89b3025c2f68d3b0c7a13642e786190f8e1e2412b869717ee085c8de8bde8b9f025c69d85ed09b2173c2dc85fd15b24b9a2e7c0971a76234c2e744d99732306415984d88b8b21d46df8653064e23c46fb8ed48a03025c2ce863d0a0218643248c9516722adc5d5888b05664252280c9af0a022cbc4e4450197322cac6228c5f181a0acc280459d812e18f42e2859d0f4a36fc43a937f0bda13f445a883b168e29e45b98b7d091641ea41dcd33256e18f43e3883b25cd22d61698cb105ad1e9604b859d0b8a204456c87a511b222d49748b38916b2b6446088b491b307c469948c1a5d2222c12b48b59582229e9748c788f4b025c65a87a51e724b9a2e7c0971582173c5a34811864e4f5c75c870d233e05940158019005a39dc6eb470d86124afa2e2c0970b8a1c345a38f390cc64b9c3238b728e1b171404b859d0c7a20446df887526fe16842f684fd19b234cc2dc87c70e1a20ee12b861d234241ec18047c797760acc3e34811812e16742e285a10f4b025c2dc8cb51e321c3646985cf9776085c6d292e68b8b168416b83270d0a474c18492bf274e46bc3198e870b9d16862fe805c8b3b2e645958f1d0566167460c866325ce1f1c32485ed1b7e30322ced3d7189e315c2c0c6471d6115263eb854f0fa9135e0468e8c880b19741f8c7df0f3a3e321abcfab14b50b8e2dc83de85bb42d474792e68497187c3e187111fb5082e159936c83ab38941d98f9e829b0cac1848356815f0b744b6409784ea161404b86550ab602bc31e9077061a1604105826b029a12ec8848fd910761274249908f102a444c20384a5025a253c2a4870d222a47720a6c2750b0a19743eb87110fb2025c2ad90770caa02bc1868581041609ac15f91870b0619a433685c51fb24b1c26b939b1a064a6420287a5052205349798087002e00a444e8d2907460e54125414d880a07540a68e690b39053632a855b0946458c091889d129a0fc416482e30b3616844f2814d1d410a46148902919911e962ad826b207a31a4816849d094a33242098493025a229c64445c584ea16148848f45099516061698c3505f915266a68ac30a9219621bcc32924cd09d62e280af04ea41fc90882bf061a26b415982171f2509d613a90770b8a0de401180af012e236432e834d0fae1f642c087110ca61e9432e87e10e721f7434b87d70e22008c46c8d43127a442464b8123079e0b2416a82e307e2279460e83e520e61d4c6cc8c6119722e6a13ac5c5194216f49ae85c506f2008c46c82748f4b3f6426bc63d20e6364474984d719322d922e2c0af012e340c3d28379116a41dc34180970ca628aa2ced261211d0c7e1698bb1063d142e071917a87fb142c1fe927686f30de425d910920ee0de42ce8811015e17146778afd18ca3cbc53848118cc2197c73c91748b8b18f433392e70e72191c3228cf315da354c9c08b748b3b0de483b80af012e1a0c681937f0b8a48bc2ce87a592764bec3f8830d22e517263eb92590e22243c8b28aba8b3b16746a692e70c8e34922cec63d0a92196430e86470c8a46845768cd5191a357a2a4c63d0fb2323c3fb8ad086f341dc057865d0b920de4460854886f3172432e9077015e025c1bc85498a9216721bcc2d30ca60de464b45498fba1a5c3eb87b30c7a1e942a489e515fa3fd449e47a58fbe1e743ec8b6d0fee35a467c8db115e9172683b80970d06340c9bf85c51fb241cc5618ae5121e2aec8ab893a8b8b194c1698ea31a321e94636459da3fa18f432e90730b3a1f5a2a4c65f15e641ca1bcc3791b8e15222cecafb15b9152618693628a8b13f475d44d98cc61f1a14dc5db09be1a02057c0af0b0a0a6a181c4c91dfd0a6e83b8097060641dc14d832b012e2ab401186850ca636fc43a8bd725260d6c97c8a2b0bda145c06482a3092234f4884893d069a491425d812324660b2432e84eb0fae0f9438887b305c627942e485c50aae24321a6c635235a128a150c68510ea2f5c9498516853702bc2c2829b20ee025c34286531b7e21d45eb929314560a8447888c10a2d0a6e05792fb0c62132488485850d0e41dc04b84d9235e467c96185d51d0a3ca414d8f6b069a237a26cc0af25f618d42c1866d0c721a1c49d858520ee025c1ad91911a3102be05784bb09b2152465044d9815e328404b9077015e4dfc43a84fd1b7e17b42a284bb0c7a444c40888150b3a13e47ec91e108c6280451784d9144d151634380af0976025c9618eef235e15142a69353069a237c24e459d8d0e0c9c76a835b03ae48e424e40afa0ee025c057859d06561a143298dbf053a231c16092c3233e3bbc471820b01ea4a5445c8491120242ea471c32b1782008a45cc32b069a21a40ce812b12311676471855b015e0a9483b8097117236fc63e85ed058203048c3859d118219747ec87d70e22195463684db0c720b24251812305c6243c3e348e3815e41dc04b83038d0a194c6df829d118d02be83b8303012e02bc55680230ab62364105826b09962146252812d1ce9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c0c043138ca6172461f890f27310b7e62d86530b920a465ec8647111d087e6108c5b1785054e3e38a9e828f051c27a84f909e2016432980bf02a63c8c62d8a8e82a71a0c2e491a1052219620a3c621012e0e0403a81470e6e048c49d893d18b624cc0a9821f05be071c1bf831316210dfe5f18301897e101216fcbe50b022fb210fc0bf178a2f246b08bc682a72a3c2328a8a828f0164310837f070a0b742b78153061e18f410f89e50cbe4b9c3f387cd20e6187432387ad0ece12ec2f591091542312c4628c4d07d6355c4338146843f02fc04b80590c420e0403a82dd02a6194c169830107fa11cc287821f0cc24b9c34c82de843f31545ca82b5043d143e6118c251ac2309a239c3fd192e24f488489d50ac6048c25d85751a5619746f08e47030a1f7c13b84190f3a14cc5cb43fd8c7a2a6c5528a7f056a11948198f4686033d3432982d31a061a0c36084c90a1e16847518dad1dfe49d4301847301f20f720a9c05902a60ff4329865b09e20c043478aef221212ec02993008d1f4dfc8d08e6d0a9319642a985488cb70ff40a9863d12661cdc091893d1fb24b9c30e864716ee2d0c5398c8d16e117ae30e86530c7a1a0c9bf91a107d63b7c85543fd82a601644f28c1d07fa3c8c9bf890e87fb18f497390730c3a191c25d91091826312c1388d5686032aec2e488e6857b158c657415382a6016418089330ca60af433183fd1e46243c2e4cd2f2112325a1fec9330d320b72180c0970602316c33883fd0cc6078429784f509f2332454781f1152514be39b8a8720e50ff662d80bf012e2c6c31087370702048c03a893d1276335c5da8bb88603054c02c863d0ca60af433183011e46199c39c8a69160a4f54594430186021884085890f03e21e92180c683017e016432980970c7a0e0403a893b0992048c70985c90cb20b7e3238b24857b2a645c582b50302305c10fc1c708ca46ea0c0c6830b4240a4695865882a702fc0a989331536303c27c866325ce191c6114153817e2cfc3318ccb20e612ec5908125857a1cda048c2472651016602c809112663c8c48781f107f902460488059024a192432c87d70e22196c41d8b90824b24cc602409180b224cc0488f23121e07c424892fb0bd5024602c862107020b7449980bf012e01d4048864925d2196433088a31181024604b888a80b301645918c5b161d016604b81250ce2016427c830080b304940a98671042a087c310873707020dfc09182df030214bc32492e90cb2198433189470faa1c6402c8091127a24ec5bd452f98b62c1a0c0ca6b127a4ba43308a7482a7049405f8c5b1615049605f8097024a13e45344125964218841c08b1d00ea4ba43308b2709224bec45a40918c9219643f087390fbe1e743ee86970fae1c4436d8125038e495c880868f0d1a0ccc19886d902a6060404884190d6e46f4223852e918302fc4ea88b583ca0c1c2ba8da08c4318f4310861b0c324b2a1fec097017e004c487849107fa4bec25183a900ea16dc1838fb68bd7025c03a8381021617aa451c8a309924bec34191090c6240a45ca48a38ff63092447cc5b19923ac45ed48118aa22862405cd6318b641fa3e4c21d12ed1f1e62d8a888f4b311c27c8aa88e6f388c30c86251bd917ae76c89948b9f2bbc56e45678412230a135c56704d515a62b18df289b313bc56f440f8ad2248a177cc971145081697191c4824306a47f940c78d064e4205fc09709b202fc063840f1b7d031e05f80c71b7e0a7426c88750582467c07a8121040a16bc86d42058ca60cac1698ed5199e352a090c0bf0ca6025c26c832b018e4b0c94a8dbf053a0b0407d80f5020607645eb8e85054a17b443a8e9526fe331c0cc812302b6048409682051b6e0b242e782ef1c1a4bfc9808fe48b9f16e42e784bb253a19722e7c3e319423602063c0bf012e13646df80c7081f17f420740c7812e136405f86851fe236fc7f481d30b72031c301840e818f005c06341f58c16231c22a845b111d02fe04b84d9081e136405f860506561a140a682c103b23e0205fc09709b2103c05f84d90d0a053433d867f233e46bc28b81f50e6e16ba207c5eb06850bbe2e78663163d02fe04b84d9081e1a140a6867b0cfe19442dc87c90612202c6dc8fa505de2fdc4458b33017e235a2e7ce0b0f4914b63288ec48a03067c28b44d9812e13642808dbf0bda14b440885cf126629c462d8ce116121a5c4ae45cf8c7a3c8c16e8bf70f8e2c7c2e78b228f8f0b7431e87c7043218644af8b909023171428047a5a7862cb22cec25b182d14b628084d926fe14b42ce87a518b63324588933f27311e9626c850126fe14b4499859d921e4dcc16e8699164a191c2ce469984324e645c9452da6fe36fc16b85fd1169140626c85010a5a24cc5388c5b160e192434c80530f4914b6791852d05ba230410c88108a5b14b45948b1d164611943248f47054a1c32296cf2310760c9c3428b89172e2e443248e4508ca1f743ef8f470d2e1e7415291bd06b617b429684bf1725230658f88ed163920ee10c82dc8a03136428088c11076234c0f88c5b19922c244768b069077140441d8b1f163a2c8c5348663137120ee460850109b2204410c90b503e235e441d48c18a02136446088d918b62c2458c8b0f14ce198c27c8e5491b32304469c93309b1230628088c116762c7c5918a690cc6) (ReplayFast.packedGroup 6 0x99401843498c02179c94685db09720fd21a3c1dd0d0e0cac43c93cf1e610cce2b681da866319749a087d713ca16c4091893d10050bde3ef879d0fba1a5c3eb87551f420bda197c37720a50b4669e9066844306f487d41db844a02fa0c0ced3221d05ce25d91088217087416f405982a6042c009818100b205cc324865918b60d1c8d28c5b25d219844e2417382e601640c086490216004c0a98659201e1f5c38f913d0442076c16884f3140d0b4691792e884431924085930325ce13cc50b417380b20604324810b002617040a9865918b63a7c3eb87d50e3e1c6489e82d125ce05cc1108abf065e0bac84581e10de21a52110c10b002618ac0a9417382162a1202cc1810c92042c32c8153002605cc11083471e7e192432c87e10e721f543bb87dd0d2e1f5c2e0840b0c7e1d843308623184a233c4658b9522b247cc846836906620ccc21d80ed038e23343b987950f7a11b428385fb00b2312a1a3c7dd0d2e0fec2f390e9100e3aa422e80f70c1e17b49d492fd0bbe144c66842218302192408586590fc21ce43ee869702a6004c54d885d10b20884551866107e213bc53f915923e642341b48331066610ec076912a844329fc944908c82e7042c0c0801302a6088432486590fae1c7c89e937325ce13cc60a8c25065e05cc18a4221830219240858a9b15320cbc8ac8a7e8303088462d8a8103022e9c2798c5b174e1984297418198b6042c009815320d23fac0c042218216004c0a98c0317120ad41a38349181219841104347952e41a41a38c0b0cca071c10f8344868f41a46bc834686270c4c6bc437784ca375a1a4ca9709e63022109c5fd237d0586874880708ee47620afc475114a132497d893b0a9a0ddc88c842a8217058410981530692042c2e08eb90cbe316c297815f05bd0d260b082130216197c62d83490c923fac2974349821605841098c5b0cbe15245dc831715050586109810b0cbe17040a983491d7235e40af8f6325cd057e6fd86850922057c0b0893d2212132c72b804d085611dc8a743499af2042c10983490cbe4b9c32c8f630fae12443d984a324a20f9463143498cbe0d2418b859d172d0d2654c825b14fd0d1e54b831718150c4e323864907fa2e92109c10b0b820d1c109810b0aa6197c31f83130c920b2c32c92f10fad0c4e109810b0cbe14bc62d85c1062613cc1c18ba68427042c2e08213068f0b6c9eb8eb91082207a109c10b1af219643eb87b324ca1f7434b856d0b82054c2a580751e160df42a9909b008a146432f840b0c7e4b9c1a3834909e60e0c60a8b951896232c22f825b2572084c928848d16810e0e248850d127a1cac9e784ac86931ecc2a9863f153229fc550825b2572122c2e39251088213ea1a3ca9718022e24279825b181249442868c1086272a044258aaa85a3198455e410b82160b441a38c5b070a0c4c5fd812309ee14bc49e92da868f316c0a986850bce49b489e933f05be14ba168c10b02a627942f3868524da054c6bc86590fae44f47b1837e8217042c62d89331335042e0a989e50bce4a3c8348d7926e6042c53f8c3d1729042e0a985e7251e1a1c8d3906907fe3db416884bb068e35e432c810b0fad0d1e34393bd0bfa194463e936b2532144475a85d521950b460a985e7251e1a1c8d3865d0fae41a41ff85a102174dcc6bc92e70f4618fc23984f3182a302446588cf18963164168810b0aa23bc43e782130912123497d85510ada01d41d385b70aaa0e4c2c88383207217d43468347069240547c19055034a4272239d3730c7e2a6454b8aa315522a84168864e880b2fe45d48be510222fb21fec21d0d890fc69748a96870b316c8078bac86ff18fc3b08f8526e6087499f431393ca316c54a42dd9c9213dc16e43019ce213dc7aa42df85be13bc2798a8e85bf2fb427b8a8c85bb13bc55942918bce4a3a0f8c02d02c9054e0a98053041e19c20a9c1531e46014c10782dc82a7014c10781f102a60b720f8c053041e3bc43d282dc82a707c448740598982441a029c09700b228e404b8059017e014c69d83010626191c32c87dd0d2e4b9c330837f02a60b7c6b24153812e02fc02c80531a760c0414883130c8e19643ee869706fe1cdc09191050976054c04b805900a6295a1bfcaf91c562a42189c09700b202fc0298d3b06022bac10f8d51038e4c745b942918522313a180cac919e233f432384bf11ae195c33087d70fbe33dc3aa879d17963b84248882d10cd0b7e0e383008523317c61482df097e0fc2029c05300b2025c18982911a650c4e04b80590626014c52286470cb24b9c33086830ca60a448148bee8523194c2e440538522025c02c84f9070a4ba43308a4f00a60dfa1c2c059012e27da1bfc29109f2025c02c8313193a303404b805925d2196410f86610fba315c34b92af17310a4604b805906262a9c1bf8d3300a7014c148437f80b2025c55b8c9d00b2025c9748659043e19843ee8af10d2e4abc5484313812e02fc02c8a1a85bf313c9518c5e8523016404b900f1e6e1cda0a3c683028d054e0e38404828f340c3018ea280b3051c02c82df18b6054c5ee84f70e6e048c49e829085bf02fc0a3805918422a7c7918c43038e417c10fc63d0e621ccc99387608303014c39b4059828e01640c0821f18b6194c2e491fd199214ba10fc9e50cbe0c4a0c0c14700b202fc10f82df1722)) (q (ReplayFast.packedGroup 6 0x1f40808f5f0452207e0758fbc8453030406180bd088a11047e08fc312d6138c11490da902f01f4719803312f641aa0d1c1a10346202e7a886ff9b8e3c822bfc57f0dfd149631f87e685630ac410b87d710161f82291cdf507d21c1210cc2b30432375217ac5250a4e148c17a45258e1614948dd4811979e008a405c7030e221ce41408fdb05ce45f416783c4900742f43054801861a237a3e7c6410ee9080627f84ef0f9a08043c381c11dd51f2e10b910c8f8f190495e47bd81ca44aa2c5c4e30b151e961b2841524fa4d3404d41699ede05a23cac64523b63b723c9d27b10891d9e35c80228b1313442c44755844a02fc19392ee8d73259c32986b88e67348411146f9825a423a378d19f1c2d15be31e856e848b0cac12246dba0ee448a2b7c6671dfa4b9a20dcc330836339c36d8c830ca615bc37886b9197d1bc65ae841b19ce1b6c6418dbf0bda2f44239cc9908e61c5235cc3270d711b6e5e8856f1a2217d45ae46c5841e474404b45f5856608c47008cfe8837106c689856f1a222f4415a88311a29106e5ae85f504a6106c320894717a23b1c22f91f30f861f2c38187110e7233fc8b08ad5190632fc1bc8ace8beb2f4420d8ec7210a1c243e591f288371a64687856f1a22249c49289470bda003c12985f70bea2f4468a82b50c8a196497386951e8e1f5c3ee87e10e061a5c39c827d19720da406f841b1c811ae61698ccf063d1a662b680748adf15bc2f68c3316ba34545e8824ba67a092c91a468f856619f22b7cd1518662f442b78c5b1a1d15be6198bd10ade179400782530d1e19545378b5d045a085c159910d19361be4382468f98662f44641868f0fae1c4467f8b5c8d1f34547228c828c53086c886870521e61e2c7ed8629102d15be5ae856f19ce1a3632886850cf515be15b833d1a2a004c5e880750ab619446898c330cfa32fc1698e370b5a18ec1b7856f208d19f610b8df50f2632622d6c5ad24cd15462a88b5305662f2a32dc4c90d0611d42a6854b094a469c0c9832c8c9f26d44d092ed133918ae072806e850f016c041843d0d6d091e14382471d11189e6ba8cab04622e0a311c4bf1d01188634391d08c3b19044004603843a0b340a28e691c223cf43904601939e096c50845fb883242dc84c45eb8b364aa22efc20f0bb73f4c04b45d5886a10343f445cf8e760e92221d1370e8e12c42218ddb03ed172601c80691c3203947b245b7856e2a122d9c5b316220ad45a645b3856e477a2cecec31b9e0ecc76045919dea37941d98ef283ab07547ce458f8ca61e1443a427585e209d22c0c627139d15d624d83dc8adf116c35c45619f82110c7e445558c8e3a0a2a8c2b7056a2c5a25ccd0327364a6411484b901b10ede67483b6874f47dc3fc83a706e613922a4c7f9117610a2299c5e51a15144e33084ff1fed143e330858e89f7195c3ee8697252d13768a28354897302949b844ad809e1bf2246c647189d12262488f171e0d11ce34b923488bf4b0491a440583f615821ffc5fd1d690bfe6628f5d04322e52069c2fd256a0bfc069813c87070e0c4cd821b136d0ff675b8da287ef2f5c28b887487eb132425291c306250fce52184ef14810dee49e812d025641bc1bd43f1809e43f21c9c65310850df6577837c870b25f427989aa8707087497b437f89ee13bc25f8ae686fb173c26c8d3086ef361c44043579c5a4c42137c26f1bfa39ea1a4cf11238e03f421843478ca64242189c49d26f21292188c5e707f210a2120c241062615b4188847500ea09b6260826c8623090425d8313029a004c2f380590ada0c2c188834900ea16fc1a343118626090425d85ba84db444c62d89da84830c4c0a680130bce01642b6830b04da0c441208349894a06448cb426d844a0c2c15f8013099201d42df8fa5200a0d1c3ff8e65049a3e5c136833f20450d1e2f38f7900ee397a188c56d062109060a6830b057e0c4c00985e70ada41142df84750482473c2184241844a3e8c1208b9d1f2d0cd67ff842886630fe40184313829a004c02c831325b2056a189c14d101615b41128307062616fc1984313829a004c2f380591d520834405856d06260ca419a85b90ac60d249b585fd0ad21944069815507f209943408eab20a2066219ac14d0ada089418383319b723e948398bf709de0cc2189c14d0cba15b418380130626158c15f8deb0bfa19446aa8df903b2314a198c2bf1eba49e496f8b2682b7179c2488bcf07f64a043e8880502b641bc900867727450c4e3f087390fba1a5c3ea87d7029a0dfc1898c5b06623bc46158cb918c10cc63f087390fae1c7c19884ef1812305441c8c2486631f8439c87d70e3e309c6058839182d0c4e1898b9509de2e5a189c665080a13bc5f881e1176d083623b911083b316cc1e785aa83a704b4992414d8666016419586850686469c832814d03ba20ac1a388a10a2216ba0a6c38300b20ccc189837d0ca20ccc02c868520ca01ec1c1831306fa18c4940862f0c660cac8d3835703b2074c251812b030e0644198820f06ee05346c191b31d0a083419a83f700610dde804837708560644251437d86561a148d3906506ae19743eb87b30cfa19ec2f6845b264624f42488123030e0df477184ea8707016419586851f010d5e55883572422212c83f437d93ca4a9c14a8bbe86ef035c1f98eab09ba19fa18cc319251a) (q (ReplayFast.packedGroup 6 0x140c80b8fbe801703dc7e285211ebe03fc7da80c1018603149278ead01f238cc21c810306d610440058d410d561a9c3a5873b00c213fc1f6400b81ee3f142088103018609dc1398f871f661eec2e083ef0eb21a7c15988d0801303dc7e28fc90872040c0058fc100123ab40678f5f01f203fc7198fb5006601ac7e184110d46142c1538de280d703e4719803301fe3ed403580f71f8a10e408180db045211b46f1876d12f61aa43db8273057108a607b82271f89033e03e805b01ee3f1421c810301b6033c83082ba819f033c71980fb103e3ed2067c0f71f8a10e408180db02861dbc114406b9f9a01ac7da80fb01fe016c06780f71f8a10e408180db0bee17ec7df414382061a7c42640cf9ebe01f407b8fc50206418434d883a80d703dc3068fc48013002c7e08fc901ee3f1407a8fb5001201ac05bc60d1f9901ae7e1836b01e63d7c07a8fb501e238cc02d80f71f8a3f2408185ed1f7e10e401c85d5081a378c3b7876d235209343a08757050a0e2c4b88ff8801303cc7af81a701ea3ed402d80f71f8a10e408180db00121a6c352869f0e8e1dcc9c380b708da18347d983610816033c7e6400981e63d7c0d380f51f6a016c07b8fc50872040c06d806b08da18342058fcb1f9a050c7d9938700121d2c05b4143819e1b7c2cc896c801303cc7af80f11c66040c0049020816f040c07b8fc501ea3ed43068fcd0872036c236840b123a03cc7af81a701e238cc06280c1072e1efc25885871e421b7c7d989090f22141c2668d5d080218ec0168653028501ae0798f5f01e238cc07b8fc50206036c00180f51f6a0a147d9828b1f9a03c471980f700d63f12005cfc90016205c7e180b71d5a03d43488fb480d74d447df897b00d502de7e4800b102e3f0c08180b70d561a7c3488fb501f620ea05bcfc90016205c7e18371017a02dc71980fb01f23ed47af828b050a3f347d980cf0bae102c86e8dd3051a3e1c77488e503fa3b9a05bc8171f8602dc07b8fc50872040c06d88390d361a940f5877308da102c43190b29073040c426481781ee3f1421c8103102e1dbc34f881f1f6a03d407d883b1d59207e1448fbc902f040c07b8fc501b611b43c9c40d1f7d002e07b8fc51f92002c75680f101ea03cc7198fb50f261a447e185d51f7d1e4e7198f5f01ee3f1408180db000701543b7876b0d3e418400180688d2303dc7e2860d1f9a409c7e5400b81ee3f147e484390206036c03e800b1e42015c0d886b30575002e07b8fc51f9210e406d800b1ebe03e471980550d221bbe8a48dc71ea11a8e719805500fa03dc7e284390206036c208846d0ed6434c7de400b80fa03dc7e28fc90872040c06186910e76418402a8001001638cc07d8fb50d463f0c208850b07de09dc13985c11f0e1eec7d946a380aa38cc86583d31f951a4608180f71f8a036c15dc76b045311b4113c4191f7d072e02b8f2082673ba423d8fc282073f2c08183ad0bd63f347df80f71f8a0ef471980fb0c1a3ed2081c0f71f8a3f041d78fbe8203068c35a40fd9ba6437c7c340f781b603dc07e8ead1c6600cc080806904aa08a47e681031f6a03f471980f71d5a040444c8be70066036c03483ad0bd504061148fcd01fa040412a83ad0bd63f2a080c1011ebe068c35086eb02023d7c07b8ead02063ed406d81331dd205dc416413382663f1c34e86a90d361d1c1148fcd01fa38cc07b8ead02023d7c0818fb50182072c1138fc11f7e03bc7e4847b239a222415d447b82da05c47a881130ddd11de6e48f50888f3ddc6e9827305773e1c15cd3511f65089e86583710d461a4434e86a904523f3407e8e3302023d7c07b8ead02063ed41e5847b08ee2fac0678fb311120aec0b6833d1f75072e34e86a901fa38cc07b8ead02063ed47e182b91f82072c1e58beb1f7e105492188db1ba609cc2b68f87044e3eca15cc69b01fa38cc02a80f71d5a01f40808f5f02063ed421e881e83973f0c09986a10dd61a7435480fd1c6604047af80f71d5a040c7da82b90396146479982b524863efa15cc8171f7d072e7e3841b16c212fc5b1413384523f3407e8e3302023d7c07b8ead02063ed422e80db017a12ec0d181331dd20ae41e481cb1f863efc2f58fd50b4610545f5801d00ea1e4c5ad41cb82023d7c0d18ffb057104ce35086eb0d3a1aa434d80551b5236ac0bb81331b9a0a340e681cb11123e1c27a82a91f664d443fa906d1f850ae67e086a10dd603f4719805502023d7c07b8ead02063ed406d82b9087a15847e1853523123ef47a8833f24450ae634d807d103d08a607e8e3301ee3ab401980db0572095403482b91f8211142238fc902063ed414580fd1c66015407b8ead00fa04047af80db0d3608a435981a11ea10ae641c8fc7088e3f247df81031f6a0a2c07e8e3300aa03dc756803302023d7c06280c107920e8c15c90cb06c213347e18441082a1fb41f68f510eba08a43588899102f0acc921444782023d7c0d380f71d5a03f4719844701b6040c7da828b00aa377434f8fcb1076095440b9117208120ee4268e3290733efc0818fb5051603f4719805501ee3ab4019807d02023d7c06d83bf20421a6c41c8fc9088e069c359483981b6040c07e80f71d5a04047af8fbf1c6600cc1df90210d421bac7da82291ea205c40d0882d839620ae19f8fbc84531a6c0818fb501fa38cc02a80f71d5a) (ReplayFast.packedGroup 6 0x1941d68255077a432c7e291e91b8e3f0c75b8f5102da1e92000c0011d5a03c471980f51f6a01ac7e4800b1ebe03dc7e2810301b600f40048fb2807b01540d38521087224249c386eb0d3e074415b862a8013000475680f11c66015407a8fb500d63f240058f5f034e03dc7e285210872002431b86330c72036c06188651ea23ef403f833f10bd00060358fc900163d7c07b8fc50a4210e408180db00fa08a4236876d0ed61dc435486eb0132242c04d8001007a00cc8308f871c6643847da82a9013d026604e8ee900163d7c04c80c102da05c4075409d81ee3f140358fc900163d7c29084390206036c0bb81cb1f7d002e0358fc90012031406080c3249e03fc7568fb5013a3ba405b86d7017609cc0058fb31ea206b4104826702ea04248eb40bb816e1aac06080c3018a493c75680f71f8a48c47df40b78182030c062924f1d5a03e40a18e32813b002405b809d03fe088a04ec0c1018603149278ead01f238cc01980ff1f6a03dc7e2810301b625ec7c388d104ee1a743548227013902de07f8fb50182030c062924f1d5a03e4719810301ee3f14028897b1f0e3efc4688277230a48c204cc06b099a22c404c816d01ee3f140358fc908720024060811f02c63ef418d81b31f6602dc75680f101ea03cc7198fb51ebe2424290833f0dd63cca05bc009013205b47de811f0182058c18d8fb300d63f240d980f71f8a10e406d80b71f6a03ec719805502863f8a05bc009013205b408f80c102c60c6c7d98fbd26c201ac7e481b304e602dc71980f91ebe05dc1268ee8816f03dc7e2806b1f9210e406d80550066089c3f7409981ee3f140358fc90872002408180db016e3ab407e8f5f01f203fc7198fb5039e046c790809910d60a247a840998066015403e86d70db21a7c35680bb11a20a9c04c428981fe3ed407c8e330206002c3ed411b823648a20e7c06b1f9206cc7de41cb88324d546be40fd80d63f240d380f71f8a148406d81cd00d63f240d380f71f8a148421c932c819f07ac28340b781ee3f140358fc90872036c07880f501e638cc7da8f5f00aa02dc7de833f0512242c37786e4816f03dc7e2806b1f9203cc7af852101e238cc08180db1e424a7c374869f0b923efa035c10301ee3f140678f5f03463efc0e78e330b9200e434e86a900d635f40e5406b81fa3ab40678f5f016e3d440b78ee9009a002408a806b025d02de7df810301ee033c0e78e330b921a6c39d806b00123f14060811f02ca372405b40fd9f7e040c07b80cf039e38cc2e4869b0e7601ac7af80091f8a03040b880fd1ea23f0c08f8165099a0e920e7c06b019e3d7c00480c101e23ab40e7817102ee3d447748fb9049b01246cd41cf81ee3f140788ead1f7e35f435686eb01f63ed40678f5f0346036c416406b9f7e033c7af81a3020603dc7e280db02da01ac7a8824d01f603c47da8ead120e00fc20c8d7d22221ab43758fbd06aa0cfc1448915039e33943f68529086e3f1c1e88fc0849b05b47df80cf1ebe068c08180f71f8a38cc01c8dcb03971eac75680f510563ed2035c16d1f7e00240678f5f034618dc3198639020603dc7e280db0186072c71980550b92372c34f8ead01ea01ac0528fb510ca25ac7d98fc3086a4e1a0e5c16d1f7e00240678f5f034618dc31980f71f8a036c06080fb01e23ed4756803f083235f400586ad0dd63ef419f8289039e118463681cb0fdd03f60bb80fc82670bcc7a840cf9f7e02f406280c3255a3ed4060924f1d5a03e471980090c6618e408180f71f8a036c20c80cf1ea2372c7bb817504ee3ba47c3811500a2440c8ea83610ada4caa067c0c1018603149278ead01ee3f1420c80bd255a3ed407c8e330206002c7bb40b7899a02da005c0090c6e18cc31c80c304e6002a05bc3a51f85002e4328fb280133efc0058fc7019e38cc05b8ead01e63d7c07b8fc50a5203d47da8009020601ac2e486a50ee618342ea8fcd1f860dc486591f90b360f8a05bcfbf016e02f40628009018604cc7af92ad1f6a033c719810301ee3f144268f770d3609dc139873b1f0e3ecc30687bb1f9a17042eb8ff91f8502de05e80c50012030c0998f5f255a3ed407b8fc5016e102c00480f71f8a10447e184df051504ce7df80cf1c66002c7e380330206408435287730d3a1aa407b8fc50a52002406084191afa1754146813281fb11ec77440cf81ee3f140678fc101f63ed43068fcd071e3f2a067c00b1f8e033c7df40eba4963d42067c0f91ebe03c4756810301ee3f1420c803f0fa61dbc3a093108017002c7e080cf1d5a09347df805b01ee3f1421b84191f7a03e47af80fb1f6a01f407586a701fa3f2a156c69907150936067800b049a3f02145c91d20b109367568e3301ee3f140818fbf109a1a7439f803308324c42067c00b1f7e01ae0798f5f01ea3ed40788e3301ee3f147e0843700b6040c06d80c5018600e492080690b0e1a6c34f873b0c1a3f343058fbd0b8206947f18ff91f66175c7e1400b801203147e583cf0b3e47da004c0f71f8a03147e480090a3a3f1c0058fc11f960f3c2f583a9208e165a005c0f71f8a3f24232800b1f86030406180c501ee3f142908f5f249e3ab407f8fb500d609dc1398f871f664d4405b406b8182030c06280f71f8a14847af924f1d5a03e4719803300aa03fc7da84390206036c3db86ab0e961a7c46882ad0fde)))) (q (q (ReplayFast.packedGroup 6 0x1d643ae869f0d62034435e40fb867a3f0c00483ed099a492c7de833f224a3ed2075c0dd006602e47a88087082a069c02a80010dd21b9c372869f0d524ac4068c89926ca0a0c15380d9233e3ed205cc1710f4900fe035803f219501c601f806b00024354719801f086a046a037c00100124762035c00121aa38cc7e0806b1f8a10dc00f8fbe80d73efc07885411ebe14d47e4800121aa38cc0728fc1076600e4034869b08863c84088916b1a0604f201fc4c901e1007e00480f10a32047c70c91990fd10026078851902da0024756804d0322062c7af8f5103423efc00f8fc501da0734374869f1c3201ac719401f9f7e002475681911ebe062c7a881a1032a03c40b685190002007c719803901ca0734374869f00d20eb41df82551f8e112c24084270b49007e0048ead009a000490293591f8e3efc0048ead03163d440ca80f11f820ec400f842308ea109c7e190b11f9213a425393c0803f0024756804d000202b2004cfbf0012037406f80eb1c6500260b680f10a32000400f8fc700123c8401f93591f323dcc7e28fc1075a10dc0e5403f807e05b428c80011c66372c7e285411ebe4a7c37486e70d3e1aa4426809b04aa3f2c205844b22cd002600f8fc701e205b428c80010222464c7e480711c66372c7e285411ebe069c0e686e90d3e0024426401f800201bc790801f01a23d440788519077e213435086eb1e9246447af401f80de3c84088816d000206ec0c3818d1ebe02e47e083b101f6102c20c84151f8a3f0c89f80711c66007c7e484e30e3648ac1319267027503ee01f800100da03460388e328173061c7af803f02da03c428c80b90816034205cc1871ebe00fc0b680f10a3202e4068c09b0d5a1bac0d181cc8173106420a8fc501a23f0a037c4bb007e05b4078851900de12ac2548fc11f9202e40c38f5f253e1b9c354809b081610544b58fc2817300fc046816d01e214647a881a9021e02e4205809b0d4e1ab436986eb02a24a7c2668f5f032614f490a90dd085502e67a8810f035203c4438803f02da14646d48dab0172026c35586a70d5a1b2c36986eb226205440a7929f099a42cc7e18a15099e453205cc419082a3f147e1853d1e8242ca037c0f110e200fc0b680b90e9a1ab40378d7d01363f047e2840b082a3f0c85984cd01a23d440d4915281a3112c0b6800112d6061c7e48f5f003e03ec24040b982da03c428c86cd0dd621cc94f8f51030e3d7a037c363076200fc28c80d101de0e6c1cb80611f8a3f242c380b9088a3f0c29e8fcd1ebe377c8e08fb504e61b7c7d9406d909a037490b40379c6601b44268beb0492451475640118e8e44dc1cb80110269000e0d380ed0ede1dc4001869f0dd6213403780371e663ab41558f87228a3ed208fc001081610649108eac82073dcc71940fd86d60a1c42b83ef050617dc2e088c71f9903ce25491f11f9103c60a18e3301e23f140798fc7023e040c7e08fbf221203f470c86a50ee6175408d4143823e00047b9410381e63f1c0788fc5076a047c081841a823f03cc7e380f11f8a0eb47e58fbf2212058c7e08103023e050c756416387a638cc70c86a50ee603f42ea8fc30ff242cc2cd840b1f9a10ec3f4414381e644247df8fcb075a3f1c0788fc502863f041e98e331c321a843bd80fd0989050e7df83ad01e63f1c0788fc5071a405c1ee874d0ef61314294851d1ebe3f240dc8191126d047e80b803f08320d5a081c4a709563f248ca8f2081fb14a428e8f5f21c63f22079c0f11f8a00047df80f301fa102c08190d51c65040e08180391c321a7439f9311013e3f02079c11f081603ca08fc0f11f8a3efc08180011ee638cc01c8e190d3a1cfc98883891f820d9408dd0cb1f85040e00083af077a3f047cc8e3281fb03f40788fc51466119452140fd9f7e03c47e280f3075a027c7e0836301fa03fc7198039260e386207fc00121a903f67df809f1f82000420b8419081a3ab4913804d24423d7c0b6818b1ea203f43c68e3281fb06840768da91c321a6c35086d30dd607342908fc9232a3c8425790a910d503e670c840d06ca4c1a079c0f1203a3f12078c00101e23efc07991e318ce132c7e48fc11f8e0ec4253841a81e703c407c80c101e503ee1e68e3281e73f1c1d68fc300023f2c1ec83cb1c6603cc7e040f981e20004224848281e703cc7e4844d090503ce1b584a71d2e03e47af92271d5903c607880f31f8230bc07bd0411f9503ce0788c2f1f8e102c07b8f5f1f7e44241d883631d2e03cc7e4846f0a2e067c0de81bf05f63d44790810f095604d436486d10e7e1df41c38241098d03e61dc80f881ef03c407b40f99d22213207bcfc71f7e4424862923d23223f247a88f210952435c07740f188164d647198fbf007203c407b8fc104aa4c443a286a5109a446475640f78792112c71440f19f7e4d64719800101e23d7a079d1e91f820ec420d84ab094e3c847e481bf267103c607280f101e640d412a40f381ca03c401c80690d3a1cfc98883891f820d848f440f180720eb41e48069261e3f02075d1411ebd036e09781170939030e7e380c187aa3f2a05dc455016f17dc7e6409f879e3f2a04ed2291e41026621d84391f9a24ac7e4406b80021e32005c001241e3efc7a88ee902de464c7e4800b075a0f5c1e88fc50ac203b429081cb007b473c756400b800201e2004cfbf0066) (ReplayFast.packedGroup 6 0x3f0c28c85351f8a00fc71983db1f9500ce0608fbf075a000c7e180151f820dac21e8fc501da10347e583db1c663864920869b0d3e161c3a3873b074a0fbc26685ef1f9a19dc33a845b0a0203f200ac09f08ae0e8c1b980090945000e0048ee901ee00547af80031d5a05dc0688ffb00063ab400a8f5f00123ba40bb80d11f7e010c07b807908161ffc719825500d9000e00a8f5f00663f240d3803708463f14019807f02da00dc2118fc5002a3d7c0198fc90a4210e40358fc101da102c07b8057219611b41e880031c6500ce0358fc1002a3d7c07b80091dd2432c01983ad07a20f3c3fc8f511c660bcc266891f21b901fe00a8f5f01da3f2404e8521039901ae00a8f5f006e108c7e2840b00123ba47df8da91b5601ac7a8807f021206840b780a9015600041418fbd052e4d847e685d7261a09a2055c0091dd200547af806b1ea205bc0d0810900fe00dc2118fc508163efc6d48dab032e0ca40548fbd052e4d847e685d7214102a61d7843706c6016c07680430d661adc896912b0d7e1cf43a58527024e0e2c84c8215209101ae0358037084a03dc054818f0cde14dc8c440a9800202a4035c03708463f147df83af086e00547af80ed081600247748fc9013a069c29081cd08da05bc3b78f510e9601bc80b4037802a3d7c7df80091dd2000401b8fc501da01ac06a843308a63f2404e81a70a4207340b6816f096602ac7a88e33003238640b2869b099a033a035c0b9006e3f1400a8f5f01ee0024774805700d63f0485990cb12d613341e88f5105e638ca035c06b11ee38ca035c0371f8a10dc7df836300b6015c05c84fd002a3d7c07680091dd2010c1f28da91b563864920869b0e8e1b4c80b864b00d6146429391891ea201fc08481a102de1f8c0a891b90d123e2424582cd0ab243e2035c0371f8a3efc70c86a10dd610dc02d80b9002a3d7c076808b00123ba4000806b01b20a0c05d80ad1ea102ee03f81a102de1ef205cc0151ebe00dc7e280ed00023f240d38521013a07340b680ab003a1004004893c813b3efc07b86e90d3e3864719809d203e3f0204ec6e500ae3efc374869f1c3238cc3a58fc9002a3d7c07b8009202e01bc221800b80163c8202bcfbf075a0ebc8658fc0806f00547af807901ed005607b8001002a3ab401b8449084602e201bc0f71f8a00dc7e0809f219500de7df80371c66386434d87470d3e03a402a909900ae3c8407f81b71ea201fc04e81ab1f79027621b808b00021adc14180bb01b1015e21b80f7007a3efc01b8e331c321a6c89b869f01d2015400081f71f9214e48c48eab1ea20a0c03f81a90d6d00f60048ee9020a041c04e4037807a005607b80091dd200dc7a8817501a21ffc00a83ad2196095200ac00901ee3ba401b8f5102ea03443ff8e331f7e010c036840b002900de03e80f700123ba407f8f21020e3acc7e481b1006e12dc14180f11f821584258913901ba03847198fb5026e3f2a01bc0f701fe3c847598fc903620024774810700ae01f47df804300023f1406880e302da043c21c8fc108a2432c70183ad07a20f3c1419133006d043e1d78437020707dc25886d10e9e47fa07fc119245103ee29e84828153372400c80a8815b162c00e80ac81ef002425240f380123ba40db81bb02663d7a078c37101ed03ae748806881a33f140048ee900763efc6be86ab0d8604a40048ee9020e0424405401580123ba47a881751c6603740008fbf1b9600547e28fc7089202e62a0848281330024774810702ee00ec3638f9a80f3112400080791c660f5c240407980123ba407280790d421bac04c816d02ee1c0475640998892000424185190a6a07340d38fc880f303940048ee9006a11240008069075a1202037c4b10dfd01ae0048ee9037e06e40de8f211ebe3d440b7929e80930f4403c403f9c3246642ea4033a1961fe47ee83cf123d0026078803300123c8401f91910b7500fe0378fc1089600fc1d1806f1f8200cc85f403f80de3f0400fc3cb1f9500260378fc11f7e00cc7e3800901e214640008049005a045408b81131ea200fc07f8e330072007c7e2806b006e1a6c35091370dd621cc9c780f31f9211d429e92211ebe3d24756406b88960f2c3f5401f81fe38cc024806f1f823efc00f843b0b463f3201fc117022a00b40378fc11f7e00cc7e383ad077600fa024cfbf00663f1c0008049075a0efc0814049801202647a8806b017238cc024812e81733d7c7df800901e2146403886a10dd63d2488e8eac80d73efc00480f1000202e47e4853d1f8a047c8a08e3300d6476475640b981323d440198fc701e214642549013271d02660198099221248f204cc0991f9200cc7e384a900de3f047df80f10a3200047af8547017238cc03886a10ef6131205cc0492409026601980091b761272038c039204101be7df80331f8e002407885190762127408b806f1e4212ac42d87790e8e44dc221806110e63f2423b8fc280df00cc24e81171f7e0d8c7e383b123223d7c74b91931f9101ae0198fc70782213435287730d421bac34e86a901ba0024078851908da10e421d84351f923f347e18dc90116111c7a88fb51e9202647af403f9f8a3f2c22587ea80673efc00080f121aa38cc0378ead0066037403e805500d614640388fc50a8214d42258f5f1f92069c01f8fc3087e0d9420a80b91ea2021c0758f3301f6)) (q (ReplayFast.packedGroup 6 0x1aa499a83ef099a17040168fc909a23d44020816d03123ab401d809b01c202843458fb503da096473b8fb28083002c7af81b5075a01cc0b2402d9f82000c7e18f210022011c01b86c90eae4cd426686cf06ba1aa436a806100163d7c00081b90082362c7d9805500ae3ef402f8f5102ca4dbc00c802d064e375a02fc28f067a06a4903405582da017c02a8f5080bf05b40058f5f00123ba4043818912563ab47da803b01c2026a02ac00b1ebe06e40008d8b1f660024774810704be3ef2020cfc100063f0c1b5843d1e420044023839d006e1b243ab83ef0aae4cd4367835d00c20eb400a80091dd2041c02d8083000236a46d58fcd0bf216348e38f8700821a2c0f9805509a63d4202bc00b1ebe06e4000805e80ab016c0018fc301060024774810706d60104345800b1ebe06e43ab9335099a0eb40008fbd035e015402b805f83ce1bb429c8fc5076a3f1a02bc0091dd2010489086a900163d7c0b68189024e3ab410880a080ab0cf419c830f0ffa393a01bcf21001200dc774404780123ba43a686cd006f387c7de401580123ba4719803500223c8408380031f863f041b5843d00163d7c7df8255020600dc7e484ab1f8e14e400a8fc5218a133499a87590e820e2c2b68fcb07aa01d200ac00b1ebe06e40018fc3087a3864074869b24821cec7fc83a50bde13349238fcc802300247748f21020e000c7e18fc1087a002c7af8001081600547e28fbf082a3ab4008825502063f2422680fa806f010c8ff874d0e9e1b3435280631ad900460048ee9020e000c7e1843d00163d7c02384b3046a431c0b68f511f8e06a41d884ab2522004435f4033a5160d2a00ac0030f263f0a005cfbf0066002c0368ead002a3f1429080031f8600fc5624033802a002c7e2852101da000c7e1843f00123ba41d68fbf00860d9420681f8801700540d380031f8600247748fbf0086002c0198037075a0f5c1e48e331f820394034869f050d00de0048ee91f7e010c00a80031f8600dc7a8810902de134402f8128806f00cc7df8015034e000c7e180091dd2015c28c80671d5a00dc0728e33008e4a2c03285a4806f002477480031f8600540d38fbf00ae14640338ead006600dc79084b500a9019e20a834e80ab146400580091dd23efc02180031f86005421f81a709fa020c71980550f7a1adc0b6869f1c5e01a42728255092e47a201bc0570a32002c0048ee91f7e010c0018fc3002a10fc0d380830002041c47e8037227205b475684b11f823b6c8f440578066002c0018fc31f7e0d940048ee90086005421f81a70106000423e84850816112c7e0805b00ae1adc35a87410d520e241468255096a3ab2032c18f228d00ce7e38fbf00063f0c0048ee9002a01947a8806f010610fc0d3800b006638cc0358067099a38bc0b58fcb06520704309819c80df000c7e180831f7e005421f81a7001600cc7198365075a0f3474b8fc080cf000c7e180831f7e005421f81a700163f1c0198e330a3e019c3bc806f075a01c4262406f9f8e019c3bc80091dd2000c7e180151f7e01947a88083087e069c00580331c66147c1b2800100d601bc28284c50f1e0ec43ab8fc107da01e622591b680df06ec27e8003094e44ec7e0844b23d20ea41b9928509ca390a033c0031f86020c7df8015087e069c00580331c660d9400087470e7607ac07783ed0a0a3f04205807125490196084816f09a24a4402fc23700bd002e00a800100ce01947198071001622547e0400b802a0024253806f0962002c7e34071879a0f5c7e084a71f8d0196033801500ca007c7e084a701850196032807100f20952038c0091f7e00540388fc1201a47a2038c0091dd2010c05a80690d360a0c0018fc3087e000492084430b0e3c8403880b7089e200c03a407180063f0c0dd853101e5019e05a80091dd23efc02180031f86019c719807100f23f0412a80ea80f3112c1d48fcb1f7a166c14b8fcc80e300247748fbf0086000c7e18015087e0eb4034869b0d421d1c3bd91ff1f820f247e3851f0989019e0018fc31f7e0d9400a8067075a0f341eb8fc11d2e3f1a033c0671e4200247748071020a04247a78f5080e301c49b08fbc80e3019c790881f1f6a02240388fcd052e3ef2038c0031f86005421f80091dd2409498281bb0a323d440b7858880cf3efc0048ee9002a3e6c0338e3301323ab478880091dd2041c0018fc3087e0eb41e681031f81019e36686a10d961ba405a828300123ba47df8043002a069c000806500d2019c12a83ad0896121428c81d1067a0aac9128fb480d7002477480031f863c840838f111d5a00de20a83c4802b005407b403380aa0efc072913300e100567e48015006600dc03c806d00d63b3a03ccfc90066000484f4037806e3f22036c0091dd205dc068405781be03945628eac806f000401b844d006601b4242403780063f0c00a8fc1087a0dac0198fbf00da00dc02b839900b6020c7e280ed081a04042c380091dd2010c0018fc3050617dc7e6845b0c16170403a856d11f101b67df803300063f0c00a8fc1087a002477485190a6a3f14076840d007e11b4719876d0d520a34035cf111d59015e01980031f8600547e0836b087a1d243a5876f006e146429a8fc501da103423640378e7e0024774804300063f0c00080371f8a113423f840b055900de39f840d055900ce0198fbf0006) (q (ReplayFast.packedGroup 6 0x1f7434b91bd0bda194434040a18976191c32b87d70992028432386570fae01dc0548a5f254e2732054c65f00ee191c32b87d50fae18f405480ab257a04e42a784ef0246154c49e8a4e815701dc3d18a0b1c422682054c0770cae1f5c31e80a900463c7c95389928153272409f92091e850286388863d09923f442c28a3d041e197c78f80771316008c8b08a02813f12ec5198a490bd23f4427d8a46813b307c71e90830a22256c2d7409b86561a140118dc51fd2081414c92671d5d01e64ba93770bd209142bb84a512a2036a03bc9e7003f007c043803d13c217a4342926d13a6198c4db82451302102c31e8079104a19743eb871f275a3c7c4ee89df092244f49bf872b13ca1d444e8401f93ce021c205801513c201e4412865d0fc21ce43ee86fb13aa01dc4c0809b26361944107801f133a0c341a2824f263208b42d086c10f0a004a04dc08713ce00544f0840b00f2209432e87dd0d2e17a44f1929726ea2792043c087007a2782043c08713cd024634292cc811f1244273893d1e2e39aa03bc077133900fe2da920c807b279c00ac03f012200f400a89d91262023c4f1403d93ba198404d803d09de235c4ed4091829a259c6df89e30bda26743228ef101221e5204dc14d0482026a01ec9df007e00f49bf89dc813700544ec403f93ca276c4ce86471dca26da01ec09b007e1f5c01e409b93b20ccc00a403f8c7e179c01f80890d0e274c9d690ad130100fe31f86611046194c0a380c508f21d8434185e7007e196c188808f07460ffc4f1408f802a27642f38241104602743ec803313ba198404784ef09e6277c4c0805580aa051a047c63f0ee900de25f8799230613fc245846108d604840474033900e124449e80470fa100564f389d5081600544f1809b0c8a277c232809e802b102c4f389d50066277c27a8465006e277400a8619013f007c7a3401582e6005201bc40b0066277c23289e70f32276a019c65113ce00cc2fe89db105200dc3238eb113b9026e04d89d713b218fc04e87d90fee1fec4ee409d9dba279a04dc9d513b221b43d187c308c6007c30a403d807a1962019c03313cd022635c814c810f276c323808902da026c04386588137276c32389d9103a277c83f865701061f7400f835e8113276c32389d9012e18f44c084f90112026c4ef907f08ca1e6432b89dd0fae1f7c78b893d257a1e7409789d30a8a14aa04dc93b0992026602880da811327644c084f913b6191c31e89d708c6155426087d70fba4a6c95e86970bda274c30a82a5003e27546df870c810f1f5c3c0808713ae025c4ec89db1276132497d9109222e014431889dd231a1b0469384fd11de2792043c9d901121f7434b880f0bda021a044c55513b5021e4ec84630c2a007c4ea808713ca17bc34689e2810f0eb40b6881d067a14cc33989df0cba020e27a82f680ef26dc15989d70bd21c2c22e914300ee0cd411583b680f327642f48fd113c6191403c86570fba1a5c4ce84fb13ca41dc04189b7246a48642f6845d1afe003a041c9d900f23f444f186450bd213ec4f286570fb218f44c0912713ba198403fc4f30ee901e625d8fd10bd241fc23a8431239e494a039c6310c7212540694071a0222992037c875061101b688b918d0eb501ae51f8827133100461c1801080cf004c182858112f607545b1406583be075c63e929901b1018e8b5923f09450186342802300bf1794936405b908a255c1a6405789ea41ca02ac4792221012622e83e521d5011e0268113031604ba020c231000100fe2798d9d130100f632389da8067276c3238032806f276466684f51b86277a019c9d50cb21f7434b87d70f6627942a980130ca626dc8f985ed0066172c129825b0b5a274a019c9d513ca19643eb87dd0d2e1f8439c89b70cbe3e3c8f987031042207422085c322b249fc1b4908d197217cc07181a502f644aa00fc2b71339005683989e68017190410b845f22ba425a004c2bf044a002c00a801f0066316c00482b505662c82019c00b002a007c0198225057e0c347c982b70ce22e32019c671160900b632c86471621007e1c180158aa2089415f830d1f2600464e489e1042e26ba005c2bf044a032c2c08009861a3e4a001c685108e0b02000cfbf00020eb40048ee9002a38cc01a801100063f0c07c801f1f89000601980371f8a00b47df80151c66002c7af8001077e468c7e34033806e3f14008802d074600740048ee9002a38cc0058f5f007a32a442680e71d5a00cc7da403d80063f0c01e8fbf06ca002477480151c6600d434e873f055900f601b8fc50022000403c403780063f0c7df8365002a38cc07483bd081a1a64995402d9f7e0054719801100063f0c22584571f8a3f241de8e19007e106c34d84ff0b9d005607b801100020122008c02d002a002c7af8011036e000c7e18001245203fc00c811d0e5a078c7a88fc909da150486084d11d9e1324513401580163d7c00881b700063f0c0048ee902da00547198035005a00f407f81411ea200dc29c85411f923f1476781ad09a203a40e4403780163d7c000858f03d100b60058f5f002206dc004814111be127a00ac00b1ebe48b4008cfc100163d7c0008f21002a004425884ab1f923f1c396816d239e3ab43ff80d08023005400880091dd23c8408380031f863f041b5843d00b6002c7af8083008e018401b86c90eae) (ReplayFast.packedGroup 6 0x1c424584ef0046273c50880830f721eb43c3879d0a4a41f42f48a60810713bc32f925514c63f445308525012a3e3c3bf85ed0f2e4edc83e4057806e003452584c914ba015c04487b90f0e421c52a926f127a048c041405780ee190432f805f0992003452e84bb00ad022600683e714c617047e88a6124a2180401b84bb027d017e01b816d001a292c2648a5d097613f427f8a55092249bc458927700ee32cc50883e50092299402f84f5147e24f4091808307ce298c7e88a610c06273a041c0771242284202fc00d0976132452e803702da13f452584ff14aa01dc9378a110092299445881450c022e7a024c6630c8249dc1f288b1028a12442e08805147e13d47ca87e70f122e7c333871d0eca1c5c25188ad1d36048c14780df22f20b9a01bc00d099200dc024805f09fa01dc93b8a610c7e479c2c08083127a0fec0918a6505ce197c3894083939e266403b927707ca124431f91e714ba28fc05888670eca1e2404787c880bf0124248800d006e298431f84c923ce297425d805f14ca020c51f8f0100d602c47fb8d9325423652041c1611279017e530863f0cbe1dd4879893d024601dc2c082e680af3fdc51f4049801a2954006899909922974525848b09fe00dc530863f20f6284425d850f144219848f387e721521fd43bf83e508ba3c048c181450852179c75c4037801a13248f38a5d149612ec01b8a550cc2122c27f80770c823fdc51f8661215201243fa4037801a13248f3893d024600dc3cb879d0e2201dc32082e7041e41dc9398a64806f24f4248800d0992479c52e84bb006e3c5c03b808f025e190427e81131dc213ac51f83e51fa2298c8938dff14c900de49e8491001a13248f384bb0b0a41dc5318a65006e284463183e507ce1ec44ae8076806f41dc532865f127a048c8f3803713fa097403b40378922479c4cc8a5d00ee0b4c2ab85ef0c8241e4371825302fe4e2c510400d899212ec0068a430c8e0d443eb87dd0faa1a5c01b8a5b14b2155c3a9915f00ee117402f805714ad017e1f284c921d6153c51b8a0907d642e4526912f132100de25d84c9001a00dc52b8a4306a21f5c03b8057a54e271a01bc4bb0992003452183510fae1c4483b85e50aba00fc107840500be01dc1868e9f0152027c4fa400d8976015c0418037001a02242f2855d080a19743eb87110142017c18680a9013e02aa056ce9f13e102ae03b8e9f00ee27ac4cf82b71c4e0bd43129336815301dc8b08e9f05c227a416492ea80bf01dc8b0855d00be3a7c17089e90592194c9ca8d2280bf1a1402f40a180ee4584506809f1d3e27e204fc6b9061a0e4a044c65d01121f5c3ee87e10e221a5c39c807722c219c45058e9f05c227dc31286b91392286c65c88d6801b00dc03b8083097619743eb809f097619743eb87df0f3a003204fc7a324b64a9c4e54089948e060452240378976197410787d70fbe1e7401b800d80ae41dc522878100ee12ec00680330bce293c3cc90ff210d003631e8a3900a613d47c685130f8e38140e08a4f001a282a01bc20f00ee086c3eb805700ee020c31e84bb006e02245238a0d257a04e427780b6811312ec02b8083006e01dc0f089a0806f01dc3eb92a7011226f44e580770fae4a9c3ef879d0fba1a5c3c0863d055e270c01b89c11dc2144c27e89c524de014a01bc0330482271417480368107015c01f8083099212ec04f865100ae158c2fe81d9045a12ec04186470cae1f7c3ce87d50eee1c643eb878109924f140ab867b07ca13f48c48685210e3b84050824102a627bc50a8a3505a20bac50140a18ca217f433d868502ae13f403b8647061a04c449989ab0fa2269a04fc6470cae1f7c3ce87d70f024f140ab83e509fa46248438ee1149e241451c408380ae132425d8651010628cc232870b0cba1f743ef86970f3a38e42d9408392620fcc520866120e5015e25d8083149201dc04f8a4700ae28cc7e88a452682086c4d440579492197c02b409f810601dc52484bb0c8a443c2f787d70fba1e8c34b91bd013e291499089c2810712ec32386570fae1f743ea87110e3e1ecc3d786970142020c0568077015213bc27b860f0c221184235851b016a24b405588351476262c82690cf07ce155c6de8491050a0f9499a8593225e13ac3ac875d1406051437986bd059a22b419b824705c102ae25d80a10106191c32b87dd0d2e01dc05484ef09ee02d433287d70e221f542648e53016602e40558023132a17144bf883f130d02ae32b87dd0d2e1f5c50692970bd202aa05cc0b9004628348a889e8817326548a8898281670b347298139016602de091893d14a102d626484bb147a294c4cb893d1022048c09c8a0e815301dc25d80a8815b12ec05680a10976020c32386570fae132427784f7016a0bd415b89b3099212ec32386570fae028404184ef09ee02d43ee86970fc21ce465c85ef139502d603b85ed0e2202d42f78a3b14a228744ca893d1b7e09140918811029a39fa05ac0770e2228f45298a1f132e2734248893d1b7e09141bb8123102239fa056c0770153381446b81230cc2197c49e8a528107191c32b87df0f3a1f7434b8465237a3b843cc85ed09fa01dc041833d1c6e004a041c4f50fae1f1c3ef879d1dc213f40418a53143e4efc50740838fba1a5c8de87d70bde42e44248082814312ec32380a10cae1f7c3ce8ee109fa))))) (q (q (q (ReplayFast.packedGroup 6 0x127442881fb0d0e200207ec0750982352204cc0990ada043408580fd0c8e130432c87d70f46047c09092e1041e046c02941219cda152c56b411f898213cc08f8e6d0a96347208fc4f30c8e19643eb87a309824b8410780530a96289a07ec10d01f9026608684bb023e04845738aeb09e2026456d412189f213cc69680991a91047e086810b09761304323811f00a6083c2528123121e386c32c411f8132046e2a58074821b017c085c4bb0236042c884837e8217046c25d8173021a191c03b84a5024619643eb871105ce083c07b810b1a6d046e08d84bb1486191c32c87d7094a1c440918077004604768b28a08823712ec27791091efd04661fe92c8822f469c2f3853f0669045658782b51695044e8f58b14821f2eac0a68bae8213103c6eb4107832a476204ccd3501324dda082cc2f0bd21294707819523a1040e2a591a7094a11d441789a281ff00cc88440ef9b12003205bc63d08ca02dc30c8f4680ff19244414067942201dc31e8a050c8e03fc50580ef00be1a0c50380670ca619643ec87f7140601fc4c28245137640a44ff407f942203bc02f8a070c7a281432386590fb248bc03f406780be281c91786470c7a220c033807f1309019e02f8a0713d2040c50182450026157403341038c7a102c3fb809721e63b42077ca0501fe282c03b8101142203dc1078a0901de4a8a07fc0ff1421040601984ca81ff01dc62d89ba81fb2904279898c817701dc03a80bb145e157451885df146203f438b87e1144a196207eca311d3e27b405d8a2f22c20b84500861f0d72284c05989be81f743cc3ec886105c102ee03b8a31128e30e403a80fb0b8228c441980bb144e13bc2788a2914461a0c1228e5b1f5e284c00984b9137e28043e08a2c8177017c51484f51a7a288c25080bb0bb503ee518898900ee01d407d84f709e628a402f8a2681f7251c839856f097603e610780f7a6ee025a006c9b500ee00344d780110ce103ce07984bb00ee04944da40f3801a26bc0798077136a3f7c10780bf061a4d146da8db9006616fa079c077001a26bc07986610c4a197c4d589b31262266c98489b081e701dc00689af00224aaa006c0f3135226d4323800d12764bec09186590c6a1f5c2ed8711041e0b9c03b40f3801a26d431e89a9134a30ec2aa87d900be1a0c4d586610fee269c0798faf070a41ca079c9b5134a30ec4d4864701e5003670689b5001a083c4da80770cba03be3eb871101dd003604b800d26ed03ce03b89b51342193c14a80f1841e048c178809681df22a4252800d801a132a076c01122c103ae107856e81d303642d440e78e4615fa071c6470c450386317936281bf194c2d640dd8ad2178a06dcc9f0c9903662ff90ae81a725141b640d18c620a6a067c62f0931031e35c8cba818b1ae466140c38bd20022060c8f10d722ab473b826111c502ee107808881730ca418e40b788ca203205ac1d3065d02ce32c87d70fba1c0c34b80b1a10a45748f940ab8bfa1a32054c4890bb500762ae85e5003a349c83b90e51036035c20040a18142087415a82810c8202a4173817702fa4c2a054c7170e22199c398817b06d1028610e86410e0a1c2438390f30e6a0b9c17083690c4a05e43334043843a154c166825b22c2081c78987150e1e010c38387b10e3a245c6fa85c70b9647b40708175082a0a5c22081ab2295027e19386510cf617f416980959ef60c7a044d1091f5224f2041cfd3061a08fa037c2b71281019e49785da80bf3d1449e8491018e019c28684e50b9a022402f895311ca04bc9dd800880cf1434341867f00de0bb404a850d08e24df431884e5084218bc23a83a71e820d1c044935911ca017c91d8083054604bc04793bb00cd0256044806f26fa0bb42868631159a1392044c06f1e820bb4286868326fa18c4395818d21ea19bc0448f6b018e01bc176850d0c6213942248683110e07d2044c05f0bca0022037c93d00de061c395863126f901be884850d26fa18c427287f90c5e24f49bf914100be150418384c9011e0e5475e85db1461017e28693d700be1b04318872b2466128a02fc50d0d0619fc286805f00de0d52041d0690c15017e83a82ec80af0194792854c80930f3c1ff40378b82190452a8071091640ea019c4bb0992003452e805f006628fc770879b0d2e29744e7820b136900ce0248037001a21542648077006629841a68fd10bd2016c7e989cf14c60f541078f79136a4634875935b0bea0acc8c4808d13fa0a04786870507d22842019c4c9006e012403b805f001a297452584bb0ada18fc0198a550cc2122c27785810fea42a4333845d07ca1c5c92482e702460802019c03314ca1454011807714220b34248856d139e18042c086031e7a13ac3da933a809300dc264800d14ba015c5328049142249bc52a866109de020c044934f14c1022600684c914ba00dc0248a1124de29544e784ef0cc2015c5328077136a0acc0054049801a015c532803702da132452e84bb01120f9404a8a55009201da04ac05f0992003452e8a4b091613bc854864100ed0226006805714ca017c2648a5d097649dc52a84ef0106022451f8ee10f2e1f1c03b40898cc600342f3842907aa1f34906863f14c1020e0068a4b0916017c2648a5d09761e1c3ce8ee1147e179c83e405780be00dc264800d14ba292c25d85c10cbe015c1f2927714aa) (ReplayFast.packedGroup 6 0x234483814502ba295407cd2d3149503ce0058a2103ba1c1414082a5012102e651f89cf0e0a1b740058a21133201ac27c900b030a0a940e08090816b273c38280a114ca083c6fa82b31369028607c820f00ee02e403382cd029602d453085e501e628fc05080770172019c33187ce81e703cc05a8a61224e295408b871701e6266405c806709e601dc33186410ccd045e07c820f00ee02e403740f9816a41dc53040f3816a29840058a2101e6091451f40f3816a298403b80b900ce0b3433185e50c8202843ba90f31d9641da05cc00b144201dc35c89fd139e02ac07940b58016288403b80b500ce0b3405c896714c64c5c00640b980ee27f44e780b901e7298c2fa89b48173002c0558a20816b002c51086850ada01dc35c89fd0596160498a8be114c502860058a2109f213d44cc8d0b14b901be8b080668017002c532813514aa198403b806f14c202d44e78581056a0284291899902b2019a05ac06f14c2002c532813514aa198403b8641147e2ff407c80710fce23ec3bf85ed0bde1a0c5318a4b1e762372037c00b14ca01dc4e7806f00ce1a3c4da406f939e0ad409a8a550cc201dc320806f147e02d407986670c3a425c39c87090e2e094c1b4828105c205dc05c40f3826a295427784f314ba44d44cc40b5826201da037c9cf00ee04c403b8641026a295433084f10cce1c243fb90f3056a0b84842909501e5002e0378a63016a01dc320813514aa2ff4330800b14c21604824400b936a04d405a8bfd00ee295433082b70016273a037c135016a2ff403b864114aa198451f87610f86045c53081370b6a003403780ba826f045c9068a60822f01dc09a80b517fa2954330813681e7094c05cc999059202e205ac13514aa01dc05a806701e62664279825701e6266405a8067026a29543308077067a190408b8a5d1ee20f1c09181071ace379c05d4117816a03cc19e8683065a47442c040f3816a019c03b82cd026a29544e780f314c21604984825714c613bc2d0822e81e702d407992cf00ce04d452a855d0bce01dc42a8fd3041e095c277805514b903ce0338077139e0ad41a087310e2204148b08123041e0bc42c040b581e60ca409a8a550cc201dc19e864110aa04e4530855d108a3f4c18689cf041e0ad405a825304ca425c42884ef0066437c52e8117017502d6194840f001e17b468d81c1016904e607985e7065204d452a813909de474c52e4139826a04e452a40f3826a29544cc84f30cc201dc19e813b14c2273c07980cb001504ee09a8a55133213cc09cc66100ee04de96289b4826b017c099c101221104c610b89b4825346ac4cc41078066129207cca3f14ba13d45328a4b0202442401b40f19f4e023e4878808810311d424d85350bd211e423885a5020e020402d808f1fcd02062f4842f00a216f488b921d00a2255c095818d231a440c1c88599001d01f603b885302521f5c32c813101e204cc32e84bb0c3e01f404080f904f103c607882b5026104ce098885302521f5c32c86471292316c464413190a604a43eb86590c8e22aa097c6530c7504a638180f100fa020493f8818824f0b4c9338379064a19ac6dd915a824b156c32980d70c1208ec7a58e310b6a0dd2090c65f0ec103c6429812101e2192432388ea81e3214c07886588243214c0788121024e259c32c86450c2d03c609081250fae1ecc04080f1219e24b430b85ed0d1903c6429814d0fae1c44381807d010204a447f896f1166279497a80f104fd04a6429814d025222bc44b855d0bb61f5c388820f1dae224a094c853029a1f5c381807d010209f413f82b3041e41dc446412582421f5c381807d010204a4097887d024a224a097c7d70e3e363c3ee8697025e36fc2f6887f246a226a097c6b91b7e17b44489235116504a63d989631259048645e889f00fa020409487d70e06048413f412990a61964323891a824f005432e4125856609f2090c2171109047e32087f2823b179c0af411b829a042a086c60f268614aa045c5e7085210c4053808a821715b40044017802e47ba030c06103ba3bb2082c07722ca019a07ec11d00ed03ae18581e51eea3dc402c8e7c808b375c0f88320804b009c01280448117022c198409d8bba4d9c2f0408785c201da022c03120ae04ba01ed19f25990056022865f007a005425d808711aa03dc107856f20fd021e022865f007a005425d80870176310403b80eb01ed021e043854b008a197c01e80150976027402992e70c8e35644a588e0813b083c2b7848d25cd021e2a580450cbe005425d80f7041e15bc043409b8ade279204cc09b013901164f2817314a6198400a852e807b005425d84a502461cdc01e40158216017c04c80fd008a13c425d8a3d0aa6129409180151e56003204cc0fd02160264172826d017503f625d810b013203f4172857112ae03dc8918105093a39d40fd86871002004a07ec04509e2205402284f10976042c04c80fd01ee12941078123010e0b9c38b87e10cb2191c322893511c2343207ec04509e228e2022c10b0132123c0858099008a0b9407e91a10cb21f5c3d18a5301de444a022c0fd2342294c78586590fae18f425d87d50c5a1e8c97080450aa61ecc077803d107a28d42a782cf082632da07ec0fd149e468432c87d70e2212ec07b820f094a048c173808681fb026408584bb05ca03f44ab80f7020a)) (q (ReplayFast.packedGroup 6 0x2e4732904308764834818836f080600e43578fcf207d02e61e49045241a005203fc07f001d02de00785be814340c48b49038808301045314071856a2e5201ec353007901a604182f080c3018401a800b19f500d6030803500ee01c40468069134a085c12580fb1d3e17b43828c8504f6094c06f4069801202340348097222e468404b820f0cb24ca43eb85ed0e0609ec1298d2701be004a034cfd100d2083c10b9077017d01a67e8840b1d3e3afc32c932900d21f5c2f68b4f18fe1c0c06f807f84a61f2a034c0b30cb20ac405f403580c201c4187807717a62f1c03f8bef011a2c4c0508fd117e2191476e88310d2a1f5c3ee87e117e61c4437d873920ee4c7410781a51d3e46041738251052600d4072833b0e5201a2050cbdb012e02dc10791a117da3a7c99486830fca2e9a03fc061021501c603b80bb001201c405c809720ee02347e880bf00fe2fcc4188bf080ff085c03f80a0817f2e044188b7e817301c45fa8cdd19f60ad48e5852320ee35da038c20f00e22fd466e8cfb22c20ad438a85230e0e1a5c0588d7680e3083c038807f176d01c61078071197a0284059864719a5028665e82b500263f642b7865305ea4684504905d0cb101c6107807e80c301dc0308d1f00ea01c466080a100fe083c04b8fd30bd20bc41fe855d259101fe166807e81430b3403a8245012e083c03fc2e10e2e1f848d0865880e301d468f89470d0a4d5c19380b5190a01fc3ba866f0bd2179404b8ab90042008a030c0a126ae01c405c8061020a02fc7e8824501f203cc107821720ee2dec53a8b3b16920c5a079c0f31d3e1c5c16e8116817f02fc10780f31d3e1c5c71d81178ed2199a082d1a10cb21f5c38880f3041e025c83b854a81e7458474f8c7480c301c405c832700c2468472d8659017e1f5c107871100423a7c1708aaf14f900861938533155a07748cd80210e65018603880b901e60c2403040f3864e1a1407980f9042e3a7c16e8ca5116e3f7a07ccba7201e048c08340f3966a1b1474f40b9816a36fc2f6807101722d141258bb6817321d45eb868501720fdc86181bf233e0d6c7f4866d0f524a4c2ae90771ade467420280ef83de128a05cd1a10cb21f5c3889161041e025c83b85db1c7e4d2a038cbf5170601c46df85ed016a11cc66e40b5808a1d9c2e2407197062fd4159807114c602ac6bb867d0a5a3372050c0a117ea2e0c6b882b30c52094c95386f7193608b405a8cab0c4e4b746bb85fd0cf24eaa05ac62904a623c466e82cd0d1e4c5c6bb896714c5028605082ff0ce102865be8bef042e092c74f85ed1b7e329a04cc01f18b9023691b91fb178d021e04b86db0942176a03ccfd30b7101c66558b830bea2fd2035c077117e021a020cca300822de202fd16118e601045a140458ca61a1c19386b905a615945e0401982ce059400c8044806f010c09980a114ca010c52e805f147e13d403b80371495017e021800b1442017c0058a21139e1a1402180a114ca298403591b100ce08644da406b8276298202fc10100f1010e046804300d6028402f8071147e266427c8a65016a197c03b80b90132155c53185850176118c08f841c81330234021806b0142017c0388a55147e266427c8a650cbe002c51080771496122c04c893b0176118c20e87630ebe1e7c3bf89fd1f16135204cc05f00860284046809900d6273c03880b500ee25840988ea481730284021808d00be02640358071147e266427c80b514ca29842c08553085a3a944b080f281330ff4203408d80be023402180b50142002c5108855069a160c04884a325f604b404c80b901830b1c55640b983ba1a1c43482210b5d026603080c1061102460ee832b0d0e18c431c8f090122006c930826927161742048c49503ba0cac04c849b1d1a065c0b482c7012102360058a21008628fc0508a61017204b40468381146200cc04c408d80be02e409180a1001628840ee832b008628fc52a8bfd00e203bc0cc808d083e1d8c3af90f30efe041452590631f1103be0508a6114ca051407787830f1621da077c0a10086295451f80f914c902e6530800b14420cac0ee8197028a3a340468043147e03cc525805f0142299451f8a5517fa01c4245841f24d2424a021c07d0142299403b884f0086273c08b8a6101de056405c411780162884021832b0c4103be03b800b1442028402189cf14ca29842c0815905ce019c38a870715a637d2021c0a114ca045c033800b14420c9c3108a61008601dc4e7858105ce1c543d380ee822f017c02189cf07fa01dc4cc80a114ca29540a484f31c221c8439290f30dc20b9c0c18581011a4aca021c0a114ca01dc42781231a6a298408b80670086273a08bc0a114ca048c69a8a610aa6292c08380bb001628842c085730f421cbc4b982db14c502d605a822481e70e0449d8a30808701f402140b98086019a05ac20f0016288405a812301721c5438790f30e0e1c7408b8067064e18844e7812909ae03ca094ca3f0142299432f80770c8204a208bc077061e0284532800b1442273c3008df51c2209fc1528175155a266205cc20f00ee01bc03b820f0142002c51083270c4202e42bd82e11dae0b244fe88f11ef6466c0fe8aad053e00348c7806b05f102e6005928f144102d610780771c3a1e0c10780a114ca002c51089cf016a019c1938621147e02e468581dd01e6) (q (ReplayFast.packedGroup 6 0x467c00190ef014a45fc8bb40179b7e194c00881350d0a0d0c00b8767214600661a98dbf06561a1496b8fe9233e0b1407a88b8802f0044329832b026a1a141a983588023005c01c801100aa012401687d70e221f6400c8135075a018431e80b900c901264b3868500cd00e601c801900f6005c00c8011026a1a140ed85e700ce194404f804900ad019e26481028073005c3428be1029a04d469b8011075a01843308cb525cd005e01c8067029a04d469b801700220eb40308661002a3eb2033c039002e04d4150406597ee03b201cc0110a96076a00bc13500220eb403086610c7a1a148ad80170a22005401c802d0fae1e8c3b08f6306023c9c7108d36807304d400883ad00c219840a68c9d1a6e3d0a00bc0170cda076c75481db002e19b432886850cf6456c63e801116be394405193710dfa004409a868500c9005e32886850cf6456c63e81350022005c5af803900cb0c0c86d40398ca21a1433d860722b604d403290c2802f1a148ad80bd25860d6c00b872d094900661938011026a1d5475c803900320594925802b04d224ec92f40398eaa3ae419386850de100d614e835a802300e401a8011029a32d403a81350c7a19643ee87d90f5e019c0638aff15e22bac4b987f716020a4457040c7806a019c01c8011029a32d432c87d7064e1c0c09a863d03b60a4495b88411d721d8400c84f304a62df462b87cb17dd019e09a8011029a00e465a80f30cb100d62658011029a39bc2df8aca802316fc01a84cb1ace08940088fb0806b00e416b802d0fae1c4401a4039807200b43eb8711026a031c01a403980ce31f409a868d0bfa03dc19393cf21ee144401c40f7826a053434685fd256e17b407b80f902160414453410ba5d227ea082c63d04b641e430d80151e8503e6974810e81ef04d40a6902b0c92005432b80f381ee1f5a04fc213278d019e34280750ca2019c0a681351a6e19ec2fe92b701e5019e32885bf00ea04d43428dbf12ce03e404f92d1020a3fb426d85671f22019a082c685026a16fc04f896718fa041204fc685013d041603a8f910ca24b4413780678996312403340f990ea2f5c09a90d881ef019c4c9863d275a293a079d073098632b204dc63d0c36190c3238649013631cc60d8ba481db256403b40e5802a41ca06fccff24d645f206cc34d0bb5034616586491d3e083c04b93b105e102e6330920a81530ca41974041860a010204ac61f05c234aa037c0511e0d00d603b80ed00cd0006037855b0bb6000401a4093999201f2000c00100de156c32a82d30c76325c2ed8125024e463c3dd935b01b216842fe8157271a3ca201ac55b0caa0b4c31d8035024a1eec0934083872a169429d406f80ee00b43eb87110ab6176c107806e800301dc2ad8655005a1f5c3888fd10bb6024c04a80010c720b54940822280031ea4336855b00023f4432a8c9722c6125443d830d025a020a04ac5db041e458417082c9192e2aec03e40938caa000418682d30d720c9c04a40839ade445c96a8223185a08e469140358bfa17942ad82d301a2458a016c6590cba191c3228015005a00d46288c4f0b42020a01ac65d002a024c2d0865d002a00b432c8d590976191432380f7006a2fa2049c6590cba1914323809319d6354a049c02d0cba2354041c65d002a00fc650402d8ada00b432c86470cba00543228c5112ce0022016c93318b600b202ec33b000f0d740034055844a014a01ac20f01f61f1438285e50aba01fc05880350106024c2be85bd015617f402e8b50806b083c07d87c5001e17b4307845d23e6184403f807d010615742f2918b080a3cb4107857d0b7a0eb404491171ade027401a843109e6013c6168d23022601545364093841e094c8c681fd00a2024c6df86b91fad024e13d893b022501fe12580fb0bda1c1403f408381063cb405c86530986119c32e87dd0fbe1a5c3ce80930cca0432049c467098619743ee86970c1e17b46df80bf056a48644bc907314da13d4277811502b60232041c6530106130c23380bf0cba486415a87dd0d2e183c2f68dbf16ae197c2f7907316aa13bc2ad80a90119020e04980970bd2020c15989a50bb64d2431a8637094601a43428875232a3462041c093012e005432e87dd0d2e0bc430885ed1b7e020a05fc4c324e102e62ae85db0127194c107807d09de1224030407d8ade186431291548073059477d8018800f01f435d40018b0a16d400380010072156c73d857d1a0e19b480292d506ce032a01cc55b0b6a001c6378e7a800f00fc2da8001000e3f4474c903f0072410c2d3809307a240c42068b6f17d6163c15f40938b6a00040038fd11d3240fc01c90430b4e0e7c32a918720620f8c206804b127e30b417e40398b4e16d47e883ad0ada0f347329187206223d476488db082a2fac49f919f2049001e00085b51fa2156c32a85ab09c200fc74c8007230e341c47a836f01261abc5ff40078b6a410c2ad85ab1fa23a642da903f1fa240c41b7840d0d5e3512000c0bf000217b42ad85b51cf6001c682845d1025001e2da855b1cf6176c9cb84bb07c100062da80bf0bda3f441d0839f0b4e02e40009043000e00fc00a4007875a15b4174904507a248348188e65080600e481f8365081a19741c587dd0e861d1434b911f0d4a001c30840bf8ab6176c2da8fd1075a15b432a904b0b5613849cb83a1073e) (ReplayFast.packedGroup 6 0x76400c82e2807b128c2f38ea9086200f40028009009e0bc201ec203100100ee2f384290bb23aa421883f9239e013401d849d057a00641ef918f00f100ee2f38431009a3aa48e7849b211e494c101896911bd007e2ba807f07c5006e31c9287185900661e48e5c80271fc4119813c801700f48e4800b07fa00f400c801b041e007c78b80450025007e032803d0032005c00f8f2d0aba1794002893d005707f404e401f8016487c01e401b807a02ec260801f041e02b200cc00b007a019400c920d0b7a4834184840b01763f8401d853b072a1464040853507e215042c8809f0b3a38d470a400b8016019400b801b0a6611f405d920d214a0c24015401b80ca005c00580bb0616006c23e920d214a00ae44e80490729006e03280170bca1574005803d241a012c00d802b005e07f40ff85bd016e02742cc91f48097019400b920d00920c2c2f2855d1e5a002c01e80bb06f601543188493211e027402593751b4e020c1948fd680ab00f478a8222801701940338065002e016c7f0806500164eaa024cfe1200d00f60328097263616f4474403b81760c24265853a802700dc7ef8076801717940738090800f004400480990016004401e8061011a001c01b8011002600b43eb871122c201543ee86970c7a05b430a8831017e118c23480490e221c0c140812105ce00ec3494055806e0044009802d0fae1c0c0038cf917e6336c84283291a0100f601b8055000d002e01b800b00b200f459a80d1164d00f601b800b002200f463f8e450fae1c440088c2519fe2f1a01ec03700b2002c0038087041e01743248e9f007901760038037010e083c60480fb0e0a1f140588ba680b30044004400b938a00dc008800b0022002401b8c2500da2d3a005c009005a1f7434b87d70e06002c0584055841e021a021c46f1e35001e02a8043000d015602a8059005a1f5c03b80a30019015603b898f149e004431e805500a6083c02e802d0fae1f843ec87110e720b9c17086252356024c03e90c919d9017602a8053041e0344648807c80ab001c0088055065a396a02ad1a100220c3c50b883d138a0ad432c80d11e8e4ca434a87e108760a5c39c8345038a070c02e4007800e004450b4007949a001c5518c4b00c2119c25e80710a11001e0038a4d131e13dc0e380610156119c0e384f70c823ff405286f48017083c83b400780aa001c008800b015e31fc16e8ca51956087c9c040af815e004400480d100ed02be005801100aa33ec62e8d6b038e037c5fa40a5897a353a005c055000e00440528c2519f6002c63f40a580c2029416e8ca51956071c055c4670986121a052c01100ee00240688b8280ab001c0088aa315662bdc005c0d10011001e003800b002233ea003c30f014a018401687df0f3a00440038bc717da27cc546400780c2194c01687df0f3a1f7434b800719ea130c02a400780c200b43f087390fba1a5c1748006814b018401687e10e721f7434b82e900222b1c16f8007a11a47cc1b48f03209e10ec2348297034a0cec4aa80068147086c41b409fa05e398c1d99036813716f44224091847a381a03fc45923c901d600b803680df48d48ae910c80db085c03f40678b7a016a032c0030011015e16c832280ab119c08640518bca090a024c00117e100f60598b948073301c6118c1304e20c5200bc0030025004601b8003826a000c00b8245002200e42f4931b0bb6046413a40398022000c00b8245003335bc8ce8d348023000c00880ab003236fc30290771ade4ad46918639004301bc25140198032005c1488011026a1a1401e93dc8033000c83b80030032157405580170022006c12288450b7a21bc0834019802e000c0558f2d0aba0064422908f00a2013c2de84a507aa4d6a00cc0030aba0044926863a802f004400181350d0a025c00b8039003217942ae881b242602bc86692e51a4d006600b803900f600640018097002204d4024832b03ba474c6908091219a0082024c015000604d400b8fd90072025c1078685008a026c7a14045921e3a2c5574039800600045eb8017012e004409a8685007228ac00e806c807336fc43a80c90546445c6b793890c723c546164019826a005c00180971c96445c6938fd900320df40724019826a000c04b80171c960044342832b25aa00e400c83668073000c04b92d506560044184929480430d0c847857909462534393401780224e9c05a8308802300e40228003002e025c0088651026a0cac29980211a42210406089428073000c00b8097222e000c00b80970c6618c409a8f15009200e469380150c62025c1078d8701e100e60018017012e04d43428d7b03fa3f5c2f28038809346349c540458006005c04b801103ba18c490f84a2802f000c00886510c5e091400b85e90afa160c25691970b79005e3298011000617a412286510c5e15f42c185bd232e0c2426e40118006004483b8d6f002e18c478a8e56802f000c34280110bca42b2008c0150c86005c0088f42802f00543178003026a150c2ed8123041e3e9c7b182451d2500463298651026a198432f908125b640646b985f51701000e001814d002e004409a92b70092048c0224049802e04042524045802a41cc7b08def1ed10046008832b0d0a469c0ed4039819e19fa00bc0111d5e000e008832b026a1a143298bd710ea36fc00b81dd155a011401a81db0656)))) (q (q (ReplayFast.packedGroup 5 0x1c001801700320c2c83b8e4d0852083c1f2806b01c600e402f8a46803f17a4009849d094a0c4c31a89508037006c334811c803724ec8cb804d09920c4c009c0110026132423a90830cb5004e08380050036179c1a1830b041a004c013812d025641bc021802f00c60b0c019801f00123f4472683ab01962d64020401f8022048c07f8007000a046c01188d5003d008e0028013004e048c7e880d901b6196410787d70b6201da00fc63d193a195c3eb87d90e2202e407e401b800a01d2009c01b1d52004a00dc12d002200143368013005201ec012401380662142008c0ff0022004c00d911b1d52368c00f80a90045007e25186391b46446c10683291ef2029c992846f1c1e066c0aa8e031bb207a200dc0110026446c75480ff025604b400d88510df200c401183f9062241bc77c401b825a446c194802f0036383c132810880370ca40c580570045004e008832905ca24ec23a91290256022c0238056802300140088037002e179c0098431000a005c2f38003003212741898635001225442524019802e000c00c4013800a00dc00b8033002500661ea920d01d5004e24e84950c6a12942f38ea9009a43f48a383190bfa494a008c3f50a95001602c8011061a3f4400280d307aa12740399376800b04d400d801f000a00644ab8fd10bd243ac929840901ae03540098035256a03bc6b7849b0ca6440a01ac5e912ae3f4c178834d2591006e00c85e90abd006600c801a803f00648e7935b003736fc0044019820e006c00c80050a960a847e886550b2a166c06290a1044a09ac0198c2f07ba3d4c635401b803e006c0268653061a00240348fd100e63c1a00fc005094618c431a863901860bba00cc019000a007c1ef90dd21d6002200fd1cf00374d6c0044019800a152c00c801b22da0fda00dc00500320f8c1ef849b21ba1164214842b249219a4042804d2232168c01a860b0786382464540198946368c3188639092a4a0c21591cf07be3d9c2d38d22800b179c2188429239e006400f84a3000a0f7c06e87f8800b007c2518631094a179c00286b9079e0ffc00f84a30bce10c40028ea908520fe400d84950c6a179c03c84051a45007e2f38431239e0064214801f001e381c06682e2803f179c21891cf1d5210a41fc804d003e174c00d8575025d007e03f87f907c6126c15e40058032179c2148431000a128c026801f15d21774088830d01c1007e1fc85e71d52006c2e9812e800b00642f3842907f210c48e78635251a001424d801e800b179c2188ea90076013c00281fb100100ee31a8fd30011006601d803d094618c425285e7085217642eb8431239e1ae48c78d971fa6) (ReplayFast.packedGroup 3 0x2f0a000c00b0002076c004400b800a000400385bf01d10006000800b007e001a00ac0050015001e0328021003e006c10780170ca6122400a80070046023c00b8001005a1f5c3888095000e1f743d782e7024624ec05d802509e22b6c736897315c5009600386611d39008e03b84d900f9008600c80168037006c029401f802e007c04392d901b1007e329800300020c3403980208027057400940198006006200dc5e9000a17c200cc0050bd239641a480bb000215242de830d0141004e194925d21cd00460028f051cea00bc2b5802a800b016400f84bb006e00147e880db0cae1f5c38f87110bd2006c009801101fe)) (q (ReplayFast.packedGroup 2 0x2e00a8003000e00242f2855d20ee083c88b918d00ee022404e40018002001c002800300123cb42f2805120ee004c08080108003001c001800126ea0022002c001000e000c0049077041e003403b80fb0f8a1c14037855d000a002c03e4005800a026a005ccc909223c548c6800f0bda18442db82b709f2) (q (ReplayFast.packedGroup 1 0x2c3298001001217942ae85db0032445c8c68489013900060018009001600040028007003234f400e400b800600040028007002a002c69e801d0011) (ReplayFast.packedGroup 0 0x1b80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33857 : (runProg 6 (evenMask 217) (s33857,get4 s33857 0) p33857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h64 h76 h84 h86 h90 h95 h98 h106 h107 h110 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3939 u107 107),(R Z7691 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R (R Z4814 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,(R Z5313 u90 90),Z1919,Z1919⟩,⟨Z2864,Z6758,Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4136 u84 84),(R Z7844 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4922 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2079 u120 120),Z5443,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z6867 u52 52),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4356,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1392 u95 95),Z5043,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2406,(R Z5648 u124 124),Z2406,Z2406⟩,⟨Z3524,(R Z7145 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4735 u12 12) u76 76) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1724,(R Z5168 u84 84),Z1724,Z1724⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z5858 u124 124),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3735,Z7470,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3987 u12 12) u76 76) u90 90),(R (R Z7737 u28 28) u95 95),(R u65 Z26 65)⟩,⟨Z887,(R (R (R Z4836 u12 12) u76 76) u124 124),Z887,Z887⟩,⟨Z1953,(R Z5341 u90 90),Z1953,Z1953⟩,⟨(R u57 Z2942 57),(R Z6791 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z272,(R Z4206 u86 86),Z272,Z272⟩,⟨(R u71 Z1171 71),(R (R Z4943 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z5477 u107 107),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3355,Z6939,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),Z4451,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5075 u84 84) u90 90),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2463,Z5687,Z2463,Z2463⟩,⟨Z3593,(R Z7217 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1797,(R Z5210 u86 86),Z1797,Z1797⟩,⟨Z2649,(R Z6311 u28 28),Z2649,Z2649⟩,⟨Z3775,(R Z7525 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4020 u12 12) u76 76),(R Z7759 u28 28),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4868 u12 12) u76 76) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5365 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6819 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4268 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z4973,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2250,Z5524,Z2250,Z2250⟩,⟨Z3413,(R (R Z6993 u28 28) u98 98),Z3413,Z3413⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4590 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5103 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2498,(R Z5736 u124 124),Z2498,Z2498⟩,⟨Z3635,(R Z7269 u98 98),Z3635,Z3635⟩⟩,⟨⟨Z758,(R (R (R Z4773 u12 12) u76 76) u86 86),Z758,Z758⟩,⟨Z1836,(R Z5235 u86 86),Z1836,Z1836⟩,⟨Z2719,Z6675,Z2719,Z2719⟩,⟨Z3826,(R Z7590 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4064,(R (R Z7801 u52 52) u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,(R (R (R Z4892 u12 12) u76 76) u124 124),Z1060,Z1060⟩,⟨(R u56 Z2038 56),(R Z5398 u90 90),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6844 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4316,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5006,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,Z5568,Z2334,Z2334⟩,⟨Z3456,Z7048,Z3456,Z3456⟩⟩,⟨⟨Z644,Z4650,Z644,Z644⟩,⟨Z1659,(R Z5131 u84 84),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R (R Z5809 u107 107) u124 124),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R Z7415 u98 98),Z3672,Z3672⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1868 u98 98),(R (R Z5266 u86 86) u124 124),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2770 u125 125),Z6734,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3864,(R Z7628 u52 52),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3973 u12 12) u76 76),(R Z7698 u95 95),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z4819 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,(R Z5319 u90 90),Z1923,Z1923⟩,⟨(R u127 Z2869 127),(R Z6762 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4158 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4926 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z5449,Z2083,Z2083⟩,⟨Z3317,Z6871,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),Z4394,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5059 u84 84) u86 86),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R Z2426 u63 63),(R Z5661 u124 124),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3534,Z7154,Z3534,Z3534⟩⟩,⟨⟨Z680,(R (R Z4739 u12 12) u76 76),Z680,Z680⟩,⟨(R Z1734 u42 42),(R (R Z5193 u86 86) u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2625,Z6005,Z2625,Z2625⟩,⟨Z3742,Z7494,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3991 u12 12) u76 76),(R (R Z7742 u28 28) u98 98),(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4842 u12 12) u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z5346 u90 90),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u57 Z2946 57),Z6799,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4218 u86 86) u107 107),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1184,(R Z4947 u90 90),Z1184,Z1184⟩,⟨Z2196,Z5484,Z2196,Z2196⟩,⟨Z3373,Z6955,Z3373,Z3373⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4480 u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u126 Z1536 126),(R (R Z5081 u84 84) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2472,(R Z5696 u124 124),Z2472,Z2472⟩,⟨Z3609,(R Z7238 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u107 107),(R Z5215 u86 86),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2660,(R Z6409 u28 28),Z2660,Z2660⟩,⟨Z3782,(R Z7541 u98 98),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4029 u12 12) u76 76),(R (R Z7766 u28 28) u52 52),(R u65 Z63 65)⟩,⟨Z973,(R (R (R Z4872 u12 12) u76 76) u107 107),Z973,Z973⟩,⟨(R u71 Z2007 71),(R (R Z5371 u90 90) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R Z6829 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4279 u90 90) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,Z4985,Z1235,Z1235⟩,⟨(R u106 Z2279 106),Z5534,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3424,(R (R Z6999 u28 28) u52 52),Z3424,Z3424⟩⟩,⟨⟨Z609,(R Z4599 u107 107),Z609,Z609⟩,⟨Z1644,(R Z5111 u84 84),Z1644,Z1644⟩,⟨(R Z2503 u110 110),(R Z5790 u107 107),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3644,Z7283,Z3644,Z3644⟩⟩,⟨⟨Z778,(R (R (R Z4778 u12 12) u76 76) u86 86),Z778,Z778⟩,⟨Z1849,(R Z5240 u86 86),Z1849,Z1849⟩,⟨(R Z2743 u54 54),Z6715,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3830,(R Z7594 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4086 u107 107),(R Z7812 u98 98),(R Z163 u12 12)⟩,⟨(R Z1072 u86 86),(R (R Z4905 u84 84) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u56 Z2049 56),(R (R Z5406 u90 90) u124 124),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3201 126),(R Z6849 u95 95),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4334 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R Z5022 u107 107),Z1341,Z1341⟩,⟨(R (R Z2345 u110 110) u125 125),Z5592,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3471,(R Z7097 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z650,(R Z4666 u124 124),Z650,Z650⟩,⟨(R u1 Z1669 1),(R Z5142 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2550 121),Z5819,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3679,Z7427,Z3679,Z3679⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4799 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1876,(R (R Z5280 u86 86) u107 107),Z1876,Z1876⟩,⟨(R u126 Z2815 126),Z6741,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3874,(R Z7641 u52 52),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3977 u12 12) u76 76) u84 84),Z7713,(R u1 Z16 1)⟩,⟨Z869,(R (R (R Z4824 u12 12) u76 76) u124 124),Z869,Z869⟩,⟨Z1928,(R Z5328 u90 90),Z1928,Z1928⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6780,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z262,(R Z4175 u84 84),Z262,Z262⟩,⟨(R u7 Z1145 7),(R Z4931 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5456,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3326,Z6878,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),Z4406,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R (R (R Z5064 u84 84) u86 86) u107 107),Z1461,Z1461⟩,⟨(R u127 Z2437 127),(R Z5675 u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3564,(R Z7178 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z689,(R (R Z4744 u12 12) u76 76),Z689,Z689⟩,⟨Z1770,(R (R Z5197 u86 86) u90 90),Z1770,Z1770⟩,⟨(R Z2634 u52 52),Z6047,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3754,(R Z7510 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u12 12) u76 76),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z4847 u12 12) u76 76) u124 124),Z926,Z926⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5352 u90 90),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u121 Z2956 121),Z6807,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4235 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1193,(R Z4957 u107 107),Z1193,Z1193⟩,⟨Z2207,Z5490,Z2207,Z2207⟩,⟨Z3380,(R Z6969 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z493,(R Z4508 u124 124),Z493,Z493⟩,⟨Z1558,(R Z5091 u84 84),Z1558,Z1558⟩,⟨(R Z2479 u64 64),Z5725,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3615,(R (R Z7249 u28 28) u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z5223 u86 86),Z1820,Z1820⟩,⟨Z2664,(R Z6543 u28 28),Z2664,Z2664⟩,⟨Z3801,(R Z7562 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4042 u12 12) u76 76) u124 124),(R (R Z7773 u95 95) u98 98),(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4878 u12 12) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R (R Z5385 u90 90) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6835,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4286 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z4994,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z5538,Z2310,Z2310⟩,⟨Z3430,(R Z7012 u98 98),Z3430,Z3430⟩⟩,⟨⟨Z621,(R Z4608 u107 107),Z621,Z621⟩,⟨Z1651,(R Z5120 u84 84),Z1651,Z1651⟩,⟨(R u57 Z2509 57),(R Z5796 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,(R Z7322 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1853,(R (R Z5249 u86 86) u107 107),Z1853,Z1853⟩,⟨Z2755,(R Z6723 u98 98),Z2755,Z2755⟩,⟨Z3837,(R Z7605 u98 98),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4103,Z7823,(R (R Z188 u76 76) u84 84)⟩,⟨Z1077,(R Z4910 u84 84),Z1077,Z1077⟩,⟨Z2058,Z5420,Z2058,Z2058⟩,⟨(R u127 Z3242 127),(R Z6858 u98 98),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4340,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1361,Z5030,Z1361,Z1361⟩,⟨(R u62 Z2356 62),(R Z5619 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3500,Z7121,Z3500,Z3500⟩⟩,⟨⟨Z654,(R Z4686 u124 124),Z654,Z654⟩,⟨(R u65 Z1698 65),(R (R Z5157 u84 84) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z5826 u124 124),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3692,(R Z7446 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,(R Z5287 u86 86),Z1898,Z1898⟩,⟨(R u56 Z2828 56),Z6748,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3878,(R Z7662 u98 98),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3983 u12 12) u76 76) u86 86),Z7723,(R u65 Z21 65)⟩,⟨Z877,(R (R Z4831 u12 12) u76 76),Z877,Z877⟩,⟨Z1937,(R Z5334 u90 90),Z1937,Z1937⟩,⟨(R u57 Z2938 57),Z6786,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z268,(R Z4198 u86 86),Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z4938 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z5473 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,Z6910,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R Z4434 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1481,(R (R Z5068 u84 84) u86 86),Z1481,Z1481⟩,⟨Z2454,Z5681,Z2454,Z2454⟩,⟨Z3572,(R Z7200 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4749 u12 12) u76 76) u124 124),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1788,(R (R Z5202 u86 86) u90 90),Z1788,Z1788⟩,⟨Z2644,Z6151,Z2644,Z2644⟩,⟨Z3760,(R Z7520 u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R Z7752 u28 28) u52 52),(R u1 Z39 1)⟩,⟨Z958,(R (R Z4853 u12 12) u76 76),Z958,Z958⟩,⟨(R u7 Z1986 7),(R Z5357 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6813,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4254 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1202 56),Z4967,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2212,(R Z5504 u124 124),Z2212,Z2212⟩,⟨Z3386,(R Z6984 u98 98),Z3386,Z3386⟩⟩,⟨⟨Z519,Z4524,Z519,Z519⟩,⟨(R Z1577 u63 63),(R Z5096 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2487,(R Z5730 u124 124),Z2487,Z2487⟩,⟨Z3619,(R (R Z7255 u28 28) u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4769 u12 12) u76 76) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,(R Z5228 u86 86),Z1827,Z1827⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z6563 u28 28) u52 52),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨Z3808,(R Z7586 u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4057 u90 90),(R (R Z7792 u52 52) u95 95),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,(R (R Z4884 u12 12) u76 76),Z1030,Z1030⟩,⟨(R u71 Z2022 71),(R Z5392 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6840 u28 28) u98 98),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4295 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R Z5000 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,Z5560,Z2319,Z2319⟩,⟨Z3446,(R Z7020 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z631,Z4630,Z631,Z631⟩,⟨(R Z1655 u95 95),(R (R Z5125 u84 84) u124 124),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u57 Z2522 57),(R Z5802 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3665,(R Z7393 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z798,(R (R (R Z4788 u12 12) u76 76) u90 90),Z798,Z798⟩,⟨Z1863,(R (R Z5259 u86 86) u107 107),Z1863,Z1863⟩,⟨Z2764,Z6728,Z2764,Z2764⟩,⟨Z3860,Z7613,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4122 u84 84) u86 86),(R Z7828 u52 52),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1097 u30 30),(R Z4915 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2071,Z5425,Z2071,Z2071⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6863,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4350,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,Z5036,Z1376,Z1376⟩,⟨(R u62 Z2368 62),Z5628,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3510,(R (R Z7135 u28 28) u52 52),Z3510,Z3510⟩⟩,⟨⟨Z665,(R Z4714 u124 124),Z665,Z665⟩,⟨(R u65 Z1704 65),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2593,Z5839,Z2593,Z2593⟩,⟨Z3725,(R Z7461 u98 98),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4808 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1903,(R Z5293 u86 86),Z1903,Z1903⟩,⟨Z2838,Z6753,Z2838,Z2838⟩,⟨Z3899,(R Z7683 u52 52),Z3899,Z3899⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3947,(R Z7693 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z4815 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1920,(R Z5314 u90 90),Z1920,Z1920⟩,⟨(R u127 Z2865 127),Z6759,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4138 u84 84),(R Z7849 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z4923 u86 86),Z1129,Z1129⟩,⟨(R Z2080 u120 120),(R Z5445 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6868,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4376,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1393 u95 95),(R Z5052 u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2408,Z5655,Z2408,Z2408⟩,⟨Z3528,(R Z7147 u98 98),Z3528,Z3528⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4736 u12 12) u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1728,(R (R Z5170 u84 84) u124 124),Z1728,Z1728⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z5864 u124 124),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3737,(R Z7472 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R (R Z7739 u28 28) u52 52) u95 95),(R u65 Z27 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4838 u12 12) u76 76),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1954,(R (R Z5343 u90 90) u107 107),Z1954,Z1954⟩,⟨(R u57 Z2943 57),Z6794,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z286,(R Z4208 u86 86),Z286,Z286⟩,⟨(R u71 Z1174 71),(R Z4944 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R Z5479 u107 107) u124 124),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3357,(R Z6949 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z440,Z4472,Z440,Z440⟩,⟨(R Z1498 u125 125),(R (R Z5077 u84 84) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2465,(R Z5691 u124 124),Z2465,Z2465⟩,⟨Z3594,(R Z7219 u98 98),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u107 107),(R Z5211 u86 86),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2651,(R Z6363 u28 28),Z2651,Z2651⟩,⟨Z3776,(R Z7527 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4022 u12 12) u76 76),(R (R Z7761 u28 28) u52 52),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5366 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z6821 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R Z4270 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1232 u86 86) u120 120),Z4980,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2259,Z5525,Z2259,Z2259⟩,⟨Z3415,(R Z6994 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z545 u107 107),(R Z4592 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5106 u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2499,(R Z5741 u124 124),Z2499,Z2499⟩,⟨Z3639,Z7273,Z3639,Z3639⟩⟩,⟨⟨Z761,(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107),Z761,Z761⟩,⟨(R Z1839 u52 52),(R Z5236 u86 86),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2735,(R Z6695 u52 52),Z2735,Z2735⟩,⟨Z3827,(R Z7591 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R Z7804 u98 98),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1064,(R (R (R Z4896 u12 12) u76 76) u124 124),Z1064,Z1064⟩,⟨(R u56 Z2042 56),(R Z5399 u90 90),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4322,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5007,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z5573,Z2336,Z2336⟩,⟨Z3458,Z7049,Z3458,Z3458⟩⟩,⟨⟨Z646,Z4654,Z646,Z646⟩,⟨(R u1 Z1663 1),(R (R Z5136 u84 84) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R (R Z5812 u107 107) u124 124),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3674,Z7416,Z3674,Z3674⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1870 u98 98),(R (R Z5277 u86 86) u107 107),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2771 u125 125),Z6735,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3866,(R Z7632 u52 52),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3974 u12 12) u76 76),(R Z7705 u98 98),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R (R Z4820 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,(R Z5320 u90 90),Z1924,Z1924⟩,⟨(R Z2874 u120 120),(R Z6771 u98 98),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4928 u86 86) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z5450,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z6874,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z395 1),Z4398,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5060 u84 84) u86 86),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2429,(R Z5672 u107 107),Z2429,Z2429⟩,⟨Z3546,Z7155,Z3546,Z3546⟩⟩,⟨⟨Z683,(R (R Z4740 u12 12) u76 76),Z683,Z683⟩,⟨Z1735,(R (R Z5194 u86 86) u90 90),Z1735,Z1735⟩,⟨Z2629,Z6007,Z2629,Z2629⟩,⟨Z3749,(R Z7499 u52 52),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3992 u12 12) u76 76),(R (R Z7743 u28 28) u98 98),(R u65 Z31 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z4843 u12 12) u76 76),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z5347 u90 90),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u57 Z2947 57),Z6802,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,(R (R Z4219 u86 86) u107 107),Z295,Z295⟩,⟨Z1187,Z4952,Z1187,Z1187⟩,⟨Z2198,(R Z5486 u124 124),Z2198,Z2198⟩,⟨Z3375,(R Z6957 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u106 Z473 106),Z4486,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u126 Z1542 126),(R (R Z5082 u84 84) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2475 u64 64),(R Z5700 u124 124),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,(R Z7240 u98 98),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),(R Z5216 u86 86),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2661,(R Z6411 u28 28),Z2661,Z2661⟩,⟨Z3783,Z7547,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4030 u12 12) u76 76),(R (R Z7768 u28 28) u52 52),(R u65 Z64 65)⟩,⟨Z976,(R (R (R (R Z4874 u12 12) u76 76) u107 107) u124 124),Z976,Z976⟩,⟨(R u71 Z2010 71),(R (R Z5382 u90 90) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),(R Z6831 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4281 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),Z4987,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z5535,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3425,(R Z7002 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z615,(R Z4600 u107 107),Z615,Z615⟩,⟨Z1646,(R Z5116 u84 84),Z1646,Z1646⟩,⟨(R Z2504 u110 110),(R Z5791 u107 107),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3645,(R Z7288 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4779 u12 12) u76 76) u86 86),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1850,(R Z5241 u86 86),Z1850,Z1850⟩,⟨(R Z2744 u54 54),Z6717,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3832,(R (R Z7595 u28 28) u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z164,Z4090,(R (R Z7813 u52 52) u98 98),Z164⟩,⟨(R Z1073 u86 86),(R Z4906 u84 84),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u56 Z2050 56),(R Z5408 u90 90),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u126 Z3203 126),(R Z6852 u95 95),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4335 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1353,(R Z5023 u107 107),Z1353,Z1353⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5596 u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3472,Z7100,Z3472,Z3472⟩⟩,⟨⟨Z651,(R Z4668 u124 124),Z651,Z651⟩,⟨(R u1 Z1672 1),(R Z5143 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R Z5821 u124 124),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,(R Z7436 u98 98),Z3689,Z3689⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4800 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1879,(R (R (R Z5283 u86 86) u107 107) u124 124),Z1879,Z1879⟩,⟨(R (R Z2821 u86 86) u120 120),Z6743,(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩,⟨Z3875,(R Z7646 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7714,(R u1 Z18 1)⟩,⟨Z871,(R (R Z4826 u12 12) u76 76),Z871,Z871⟩,⟨Z1929,(R (R Z5331 u90 90) u107 107),Z1929,Z1929⟩,⟨(R u56 (R (R Z2901 u52 52) u54 54) 56),Z6782,(R u56 (R (R Z2901 u52 52) u54 54) 56),(R u56 (R (R Z2901 u52 52) u54 54) 56)⟩⟩,⟨⟨Z263,(R (R Z4191 u86 86) u90 90),Z263,Z263⟩,⟨(R u7 Z1146 7),(R Z4932 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5457,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3327,(R Z6879 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z418 65),Z4408,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R (R Z5065 u84 84) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 Z2441 127),(R Z5676 u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3566,(R Z7180 u98 98),Z3566,Z3566⟩⟩,⟨⟨Z690,(R (R Z4745 u12 12) u76 76),Z690,Z690⟩,⟨Z1773,(R (R (R Z5199 u86 86) u90 90) u107 107),Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z6083,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3756,(R Z7512 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4004 u12 12) u76 76),(R Z7749 u28 28),(R u1 Z36 1)⟩,⟨Z938,(R (R (R Z4850 u12 12) u76 76) u107 107),Z938,Z938⟩,⟨Z1977,(R (R Z5354 u90 90) u107 107),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6808 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4239 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 Z1195 56),Z4958,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2208,(R Z5492 u124 124),Z2208,Z2208⟩,⟨Z3382,(R Z6972 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z514 u12 12),(R Z4518 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1559,(R (R Z5093 u84 84) u107 107),Z1559,Z1559⟩,⟨(R Z2480 u64 64),Z5726,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3616,(R Z7250 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z5224 u86 86),Z1822,Z1822⟩,⟨Z2665,(R Z6551 u28 28),Z2665,Z2665⟩,⟨Z3803,(R Z7568 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4043 u12 12) u76 76) u124 124),(R Z7778 u95 95),Z88⟩,⟨Z1023,(R (R Z4879 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6836,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4288 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),Z4995,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2313,(R Z5551 u107 107),Z2313,Z2313⟩,⟨Z3441,Z7017,Z3441,Z3441⟩⟩,⟨⟨Z625,(R (R Z4614 u107 107) u124 124),Z625,Z625⟩,⟨Z1652,(R Z5121 u84 84),Z1652,Z1652⟩,⟨(R u57 Z2512 57),(R Z5797 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,Z7329,Z3658,Z3658⟩⟩,⟨⟨Z787,(R (R (R Z4785 u12 12) u76 76) u90 90),Z787,Z787⟩,⟨Z1854,(R Z5250 u86 86),Z1854,Z1854⟩,⟨Z2757,Z6724,Z2757,Z2757⟩,⟨Z3854,(R Z7607 u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4106,(R Z7825 u52 52),(R Z189 u76 76)⟩,⟨Z1079,(R (R Z4912 u84 84) u107 107),Z1079,Z1079⟩,⟨Z2061,(R Z5422 u107 107),Z2061,Z2061⟩,⟨(R u127 Z3243 127),(R Z6859 u98 98),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4342,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z5031,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),(R Z5620 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,(R (R Z7129 u28 28) u98 98),Z3501,Z3501⟩⟩,⟨⟨Z656,(R Z4688 u124 124),Z656,Z656⟩,⟨(R u65 Z1700 65),(R (R Z5159 u84 84) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z5828,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3696,(R Z7449 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4805 u12 12) u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1899,(R Z5288 u86 86),Z1899,Z1899⟩,⟨(R u56 Z2829 56),Z6749,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3879,(R Z7663 u98 98),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3984 u12 12) u76 76) u86 86),(R Z7728 u52 52),(R u65 Z22 65)⟩,⟨Z879,(R (R Z4832 u12 12) u76 76),Z879,Z879⟩,⟨Z1939,(R Z5335 u90 90),Z1939,Z1939⟩,⟨(R u57 Z2939 57),Z6788,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z269,(R Z4199 u86 86),Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z4939 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2166 106),(R Z5474 u107 107),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3351,Z6919,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R Z4435 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,(R (R (R Z5071 u84 84) u86 86) u124 124),Z1490,Z1490⟩,⟨Z2456,Z5682,Z2456,Z2456⟩,⟨Z3579,(R Z7205 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1789,(R (R Z5203 u86 86) u90 90),Z1789,Z1789⟩,⟨Z2645,(R Z6195 u28 28),Z2645,Z2645⟩,⟨Z3761,(R (R Z7522 u28 28) u95 95),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7754 u28 28),(R u1 Z40 1)⟩,⟨Z961,(R (R Z4854 u12 12) u76 76),Z961,Z961⟩,⟨(R u7 Z1987 7),(R Z5358 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6814,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4258 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,Z4968,Z1203,Z1203⟩,⟨Z2242,Z5509,Z2242,Z2242⟩,⟨Z3388,Z6985,Z3388,Z3388⟩⟩,⟨⟨(R Z540 u76 76),Z4528,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1579 u63 63),(R Z5097 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2488,Z5732,Z2488,Z2488⟩,⟨Z3620,(R Z7265 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4770 u12 12) u76 76) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,(R Z5229 u86 86),Z1829,Z1829⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6611 u98 98),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3809,Z7587,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4058 u90 90),(R Z7798 u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R Z4885 u12 12) u76 76),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z5393 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6841 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4306 u90 90) u124 124),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5003 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,Z5562,Z2320,Z2320⟩,⟨Z3452,(R Z7032 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z632,Z4631,Z632,Z632⟩,⟨(R Z1656 u95 95),(R Z5127 u84 84),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u121 Z2535 121),(R Z5803 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,(R Z7401 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z799,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z799,Z799⟩,⟨Z1864,(R Z5260 u86 86),Z1864,Z1864⟩,⟨(R Z2766 u125 125),(R Z6729 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3861,Z7614,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4124 u84 84) u86 86),Z7834,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4916 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2074,Z5426,Z2074,Z2074⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),Z6864,(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4351,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1388 u95 95),Z5037,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2370 u42 42),(R Z5630 u124 124),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3512,(R Z7138 u95 95),Z3512,Z3512⟩⟩,⟨⟨Z667,(R Z4716 u124 124),Z667,Z667⟩,⟨(R Z1706 u98 98),(R Z5165 u84 84),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2599,(R Z5841 u124 124),Z2599,Z2599⟩,⟨Z3729,(R Z7463 u98 98),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4809 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,(R Z5294 u86 86),Z1905,Z1905⟩,⟨(R Z2851 u63 63),(R Z6754 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z3903 u84 84),(R (R Z7688 u28 28) u95 95),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R (R Z7695 u28 28) u52 52),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1921,(R Z5316 u90 90),Z1921,Z1921⟩,⟨(R u127 Z2866 127),Z6760,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4139 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4924 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u120 120),Z5446,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6869,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z387,Z4378,Z387,Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z5057 u84 84) u86 86) u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2423,Z5656,Z2423,Z2423⟩,⟨Z3530,(R Z7149 u98 98),Z3530,Z3530⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4737 u12 12) u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1731,(R Z5172 u84 84),Z1731,Z1731⟩,⟨(R (R Z2612 u98 98) u122 122),Z6001,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3738,Z7479,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3989 u12 12) u76 76),(R (R Z7740 u28 28) u95 95),(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1960,(R Z5344 u90 90),Z1960,Z1960⟩,⟨(R u57 Z2944 57),(R Z6796 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z288,(R Z4210 u86 86),Z288,Z288⟩,⟨Z1182,(R Z4945 u90 90),Z1182,Z1182⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z5481,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3359,Z6953,Z3359,Z3359⟩⟩,⟨⟨Z446,(R Z4477 u107 107),Z446,Z446⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2467,Z5693,Z2467,Z2467⟩,⟨Z3595,Z7220,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,(R (R Z5213 u86 86) u107 107),Z1814,Z1814⟩,⟨Z2656,(R Z6395 u52 52),Z2656,Z2656⟩,⟨Z3778,(R (R Z7529 u28 28) u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4024 u12 12) u76 76),(R (R Z7764 u28 28) u52 52),(R u1 Z45 1)⟩,⟨Z969,(R (R (R Z4870 u12 12) u76 76) u107 107),Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z5367 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6822,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4277 u90 90) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4983,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5526,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3417,(R Z6995 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z599,(R Z4594 u107 107),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5107 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u110 110),(R Z5748 u124 124),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3641,Z7274,Z3641,Z3641⟩⟩,⟨⟨Z772,(R (R (R Z4776 u12 12) u76 76) u86 86),Z772,Z772⟩,⟨(R Z1842 u52 52),(R (R Z5238 u86 86) u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2740 u54 54),Z6713,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3828,(R Z7592 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z141,Z4078,(R Z7808 u98 98),Z141⟩,⟨Z1067,(R (R (R Z4899 u12 12) u76 76) u124 124),Z1067,Z1067⟩,⟨(R u56 Z2044 56),(R (R Z5401 u90 90) u124 124),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z3182 62),(R (R Z6846 u28 28) u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4326,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1312 u28 28),Z5008,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5587,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3469,Z7075,Z3469,Z3469⟩⟩,⟨⟨Z647,Z4655,Z647,Z647⟩,⟨(R u1 Z1666 1),(R Z5140 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z5817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,Z7418,Z3675,Z3675⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4795 u12 12) u76 76) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1871,(R (R Z5278 u86 86) u107 107),Z1871,Z1871⟩,⟨(R u126 Z2803 126),(R Z6738 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3868,(R Z7633 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3975 u12 12) u76 76),(R Z7707 u98 98),(R u1 Z13 1)⟩,⟨Z859,(R (R Z4821 u12 12) u76 76),Z859,Z859⟩,⟨Z1925,(R Z5321 u90 90),Z1925,Z1925⟩,⟨(R u56 Z2888 56),Z6772,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z247,(R Z4167 u84 84),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z4929 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R Z5452 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,Z6875,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z396 1),Z4402,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5061 u84 84) u86 86),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u127 Z2430 127),(R Z5673 u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3550,(R Z7156 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z684,(R (R (R Z4742 u12 12) u76 76) u107 107),Z684,Z684⟩,⟨Z1765,(R (R Z5195 u86 86) u90 90),Z1765,Z1765⟩,⟨Z2630,(R Z6021 u52 52),Z2630,Z2630⟩,⟨Z3750,(R Z7502 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3994 u12 12) u76 76),(R (R Z7744 u28 28) u98 98),(R u65 Z32 65)⟩,⟨Z917,(R (R Z4844 u12 12) u76 76),Z917,Z917⟩,⟨(R Z1974 u110 110),(R Z5348 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2948 57),(R Z6804 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4226 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u56 Z1189 56),Z4954,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2202,Z5488,Z2202,Z2202⟩,⟨Z3376,(R Z6961 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u106 Z484 106),Z4495,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2477 u64 64),(R Z5717 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3611,Z7241,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,(R Z5218 u86 86),Z1818,Z1818⟩,⟨Z2662,(R Z6443 u52 52),Z2662,Z2662⟩,⟨Z3784,Z7548,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4034 u12 12) u76 76),(R (R Z7769 u95 95) u98 98),(R u65 Z66 65)⟩,⟨Z982,(R (R Z4876 u12 12) u76 76),Z982,Z982⟩,⟨(R u71 Z2012 71),(R (R Z5383 u90 90) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z6832,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4282 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),Z4991,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z5536,Z2295,Z2295⟩,⟨Z3427,(R Z7009 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z618,(R Z4603 u107 107),Z618,Z618⟩,⟨Z1649,(R (R Z5118 u84 84) u107 107),Z1649,Z1649⟩,⟨(R Z2506 u110 110),(R Z5792 u107 107),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3647,(R Z7310 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4780 u12 12) u76 76) u86 86),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1851,(R (R Z5245 u86 86) u124 124),Z1851,Z1851⟩,⟨Z2748,Z6719,Z2748,Z2748⟩,⟨Z3833,(R Z7596 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4092,Z7818,(R Z165 u12 12)⟩,⟨(R Z1074 u86 86),(R Z4908 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2052,(R (R Z5413 u90 90) u124 124),Z2052,Z2052⟩,⟨(R u126 Z3208 126),(R Z6856 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4336 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,(R Z5024 u107 107),Z1355,Z1355⟩,⟨(R Z2347 u125 125),Z5600,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3491,Z7102,Z3491,Z3491⟩⟩,⟨⟨Z652,Z4675,Z652,Z652⟩,⟨(R u1 Z1674 1),(R Z5144 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,Z5823,Z2560,Z2560⟩,⟨Z3690,Z7437,Z3690,Z3690⟩⟩,⟨⟨Z811,(R (R Z4801 u12 12) u76 76),Z811,Z811⟩,⟨Z1893,(R Z5285 u86 86),Z1893,Z1893⟩,⟨Z2825,Z6744,Z2825,Z2825⟩,⟨Z3876,(R Z7648 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7716 u52 52),(R u65 Z19 65)⟩,⟨Z873,(R (R Z4827 u12 12) u76 76),Z873,Z873⟩,⟨Z1931,(R Z5332 u90 90),Z1931,Z1931⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z6783 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z266,(R Z4194 u86 86),Z266,Z266⟩,⟨(R u7 Z1148 7),(R Z4933 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5458,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3333,Z6901,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),Z4425,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R (R Z5066 u84 84) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 Z2443 127),(R (R Z5678 u107 107) u124 124),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3568,Z7181,Z3568,Z3568⟩⟩,⟨⟨Z695,(R (R Z4746 u12 12) u76 76),Z695,Z695⟩,⟨Z1779,(R (R Z5200 u86 86) u90 90),Z1779,Z1779⟩,⟨Z2640,(R Z6095 u52 52),Z2640,Z2640⟩,⟨Z3757,Z7515,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4005 u12 12) u76 76),(R Z7750 u28 28),(R u1 Z37 1)⟩,⟨Z940,(R (R Z4851 u12 12) u76 76),Z940,Z940⟩,⟨(R u7 Z1981 7),(R Z5355 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z6810 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4246 u86 86) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 Z1197 56),Z4959,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2209,Z5494,Z2209,Z2209⟩,⟨Z3384,Z6978,Z3384,Z3384⟩⟩,⟨⟨(R Z515 u12 12),(R Z4520 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1564,(R Z5094 u84 84),Z1564,Z1564⟩,⟨Z2485,Z5727,Z2485,Z2485⟩,⟨Z3617,(R Z7253 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4766 u12 12) u76 76) u84 84) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,(R (R Z5226 u86 86) u107 107),Z1823,Z1823⟩,⟨Z2695,(R Z6555 u28 28),Z2695,Z2695⟩,⟨Z3805,(R Z7578 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4044 u12 12) u76 76) u124 124),(R (R Z7780 u52 52) u95 95),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,(R (R (R Z4881 u12 12) u76 76) u124 124),Z1025,Z1025⟩,⟨(R u71 Z2019 71),(R Z5390 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z6837 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4289 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z4996,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2316,(R Z5554 u107 107),Z2316,Z2316⟩,⟨Z3443,Z7018,Z3443,Z3443⟩⟩,⟨⟨Z628,Z4621,Z628,Z628⟩,⟨(R Z1653 u95 95),(R Z5122 u84 84),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u57 Z2515 57),(R Z5798 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,(R Z7333 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z788,(R (R (R Z4786 u12 12) u76 76) u90 90),Z788,Z788⟩,⟨Z1861,(R Z5251 u86 86),Z1861,Z1861⟩,⟨Z2758,Z6726,Z2758,Z2758⟩,⟨Z3858,(R Z7608 u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4108,Z7826,(R Z190 u84 84)⟩,⟨Z1082,(R Z4913 u84 84),Z1082,Z1082⟩,⟨Z2067,Z5423,Z2067,Z2067⟩,⟨(R u127 Z3245 127),(R Z6860 u98 98),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4344,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5032,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2362 62),Z5625,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,(R Z7130 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z657,Z4695,Z657,Z657⟩,⟨(R u65 Z1701 65),(R (R Z5160 u84 84) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2585 u54 54),(R Z5830 u124 124),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3703,(R (R Z7451 u28 28) u52 52),Z3703,Z3703⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4806 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1900,(R (R Z5290 u86 86) u124 124),Z1900,Z1900⟩,⟨(R u56 Z2831 56),Z6750,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3881,Z7668,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z7732 u52 52),(R u65 Z23 65)⟩,⟨Z882,(R (R Z4833 u12 12) u76 76),Z882,Z882⟩,⟨(R Z1948 u54 54),(R Z5336 u90 90),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2940 57),Z6789,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,(R Z4200 u86 86),Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z4940 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R Z5475 u107 107),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨Z3352,(R Z6922 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),Z4440,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5073 u84 84) u90 90),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2459,Z5683,Z2459,Z2459⟩,⟨Z3589,(R Z7207 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1791,(R (R Z5204 u86 86) u90 90),Z1791,Z1791⟩,⟨Z2646,Z6245,Z2646,Z2646⟩,⟨Z3762,(R (R Z7523 u28 28) u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4017 u12 12) u76 76),(R Z7755 u28 28),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R Z4855 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5361 u90 90) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6815,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4263 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1229 u84 84) u86 86),Z4971,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2247,Z5513,Z2247,Z2247⟩,⟨Z3390,Z6988,Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4535,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R Z5098 u84 84),Z1606,Z1606⟩,⟨Z2489,Z5733,Z2489,Z2489⟩,⟨Z3632,(R Z7267 u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4771 u12 12) u76 76) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,(R Z5230 u86 86),Z1831,Z1831⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z6617 u98 98),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,⟨Z3823,(R (R Z7588 u28 28) u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4059 u90 90),(R Z7799 u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R (R Z4887 u12 12) u76 76) u124 124),Z1044,Z1044⟩,⟨Z2030,(R (R Z5395 u90 90) u124 124),Z2030,Z2030⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6842 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4308 u90 90) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),Z5004,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2321,(R Z5564 u124 124),Z2321,Z2321⟩,⟨Z3454,(R Z7045 u98 98),Z3454,Z3454⟩⟩,⟨⟨Z635,Z4636,Z635,Z635⟩,⟨(R Z1657 u95 95),(R (R Z5129 u84 84) u107 107),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u121 Z2538 121),(R (R Z5805 u107 107) u124 124),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3670,Z7404,Z3670,Z3670⟩⟩,⟨⟨Z800,(R (R (R Z4791 u12 12) u76 76) u90 90),Z800,Z800⟩,⟨(R Z1866 u98 98),(R Z5261 u86 86),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2767 u125 125),Z6731,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3862,(R Z7616 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4127 u84 84) u90 90),(R Z7838 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4917 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2077 u120 120),Z5427,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u127 (R (R Z3260 u95 95) u125 125) 127),Z6865,(R u127 (R (R Z3260 u95 95) u125 125) 127),(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4354,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1389 u95 95),Z5038,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2401,Z5632,Z2401,Z2401⟩,⟨Z3519,(R Z7140 u95 95),Z3519,Z3519⟩⟩,⟨⟨Z670,(R (R (R Z4733 u12 12) u76 76) u84 84),Z670,Z670⟩,⟨Z1715,(R Z5166 u84 84),Z1715,Z1715⟩,⟨(R (R Z2607 u98 98) u122 122),Z5843,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3732,(R Z7464 u98 98),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4811 u12 12) u76 76) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1911,(R (R Z5296 u86 86) u124 124),Z1911,Z1911⟩,⟨(R u127 Z2862 127),(R Z6756 u98 98),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R Z3911 u90 90),(R (R Z7689 u28 28) u98 98),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3966 u124 124),(R Z7696 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4818 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1922,(R (R Z5318 u90 90) u107 107),Z1922,Z1922⟩,⟨(R u127 Z2868 127),Z6761,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4925 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u120 120),Z5447,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3306 126),Z6870,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4386 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5058 u84 84) u86 86),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2425 u63 63),Z5657,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3531,Z7153,Z3531,Z3531⟩⟩,⟨⟨Z679,(R (R Z4738 u12 12) u76 76),Z679,Z679⟩,⟨(R Z1733 u42 42),(R Z5174 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2613,Z6003,Z2613,Z2613⟩,⟨Z3739,(R Z7491 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3990 u12 12) u76 76),(R (R Z7741 u28 28) u98 98),(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4841 u12 12) u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1966,(R Z5345 u90 90),Z1966,Z1966⟩,⟨(R u57 Z2945 57),(R Z6798 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,(R Z4212 u86 86),Z291,Z291⟩,⟨Z1183,(R Z4946 u90 90),Z1183,Z1183⟩,⟨Z2194,Z5482,Z2194,Z2194⟩,⟨Z3372,Z6954,Z3372,Z3372⟩⟩,⟨⟨(R Z461 u12 12),(R Z4479 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1530 126),(R (R Z5080 u84 84) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2469,Z5694,Z2469,Z2469⟩,⟨Z3596,(R Z7228 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1815 u107 107),(R Z5214 u86 86),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,Z6407,Z2658,Z2658⟩,⟨Z3780,(R Z7539 u98 98),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4026 u12 12) u76 76),(R Z7765 u28 28),(R u65 Z62 65)⟩,⟨Z971,(R (R (R Z4871 u12 12) u76 76) u107 107),Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z5368 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6826,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4278 u90 90) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z4984,(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5530 u124 124),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3422,(R Z6996 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z606,(R Z4598 u107 107),Z606,Z606⟩,⟨Z1643,(R Z5109 u84 84),Z1643,Z1643⟩,⟨(R Z2502 u110 110),(R Z5789 u107 107),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩,⟨⟨Z774,(R (R (R Z4777 u12 12) u76 76) u86 86),Z774,Z774⟩,⟨(R Z1843 u52 52),(R Z5239 u86 86),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2741 u54 54),Z6714,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3829,(R Z7593 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4080,(R Z7809 u98 98),(R Z162 u12 12)⟩,⟨(R Z1070 u86 86),(R (R Z4904 u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u56 Z2047 56),(R Z5404 u90 90),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z6847 u28 28),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4328,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5021 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5589 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3470,Z7077,Z3470,Z3470⟩⟩,⟨⟨Z649,Z4658,Z649,Z649⟩,⟨(R u1 Z1668 1),(R Z5141 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),Z5818,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R Z7421 u52 52),Z3677,Z3677⟩⟩,⟨⟨Z808,(R (R (R (R Z4797 u12 12) u76 76) u90 90) u124 124),Z808,Z808⟩,⟨Z1873,(R (R Z5279 u86 86) u107 107),Z1873,Z1873⟩,⟨(R u126 Z2806 126),(R Z6740 u98 98),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3873,Z7639,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3976 u12 12) u76 76),(R Z7708 u98 98),(R u1 Z15 1)⟩,⟨Z864,(R (R Z4822 u12 12) u76 76),Z864,Z864⟩,⟨Z1926,(R Z5327 u90 90),Z1926,Z1926⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6773,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z261,(R Z4171 u84 84),Z261,Z261⟩,⟨(R u7 Z1143 7),(R Z4930 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2105 u42 42),(R Z5455 u107 107),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3323,(R Z6876 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),Z4403,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R Z5062 u84 84) u86 86),Z1447,Z1447⟩,⟨(R u127 Z2435 127),(R Z5674 u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3563,Z7163,Z3563,Z3563⟩⟩,⟨⟨Z686,(R (R Z4743 u12 12) u76 76),Z686,Z686⟩,⟨Z1767,(R (R Z5196 u86 86) u90 90),Z1767,Z1767⟩,⟨Z2632,(R Z6023 u52 52),Z2632,Z2632⟩,⟨Z3752,Z7508,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3998 u12 12) u76 76),(R (R Z7745 u28 28) u98 98),(R u65 Z33 65)⟩,⟨Z924,(R (R Z4845 u12 12) u76 76),Z924,Z924⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R Z5350 u90 90) u124 124),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u121 Z2955 121),Z6806,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4231 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u56 Z1191 56),Z4955,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2204,Z5489,Z2204,Z2204⟩,⟨Z3378,Z6964,Z3378,Z3378⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4506 u124 124),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1554,(R Z5090 u84 84),Z1554,Z1554⟩,⟨(R Z2478 u64 64),(R Z5720 u107 107),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,(R (R Z7248 u28 28) u95 95),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R (R Z5220 u86 86) u124 124),Z1819,Z1819⟩,⟨Z2663,Z6515,Z2663,Z2663⟩,⟨Z3789,(R Z7550 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4041 u12 12) u76 76) u124 124),(R (R Z7772 u95 95) u98 98),(R u65 Z67 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4877 u12 12) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R (R Z5384 u90 90) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),Z6834,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4283 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R Z4993 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2304,Z5537,Z2304,Z2304⟩,⟨Z3428,(R Z7011 u98 98),Z3428,Z3428⟩⟩,⟨⟨Z620,(R Z4606 u107 107),Z620,Z620⟩,⟨Z1650,(R Z5119 u84 84),Z1650,Z1650⟩,⟨Z2507,(R (R Z5794 u107 107) u124 124),Z2507,Z2507⟩,⟨Z3651,(R Z7318 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z782,(R (R (R (R Z4782 u12 12) u76 76) u86 86) u124 124),Z782,Z782⟩,⟨Z1852,(R Z5247 u86 86),Z1852,Z1852⟩,⟨Z2749,(R Z6721 u28 28),Z2749,Z2749⟩,⟨Z3835,(R (R Z7603 u52 52) u95 95),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4102,Z7820,(R Z166 u12 12)⟩,⟨Z1075,(R Z4909 u84 84),Z1075,Z1075⟩,⟨Z2057,Z5419,Z2057,Z2057⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z6857 u98 98),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4338,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z5029,Z1358,Z1358⟩,⟨(R u62 Z2351 62),Z5601,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3498,Z7103,Z3498,Z3498⟩⟩,⟨⟨Z653,Z4679,Z653,Z653⟩,⟨(R u1 Z1675 1),(R (R Z5146 u84 84) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2570,Z5824,Z2570,Z2570⟩,⟨Z3691,(R (R Z7445 u28 28) u98 98),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4802 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,(R Z5286 u86 86),Z1894,Z1894⟩,⟨(R u56 Z2826 56),Z6745,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3877,(R (R Z7650 u28 28) u52 52),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3982 u12 12) u76 76) u86 86),Z7717,(R u65 Z20 65)⟩,⟨Z875,(R (R Z4830 u12 12) u76 76),Z875,Z875⟩,⟨Z1935,(R Z5333 u90 90),Z1935,Z1935⟩,⟨(R u57 Z2935 57),(R Z6785 u98 98),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z267,(R Z4195 u86 86),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z4937 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z5462 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,(R Z6909 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),Z4426,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R Z5067 u84 84) u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2449 u107 107),Z5680,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3570,(R Z7194 u98 98),Z3570,Z3570⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4747 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1787,(R (R Z5201 u86 86) u90 90),Z1787,Z1787⟩,⟨Z2642,Z6149,Z2642,Z2642⟩,⟨Z3759,Z7518,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4006 u12 12) u76 76),(R Z7751 u28 28),(R u1 Z38 1)⟩,⟨Z943,(R (R Z4852 u12 12) u76 76),Z943,Z943⟩,⟨(R u7 Z1984 7),(R Z5356 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6811,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4248 u86 86) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1200 56),Z4960,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2210,(R Z5501 u124 124),Z2210,Z2210⟩,⟨Z3385,(R Z6980 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z518 u12 12),Z4522,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1565,(R Z5095 u84 84),Z1565,Z1565⟩,⟨Z2486,Z5728,Z2486,Z2486⟩,⟨Z3618,(R Z7254 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,(R Z5227 u86 86),Z1825,Z1825⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6559 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3806,Z7581,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4054 u86 86),(R Z7787 u95 95),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1028,(R (R Z4883 u12 12) u76 76),Z1028,Z1028⟩,⟨(R u71 Z2021 71),(R Z5391 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6839 u28 28) u95 95),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4291 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z4998,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2318,Z5559,Z2318,Z2318⟩,⟨Z3445,Z7019,Z3445,Z3445⟩⟩,⟨⟨Z629,Z4624,Z629,Z629⟩,⟨(R Z1654 u95 95),(R Z5123 u84 84),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u57 Z2518 57),(R (R Z5800 u107 107) u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R (R Z7360 u28 28) u52 52),Z3663,Z3663⟩⟩,⟨⟨Z794,(R (R (R Z4787 u12 12) u76 76) u90 90),Z794,Z794⟩,⟨Z1862,(R (R Z5256 u86 86) u124 124),Z1862,Z1862⟩,⟨Z2761,Z6727,Z2761,Z2761⟩,⟨Z3859,(R Z7609 u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4116 u124 124),Z7827,(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,(R Z4914 u84 84),Z1088,Z1088⟩,⟨Z2069,Z5424,Z2069,Z2069⟩,⟨(R u127 Z3254 127),(R (R Z6861 u52 52) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4346,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),(R Z5034 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2364 62),Z5626,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3509,(R Z7132 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z663,(R Z4703 u124 124),Z663,Z663⟩,⟨(R u65 Z1703 65),(R (R Z5161 u84 84) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,(R Z5833 u124 124),Z2590,Z2590⟩,⟨Z3716,(R (R Z7459 u52 52) u95 95),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4807 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1902,(R Z5292 u86 86),Z1902,Z1902⟩,⟨(R u56 Z2832 56),Z6751,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7671 u52 52),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R (R Z7734 u28 28) u95 95),(R u65 Z25 65)⟩,⟨Z884,(R (R Z4834 u12 12) u76 76),Z884,Z884⟩,⟨(R Z1949 u54 54),(R Z5340 u90 90),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2941 57),Z6790,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z271,(R Z4203 u86 86),Z271,Z271⟩,⟨(R u71 Z1167 71),(R Z4941 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5476 u107 107),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3353,(R Z6923 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),Z4442,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5074 u84 84) u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2461,(R Z5685 u124 124),Z2461,Z2461⟩,⟨Z3591,Z7216,Z3591,Z3591⟩⟩,⟨⟨Z705,(R (R (R Z4753 u12 12) u76 76) u84 84),Z705,Z705⟩,⟨Z1794,(R (R (R Z5206 u86 86) u90 90) u124 124),Z1794,Z1794⟩,⟨Z2647,Z6271,Z2647,Z2647⟩,⟨Z3763,(R Z7524 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4018 u12 12) u76 76),(R (R Z7757 u28 28) u52 52),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4857 u12 12) u76 76) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6816 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4266 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z4972,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2248,(R Z5523 u107 107),Z2248,Z2248⟩,⟨Z3412,(R Z6990 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4548 u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1614,(R Z5102 u84 84),Z1614,Z1614⟩,⟨Z2497,Z5734,Z2497,Z2497⟩,⟨Z3633,(R Z7268 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4772 u12 12) u76 76) u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,(R Z5231 u86 86),Z1833,Z1833⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z6619 u98 98),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,⟨Z3825,(R (R Z7589 u28 28) u98 98),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4062,(R Z7800 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z4890 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u56 Z2036 56),(R Z5397 u90 90),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6843 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4314,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1296,Z5005,Z1296,Z1296⟩,⟨Z2332,Z5567,Z2332,Z2332⟩,⟨Z3455,Z7046,Z3455,Z3455⟩⟩,⟨⟨Z641,(R Z4644 u124 124),Z641,Z641⟩,⟨Z1658,(R Z5130 u84 84),Z1658,Z1658⟩,⟨(R u121 Z2541 121),(R Z5807 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3671,(R Z7413 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z804,(R (R (R Z4792 u12 12) u76 76) u90 90),Z804,Z804⟩,⟨(R Z1867 u98 98),(R Z5262 u86 86),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2769 u125 125),Z6733,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3863,Z7623,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4135 u84 84),Z7843,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4921 u86 86) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2078,Z5435,Z2078,Z2078⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),Z6866,(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4355,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1390 u95 95),Z5042,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2402,Z5634,Z2402,Z2402⟩,⟨Z3521,(R Z7141 u95 95),Z3521,Z3521⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4734 u12 12) u76 76) u86 86),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1718,(R Z5167 u84 84),Z1718,Z1718⟩,⟨(R Z2608 u122 122),(R Z5848 u124 124),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3733,(R Z7465 u98 98),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4813 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,(R (R Z5308 u86 86) u124 124),Z1914,Z1914⟩,⟨Z2863,Z6757,Z2863,Z2863⟩,⟨Z3919,(R Z7690 u28 28),Z3919,Z3919⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33857 ok33857)
