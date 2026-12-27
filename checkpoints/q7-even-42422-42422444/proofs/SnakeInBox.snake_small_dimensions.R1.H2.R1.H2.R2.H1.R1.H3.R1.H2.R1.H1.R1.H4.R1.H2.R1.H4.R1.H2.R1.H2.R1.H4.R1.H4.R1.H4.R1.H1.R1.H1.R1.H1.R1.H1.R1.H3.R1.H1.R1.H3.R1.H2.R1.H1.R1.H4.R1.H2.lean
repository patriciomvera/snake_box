import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s35012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959367) (lf 91266444738592) (lf 57349)) (node (lf 1026915284114751620) (lf 8486367059599694495788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 1144039658134257764) (lf 110514274869385) (lf 110514274869385)) (node (lf 1933488) (lf 882780300735184904) (lf 1933488) (lf 1933488))) (node (node (lf 352267) (lf 1116992772475125814) (lf 101166210678822) (lf 352267)) (node (lf 1433647) (lf 954863182198439990) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 137998776467478) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 6494019602851450667020) (lf 1810621) (lf 1810621))) (node (node (lf 10403111059) (lf 126452897726550) (lf 882809987549134910) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 8412697187890150195264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 138001997496390) (lf 6241869901) (lf 6241869901)) (node (lf 3195179) (lf 7231862348601457147924) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 864776897476165660) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 1026940568519524428) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 8191047997842755108872) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 7010501420816051503126) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335431) (lf 981870486713761803) (lf 6272640672762163413028) (lf 1335431)) (node (lf 7046750245) (lf 1026915279751970860) (lf 7046750245) (lf 7046750245)) (node (lf 119860392116362) (lf 1130500272620437512) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056371) (lf 6051198665889813790732) (lf 2056371) (lf 2056371))) (node (node (lf 86321394720901) (lf 105560230330379) (lf 7305703380186586021930) (lf 86321394720901)) (node (lf 12819226795) (lf 1026920777310191670) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 137999849668640) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 891789697402585100) (lf 3162371) (lf 3162371))) (node (node (lf 116558702747794) (lf 125351439925259) (lf 1071965570348154950) (lf 116558702747794)) (node (lf 12684992669) (lf 109956934762568) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 6272523563778688778248) (lf 17114587355) (lf 17114587355)) (node (lf 3473717) (lf 6494019607249497178132) (lf 3473717) (lf 3473717))) (node (node (lf 8117414155484147122316) (lf 1035913683047907356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377215173) (lf 1026937269984608340) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 7231862342004387381256) (lf 57731273498697) (lf 57731273498697)) (node (lf 3514795) (lf 101165136936982) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 900814492802809900) (lf 855785095276511268) (lf 4630683653)) (node (lf 7181000739) (lf 1144008871808516140) (lf 7181000739) (lf 7181000739)) (node (lf 5302214727) (lf 1130488178260787212) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7010438364923710062604) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 1117002667811340360) (lf 855780693203468336) (lf 1433739)) (node (lf 11879686289) (lf 1116992771199942710) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 134702523793446) (lf 5973385289) (lf 5973385289)) (node (lf 3162383) (lf 7969669061156398088212) (lf 3162383) (lf 3162383))) (node (node (lf 100066162565254) (lf 139647305891946) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200551833775) (lf 1035937872303800392) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181492323) (lf 7305577260705321746440) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 7305766418486741418004) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 1144000075715493916) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 9371981933915436531796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164705535279146) (lf 8781397851398063046664) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3309935) (lf 101165404782618) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581639) (lf 1116987273641295883) (lf 891802893152731172) (lf 581639)) (node (lf 11068532859376786243596) (lf 7822284278442500816950) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1513254010118275088) (lf 134700107366420) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 136905708437720) (lf 855760899175350284) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5435957257) (lf 116557292945492) (lf 909834889216999492) (lf 5435957257)) (node (lf 101717107957927) (lf 1035933474257207360) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625001034) (lf 138002266783818) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3440925) (lf 765693303332274196) (lf 3440925) (lf 3440925))) (node (node (lf 1946378259) (lf 819740899189112860) (lf 1946378259) (lf 1946378259)) (node (lf 106115557171377) (lf 1117002666804592712) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568224772871192612) (lf 7453160220494521352200) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3195211) (lf 999880488116797460) (lf 3195211) (lf 3195211))) (node (node (lf 11476983971) (lf 7084369473998944649260) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 136347495776342) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076833839) (lf 909828288926007304) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539321) (lf 891813891624452122) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286731) (lf 864776894657298443) (lf 12348686368) (lf 286731)) (node (lf 1368103) (lf 900814488574951468) (lf 1368103) (lf 1368103)) (node (lf 110514207752328) (lf 1144050653250650218) (lf 110514207752328) (lf 110514207752328)) (node (lf 203417570787410) (lf 891787499989942280) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1400971) (lf 105562176585792) (lf 7453340380972290916390) (lf 1400971)) (node (lf 7449485359) (lf 1035927976699068470) (lf 7449485359) (lf 7449485359)) (node (lf 12544200348022960848916) (lf 1130494776270176282) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826438225983) (lf 828759097855049740) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 136347495612427) (lf 972881980096708670) (lf 14161240211)) (node (lf 136352328261814) (lf 9371927879724791709760) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241755165) (lf 138002265931850) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 7969732111551181389844) (lf 3375405) (lf 3375405))) (node (node (lf 10477894764999764770828) (lf 7822320292945868685340) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161633475) (lf 1144034160575987788) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 101164196823048) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 828753600967917590) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597579) (lf 1035913683047514123) (lf 7305658340891777351716) (lf 1597579)) (node (lf 3288637449) (lf 1144008871808434220) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921869) (lf 1130511267736879112) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 828743704692031500) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 702640716170477700) (lf 1116998270033264704) (lf 101166479114282) (lf 702640716170477700)) (node (lf 16040583343) (lf 1144014369366655030) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 16845832224) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 76972793921548) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1144039659006836836) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 109958276939848) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612367) (lf 7453115184498247565320) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408183) (lf 7010555462912068419604) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 954848888681562140) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276696404162) (lf 1144030862041071700) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274569) (lf 738665112659066888) (lf 7047274569) (lf 7047274569)) (node (lf 3457381) (lf 855766399552307222) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 954857688331354156) (lf 101166076461092) (lf 11074084997)) (node (lf 95669055742090) (lf 9150566939844758159404) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731143) (lf 1130507969470382092) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 6125012663782550487052) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 116557561364556) (lf 7453376415266868084784) (lf 1695879)) (node (lf 12282388627) (lf 7822320312737077985344) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 134702523826218) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 6272586620770541846548) (lf 3293455) (lf 3293455))) (node (node (lf 5972877333) (lf 7379472334386467536924) (lf 5972877333) (lf 5972877333)) (node (lf 1144019871287656606) (lf 8412697192288196706376) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15504007363) (lf 8191020976244990836744) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 855765300040679444) (lf 3195205) (lf 3195205))) (node (node (lf 2214846493) (lf 9150566931048665137180) (lf 2214846493) (lf 2214846493)) (node (lf 8486430125394151096454) (lf 1026940568519524438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 7305676339897124077576) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 84667764310042) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 828755801064947750) (lf 1630343)) (node (lf 103915728511141) (lf 8486367065097252634678) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 1103472078725873686) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 76971182915596) (lf 2089211) (lf 2089211))) (node (node (lf 9731940489) (lf 1026937269984591883) (lf 108863999836230) (lf 9731940489)) (node (lf 135802505339063) (lf 954868679890862144) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287405265141786) (lf 138003206307928) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211553) (lf 882786895388737556) (lf 3211553) (lf 3211553))) (node (node (lf 85232590831888008332066826) (lf 8412535038512355262492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624272048) (lf 981901273039798348) (lf 106115624272048) (lf 106115624272048)) (node (lf 130307497435301) (lf 675614717875765256) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342667) (lf 828747003898052630) (lf 3342667) (lf 3342667))) (node (node (lf 15235113123) (lf 819749695953223724) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 9150612001129799385178) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 101164197412872) (lf 17114718439) (lf 17114718439)) (node (lf 3391869) (lf 972862188887408666) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696709787676) (lf 104460584468512) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 8412616112101741101100) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 1130485978969063432) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007251) (lf 909801898499457032) (lf 2007251) (lf 2007251))) (node (node (lf 24740957888517) (lf 105562176667712) (lf 7969876236634862157862) (lf 24740957888517)) (node (lf 4228243495) (lf 954863182332723254) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237829) (lf 1130507970409906202) (lf 121510599237829) (lf 121510599237829)) (node (lf 1720444884026638398) (lf 882806691430170636) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 237589) (lf 1035947767908483083) (lf 972885277557784644) (lf 237589)) (node (lf 16644571321) (lf 9371972915721065496640) (lf 16644571321) (lf 16644571321)) (node (lf 1810645) (lf 138003608223824) (lf 1810645) (lf 1810645)) (node (lf 3506477) (lf 6494001592850987663380) (lf 3506477) (lf 3506477))) (node (node (lf 10478164982626875768844) (lf 8486403079600620503068) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 55530505183301) (lf 1144039658134208588) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 74772159660040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 747680006884605974) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548142599) (lf 828755800930730020) (lf 7158066364012550996100)) (node (lf 1333091880531165192) (lf 8486457131592242069548) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 44535388872717) (lf 1130522262853320712) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 109960223178824) (lf 909820590197129258) (lf 385035)) (node (lf 4362477613) (lf 9371927874227233570870) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 138003205521440) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 6051207677487115059220) (lf 3514795) (lf 3514795))) (node (node (lf 3691241495) (lf 1117019159478976523) (lf 3691241495) (lf 3691241495)) (node (lf 4228309039) (lf 8043735289215570313288) (lf 4228309039) (lf 4228309039)) (node (lf 14899970264) (lf 666607513789169672) (lf 14899970264) (lf 14899970264)) (node (lf 3391803) (lf 882806691967041556) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 954848890023739420) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 9150566961834990714964) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032777) (lf 828753600028393480) (lf 8121032777) (lf 8121032777)) (node (lf 3457383) (lf 891795194960723990) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 7969849213937586257956) (lf 13221601413)) (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 134700106776596) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 7231817308207136849932) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 125351037075467) (lf 882809992917844030) (lf 7600842271574581133446)) (node (lf 20669825044) (lf 8486403099391829803072) (lf 20669825044) (lf 20669825044)) (node (lf 1794139) (lf 138000118448170) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 7231817312605183361044) (lf 3408153) (lf 3408153))) (node (node (lf 2214764553) (lf 8043555121041219354652) (lf 2214764553) (lf 2214764553)) (node (lf 1581121) (lf 9371927884122838220872) (lf 1581121) (lf 1581121)) (node (lf 59930430972003) (lf 6051207670890045292552) (lf 59930430972003) (lf 59930430972003)) (node (lf 3211591) (lf 891794095449096212) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 9150611967044938924060) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1144034160575987798) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 828759097586614280) (lf 7315693613) (lf 7315693613)) (node (lf 3539315) (lf 6272640667264605274138) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79174032212100) (lf 954863185889493046) (lf 792724800862027814) (lf 79174032212100)) (node (lf 103915460010125) (lf 7822320307239519846454) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 134702523662358) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 7010501415318493364236) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 116555346771979) (lf 111063023288394) (lf 1204243)) (node (lf 105015642841239) (lf 9150539929242110165056) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 1130511271360757822) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 972858889278324756) (lf 3326241) (lf 3326241))) (node (node (lf 120407194820755) (lf 9371765730346996776988) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730115) (lf 1117009263874179148) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 6125012661583527231496) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 101165136347158) (lf 3211601) (lf 3211601))) (node (node (lf 6778363941) (lf 819749697295401004) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 9371981937213971415130) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718383) (lf 7453340364479616499720) (lf 17114718383) (lf 17114718383)) (node (lf 3506557) (lf 101166075904032) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 954848888546885643) (lf 972886377069330464) (lf 1335429)) (node (lf 1035927981531652230) (lf 9371846803936382615596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 1103472077786349576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 1071931485487693832) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 1035933476472012864) (lf 8781559997477323096102) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 954863183674900534) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406084) (lf 137999044902938) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148555360443678942) (lf 855760901994168332) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 117108525670547) (lf 1117012563684425818) (lf 8781560015069509140550) (lf 117108525670547)) (node (lf 172627486654490) (lf 1116998268758081600) (lf 172627486654490) (lf 172627486654490)) (node (lf 69825364451415) (lf 5534653800828964536328) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326257) (lf 7453232284685629177876) (lf 3326257) (lf 3326257))) (node (node (lf 846763051944411276) (lf 954848888547278876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681079912863791333380) (lf 136347495776332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 6272631650169745866760) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244383) (lf 855785094336987158) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409392645) (lf 819749699509993516) (lf 7010555471708161441828) (lf 1409392645)) (node (lf 3154485291) (lf 1026915279752052780) (lf 3154485291) (lf 3154485291)) (node (lf 5436465227) (lf 1130534357481406472) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 666609717644263436) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 1026930675263766600) (lf 7231979457584931782704) (lf 1302673)) (node (lf 11879702701) (lf 9371972910223507357750) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882121) (lf 1130507971080994852) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 828744804740546580) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488019) (lf 136347495776263) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691372703) (lf 9150539933640156676168) (lf 106115691372703) (lf 106115691372703)) (node (lf 1802456) (lf 6493920521460625080328) (lf 1802456) (lf 1802456)) (node (lf 3522875) (lf 972878684514615316) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 1026906483659030556) (lf 6375858207) (lf 6375858207)) (node (lf 56630687948871) (lf 9150611997831264501844) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 7453232278088559411208) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 82470352060438) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7231862348606289805445) (lf 1035922479140667403) (lf 882795692287361060) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 1144008871808679980) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 1130494775867523092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161192) (lf 7969687071156861091852) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473613) (lf 9329000524) (lf 972881985465417790) (lf 3288473613)) (node (lf 1396180759832092710) (lf 954868679756578880) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 51133398212635) (lf 134702926594110) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195163) (lf 7969687075554907602964) (lf 3195163) (lf 3195163))) (node (node (lf 1261056275651919880) (lf 9150359765465805717532) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 175926222913568) (lf 9371972920119112007752) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139018789) (lf 828744803935240200) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342663) (lf 8781559987581718446100) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 9371981903129110954012) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 1144039658134208598) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 792708308187611144) (lf 15906676909) (lf 15906676909)) (node (lf 3424633) (lf 7453232287984164061210) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960827576452) (lf 1035927976698888203) (lf 909828290939273254) (lf 109960827576452)) (node (lf 8707655931444491223180) (lf 8486403093894271664182) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981901281160872082) (lf 137998776270870) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007261) (lf 828753600296828940) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 1144030862041055243) (lf 130854232637544) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1035933474257289280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1130525565012131902) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375401) (lf 6272631656766815633428) (lf 3375401) (lf 3375401))) (node (node (lf 981870491076804746) (lf 864776896133988380) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6644392003) (lf 126450683002956) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616135) (lf 7231817306008113594376) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277139) (lf 82470351667222) (lf 3277139) (lf 3277139))) (node (node (lf 125905692565667) (lf 7822284272944942678060) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 1035953265735155812) (lf 57730333745161) (lf 57730333745161)) (node (lf 1949932) (lf 7305793433487435923464) (lf 1949932) (lf 1949932)) (node (lf 3408255) (lf 792724797103849504) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 774704900767711243) (lf 96764002959392) (lf 155653)) (node (lf 125355399856260) (lf 864785693569187884) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125705) (lf 9372063007504822370404) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 7453376393276635529224) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 1144014370239397942) (lf 1071957877524906022) (lf 614411)) (node (lf 3288719403) (lf 100061330112566) (lf 3288719403) (lf 3288719403)) (node (lf 12544200349672429731908) (lf 1130534358420930582) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1126034063100707004) (lf 828755799320117260) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12013723795) (lf 126450683002891) (lf 891817185193279550) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8486484164185122619456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 1130525565549002822) (lf 6241869853) (lf 6241869853)) (node (lf 3244331) (lf 7305649324896429572116) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1035947767908483148) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 738665108095631368) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 7231862349700968775702) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597575) (lf 981870490002604060) (lf 6494001601647080685604) (lf 1597575)) (node (lf 3288653833) (lf 1035922479140929580) (lf 3288653833) (lf 3288653833)) (node (lf 981897982089117834) (lf 134702523547656) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 105562445267008) (lf 7453277332776530870314) (lf 95118293082253)) (node (lf 16040452267) (lf 1035927976699150390) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 138000118136864) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 891789699013197836) (lf 3187075) (lf 3187075))) (node (node (lf 116558232961156) (lf 1117018059967332359) (lf 1071967769371410506) (lf 116558232961156)) (node (lf 105565801250972) (lf 981894675969966152) (lf 105565801250972) (lf 105565801250972)) (node (lf 14967070879) (lf 7010393326728413020168) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 828755799856988180) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651824268) (lf 85769021128732) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 117111478853765) (lf 1035944469373567060) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274597) (lf 7305649318299359805448) (lf 7047274597) (lf 7047274597)) (node (lf 3375461) (lf 7231979443291280621590) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 94563100622859) (lf 909828290805055524) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 8412697176895033917484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 137998104789004) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7231799293808627335180) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 1117002666804314123) (lf 7305793455477668479024) (lf 1695883)) (node (lf 12953460881) (lf 1144014369366818870) (lf 12953460881) (lf 12953460881)) (node (lf 8120901717) (lf 138001058676774) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 675621314945531924) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 1144050653250650123) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833759) (lf 109958277021768) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504023779) (lf 7453151213295266594824) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 7453340371076686266388) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 8412697168098940895260) (lf 14966579351) (lf 14966579351)) (node (lf 127007083520195) (lf 1117009263874359380) (lf 127007083520195) (lf 127007083520195)) (node (lf 13355929156955920744490) (lf 828755799051681800) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3342703) (lf 855768595756744730) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 90166933454884) (lf 1122439)) (node (lf 97318390292645) (lf 864791189785149494) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 137998642249748) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 882782497342226444) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288604689) (lf 116557561380948) (lf 107764488208452) (lf 3288604689)) (node (lf 101717107957911) (lf 105560230428736) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955625000986) (lf 16443179088) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3490077) (lf 792714901499150356) (lf 3490077) (lf 3490077))) (node (node (lf 6107144219) (lf 7822239228152575868956) (lf 6107144219) (lf 6107144219)) (node (lf 869299194305118384) (lf 1144024264971468872) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568226422339960868) (lf 675614716265152520) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3244363) (lf 693636808134836246) (lf 3244363) (lf 3244363))) (node (node (lf 12013854883) (lf 7379517379178834346028) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 139646433312854) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503516619794991923246) (lf 101164197216264) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3187075) (lf 909828290133966874) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 864776899690758172) (lf 118759604551712) (lf 548875)) (node (lf 6912663591) (lf 7822320301741961707564) (lf 6912663591) (lf 6912663591)) (node (lf 118760746303624) (lf 1130480481410842632) (lf 118760746303624) (lf 118760746303624)) (node (lf 2023669) (lf 8781541966586139164680) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 105558217064459) (lf 855775194034716710) (lf 1663115)) (node (lf 3154468903) (lf 100062672289846) (lf 3154468903) (lf 3154468903)) (node (lf 12544200349672429617172) (lf 1130496975293464602) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1720444884563640414) (lf 7010555458514021908492) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 136348770959446) (lf 891820483728162884) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 8486529200181396406336) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810651) (lf 1130525565817438282) (lf 1810651) (lf 1810651)) (node (lf 3391789) (lf 8191093040436098662420) (lf 3391789) (lf 3391789))) (node (node (lf 10478164982626875818004) (lf 900805693153017884) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235375299) (lf 1035953265466703948) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 855758700152094728) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 7010510428015306260502) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 1035913685531148316) (lf 7453232293481722200100) (lf 1335443)) (node (lf 7046832165) (lf 954857684774584364) (lf 7046832165) (lf 7046832165)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 7010429357724455305228) (lf 2040053) (lf 2040053))) (node (node (lf 774698310208405636) (lf 1144019867529101376) (lf 7453340383171314171946) (lf 774698310208405636)) (node (lf 1450033) (lf 8412697182392592056374) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 138001460477984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 972854492306014220) (lf 3318163) (lf 3318163))) (node (node (lf 2080563219) (lf 126450951569419) (lf 2080563219) (lf 2080563219)) (node (lf 4362592287) (lf 1117002666804346952) (lf 4362592287) (lf 4362592287)) (node (lf 140202699612319) (lf 630578719991365640) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424567) (lf 7969786154746709934100) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 8043735265026314502172) (lf 4228128799) (lf 4228128799)) (node (lf 954873085387358340) (lf 8412697198885266473044) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738633) (lf 8781388844198808289288) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506533) (lf 7305793441184017317910) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221568645) (lf 94563771711499) (lf 7231979450987862016036) (lf 13221568645)) (node (lf 94569476931722) (lf 9371927868729675431980) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 1103464382010146836) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433759) (lf 5771984907) (lf 891809488611885104) (lf 1433759)) (node (lf 100067571941522) (lf 900825484362317888) (lf 100067571941522) (lf 100067571941522)) (node (lf 136903762026697) (lf 1130507971483648042) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326223) (lf 6493947549655459119124) (lf 3326223) (lf 3326223))) (node (node (lf 2214780937) (lf 774704902915325980) (lf 2214780937) (lf 2214780937)) (node (lf 1144019871287591070) (lf 8486484168583169130568) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504007331) (lf 666607518621007880) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 7453367392674450538516) (lf 3227973) (lf 3227973))) (node (node (lf 4362346525) (lf 9371927859933582409756) (lf 4362346525) (lf 4362346525)) (node (lf 1035937878814244998) (lf 1035947767908483158) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742797) (lf 7453250292487068925960) (lf 7315742797) (lf 7315742797)) (node (lf 3424627) (lf 972862187813208090) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122313) (lf 900819990360948790) (lf 7010528451209908797478) (lf 1122313)) (node (lf 97318390243469) (lf 864791191127326774) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 1130493676490096662) (lf 5839151171) (lf 5839151171)) (node (lf 2056411) (lf 972854491231813644) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 1026937272601968724) (lf 108864000032838) (lf 11879456909)) (node (lf 101717107859607) (lf 8412670166292385923136) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 16443179112) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244321) (lf 891794094777696276) (lf 3244321) (lf 3244321))) (node (node (lf 87421711769747) (lf 8486322014807327686684) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115490054320) (lf 1026937269984591948) (lf 106115490054320) (lf 106115490054320)) (node (lf 1099008066820260036) (lf 8781325793804024987656) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375437) (lf 738672804677025814) (lf 3375437) (lf 3375437))) (node (node (lf 1351717) (lf 8043600165833586163756) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 9371972930014716657754) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 1071957875511640072) (lf 16040911055) (lf 16040911055)) (node (lf 3416479) (lf 747687700647411744) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 85767007469579) (lf 891820483057057824) (lf 1106053)) (node (lf 819750800901554310) (lf 8486403088396713525292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 1130488177992351752) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 972852292208951304) (lf 2007219) (lf 2007219))) (node (node (lf 42333143932933) (lf 105558888153099) (lf 7453376409769309945894) (lf 42333143932933)) (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 1130512368456482842) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204310388959) (lf 909828289194442764) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5704491029) (lf 119853881704459) (lf 107759119499332) (lf 5704491029)) (node (lf 4228210715) (lf 1035933474525855808) (lf 4228210715) (lf 4228210715)) (node (lf 1810589) (lf 16845176912) (lf 1810589) (lf 1810589)) (node (lf 3522861) (lf 828753600833699860) (lf 3522861) (lf 3522861))) (node (node (lf 86322065875085) (lf 900805694495195164) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 126450951569484) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846534) (lf 972852292208558088) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490139) (lf 7969741119849947774998) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 1116978478823964700) (lf 7010528450110397169700) (lf 1089541)) (node (lf 1333122666856742920) (lf 954857686116761644) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 51132727140365) (lf 1130525561388253192) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523817079) (lf 666609716033650700) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 109960491614280) (lf 972870984980430890) (lf 81605370723245044590002182)) (node (lf 3288702993) (lf 8486529194683838267446) (lf 3288702993) (lf 3288702993)) (node (lf 48934106603593) (lf 16442523680) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567))) (node (node (lf 5838725143) (lf 1117019160754192486) (lf 5838725143) (lf 5838725143)) (node (lf 8523341879) (lf 8412670170690432434248) (lf 8523341879) (lf 8523341879)) (node (lf 14899970264) (lf 6051198663690790535176) (lf 14899970264) (lf 14899970264)) (node (lf 3440955) (lf 891813891221798932) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276696404100) (lf 9371927890719907987540) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61030211084331) (lf 7010510420318724866056) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 7969885235038023893014) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074183301) (lf 1026915282100977708) (lf 8191210142822503530532) (lf 11074183301)) (node (lf 26941055131661) (lf 9371972904725949218860) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 137998641659924) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 125353654517836) (lf 891817192172601406) (lf 1187857)) (node (lf 20669825044) (lf 900825485704495168) (lf 20669825044) (lf 20669825044)) (node (lf 52233044189259) (lf 1130525563669954602) (lf 52233044189259) (lf 52233044189259)) (node (lf 3424537) (lf 7305604288900155785236) (lf 3424537) (lf 3424537))) (node (node (lf 5972959253) (lf 8412490002516081475612) (lf 5972959253) (lf 5972959253)) (node (lf 35738356162593) (lf 8486529204579442917448) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139264581) (lf 6124994647185017716744) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227975) (lf 891794097059708948) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 9371972895929856196636) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1035953265466703958) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 7010555456314998652936) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 100064618528822) (lf 855785095410728998) (lf 900799099506311300)) (node (lf 130303739076749) (lf 900819986804178998) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 138001058545686) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 7453223273088327909388) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 116557561544788) (lf 118759604551760) (lf 1812111379)) (node (lf 100617327796375) (lf 9371900858127027437632) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1130512370872401982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 999880487445200916) (lf 3227943) (lf 3227943))) (node (node (lf 711654513434574986) (lf 7379562406379015110684) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570601027) (lf 1144030862041055308) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820014244) (lf 6272586614173472079880) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244369) (lf 891795194289324054) (lf 3244369) (lf 3244369))) (node (node (lf 827429) (lf 9371765739143089799212) (lf 827429) (lf 827429)) (node (lf 57730333810761) (lf 1117012562409242714) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203773452495) (lf 855758701360300040) (lf 140203773452495) (lf 140203773452495)) (node (lf 3539325) (lf 882795691481792544) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 954848892238331932) (lf 108858631045152) (lf 1597573)) (node (lf 8486322024707295297670) (lf 954857684640301100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 1130493675550572552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 5534689831825006821388) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 1035933474257109003) (lf 972868784883367974) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 9150539923744552026166) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406036) (lf 1130534358689366042) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555360443678910) (lf 7305793435686459179020) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117108525670533) (lf 1144034161448697946) (lf 972886377069412422) (lf 117108525670533)) (node (lf 21072527386) (lf 1144019866924957760) (lf 21072527386) (lf 21072527386)) (node (lf 12913148743045081579550) (lf 5682227753418909384712) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 7969741118750436147220) (lf 3375413) (lf 3375413))) (node (node (lf 990878240020267148) (lf 85767678951452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111478853827) (lf 139646433312844) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720617126) (lf 6493992579054663139336) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277151) (lf 101165136740374) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 864785690750451723) (lf 7305703376888051138596) (lf 2483134469)) (node (lf 3020251171) (lf 1035922479141011500) (lf 3020251171) (lf 3020251171)) (node (lf 5436465223) (lf 1103463281961631756) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 8781316788803793485836) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433745) (lf 1035937874518523976) (lf 7305766433879904206896) (lf 1433745)) (node (lf 12953460911) (lf 1035927976967716918) (lf 12953460911) (lf 12953460911)) (node (lf 5973401673) (lf 1130514568150859812) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 7010438369321756573716) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 136347495776267) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 9371900862525073948744) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859683) (lf 828743704423596040) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 999900282278887444) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 1035913683047989276) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 9371972926716181774420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 58830516477995) (lf 7969741112153366380552) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506539) (lf 972859989864153110) (lf 3506539) (lf 3506539)))) (node (node (node (lf 73735) (lf 1035922481624170540) (lf 882795693897973796) (lf 73735)) (node (lf 11068532859376786292772) (lf 9372062976718496792620) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396576851988690042896) (lf 134702523645972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161176) (lf 747674506507845644) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957261) (lf 136347495530503) (lf 104465953521726) (lf 5435957261)) (node (lf 1396180759832092694) (lf 105558888251456) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 52232909905995) (lf 138001461477438) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 693635713455046676) (lf 3277083) (lf 3277083))) (node (node (lf 1261056276323008520) (lf 9371720694350722990108) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691421881) (lf 1035937872572366920) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134568226422340206660) (lf 7010438362724686807048) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3457353) (lf 999880487445594132) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 1116978477548781596) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 126450951569494) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 855785093397463048) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 747682205907861530) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 1035927979182309430) (lf 101166210482214) (lf 1138699)) (node (lf 8707709976289488486540) (lf 900819988146356278) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 1130522263792844822) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 7010510422517748121612) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 1144030862913814612) (lf 7305793463174249873470) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 105560230510656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 138001460822078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408169) (lf 6493992585651732906004) (lf 3408169) (lf 3408169))) (node (node (lf 981871590588432522) (lf 8043645193033766928412) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 7114244172) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 7305604282303086018568) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 6125057705276382412822) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565637) (lf 864785692227010604) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 9150621013826612281444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15973843120) (lf 7453367386077380771848) (lf 15973843120) (lf 15973843120)) (node (lf 3441023) (lf 101166210138144) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 774704907143184412) (lf 104465953177632) (lf 548869)) (node (lf 1026915284114751620) (lf 9150449846254446313516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 1117019159479009382) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 891787498379329544) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 900825487650652224) (lf 7231979452087373643814) (lf 1155211)) (node (lf 3288719399) (lf 981884780365316150) (lf 3288719399) (lf 3288719399)) (node (lf 12544200349672429731860) (lf 137999044313114) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2089087) (lf 7453250294686092181516) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 126453166162006) (lf 891817186803892286) (lf 14161207443)) (node (lf 136902151184567) (lf 981890278997311552) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820749) (lf 138001997692998) (lf 6241820749) (lf 6241820749)) (node (lf 3309867) (lf 7453223277486374420500) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 9371810766343270563868) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 119853881704524) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 747672307484590088) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359063) (lf 7969732112650693017622) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 1026906483658555403) (lf 828753601907441700) (lf 1204363)) (node (lf 7046832167) (lf 94565114150956) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921925) (lf 138001058430984) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 1116998269764829248) (lf 855785095679164458) (lf 95118293049477)) (node (lf 12819226791) (lf 100062672371766) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 138000520839200) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 909804097522712588) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 1117018059967332363) (lf 118754235842640) (lf 954848892909928580)) (node (lf 1564735) (lf 1026930672914759752) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 7231754255613330292744) (lf 17114587343) (lf 17114587343)) (node (lf 3522869) (lf 7305676346494193844244) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 1116978477548535836) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 116555346788436) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 7453223270889304653832) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 855766397941694486) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9463472261) (lf 94567328743468) (lf 101166076264484) (lf 9463472261)) (node (lf 783720904639398026) (lf 8486484153190006341676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1130496974353940492) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7453160222693544607756) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 1117002668079775816) (lf 882802289357127728) (lf 1302663)) (node (lf 864788446912544912) (lf 9372062982216054931510) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901705) (lf 1130507971215212582) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 6051225691885624573972) (lf 3244303) (lf 3244303))) (node (node (lf 2214780949) (lf 1144050654123114616) (lf 2214780949) (lf 2214780949)) (node (lf 864796144030826654) (lf 1117002666804428872) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 666607517010395144) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 855765298430066708) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 8486484144393913319452) (lf 14966841503) (lf 14966841503)) (node (lf 127007486189767) (lf 1144030862041235540) (lf 127007486189767) (lf 127007486189767)) (node (lf 13355938164155175485482) (lf 7010528434717234380808) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3482023) (lf 882790193923620890) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 1144008872681259052) (lf 972867686445547556) (lf 1237127)) (node (lf 97318390292621) (lf 8043645207327418089526) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 1130488178931875862) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 891789696731185164) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436088337) (lf 981901273039798283) (lf 107764488405060) (lf 5436088337)) (node (lf 105015777091751) (lf 1116998268757835840) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955624935450) (lf 16845832272) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3522845) (lf 101165002129428) (lf 3522845) (lf 3522845))) (node (node (lf 6107160603) (lf 819740899860201500) (lf 6107160603) (lf 6107160603)) (node (lf 106115624304824) (lf 9372062992111659581512) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307497681093) (lf 7969669054559328321544) (lf 130307497681093) (lf 130307497681093)) (node (lf 3260747) (lf 6125012669280108625942) (lf 3260747) (lf 3260747))) (node (node (lf 15235080355) (lf 819749695282135084) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 8486529214475047567450) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538181550126) (lf 972878683709308936) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3219847) (lf 101165405175834) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 900805692213133319) (lf 122058139484192) (lf 286739)) (node (lf 88859811120685952352403462) (lf 900814489246040108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746287240) (lf 1103463281693196296) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056437) (lf 909801896888844296) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 954868683179196480) (lf 7969849215037097885734) (lf 1155085)) (node (lf 4228243499) (lf 1116992771199696950) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 1130500273828397082) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563640382) (lf 7453277316283856453644) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 139647305891926) (lf 7969885260326791331908) (lf 1220629)) (node (lf 16644513974) (lf 1026926275271098432) (lf 16644513974) (lf 16644513974)) (node (lf 14832853205) (lf 138002266128458) (lf 14832853205) (lf 14832853205)) (node (lf 3440941) (lf 738671709728833556) (lf 3440941) (lf 3440941))) (node (node (lf 10478164982626875817996) (lf 8043681221830785957916) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1613893) (lf 125351439925324) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 891787497707929608) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 7231871356900223533078) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 85769020735499) (lf 747687705076613156) (lf 1597587)) (node (lf 7046733833) (lf 8043735273822407524396) (lf 7046733833) (lf 7046733833)) (node (lf 51132458688525) (lf 1130514566271811592) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007269) (lf 7231790286609372577804) (lf 2007269) (lf 2007269))) (node (node (lf 774704907479523466) (lf 109960491532360) (lf 855777393057972266) (lf 774704907479523466)) (node (lf 3288719405) (lf 8486484158687564480566) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215151126) (lf 138002265882656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 5682272796012252938260) (lf 3350935) (lf 3350935))) (node (node (lf 3691175955) (lf 126453166194790) (lf 3691175955) (lf 3691175955)) (node (lf 8523358271) (lf 1144024264971223112) (lf 8523358271) (lf 8523358271)) (node (lf 1144036915530023070) (lf 5534689829625983565832) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522871) (lf 792714905257377812) (lf 3522871) (lf 3522871))) (node (node (lf 6375612447) (lf 8412670146501176623132) (lf 6375612447) (lf 6375612447)) (node (lf 1026930679425286276) (lf 8486484175180238897236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032805) (lf 6272640657369000624136) (lf 8121032805) (lf 8121032805)) (node (lf 3539301) (lf 7453367393773962166294) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000375941) (lf 94567328825388) (lf 7305766427282834440228) (lf 10000375941)) (node (lf 95668988559498) (lf 8486529189186280128556) (lf 95668988559498) (lf 95668988559498)) (node (lf 13893198023) (lf 1130485979774369812) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 828747003226963980) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695903) (lf 9328836684) (lf 891809490222497840) (lf 1695903)) (node (lf 2523172) (lf 8043681241621995257920) (lf 2523172) (lf 2523172)) (node (lf 16711885001) (lf 1130512369530224682) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 828747003763834900) (lf 3227927) (lf 3227927))) (node (node (lf 5972959255) (lf 7822194192156302082076) (lf 5972959255) (lf 5972959255)) (node (lf 9371810785588483047582) (lf 981894677043822664) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1035953273856082082) (lf 5682272789415183171592) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342661) (lf 882786896194338836) (lf 3342661) (lf 3342661))) (node (node (lf 10625612834976808796176) (lf 8486529180390187106332) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035941177416278150) (lf 119853881704534) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742765) (lf 8191120055436793167880) (lf 7315742765) (lf 7315742765)) (node (lf 3473779) (lf 6272631660065350516762) (lf 3473779) (lf 3473779)))) (node (node (node (lf 598025) (lf 100064886882358) (lf 828759099599880230) (lf 598025)) (node (lf 103915728511117) (lf 9150449851752004452406) (lf 103915728511117) (lf 103915728511117)) (node (lf 102157552558725185994768402) (lf 1130494776001740822) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 893021) (lf 6493992581253686394892) (lf 893021) (lf 893021))) (node (node (lf 11879456905) (lf 1035944471588290644) (lf 1071965575314260038) (lf 11879456905)) (node (lf 135802102669479) (lf 8486457142587358347328) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 16845832296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 909808493555613716) (lf 3277089) (lf 3277089))) (node (node (lf 120407194837147) (lf 819740901202378780) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 1035944469373550668) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 693629111553441800) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490125) (lf 747680004065984534) (lf 3490125) (lf 3490125))) (node (node (lf 6778298403) (lf 8412535047308448284716) (lf 6778298403) (lf 6778298403)) (node (lf 57730333745221) (lf 1035947768177016922) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 7231979435594699227144) (lf 16040911023) (lf 16040911023)) (node (lf 3441021) (lf 765702099425329184) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 85771235721244) (lf 107757508788256) (lf 1138821)) (node (lf 1035923583015338118) (lf 900814490588217388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 134699301470216) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 74773770665992) (lf 2056439) (lf 2056439))) (node (node (lf 42334217674757) (lf 1026926274868150283) (lf 7969885243834116915238) (lf 42334217674757)) (node (lf 7449600047) (lf 8412670160794827784246) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 1130514567479771162) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310257855) (lf 101164465651724) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 696341) (lf 119856096428122) (lf 972885278631592004) (lf 696341)) (node (lf 21072691242) (lf 9150620994035402981440) (lf 21072691242) (lf 21072691242)) (node (lf 14832803997) (lf 1130534363252768862) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 7010510426915794632724) (lf 3211569) (lf 3211569))) (node (node (lf 103914386186389) (lf 9150485866255372320796) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042086981) (lf 1117019159478976588) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 74773770272776) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539291) (lf 828755799991205910) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 1144000075715018763) (lf 7453250307880231714852) (lf 872488965)) (node (lf 1333122667527831560) (lf 9150539918246993887276) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 100344827939107644646129676) (lf 134699302060040) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147495) (lf 7969660049559096819724) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 981894679258415176) (lf 855785096081817648) (lf 1187979)) (node (lf 11215908654132681342992) (lf 1026920777712959542) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 16845176864) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 6272568606372032331796) (lf 3383707) (lf 3383707))) (node (node (lf 5838921751) (lf 1144040757645852683) (lf 5838921751) (lf 5838921751)) (node (lf 96114251527134608588390430) (lf 8486457146985404858440) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1818844) (lf 6124985639985762959368) (lf 1818844) (lf 1818844)) (node (lf 3473723) (lf 909828289731313684) (lf 3473723) (lf 3473723))) (node (node (lf 4228112407) (lf 9371900838335818137628) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 8486529211176512684116) (lf 1630279) (lf 1630279)) (node (lf 59930565173291) (lf 7231871349203642138632) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391851) (lf 891795196571336726) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 1026915279751708683) (lf 855774096133701668) (lf 13221666949)) (node (lf 59926672416811) (lf 9150620983040286703660) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 1103472078591655956) (lf 16040714439) (lf 16040714439)) (node (lf 66528440295513) (lf 7453178237092054122508) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1140957193) (lf 126450682920971) (lf 909831590682116158) (lf 1140957193)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (node (lf 52233044189211) (lf 138000118644778) (lf 52233044189211) (lf 52233044189211)) (node (lf 3490073) (lf 7453178241490100633620) (lf 3490073) (lf 3490073))) (node (node (lf 5972860937) (lf 8486276978811053899804) (lf 5972860937) (lf 5972860937)) (node (lf 175926223028272) (lf 1026930673317609544) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162520133) (lf 6272568599774962565128) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260743) (lf 909808493958610964) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 1035913683316555804) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 125351439925334) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 7305703361494888349704) (lf 1941733) (lf 1941733)) (node (lf 3375481) (lf 7010510430214329516058) (lf 3375481) (lf 3375481)))) (node (node (node (lf 109960357789828) (lf 100064886964278) (lf 882806693175001126) (lf 109960357789828)) (node (lf 6936768500368374268044) (lf 8043681236124437119030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 1130507970141470742) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 6272640659568023879692) (lf 2056381) (lf 2056381))) (node (node (lf 5570207763) (lf 1117009263874179083) (lf 12348883024) (lf 5570207763)) (node (lf 105015642742935) (lf 981890277923536960) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1130514569895690302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 81370840039444) (lf 3260711) (lf 3260711))) (node (node (lf 8043492070650799079562) (lf 864776895462899740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 119852807929932) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 828747002958528520) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 82468741054486) (lf 3260753) (lf 3260753))) (node (node (lf 3020201989) (lf 7379562415175108132908) (lf 3020201989) (lf 3020201989)) (node (lf 48933703852041) (lf 1144034160576118874) (lf 48933703852041) (lf 48933703852041)) (node (lf 1144045712428351662) (lf 855758702970912776) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3359103) (lf 972867685371379744) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 85767678558219) (lf 118754235842592) (lf 1138823)) (node (lf 3288653861) (lf 94563771973676) (lf 3288653861) (lf 3288653861)) (node (lf 113263322349706) (lf 1130494775062216712) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056419) (lf 5682263784414951669772) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017446539126980612) (lf 1035933476740448320) (lf 828759099868315690) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 9371900852629469298742) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 134701180551200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443547838) (lf 882782498147827724) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 85771907383428) (lf 1035953265466703883) (lf 108858631127110) (lf 85771907383428)) (node (lf 12953559213) (lf 9372062987713613070400) (lf 12953559213) (lf 12953559213)) (node (lf 105785658223678075989245982) (lf 630578716770140168) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391797) (lf 747678908983590932) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651873428) (lf 981870486714155036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125907571876035) (lf 1144050653250650188) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 828752500516749320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 972878684648833046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 900814492534374444) (lf 7453277329477995986980) (lf 4630618117)) (node (lf 7181017131) (lf 94565114232876) (lf 7181017131) (lf 7181017131)) (node (lf 6376005711) (lf 1130484879725854732) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 5682272791614206427148) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695889) (lf 1035937872303685643) (lf 855780691592855600) (lf 1695889)) (node (lf 106114751766673) (lf 9150620988537844842550) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901719) (lf 137999715794980) (lf 8120901719) (lf 8120901719)) (node (lf 3260685) (lf 7305586274501646270484) (lf 3260685) (lf 3260685))) (node (node (lf 86871553228934) (lf 136348770959466) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117039) (lf 981894675970048072) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 7010429355525432049672) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 101165002719252) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 85769021210652) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1035944469642133588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164705535475786) (lf 8191102041038283653128) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539307) (lf 747682203089240090) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 94565113888779) (lf 891802891542118436) (lf 188423)) (node (lf 11068532859376786292748) (lf 7379562420672666271798) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1513254010252525584) (lf 138001058529300) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 206716307046488) (lf 765688905285763084) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2214731785) (lf 136347495530507) (lf 1071961177267748926) (lf 2214731785)) (node (lf 1396180759362191382) (lf 981890277923455040) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52232909905947) (lf 134703463465030) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326235) (lf 738671705165398036) (lf 3326235) (lf 3326235))) (node (node (lf 1269787) (lf 7084369465202851627036) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 9150620998433449492552) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134568226422340206628) (lf 7231799291609604079624) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3490121) (lf 81370840432660) (lf 3490121) (lf 3490121))) (node (node (lf 12013838499) (lf 1144000075715657756) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 1117019159478976598) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324327) (lf 882806691161735176) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 6494019610548032061466) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 100064618692662) (lf 972878685722574886) (lf 106507)) (node (lf 8707709974640019669132) (lf 9150485880549023481910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995625029) (lf 1130525562327777302) (lf 51132995625029) (lf 51132995625029)) (node (lf 1941725) (lf 7305658327697637818380) (lf 1941725) (lf 1941725))) (node (node (lf 12013707411) (lf 119855827861590) (lf 7453367415764194721854) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1116998268757917760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1130534361105285182) (lf 1810525) (lf 1810525)) (node (lf 3457321) (lf 828752501322055700) (lf 3457321) (lf 3457321))) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 136347495612492) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 7453178234893030866952) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 6272631657866327261206) (lf 3391829) (lf 3391829))) (node (node (lf 94569074278532) (lf 8043645201829859950636) (lf 94569074278532) (lf 94569074278532)) (node (lf 99135754527523827993837576) (lf 9371981942711529554020) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15973843120) (lf 882780299124572168) (lf 15973843120) (lf 15973843120)) (node (lf 3506559) (lf 909818389160312864) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155659) (lf 819740903416971292) (lf 108863999754272) (lf 155659)) (node (lf 125355869642884) (lf 9371810775139363586092) (lf 125355869642884) (lf 125355869642884)) (node (lf 118760746303684) (lf 9372063008604333998182) (lf 118760746303684) (lf 118760746303684)) (node (lf 811091) (lf 7969885227341442498568) (lf 811091) (lf 811091))) (node (node (lf 1269899) (lf 900825483422728203) (lf 7305766428382346068006) (lf 1269899)) (node (lf 4228259887) (lf 1026920777310109750) (lf 4228259887) (lf 4228259887)) (node (lf 12544182333624451366932) (lf 1130493676758532122) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826975096895) (lf 765688907835981836) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013756563) (lf 9329000534) (lf 104460584615998) (lf 12013756563)) (node (lf 12886417590) (lf 9150566950839874437184) (lf 12886417590) (lf 12886417590)) (node (lf 6241820701) (lf 1130534361642156102) (lf 6241820701) (lf 6241820701)) (node (lf 3326251) (lf 738671708118220820) (lf 3326251) (lf 3326251))) (node (node (lf 51129505521677) (lf 900805692481929244) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235342531) (lf 1117012562409111628) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 792708304429383688) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408215) (lf 738672809240461334) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335435) (lf 1026906486276390940) (lf 7010510435711887654948) (lf 1335435)) (node (lf 7046750217) (lf 1116987273641558060) (lf 7046750217) (lf 7046750217)) (node (lf 59928820162635) (lf 1130507969201946632) (lf 59928820162635) (lf 59928820162635)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 1116998268757737483) (lf 909828291207708714) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 1116992771199778870) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 16443179040) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 8781559983183671934988) (lf 3227907) (lf 3227907))) (node (node (lf 116558702747780) (lf 1117018061242564708) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362592311) (lf 1035937872303718472) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 7305541231908302716936) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 765693307493105684) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 1144000075715411996) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 1117009263874195540) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032807) (lf 7969732104954111623176) (lf 8121032807) (lf 8121032807)) (node (lf 3424613) (lf 7969849206241004863510) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 954857684640038923) (lf 999900283352629284) (lf 10000343173)) (node (lf 783720904639398026) (lf 981879283881033772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 1103486371706159116) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 675616915288408076) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433735) (lf 1144024265575612488) (lf 882802290967740464) (lf 1433735)) (node (lf 12282388643) (lf 900825483691229248) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 1130514568285077542) (lf 14564368585) (lf 14564368585)) (node (lf 3260687) (lf 6125012668180596998164) (lf 3260687) (lf 3260687))) (node (node (lf 1543675913) (lf 6715389547731715719196) (lf 1543675913) (lf 1543675913)) (node (lf 1144019871287656622) (lf 1144024264971305032) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15369789603) (lf 7969660047360073564168) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 7969849205141493235732) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 981870487788011548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 927851487757353094) (lf 9372062998708729348180) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941613) (lf 7231889363602151653384) (lf 1941613) (lf 1941613)) (node (lf 3359091) (lf 891797393312579610) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 864791193073483830) (lf 6494019617145101828134) (lf 1368199)) (node (lf 95119232770189) (lf 8412580088802280210486) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 137998775877654) (lf 6107603027) (lf 6107603027)) (node (lf 136905573990584) (lf 909804095509102604) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5436219409) (lf 981901276328181844) (lf 909835988728627270) (lf 5436219409)) (node (lf 105015777091735) (lf 1144019866924712000) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765561280206010400794) (lf 134704671424600) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178785) (lf 855765297221861396) (lf 3178785) (lf 3178785))) (node (node (lf 6107127827) (lf 8043600157037493141532) (lf 6107127827) (lf 6107127827)) (node (lf 106115624304816) (lf 116554004594764) (lf 106115624304816) (lf 106115624304816)) (node (lf 125909316706469) (lf 8191029983444245594120) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293515) (lf 6272586621870053474326) (lf 3293515) (lf 3293515))) (node (node (lf 12013887651) (lf 7822239236948668891180) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 1026940568922259546) (lf 48933703852101) (lf 48933703852101)) (node (lf 110621361574202983892762670) (lf 999900281473581064) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3375485) (lf 101165405372442) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548899) (lf 900805696441352220) (lf 12348882976) (lf 548899)) (node (lf 127005875298467) (lf 8043681230626878980140) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1130484879457419272) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 8191264170624869285896) (lf 2007267) (lf 2007267))) (node (node (lf 42333143965709) (lf 954868679756480523) (lf 855775195645329446) (lf 42333143965709)) (node (lf 7449468971) (lf 1144014369366573110) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 138001058578458) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 855785093665898508) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5704425491) (lf 1026940571136852058) (lf 891820485338775620) (lf 5704425491)) (node (lf 136352328261814) (lf 9150611986836148224064) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 1130534361910591562) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 6272640663966070390804) (lf 3457325) (lf 3457325))) (node (node (lf 10478164980977407000588) (lf 8412616103305648078876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 1117018059967332428) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941351) (lf 909801896485847048) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 7305658333195195957270) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 85771235967004) (lf 6494019616045590200356) (lf 1597603)) (node (lf 7046832137) (lf 8412670155297269645356) (lf 7046832137) (lf 7046832137)) (node (lf 59928551710733) (lf 137997836746760) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007253) (lf 7305577262904345001996) (lf 2007253) (lf 2007253))) (node (node (lf 774704907278172292) (lf 954873081225707592) (lf 891806191687614506) (lf 774704907278172292)) (node (lf 35737416622125) (lf 981884781439172662) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215052822) (lf 16844980256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3449251) (lf 675621310113693716) (lf 3449251) (lf 3449251))) (node (node (lf 5838659603) (lf 1117019159478976519) (lf 5838659603) (lf 5838659603)) (node (lf 69823350956087) (lf 954873077937373256) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967087321) (lf 5682263782215928414216) (lf 14967087321) (lf 14967087321)) (node (lf 3359035) (lf 855785094202769428) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 8486457122796149047324) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 981901274113589332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258185) (lf 6494001586253917896712) (lf 7047258185) (lf 7047258185)) (node (lf 3359079) (lf 882787995705966614) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 981879282806915083) (lf 855774094523088932) (lf 11074117765)) (node (lf 1417261) (lf 1026915280154820652) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1130488178797658132) (lf 14966972619) (lf 14966972619)) (node (lf 17114783927) (lf 7010456379322219577356) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695919) (lf 119856096297036) (lf 96764003221552) (lf 1695919)) (node (lf 2523156) (lf 8412616123096857378880) (lf 2523156) (lf 2523156)) (node (lf 136354006204616) (lf 1130514568553513002) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277079) (lf 7010456383720266088468) (lf 3277079) (lf 3277079))) (node (node (lf 5972877321) (lf 774704903586414620) (lf 5972877321) (lf 5972877321)) (node (lf 1144019320927797406) (lf 9150566955237920948296) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876069) (lf 675614713043927048) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 882786897804951572) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 1026906484061798428) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1117012562409111638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693645) (lf 765686710423339016) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 6493992588950267789338) (lf 3506547) (lf 3506547)))) (node (node (node (lf 110510650499205) (lf 954863185621057590) (lf 7010555472807673069606) (lf 110510650499205)) (node (lf 130304007577741) (lf 900819986133090358) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 1130496975025029142) (lf 14698586323) (lf 14698586323)) (node (lf 25502253148) (lf 828752500785184780) (lf 25502253148) (lf 25502253148))) (node (node (lf 96766755176584) (lf 1035944469373550603) (lf 111063023091786) (lf 96766755176584)) (node (lf 105015642841255) (lf 954868681233039424) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 1103489673596534846) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293473) (lf 81369229426708) (lf 3293473) (lf 3293473))) (node (node (lf 120407060603027) (lf 9150404801462079504412) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 116555346772044) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 6051225685288554807304) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 792716001010778134) (lf 3178833) (lf 3178833))) (node (node (lf 368677) (lf 8486322023603420708908) (lf 368677) (lf 368677)) (node (lf 48933166948361) (lf 9150621008329054142554) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718415) (lf 7305766411889671651336) (lf 17114718415) (lf 17114718415)) (node (lf 3473789) (lf 792723697592205344) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 954848891969896476) (lf 108857020432416) (lf 1204357)) (node (lf 1035927981061849222) (lf 9150485875051465343020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 137997836353544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 972852293282758664) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 1026926277485690944) (lf 909818391173873702) (lf 42334217805837)) (node (lf 11879702699) (lf 8486457137089800208438) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 137999044706330) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773386943) (lf 101164465848332) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5704491029) (lf 1117012562409111563) (lf 909835983359918150) (lf 5704491029)) (node (lf 21072691226) (lf 9371981922920320254016) (lf 21072691226) (lf 21072691226)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 7305658332095684329492) (lf 3309873) (lf 3309873))) (node (node (lf 103914386137229) (lf 9371846795140289593372) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 1144040757645852748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 6125057697579801018376) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211615) (lf 7010555464011580047382) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630585349) (lf 1144000076588236828) (lf 828759099465662500) (lf 4630585349)) (node (lf 1400875) (lf 981879282807259180) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 137997836943368) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 8191020978444014092300) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 1026930672914726919) (lf 101166881767472) (lf 1187975)) (node (lf 106114751783085) (lf 9150611981338590085174) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973401685) (lf 134702523777060) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 6493929535256949604372) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 1144040758518464614) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372719) (lf 954873079279550536) (lf 106115691372719) (lf 106115691372719)) (node (lf 1818840) (lf 6272559592575707807752) (lf 1818840) (lf 1818840)) (node (lf 3506491) (lf 101165002522644) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 981870486714236956) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 1026937270387376212) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930564976683) (lf 7305658325498614562824) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441003) (lf 909809593470238742) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221798021) (lf 1026915282369413164) (lf 7305793448880598712356) (lf 13221798021)) (node (lf 24741897609229) (lf 1116987273641803820) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1130493676355878932) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264484952) (lf 693631313797922828) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214731789) (lf 7114162187) (lf 104465953325118) (lf 2214731789)) (node (lf 34638307581975) (lf 9371846814931498893376) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278171) (lf 1130534359763107882) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162395) (lf 693635711844433940) (lf 3162395) (lf 3162395))) (node (node (lf 5972959241) (lf 774704904928591900) (lf 5972959241) (lf 5972959241)) (node (lf 175926223028256) (lf 9150611991234194735176) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930430971973) (lf 6493929528659879837704) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293511) (lf 8191264177221939052564) (lf 3293511) (lf 3293511))) (node (node (lf 6644097059) (lf 9150620974244193681436) (lf 6644097059) (lf 6644097059)) (node (lf 57729259987013) (lf 1117018059967332438) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941677) (lf 7453277314084833198088) (lf 1941677) (lf 1941677)) (node (lf 3408249) (lf 7305658335394219212826) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109960827576454) (lf 981884783653765174) (lf 891813892429758502) (lf 109960827576454)) (node (lf 8707709976289488486564) (lf 8412616117599299239990) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 1130514567211335702) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 6494001588452941152268) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 122058139566174) (lf 1812127763)) (node (lf 135801968320663) (lf 1026926274868330560) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 138001460625470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 6125057704176870785044) (lf 3309863) (lf 3309863))) (node (node (lf 981871590655615114) (lf 7822284264148849655836) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5570650179) (lf 125351037157452) (lf 5570650179) (lf 5570650179)) (node (lf 65428391796839) (lf 7010456377123196321800) (lf 65428391796839) (lf 65428391796839)) (node (lf 3342673) (lf 972859988789952534) (lf 3342673) (lf 3342673))) (node (node (lf 6778363941) (lf 864785691555921964) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874249) (lf 9372063002007264231514) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960177) (lf 8781505937789120135176) (lf 16040960177) (lf 16040960177)) (node (lf 3383707) (lf 90166933094432) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 85771235803164) (lf 130849266532384) (lf 1204359)) (node (lf 2617548809) (lf 981879282807177260) (lf 2617548809) (lf 2617548809)) (node (lf 119860593516682) (lf 1130496974085505032) (lf 119860593516682) (lf 119860593516682)) (node (lf 2056403) (lf 666609712812425228) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017453136398098442) (lf 105562176831552) (lf 7010555475006696325162) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 981884780365398070) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 137999715434528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555359906676926) (lf 882782499758440460) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 954848892909928580) (lf 1035953267949748324) (lf 972886378143219782) (lf 954848892909928580)) (node (lf 12953559197) (lf 954873077803089992) (lf 12953559197) (lf 12953559197)) (node (lf 14967070927) (lf 6051162634893771505672) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 8781397857995132813332) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651873420) (lf 1026906483658948636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125908377182403) (lf 981901273039814740) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 7010501413119470108680) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342687) (lf 999900282413105174) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483200005) (lf 900814488306286603) (lf 792723701350400036) (lf 2483200005)) (node (lf 7181033515) (lf 1116987273641639980) (lf 7181033515) (lf 7181033515)) (node (lf 7449747535) (lf 1130485979237498892) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 6124994649384040972300) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302667) (lf 109960491778120) (lf 7969849220534656024624) (lf 1302667)) (node (lf 12953460909) (lf 9371981917422762115126) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 1130496976098770982) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 675621313334919188) (lf 3326221) (lf 3326221))) (node (node (lf 100065692762246) (lf 139647037456490) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200686117023) (lf 1026930672914841672) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 7231790284410349322248) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7231979442191768993812) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 1116978477548617756) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 9150621005030519259220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164705535475754) (lf 747672311913824264) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3285391) (lf 765696601867157530) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 94567328989228) (lf 7969885242734605287460) (lf 319495)) (node (lf 11068532857727317475340) (lf 864791189114060854) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1513254010252492816) (lf 1130525562193559572) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905775325369) (lf 101164465258508) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473609) (lf 136348770959436) (lf 891820490707484740) (lf 3288473609)) (node (lf 105015777091763) (lf 1026926274868248640) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 138001998348358) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 747678904554356756) (lf 3375389) (lf 3375389))) (node (node (lf 2080612379) (lf 7379517370382741323804) (lf 2080612379) (lf 2080612379)) (node (lf 106115691389105) (lf 9371981927318366765128) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134550210374361710628) (lf 7305586267904576503816) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162443) (lf 972858890352525332) (lf 3162443) (lf 3162443))) (node (node (lf 15235063971) (lf 9372062967922403770396) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 1144040757645852758) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833871) (lf 891813890416492552) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 855785094605422618) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221195) (lf 100064887128118) (lf 999900283486847014) (lf 221195)) (node (lf 8707709976289488437388) (lf 9371846809433940754486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995624981) (lf 134700241584150) (lf 51132995624981) (lf 51132995624981)) (node (lf 1941693) (lf 7453232280287582666764) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 119856096297046) (lf 882809985938522174) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1144019866924793920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 1130514570432561222) (lf 6241869909) (lf 6241869909)) (node (lf 3522857) (lf 7010501419716539875348) (lf 3522857) (lf 3522857))) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 139646433149004) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 693629114774667272) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 6493992586751244533782) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642914) (lf 8412580083304722071596) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125765) (lf 1117018059967381604) (lf 119310502125765) (lf 119310502125765)) (node (lf 1949872) (lf 7969876220142187741192) (lf 1949872) (lf 1949872)) (node (lf 3539327) (lf 972868784883023904) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p35012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3e00b8045034605e2946d28d01f6477c658c1bf25092f8e3348aa506662f8a63dcc7b18ce055c6084c7b829e053460b493f98f632c40a58c3090fb19a449f833310f94a363978b1b064a19d49438c652516304c031804700e203b41b3528b82963212944c0b9018a489a943c06501f204fa942c6730a694a0e23384c309fe476a8fcc29923f149ee334835f068d1cbe93d860d0c3a19c418b872f0fee1c6c16681eb03e615b455a52818c66196293dd27b03d6492a93fc0870cd605ec0bb86750ce600ac00b80fb03fa09ac0d1527d8ff21e363f5878ca4f749ec18b872f0e721fdc3a3871b0ffe0b340f991c30c1a1874338856d0cd62f9c28c8bd4a3fb313c642814502a23194609804923f949ee18b872f0fee1c6c306861d0cd219c416681eb03e615b460052798bb617ea3ecc7db0fb149de36480b2a4eb12c429c52738ff21fac39883168efb1fac3be5271828a0b3a937c42319e949b63348a59065a280a935c66914b20ccc4f84b1b8cd249ac1938333163549ae3348ac3065a29aa933c08724cd49a60de834ea4cf092c124802b0196477a687c1bb1a1d4996043866b01f6064c0bc526386660c5a930c14b028e314a3fac7f70fea475a92fcc8b0b7232528a5d14b1825478e8f18a4898b3051462c4c4381f64832620cc4324be30f40bf8c40a4bf06140c08c4e9887314c6428183188549761559258a4b7315c0a28c6aa4b319c43005257828a303a902c06503824812914d2290be949560a58c6ea3fb018c17391fd00e148fe91f8c65034e319a90ec2ab2439494e12180b3242e1c02928c7d30de5493e0e082e7028301940a0524d8cd630b48be8c2a8d4702cc36086a30dce073238bc05d01661c5c09b524b859a079418b52498fee1cba923c08b083d49161669243a3a61962920c085015548fe0d481af19091ae63f286b8a28b182433791450f8d47868f0868ea47b47848eb46b58d6a1fd434752098c1248243d1522b88a648aa91dc0b3013648e636087e30d6d48de33a8673008a011c0d052358eb21ab605986ad0d9548ce36280b2a46302cc1de86c5245f1f4c3a9522d86ea129c1e0522b8cd619a42964d0f810e343a914c4370d55489e02380708d9b1f4c36647178d9a1f4c36246ab81661b2415a86ab0e2d489603f80811915488e07380df185d4886152921f80ce0b9410946db8f7e1b6a8f8c6750cd202e48f8521d8ce217f290dc66906be0b941a340a9810a02a236cc7e50db14866227852ca42f1f9436152158cd6484e0438176a42302e4162520f81d201c2906c1bd23bd1bd607c813a8d9f1b3c3df86f4a4170b941a752098fee1f1a103c089040d458604591608def1aac37b5207808a01c23dac7eb0f694816173813aa4071bdc05986ab0d91343e3358d0e840f0a8412441ff83fe00641035201880a47da8ffc0871a1f04040bd4d078cd6111c2218d0722fa343a8fec66923f702e405d834ea3f3076410951f780c601d28fac495024547ce28b8534a3e30dac1a551ef8ce218743068049009615c28f6c6330d1a44d432b51eb8ce217e28f4c06906f60f2a8f3c01b23cb00bc0fe51e38a3228fa8f0c7f50d6a1f9e3f3866ea3bf19ac8eec08702f544e63199138869318cc258865a868f0d240658346a37f19a415485f5019a0d2a396c5e90d351ace359872c83cb46fc39741e383c6079431446618c56132c33051db890a1ac63c0865b0d621f7a8ecc1630315475e319868ea34f469c39751d5859e474e3eb871d8fd61c728e8c7d70cb51abe3ec86af0e860d528e7c6a3239b1dbc22d51cb8c9618ac1828662a39319041db84aaa38f192c31583050cc947160ef8030a38718fc34747278fee1c9a38fc71f06ae1abc3a151c18fea46fe3fb871aa37b0b3c8b2c66f22ca1c7a8ddc13505b546e610582d88f971f2c30451b78dc21dfe3ed877ea36b19a4323869aa3671c8c0ad86d58d621b528d8c06d097635928d7c06d1bbd46b631586490cc646ae1af85fea3531e4c3d087368f171fdc3c551a78fee1f528d2c62b0cc1468e357872b05b54686255919f8ef61e163fb8784a32f465c314519d8dc2466e3ed871ea3330b0c15d80d0a32f00ac016854ca32b07a41518246a3270c7c3414245854209128c8c29f048d463e30b860f099219828c6c62d0ad619f424c518b8c7e0cbc16c51898966461e2328482a30b005c01683aaa30701541d9518180c645fe0768070a2fb022c2268383084545ee07c811ca2f32dc42d68b6aa2ef45dc70983dd1c0d45de8b78e1507c238128bac11d0056080a8b9c66922e30c74341516f87e60f6c70443c780d20f1a8b6c75522d71efc36751698186032401851678cde1e9c8b2c7db0fd9077e0ee81df0c51458e034844d078d45862278422a2bf17e4300829d22bb115c068515b81fe11e28acc06300e1455e07c811e8ccf133433351558c56199a8a9c62b0c8e19928a8c06301da01ca8a7c4590e9e45363f1876ea29730b426f8c32a29319bc1aa87e90fd61d028a3c501082a172c270866f0f1645163fb87e6a2870a8c12445c18b9610542e051418cb2157489fc7d70f4b1fac3d2513d8cde1c3c3e287eea277140420a84e6a273196489bc68d226b1f54899c7f70fe944c631b84bd0cb544be0848174a25b18e432d512b88e211cc0185129864e0c52893c1e1053e086a1fdc3b707f5) (ReplayFast.packedGroup 6 0x22414b80d099cb0b040684cdf85ea0d3a66bc0eb1961332e33584238116108a65ec45723d532c6033829901a1107e30e86150cd2107a654c3eb08b1329615392aa883f0a7420f4ca186a625ca640cc8119fe10e46804c81888210ec6844c7588ae14b2627c29725311b2605986c90f3a1f042f24c4d8872016c1ba83df07791d4e04482a3049a00bc33584510845107e2cc85f481bf32c420f80e1192e107c06f80dd19023294654841f01ba32045618ca11945107e6408cb1019a032c335841f0ea6324c8be92ab18991d4e6278c750ea5313e6278753a3d6320420f8cd719622b0c91281a5019a032c02d8cbd19be1ddc0e0873f0ea61b2e36580b298ef31f426f8c768ea71d4c146828f19e64aac67e47539586332c66692ab0ea531d60e28517062631d46554c4f99022b0c6278ca299bf49646408cb1038e486c20f80cd01964aac66f4cd7819a032c3358cd71a0e340c68a8d0a99af4aac681843d1a0132f620f8c81019a032c9558d05256a340220fc41f23d531366408ac319623134657d25f193531ce2dc841a989f320456181c324a91d4e1468cd6883f033405f866b0ea6110421d841f1a111d4e0668669019617d42ba8c8119622b0c91281a5017e016c3358c4f18e63354689828d07be02cc36287d30ea6107c1de83751a1931ce65e805b017e03340d28c81158632c491280cb0cd217d42ba8c4f07ca31cc22f8cae997b016c05f80cd034a32045618cb1244a032c33485f50aea313c1f28c7308be32f468881c3029631e265ec05b017e03340d28c81158632c491280cb0cd217d42ba8c4f07ca31cc1929259018a145c0e3845f045a32f467282eb23f131ce33587730eee1f4c39f87530d960ef4059836d06ea0a342118cce989f31cc67d81c1189d31ce6398cab24b23204654d21b195131ce6398517038a31d2958c3bd24df4ac43a74c7387ca033433480cb0bea15d402d926f0382052c639526f819a02fc3358cf708be1dcc3e98753077a0db41ba926e98e749646408cb1038e486c63952ab8cd24aaa685d17d1a1533e636080b298eb33e40e1814b18e94ad61fb845e99430c4c6554c81a50a32840e18c6d044e320265ac0cb017e073c0ea824d18dd3286650814b044e32d2959c7eb0f921822958c7e30ede117a954c32725512c26335866914ca0ccc58452af80a60472956c2bf06cd345606680cb0cd211042228d031a2a4aae2c885f49943052c6504cd7852a335a683c44b1a0d4aa63358669065a2ac2953c7bf0e7549a6334829b24d1485e00880b3242e1a92952c2e724f54a8e07c929ea5430a742fa526183b6498209fc065027d4a7e03281c302791d2e3e9874aa53b076c13d529b81f248123acc73f0eb14a66042826504914a5e9409295a3a60b3291cd23901654a46027826703b607f2946c6c301654536059845f229a1b02945c29d0bf12b0e0448ac2a4e703ac16252618112098c1255237854e17ea910c2e506cd31ee0ec9220927f31ec49f51fd8ca60c3209dc065038204ea647c669191d47be03391f8991f06f414d834a991b17ac8f54177810e19d4339866b05320b1405c80eb02ee477c07d81a298d70ac41ac4c5f865a0d5262cc2970499313603a8cb1189a01d262bd27323ad314e3fc87318fd61cc2626d1df01f6343c9308c4d02a2319a627ccb50296320203ac07524b118368ea928080eb01d4627860d1883018c023917e8c1b18346094be3857e07f2306cbe30c1a029c1758c8e97c74a2c6324b1b8eee1cfc35f487d81d609ac162472f8fb21d0a356c6ad0eed01d63978c8f062221f403a8c1290fb029c0a38c6505d618366448227193101d608686730c1a187c031887d0156126c24e84cb009601d243ec0630cea19cc0d09237241d1cbe43e8c13021a04443978c8703e62c6c646822b19312c6e03186750ce603b40ce807123de273a397c87d1826323c08691fd0e5d2b0e0f0829f04991cbe33a872f23020d9a43ec15119091cbe08686750ce6183430f8057009e12740d080ab822204544d840a78cea19cc334872f251a029c627819d01560ccc08889dc815719d43978b1b064a314c1b380a7251a19cc0ce896d188203ac6278c5702a2304a053c6750e5e2c6c1928c5306ce4a34339866b010e029c055887d037e05dc0d180eb1586315c9308c0e95871cbc9468c53028a02aa43ec72f251a314c05580a710fa051462f487d8cd62abc3348ac30a322f8a055c0a7015632c433a8b1b064a49fc1b340ab9a1e19d458d832506ce31ac0f782bf13e1029e687867516360c941b3887d0cd20ccc62c80a718da47e49488c6a814f343c62c929501720ccc043867516360c941b386730cd6029c0bc81a32526021c33a8b1b064a0d9c027826b0155029e05c8d0f189a021c334801702d64a4c4ee8185187e09ac05352959a1e316433a8b1b064a0d9c43e91df005649ac636927f252731ac1108c80a4d70a64109525b8cb2327e33787d70fd61fa262ccd0f05ae316433a8b1b064a0d9c43e91f9193e49ac0f7925a993f0afc58d46fd8f8a1bf2629c72f10fa2c6c19286750cd2314c1998367190a343c63382d7194247e464f929183de0afc52c4c5790fa19cc306861f00e2012402591ef093a2ad454c81f3022a315a629c87f251a1cbc43e8b1b064a19d4339866b06ce32146298d0f18ce051c60b80ed00e2)) (q (ReplayFast.packedGroup 6 0x18c03946638c56198a332c62b0cc927f6043912e82eb021c0ba4173810e05ca0bcc08702f113ee33584fa879701a41e543cd80d20f32038c40f00e125ee0448c588f93037c92647698c9246923b3c38322c51d8602491508e9f019c893473d81be30ca39dc0df18611c3e06f8c2e8e0b037c616470381be30aa380c0df18511bd606f8c208de7037c60f46d781be3072363c0df18351b1606f8c168d87037c60845bb81be303a26dc0df1825134e06f8c26885f037c61b441f80ca1bd21e7c7c50e1d066e18e82768333066c340819886ef0ddc0c0817f1c610dde73381831dd9081e03483ce82f71e7439e41778d020d8a038c03f0c4218540388d0f191d01c60388673007e0a6c334834f038a14d2038c03f0c2a188403882ff0382107a03ac73f0ed101c616a803f0536020c334835f254a0d2c91f80bf018a02e40e2817700e200fc14d866906be0d2c05c80c500ea481c01f829b0cd20d7c1a580b906ee0b1203ac2d502f600fc14d866906be0d2c0e280df183a452c03a80df10fa306c1108c3680eb037c60b80750cea19cc335819f181606044e3417b82ee00fc14d866906be0d2c0e280b9018a02fc952923f010605ec038d261189e081c62c824f003201c406f8c13182e452c60d8c0b01ee00ec0c080d7013205a435b83798fc61b5a0bdc03f053619a41af834b01724a9491f80bf02f60b14062920706ef19d43388cbb04f905ee06f8c1d183e0a2c2dc86c5187105de01f829b0cd20d7c1a581c5019a02e4952923f16120aac04183250cd631b46328c67196a31f463b8443058a093c0bd8c6f02ee0a2c582824317ea1c0c38283550fa61e743a086f30ece1fac106841b0f9218ec1bb83790c1105ee01f92a5053619a41af834b038a319463b8c6705560c9433a86730cd6313c0cf8c3f030225ec4ce842f085a45220bbc0830cd231bc26d828b0bea31e42ba80e52406083201fc74f007e05dc612403f8e9e037c363874f01be1b0c01f817b158619d41b3874f02ee343c06f8c211822305c1a9925701be307c61086750cd619a4338926501f6302c13d91df04a649b44fe81bf140e16dc2dd84d318651b1e0bb8c268d8705dc616417b8e9e343c3108615060619d401f8367060d05de0bb8c9100c619d43398071241e02e4642417781f64a248ef403f95621d3c01f80df184e3244033917e807f1d3c5588067007e49ac01591df02ba029c0bb8019017201c20bbcab115861d3c06f8c2d183e325c2dc8c38807f2ac4033874f007e03b46488070816700b41d8403f95621d3c06f8c2d192e30e406f8ac3183e16e4222828d1a1e304402e8c170356020c14c8c2f1a2602cc36187e50e021d8401f8177049e090c00781d30832306c214887d181500fe36387bf0e761b0c3f286a5051a037c6878c1100ba305c0d5808305aa021c3358351066a1a2461981bf245605ec93f8c2b01e203ec60d8375181e074c01f8010992f037c60b81ab01060a645618067010e19ac3348ca5228615d42fa8215019a00ac0bd4c2581be3092558c74f1562037c64b8c2695631d3c68786210c2a0c0c5588c97a302324602380870cea19cc335928e990b068c90a4b0980ba017c6364ab182ba029c687808701be19ac3348c1d185a305c608805f0522020c0d582d70d8a30e422285b9183e499c9308c4f052e09341278c1b181600ac06b803b0d0e477c20a81bf15621a2461946c58106017c06f829d185e344c21c80b30d8a1f4c3798b09041a073c0ea824d183d2c2614e80df0cd215d42fa8455186e15f4615474f8e9e32545848ac3195e329464984411922322c1469225192e32641ee8c8500c206ac072914c990707641014c81817202f4296474fa4b247ac9428b09053219a422b8ca50bea15d43a78cf5190633dc6558cf319f601841ba83dd25611d3e5848ca5158648940d8874f199e34246568cff1a1a0a34030843b07ba45323a7cb09194a2b0c912866905324a1422b85f50aea06c48a1831301da32945618067194633446408cd5199a03941ee806106ea0ef43a787e30ede116c2148d10a287037c60f8d13185e30ac61b828d087201841ba8cc787ba48c2652c455194933160449142997f018c024807296132c2492c4cb98d8e02ca643c04500c6483a584cb091932322406f8c13044232ec6434b09961233ec66280df184e088465c8cbb80924602622c04523012c265848cc71a1a0c4c1108cba9613107c06580b9018a02fc06f86750ce6188430a921b060631149308c4f0492093415f8019033e2c2465f8071183932fe16b929296132c240b191ce988b188430a921b0606107c62283130172031406f9207183d311633a8673033e0c4c6688ca3197e3114637842903020b5c4b0521b883e070c94251f988d2451a8e7c66912e20cb44ae4d15894e2dd2683c021003201c2343d2390139134e34384d2995f32bc03a441fa3d6341c20f8673245614d2656cd0901ca32b2655ccf701ca32aa689c0df182e03946174d11a40e311203cc04b00f1323e647926906be0bfa641c4370882329467944db9a22320a269c4db09a64512688c5b918dd1b0605991cf0d8132ee66792611975313602d8083246a3132584d2a91611342e0598d010d85341e3398d0588ae14d2639c37518e532f628b928481bf4a1406f866b0cd232f42964d038ea234063f2876099fb) (q (ReplayFast.packedGroup 6 0x24ae1a4893110b2244425884c911de13fc08a92c6923b147c20e485990b2143c33592fc90b301fc041807d010219fc190885906361cd41e787b924da097c0f581f7123a15b4495853b0b854bfe26492e8a5fb0d24498862b0d06171c2eb85d5245a216448e87bd0e260eca97dc7a70f6d4be62ea8600a5ef175434152f58c564bce19085d70d050ece03e808124a90ea61d4801b07654bc630e8682a5df0144976c37d07554bae3c087e8a5d31434237849a86934ba43eb9269126a4a041a485ad12394ba61a4891d0f6a24ac973c5c924ad4b963be87a50ab6181c24152d3a4d224d403f808308c611bc9698910a5c711bc24e52c5865a0c621a4c349117b1f5c39892b68ffb07ac1664349a5aa22f43fe834925c223bc26192c4a5c30e8424f4349a4d20d2449a47fd8cfa4a4c3c987fd258a12c493489350c6617e429b85db0a2e1a2a96dc32f05b522f693489350c6622f496d865aa5bf1f3c3dc85c2a5bb188c2b6856b00ae0dfc1d552db8972240a96cc7b30e114b5e414850911a94b5608692d0a5a713a428c8902a5a34adc967c73323360b3a966d249256d476e25a91daa5971b8c3f452c9871a12628c6c3a123194b1e03f8083244e119c3c7877f09094b169348935258718cc32d52c187324afe3a48770a57b151c2a28030a57711bc2794ce585723392934d2690f2a4ae639c92b780fe020418d522789fe489a95ac5f101a14ac63978356a4d34ac4949853491370c7c9348327113548b62e3922ca56301fc04185170a42244448192ab88d213a2954c117031d4a96389825ea53312d4926529380fe020c27e850b0a22244491388eea51f24ac2e588d4a4ff492436f526d8ba62352935cc9f0cad49a603f80810631499615f85fca4bf076c123525781060204915525583e2097a926cc9f0cb548fe3ec865aa45b020c04085d5123a24ac915c53f0b85489e23384e6a44b005c0fe521b86f60ffc1e3521580a202a2907c0530405481e35c8750a3e3017425387db22da04da8e7c62d0405465628981a29ccf46546c780d51ccd465606e80d71a5146460dd810102e527f627789fca2ff036c01e8431013945d60b99213021213ca8b7c0512481458e2fb8682a2bb070409e51518d2e0d2a2c3c5870b1a18a28a5c67f0bf1450e28a8682a25f193c34c5127899a0c42776c387070a18a2689c381075534460918515033d343600b813c9a1317bc34c4cff887a1d7a67dd16505a133e603281c101a133de015811c99eb0d843414cf38eee117a66ac04d2481334600b9158999b070414d835f05ce0d1265ac29d058932be29e8560995703ac0278caa995b0c842eb827c995709ac9204ca9838a325a652c0570755328e282866e9933114c1034c9785524572648c4530799323e0e087f0990b0dec63ec453078d31e6218809a98ef0b3438e82738e820d52138c27304e21a0a639d2490fcd31be1bd83c698db0dec1d54c67840a00bc1d64c658c561a0a62cc67f0c01313e2538136989b0dec1034c3f804207f261cc45506f60f2261bc6a90e3530ce0249158986315f4617c36f077909e602280a884eb09e433f8274985b0c7c0ce4c2b8d2e0aa41a64c298f161382613c1c10281308602680ae983f19bc3a2835687030e041bf8628983b06cc3af4c1b887e116a60bc2d918271c9c38d47f7808e45623f9c0f9251204f23f8c0f902791fbe3e68301a3360b3217cc2f90c360c02343c07d0d0d1fb62208c4c8fd7038465447e5887a117a3f1c08318e51f6e221922c8fa7014c8ba47d181be452a3e5c05303f91f1605d91f08f870fd48b746678c56199a04ec07d0139090e040824282d301fc0b443bd80c20ef204cc07d013110660418418877701841dd43c180c20f021dfc061077d083602f820c826f017409b44178106105a04dc07d0135027e03e809e8837020c20d47c180ca489a3dfc7db0f951cae3ed872a8da71f6c36947a78fb61e9a3d0c7eb0fa11c2e3f5870a8d4f1f4c353475f8fc633e2350c7e30d411d1e3f1875e8e8b1d1c3a247398e8e1ce2392c7470e491c4e3a387128dff1d1c37f46e58e8e1b923c9c7a10f251e263d087888f031e843c0476d8f421db23aec7a10eb91b8e3d086e28f731f143dc47b18f8a1ec23adc7c50eb51ea63e287a88d531fdc35447b38fee1eca3d7c7f70f5d1cfe39f87c28f3f1cfc3cf47778e7e1dda3a6c73f0e991e763ce87c088db1efc236479b8f7e1e6a376c7bf0dd91a963f286a48e931f943a4466f8fe619ba3f4c7f10cdd1f463f4866e8f9f1fbc33747cd8fda19ba304c7d10c111f1e3e786088ef31f3430446a98f8e1822236c77908d9004635480108d4f1a9c00846a58d4a0042350c6a100213046150824c981f019c9354c0b8c921982396c6690e592ac60449194940f02248c8424581120912057c085015d15b6316856c8427019c109441d81161072210c08b0841086e033821a842f019c10b421580ce085210cc06704310936044824c848f0224123424981120922125c08904951a7e334869e8d3719a434d46998cd21a6234ec6690d39126e317849a89eb19ac27a44f78cd613da27cc66b09f113ce33584f2879301a41e4414380ca050a03bc06300ed02b604280ac827b019409e456b8c5a15aa2b9c62d0ae515be316856e8ae318b42b8449f8c5e127a24cc62f09311276317849c80e7) (ReplayFast.packedGroup 6 0x44cc3eb84ab0d16195c1da85790bb6164c43d486d90e2141c9938085010e058c33786e510da025c71e818f028a063247dd33b10ee058c2e0c085010e4dbc726417790a23dec0bb85c1269a4cec9b388378cde1c949af45c1a676208c435808b011220549bc882e82ef21444358f7b02ee170441b8f2311f631ce28488c891f708f42e6931718e60ccc0b188fb26a2239a791c23d0b9a021401280150112141c6398e830306047c7914f698cde1c949ba483791e621444358f7b02ee17040458085010e141c46c85d3012e393498e935109ee250499693708b83206c40a93730a0a1f9c3d9882f047a4c5c1928333106e4d444118467228e170428b85db0d3d05de43588511ef6022c044850b1ed208f40bb8823214e20520bbc23d0b9a13f498b866f18e60c94389817726b13da64358f7b0a16236498e8f68a6f308f4853c415214d1f1e3e3878109054dde282924ca6eb07dc16653738b9a20ba9b8c517247905de0bb8097055609729a6c5d326994dbe04b886ca68f1f7c3f4912d264d214699b883910a24d1a7f2cee51d9a06047144fe38a164d427b4c08b010a021c7268fe308523f92428c83910d64cdc99d8851010e3dec40281631ed204d44265347804a005404480871092048c08a82cf0e361c9c9a3884ca6db04549b54845a6d221129b5c2cf0e4a1f8432d53698b96217a9b3c5090a06233a7b1c085002a0224013820304f9398672e8e6106263d8a9b2c085011209ec13a85d926554d8e2638498a6c31ea43905333863a021404482bf26654d7e08882cea6bb3b740c08e209ec702140438f631cc14d6e12b82511d154d6640a8163119d4d5e38e82cca6ab39c41299038a6a714fc2ae4ec99cba08f4764486b90d60c329a8c08b010e148427b4ec9818202fc0458087122a13dc290834f265a398272ec0891d9239740c081831dc139767648085011238940bf8e5ca69f030405f808b0cd20d3c01f531da63a20ba9a6c5cd11b121ae4358f7b863e3442605c41509c1238e233848490d74cdc471886b0222009400a811d0182009c10980b522b2201c264881f026a14448d8881125c2302c4138203105607cc1058f7a90d7009400a811d266e0224043886b100e0b3c38d8727268e207a99dc08b010e143499d534b826a4d32435c86b11c6009400a811d25fe4d2a435c8e3004a005408e80b522b24cdc0428087269a0b3c39186d50dc621ac28192ff10ed21ae9a7886b029613246a3486b8316056c0b1806d10ee21ac26592e8a69f12c40a692e90316058c43b48e3921a238c4038871059e1c8c3c08507268a21d2486c111022a206a471c8e3121a141c9a4c5051029238e0128015023a4cdc0448087059e1c6c39388e3268f191409a934905b524360128015023a03040138213016a456499b8089010e2434167871b0e461c9c3c09347269e34b409a881ea69f052c0ab934905b6181424253479dbe34c475782d704463b9c1af8ee2921b009400a811d0182009c1099337121a4d1a9a6cead1c360604757534ba66e03040138213268f022404382cf0e364d1c9a4813505ae23fc0b18ec6a6933ad41898eaca68f1c9c924831702c623fc8ddc645237524360128015023a030405a9159266e02fc04580870a1613dc27c851708c614841a7919f121a0b3c19987231d7634f43c0814f09094d1623284b70909467e2838645026a12dc08984ad233e12129a1c53f047a10542e15341890a4cfe167933d8e4a1e0a688c085004a00540438d1103314cee23784f8a673005401381fc9ec74cd416b8ead1ec6061471e5337817e00940a15335810a021c7de8ec7030a3922639cc730635473e8e7827ca667175c13d53318b9a08f418d85bf265f1ee439a4fbf8f9e1ea42ad4ec9810a02240438e4b1f7e0614764532d90fe0ccc4a0532b802a009c101531d82c624527efd31d1fbd398604280871c9f3984727531f8c724caa730d31f1dce060c73051a38e621ca27e1d1a30ff5393e7278fc2a6534ca416d532b85b6196c994c6b30fc14c9e2e6887ea64b18e4167932398260b6a72bc18502fe395a975d2eb09054c86281866e9c9f3b3c0c28e4ea63f05fc0c08e2a9cd7060c735531d9d1e0604802531b853e078410a531985324c5298bc5cd047a1f9c924831483cf079c0f48628a62b076410a441b88820dd41e08d0308351a8602f81d10d414c4e1179080a62318ec346530f88aa0f32986c26324bd4c2e74b80391e791fd63fa87d4a27f44fc32c53098a7e1582983c429084a38b2982cc9f225949f693e84e2a6070c1c332530189be105a97ec05302454b5e14d82c4a5a7022415080d0a5270a94109528f80ae00c2934c549245b194431451a9889215e41de4935819e02f410a801900e524c60dd8101028524ae137891181d64902481d19b0e8523be199912d226a1a3a46ac29b069d226e29e855c90f3144434148598a221262414c64b0cc5049e07d81728243049c00b81208693226c3c98349252614e21a4c8790dc601f442c882900fe063c42c8829069224c4264811711dd226e94787e910f34b5c42cc87910b21eec916485990f2171c289892b10b2244403f808300fa1db43c9922711de4b4c24c88d5071a140421a48798a260d24498892b10b224443159269126a01fc04191a51206185432584690a321a0c43c84e92352226a936c6230ad5)))) (q (q (ReplayFast.packedGroup 6 0x186424d54078c4612723aec6570eba0ff2702c3e91c094fbe1ee93ee91fb145c06480c500ca018c011801f0cd61b0c66591df094e1f4447e540584b20272a01d10b07ee443aa00c5d510c94ffe3ee865ca7fb1d141aa53fb847a44a29fccd411d7a052c77553d78c6e196a80ec3e107da37e27d9c5170a653eae7d5910d07f2443a7d5c3ef07e2447a1f1c3d907ca0f8c88a44979f56125c7d983e307ca019480e814b1f754ea600f801306420472921c5d103ee0b4c80cd3610ac53ed61f183e507be44927d9cfab092e01a40328fb51f66052c80c4fb5892e0fe403480652036052c7da44979f564f5c1e8806900c6490c7038e0507ce125c6fc524380c60f449218e1307a6125c6ff524380c60f441ed83d5092e37f28fac7f52501125e24b8538a02b38241ea8e009bdf0d146f74fb18cd614b27d7d243059d125e0118013092e0eaa7d5d3d71f563ec47d7901507a6007c00991f500c6380280bc0710e0940569eb8fab1f623ebc0318e149a5738342158d2a9f5f018c1ee83d71f5e37f27d8cfab27ae01a40318e051f620fa47d78df891c713fc4714fb19f56018c0348e089f5701a40328fab07d60f647d8814b202d3eae7d593d6a02740241ef90069f5f12549d44fab803e004c8fa806900ca3ebc1ef90131f553ebe7d7814b20294fde9fb83f507ee447a9fbd11b07f244729ebc06900c64f5c6a08f5107ee3d4a9ebd3d707be0f947ae53d780c64f5c6a253f589e24e1a0ebc1d70d514fce32b86a90fa94fc639086fd04654fbe1eb8dfca7db14fc2e4855ca7d7150c2b64dd99bb236fa3aec75d0fbd4fa629e855aa7cf1c74169459b8b36185c2cb4fc783523ef2732c3d921c5394e7298fc703063992729c18502fe394a809c14b20254bde31692f6a7cb01a40328f73028e3baa9f1c6330d154f8613682c4a72b19349ca4d0b9a16105a681cd03082d475e19691d6a7bf0dd420b53dd83e60b328ead1d50cb935b668e8d311a2e06046974d1da7ba34740c18d6ca7bb06140bf8d1aa7b74f146ef53d98e3e0b3a9ebc06900c64f566a583dd1a814f4e034806500c635a41ee8d5ea7a301a40318d9507ba36329e7c3b71c114f362ea856a9c7b174471e53cb863a0afc1b553af80ca018c9d753c9876e377a9e3c131025a485a9e2c3df07d6437a9e1c5d90d054f0608a848aa77f192c8d253bd80ce01949ddc14f02ae3db29dccc3705994ede9b082cc9feb3e146d3814b1fe94ed67c9814b1ffd2406033806500c624046a981551d6524060338063029e052469a48ed91da082c43748739202082c43953b39bca05346ac53afa75a4ebc69d806500c64ec60a28d58a75f01949d680631b114eb69d6814b02a23ae29d6cee5028e3dc209bc20d0d9e04da9d5cd63028a35129d4c01f0026048a806c14b20194e9e3a287fe9bb308746ec53a58e3a0b3a75fc14b02a23afa7dcc3e51f714e8e2be8d34a7431a0c28a83aa9b3708946cd539f9b0a08946c3539d844e08bc7fc485383de07cc429539b8a1e1a0a9ccc06700c63bd476f82271a613cb67968d39044e3c429cbc223043e40da9cac06900ce17a42cd53938a8616628e7c67b239d4e460dd813ca71f143c0d1538d86de0f541dd538b8a2a12629b9c04526e548060259200a007400c111900099bf0a9466f5389817a02ec34b85f4a70f0df4211538581e6060c0b453838c9e1a6a9c0c4ef23b94dfe0f18212a6fb06bc07b8136a6f70a2c106537980aa0eb41d8849508154dce0748072a6e3090c383873f0bc54dbe190819f232a03ec8ee535988a20e2c20e53518f9e1ee42de534b8f721e429a3c7b30e354d0e08881151359205e0888115102d4d067818f09094a3ac2996c64723494c9e2f4864d0d314c7631a8656a5db011c8fb519f87263d9c2438607214f15847cad361059d3d9e3c18f238e4a0b42764c39319ab14fc2ad49158c0a4d02483c5130a6923fe327833b0d3923663198656919b19fc33e819f10db33540ce48658a8615aa42fc56d0ad6015c976485b873a0e9401840b3802e02ca426c5d103e20ac413040af80a202ba424cdb120ea0f6483b483984164202402d33302ed12ae3c284ac82ef21ac99b84ab1ef605dc41c884d100a199442d885e900b20140428025002a021c264811f1092044c9a5485b8186030405f86490c8e216c2fa834f10ca177419990dc907321ac7bd93371072207c417823d011204d47ca483990d64cdc41c8163010e0214726809701122364466823d026a3d9a41cc86b1ef64cdc41c886d047a022c0438915120e4cec28584f709f223cc28b8463233d21b6012801511fe144408f8e5c90730c9441c8f7b10d923fe06080bf01120c54399877f214a0d3c32393510cca23fc26488e71d07141c089934482ef3dec0bb886b10c620cc46f80971d0608f449e4e83810a02247414e47864a1cb6326872c9c8709647414e3d83e2158a47dc5cb2685220e4418e47084a390a441c42908563eba43bc28b0ebd21d6323866290e31924331486d804a005408e8e6090a30dd490b48398182201e01382128b830aac13044ab907221ac2558f7b100e058c2e0883889573dec4038025002a21dc99d850b023e3b220bbc86b266e022c04388511ef605dc993880711f621c4283886d10ee142c9a884f709f221d4441851708c618643118637096a4d1c3f387a10f12) (ReplayFast.packedGroup 6 0x176c15585fa9e473c8c3d654af922a4daaa2fd45f12fd52b619793d8a957045c8de54a98b9617245c754a78f02122a8e9d1d30cad52961be91690839528e0f9889aa943167c32c549f8c9e1a72a4ec3950b9e4baaa4dc383089a1072a4cc4070096102aa4bc4510be9525623384651791524e31e91e0a92314fc2e49350a91f058c4c7548d9f6a196aa45c63d0a32478291fc7330c6648fa964c4b12591522619392b09183125c4604885892e2212a43c32f256152160b1831aa90700ac016824d019e108a9b4c0cb019a4da2a40c1bd069551fe016801b024551f608682cea8f70454167522b8b9248aaa3cc311196d51de31f832f0d1951d61c58422a8cf150431a92b328cd51ce0f28314a8e30cb494091a7062951be3c087aa8e231f9c96f878b0e2107a60f481db0ad94da6126802f08451fee9b487faa8db12d425f8b42a8d747043465469a52a1972a33c7d70cb151963eb865ca8c7150c3248592a8c31c6c166545f84160b728d8c13523613ed69f387d68f873ed43e1542fa2b210228edc46523b550660899282a823006c101540588a217f29f7c31b03ca0b323fac7f50cb54e761db85808b8b15042ee85c4a723150432086a8a7031efc3db85c2a3b7045c31b91daa5634ac4896536f83f615c29b4c7d925014d8e3d087d725014d6e39c831aa6ab0cb492553098c66450296cd19d05a5203e24b880ea58f3d9c24552a5892e22ba92bc2a30bf547c6323869ca39f03ec09250b198a61a3281ac6332499400e64f865c9ffb18dc9264ce78612339a7eec51326dd23be31f88ee9f9b19dc8e74fcba73a400a7d5d35b26a920e62d388388fdb06dc8f840e181c21fb2764c5c91f95325e0428c969d4f00eca0246a580be1a92752c3e527dd0f8e1f18faa9d1b17247644c7981b631e23f2c0e50fc91f8e22087e28fb701843ed4e738a224d8a6d2c439285d337e0df941c993700e4a084c958b924c22649c1c119bd322e080939099130cbc8e14c2b838a30aa4fec4ff258d1f1607587c48ea701fc3358083192a45f4649808119162b0c64487531936187430a9256922719ac0bc802d2426033421181bd007d23f6062806300d21c0c33580c90cd223f4296873c91e306fc9c048d18ba64da242ec1bf13f91eee03e8081105a200c96c88248edb491c20e846f06fa1272388c60709cd081610285978cfa14d2102c8d10cfa171c03f808300fa020428b820510ba175449081f704be1c34384871123361e2c3b684e5086a244c1c6839511e211bca2f42058a2e171c03e8081040a165c6d281eb0cde4a943dd4da58106020403e8e85206a369449590b1008a08b46e54da58102020c81a807d1d0a175c8518e7301d23692739c07d0102020c7429241008a36961148dca8b2f175c2cb80bb0491165e2eb8a07040a17546d2859703fe39ca2cbc07f00fa020c72a81bf140e50642fb82971d4a3a9c123857b004207a41a48cfd08a6165a739c07d010639cca0c821d1d19375e22b82a301a13696503924100320114027804d048e0a5c0418fcd1bae3694111903c9baf087410f8dd69f9b3c647fe81511b7108162ea85d700fe01f4040844f083a491c017801b09e208141258e4b1f9a490449580e91fba08a46b952578afe16741a4483f88a6486a3ddc8d10cfa171c03f808300fa175c2ea885524ae1edc3dd87d90eda1e4c21a84e5071a0e541c8884f108e20fc23784990996212c898886090bb175c42e545f893a0434169545d898e14c2a2dc663234a16542c982a505ca114c90d856f11af076410948d18baa235c46852d9a4ae07dc95287bc91af175c2e3807d0102210c0fb88d704be4b6492b5459822a4d12a2bc4c90ed151562378858a8a70cec9c154518b4607c42e8889aa89f0a6410c544d8b4607c42e8944b8466226ca24c7a50df5511e015801704054f8614c80eb27c151160ec8216a63b1f7c98e54438c4a1662a20c62705fd4dee0ea937aa87f014c0924e6b89fe39aaa1ed0f121f216e48544fcb872a4c22735c5070a0a267272cce591cd63f2aa1dc511093550e632086370c7a301a8fcc51923f14fde1ef9402a2ef19442a185929f6b3ed48bb47c39f6a38543e18e169f6b3ed49fb5437977e0e545ca538182124e0264bc06301d2325a13cc0e904f1455e0239156a86b142c23784f4a86706fc09351d98a064762a18c54b006150be1b88425082d281e0f08a06a85b010c1f48559073144be1a5912f068950ae0809204a85307bc0f98952a84f175c16252f38a264bcaa12c28701ce453295fc3e70862036c21d836f257e453c9c652bf87ce10c401e80db096e0e5c95f8458a8430dbc21d8431007a45fc34386bb026648bc1dd53e580ee47dc05e93d380360f1a7dcc5cf0ab5125e24b8fb900ca018c9e98d629f734f9424b806507be3ee29e8c4ff08ce120a24bd3d1092e018ca1081471b21508e1af8600a843051424b541f8d1644d432d53d1892e05149f283df27a150762788174a83707f42b8540f8bca0d7ca07541980fa020c73f54178efa120aa0ac4790c5139660c2817f1cb1504e6128682a807500c1f583f1223930fe1348c3ea81b02dc0099240a7cb125ca069413021a4f9261fc013187d504ea068151092d50460c294108d4b02040ea86a4a823035c04d540f8d0a0d32a06c06300d2125c032940b9abe05146c65409a34a)) (q (ReplayFast.packedGroup 6 0x41b49cb8dd0ac4701540914a6186662982b10c51318c9587e16482faac1b583483682271ba1587628784f2ac370b341969472ac332294b0bc5a7113147068e094768e3f1c7c166548b8a02522ab0ac63716fd3f7606880a31fb9584e23b84f4aa9b0c44aa656118c6a2f7ab07c32718ed5836112822f1b614dde25a9376ac17144c34147fb8ff64f8ab04ca370976283aa80d50109825822a80cba909762ceaa72d4e52a015806b008af0ac07130cb015609896e2d1ab03c47508395816229840aabfb130cafe5603897a2ba2afcd5f9098212dc5a25601896e2bf2964c639259157fe26184bd145557f625e8ba4a8db51b459b84b9174957ee56484b915d157e65d384bb167157de80c82ccabeb2b2c09a8a5cabe7102ca4c9158abe32ca42808b4cabdf534c53a55ed83ee4a5a48ec91d09f157ae29f85bcabd310545be55e789fe141454255e589fe14145c255e38a2e241aaf0c50124991abe357912cab9f0e54ae755df860e198aaeecb1b08b951bea3793d0abb7133429c55d98c965312abad5750fcd575e9d3868cabab34043b855d38c925312ae8d5d109fe14045b855d1976214145c355cf87262caaae6c3910b5e38f2ae3c5250d3d53ce23394f28d6b145c35a534ba69644ea982d5c72609572e0fb9510ab9346641b555c78962545c24d55498a025522ae2d3b70ab950c62a4943098cf015c63355c38eee1bc28a0c53f0b9245023fac6330fe94ffe9ff855c895712ac3ea52c983ee17449dc846303ee18e416687210e4a1ea43f085612592196aae0d3b7192945062d69140ab7f17442e48a56ab7b4d2c91555bb9472289494c55b98b3e482444d55b796361162adac0e708b556ce2f485f8ab631d1c35b53ff8f524ffa8e8c63923a156be2e885c914654cf699e8488ab5b55d438d546fa8de3252614cc290f45549e1679527095949f631e84690a3249f434755ab860e21d2ad4c6450f7d569e0ae819cab4b18f434551c1a3820b32ad1c08d033d568629f85beab3f07cc9a9559d8e261eb29a9d3b726a55126a248234ab370a8c8da559992060b3aacbd34b0b7956562d0889aab27466ca955591822a46f2ac7c135147156363239302944b52ec512558b952a04d45d055898c02561e65d8408ab0b3bb41034563872a4f44a3785629d93459c7645583833a067cac0c04d024555fe153937eaafb0454a6f557b8ad655e602b81fca26f44dc32d545b8a86516aabbc44f248d55d63c584e2aae7216c2b551e580ae47941d555718c762d02ab7c02b005e11e2a66c11529991a2e3d087f90d1555b6227841ca3130e3c8c4546983de51a2a61c517298555ae2f785f8aad30a9c10955678986290294cc637253155962ea93eaaac7145c9935561871a557e2ea8572aabb55742e985cb13e1557654585cd13c9556eaad85d30b9628caaadcb6f0b9a286aaacc019005e0eaaaabd24d0c0a4baa916c62d0a8648b2aaac5a72aa94c763c0931caaab16c459a55538c7218d454b555185620d52aa7c6330c7218d455f554d827a0be20d0c087010a0682aa5c6390c6e298aaa4c7e70f1644eaaa3c501260955161be841caa8718cc9b54a5994b2172c2e68a2894b329642e98b9aaa8355042e585cd144d550652b85d3173154fe258849eaa5f118ca97553d8c6e12e4926553b8baa3192a9cc619091a4692a9bc51927c554d610795338b321654a98c455078d54bea3e849caa5b07ac922552b83de0b32a94c5430add549e38e8786aa4b0df42104fb59f6a1972a91d361113554862e88f68aa3f273c2e88956aa3b11a4270551583ee5452a56c111039652b2a8dc2990bf55466328854b0c51545e08691bca21718cc31b8bd087c30fcc1f683e1221554563e6950da3361e9c168950d0ac1544e286846f09324ba41be8055075952e62ea94b8a9b71504a6d55119e463252a87c5c90b9a254aa86c38d021a1272a85c4510bfd542602b80530939506e2ea941aaa0f0cbc8a45505975a14045b655038baa17e2a80cbb30a022dcaa7fc5cb0b922daaa7ec5d5248e10842289265283553ee3e6919b059a0b3c0fb9342a9f31abc32c54f78bf2509c2ff54f5865e31da89fc5c9227e3352a79c469174d53c63d49450a9df17443d054ed88ca2f3a2cbc5970bf153ae2eb85f8a9d313fc2828b80a9cf459c66a47578f3a1d5a2a9c5532289539627f85051711538e31a924ca9c3119c97551d1a5664742972c39525c945060f89140a80b50149234a41822a52ba4f9c9f3026a2902a4bd28b292d4f9e3eb811127cd537e99f848aa94f529c3d554dd8032303aa6dc3b70b4a12e432d87dd0f621602a6cc4b12659535e32186a8a73b15042ee939ca9ab07cc0368d32a5174a2c30052a1a54218023a1c65105fd1b4e3a186d302b51fa6a6787e8a9a707dca68d2952259533e3c09458a99b4cfca2c54cb89624932a64c6470d314d462ed9350a973506ca5c54c78c8e531626691a4a9871a642ed85bca94318d4a5054bd88ca12123e7c7cf0f7252f2a60d3eb0b3617fc8bb91eea97352e420e54bf83ee0b4aa5dc5c92975506e017801b283552e606780bd297152f62a085dd0b79293e0fb809704bd289652785d10b9e2892527ca4f0ba62e32a5dc5cd0b96288292bc247052e495aa5cc2c52809506e1c5837d283552de08b94aea96b26cc2848b70a9672b642848976a963) (q (ReplayFast.packedGroup 6 0x29ec54c8aa508ca5b4c29a890723e2142cb5b896d064a2abc3bd816324920c5ab69cabb09922a645528521155e5b4627f94ccad9f171c3e656cd80aa461408f4abb8a7214dc27e850b0a22144c28b8aaf153225b45528469096e044c242877b0f162aeab65c549078d5aae0e596aaad93191c34c82a923e15b1e8c29622ad8b14cc288851302415b0e190960a9577058c2714ab58b56169455a8abb2d831754ad956bf822e0b3a8c4c50523115af68cc95c92d7719fc2fe56b980aa0eaab5bc4fd09060e3c54556b58a4e14d2b59d1d9233b467416756b182224daa95ac5ef25695abe2f780d0ad5b149468456ab8a06119c0898485236e476219ec33f067a0342b54c5210a695666acc8356a5434a842fc4de59e7237940a38f9cad4f014402a8198ad4b021c04584f8ac3b0f8c6ff961d1c2d5a8e0749240ad4315141cf856a919f13fc28288ce8d4b1a942b954e189fe5382b4fcad10bba2b4a6abc151028a355ab4ec6250c2e0bf2b4dc4bd098a22cab4cc58f0c515a5e18f9194ad2b07141a556938ca21662b48c46f08e64772b45c421007d508e2a381f90ad9504e5618f770b2907a60f4824c9eef17b41264193a8460c447bb83210326175431685132d1607ec8fb9412ad1f068c0cf80fb25f92c7616491dc958b2b1458e568da48e00fab45c5d52d1258462a395e8a87350e4b08568984fa09fc15c824cad0b144c29c546b865a51ac16656758a2649d2216c42d0b8557ee48e9434a97308f412d53b18b4e2d028f2d5fb096a12fc5654f778baa5a149f5940100ae150c31685132846064ca5c91e503fa0e7c0ec8f772a66186432883092cea13e40ca893123ee4eb69d68d89276234eab3ad4232d0a50042ea862d0326144cb3a8f76ad0f18cc94a865aaceb452c2f596749eef3ddcb055685a8465a0e2ea85f92cae18021fec06d07f95a0611e952b2cff4d1c2df567d82ba5992b3ac5d50c024844b3a567b8a2e50d2b3ccc6b2cef054411a56758a5a14d2994c1ef265159ce1288354ace307bc3f7566f873e11c424e566d86aa0b34b35c251062959a611b8314aaa30cb49945031865a5542721d09d1c8640c2b33d50b0bfd59961968316acc701248fb5661816a0304162561382de584ab2fc2970491506ea0d841caaf7033cabd565d847a0c52b2dc5d5280247949f55659809647da96bd0b51d1e0964820521181964842629cc5325ad595ea858cb4abd317542b6557b817a0b12a11c1930baa18b418f85132c16067c0d1942318864ab263cc03d18f1508e316831f0d0618747bb8571063e067c0d196550f95077631281dd2af54bbe0de91dca52308f49f752258056489292ecbcf2bd22f82914c0570ad53dde47e819f0346021cb2a80fb1886015401f837d00613b06210854506fa15c23e2c7c51de2351c0a58ec09b270afc13f47c58e2a35940a88f768e2b05140a38d9284d70c349e5419384d60c7c9b985d50c5a064c28a86830c3a19ac38a857100a253f401f87c506be488e92e86f4a43b125429c47c5a7961f14920471584d618b42ea831f03261454341871524461f1490e522384d60d7c97c521d809e4f2c92047158c5a175418f85150d0619aca7e803e832717540c9955f00a21a961d585450ad9064e135831f06a24dcc2ea862d009e4a44289960b0e2a1b1461286f328021a94040819309b6069c18692fd005603e40fe86c3049e0afc02e86f506ce0a0c911921d066e48a238ad2ef063e17543168683184a508c01f46a5a522013c18f83510baa18b4341866b0e02309437985bb0082595c0fe824f057e53f437a803f0e0a0a0c63d83710dae0674911920d056a03c43528714acaf0c7c0ce9655805e00ac33591dd241a0334b29cccb007d457617f915d05f5594630f8682a9e7188c27c44dd8e624acc26e8316847708ec90b4911854a0852135c26b12221754a79804f03fa151c2b55631855217d296dc63f25b52b161938ac486af0cb41ab5329a6525542809d0131b1109ae48894010baa18b419096510a26582c30e866b0ae2108413596310bf958761eb8e06a9e72444aaf51698a1e11dc0b7891d0a1e587427a841d02de45a2a76d4f329da2ec2609c2cd18264b6ab28c5d50a8a24442b5564782da13d2994d3570e81323631993292585244602880850baa18b448893eb0a26591c19080a303f209ac13896510bf623f4646839f0bda00c4068811902d55946977862d064209c48c2803f241a560ab27c23d2c35593630c9532ac971944b1a862894db0cb4536564996e6172c5e256478c024a2c93951ed865a47b2b22c5d304c14e5e2d38b5e9ba337446ce93972049590e1968af0ac830bfcb1fc1050c51314e05d80b9069524460288c5312224be2b1ec3dd07ee377ab1dd54f249958d6163963aac63507c341550b817602f42fa4dd1ac623742629cc5304d658d4a859544ac770b24018563598a609ac19085d50c5a58d2b1cc5f50bfd58de1538214ac6b582c2fd941fa37e00fa89bc633226d3fa6859910906263fa29d0c633283d29b61998a6c98a701449d0416b82d6067218cc32d0d1e314c18c563394d617745345631845208746d853a186421754316856d0c3a15149d05601ac065802b17cde9216e088c840562d88d214648e4562ba01e37a40a58fa0ac53145489580310232126ab13c62705f5589619683149ba3) (ReplayFast.packedGroup 6 0x7bc4f646ef900e0342374c6e927650386288921d01c11bae37581571f091bae6d3814d1aa11ba60ab814b1f390bb610c821505da078a351c31f033d12ae0f3824681c3144429c84ab02a6035cb9480e1011a5a5c01c8351028a1bac378807d0f0e20fc3c48c8b2e5a4a7c01586a3034e073437486ef0dce1b6435c817b2de2026c04c84d1049e174c256878d1bc610a46f0478d8a020b5403e82e705d620347068df308221e32406c07d0852380c6f8843b0f1b0c4c3c6875f066a40d4418478d85020a441238dac8d4735ec6ba8d7f00c210ec17382eb1aee35c40d582910d451e2606b83511ac6357c21d8789034e35343c68d610852577464d478d889e4fd23c4c03901ae073437486d90d72026c2148d61089e4e1c26884f1270a35323c3c5110a691bc628884c9238e14ccb9681531ac91bae0a884abae5203842888539098e1324255806d0a225ca40708539098e132425585351a8a20fc9ea44ab8a6a14e441f84b10a2e0234b4b80d706a2262c4ca84ab1a8a350421d86eb1a5a06a40e68cf30de11bae41f8d410876035c645929f1a5e03c40d381cd0dd21bc436c877702d2116426884291a8612b62279386895718dc40680d700fa00d40a584ab039a1bac37486e7245e1ae404d89f3132e2aec4c684690a0212b43c387890f1a1f7ca8e86570852104420985a7077a3d424f9c6370fea4e8496182950faa1d7c3c28449095d12ae31b81ab0fea265c55d898d08d212aa489c14d1a5916ee0a58ec28a9b0eb4016811c86b7244c26d41c9aa2613e20c3c6390c6e29ca070d7290a2218bc29c84c70992125407081870392175c50b809716550726b9485110a7214d441f849503020614b9a8c8b1d7a35046a283dd1a95061e0c285bb0a7214d441f818102fa035c03e868322e2061cb9a81bf1916484c26884f103925ccc75e836106b635046a28d431a7234f4030843b06ea10a41438d0a830f06140c08a172e660b3c1b0871b24920c6c129972e81c35ca40c285110a7212542dd848d0992131c29a883f0c5e5cc4070868322e2061c0c285bb02fa06fc645921302e62aec2788017005a041c1d6854d1d9635046a28d2d1a8627cc214922d16fe0edc5cb4ecb830a3af675f83df0acb052c75e454d9432025c5964187830a060406b808d00fa0d447698ed71d9a018421d836106b63b2c7278287035632e495396e506690386b9885110a7212542468535030a061c0c0817d2e52023431794cb15761494b9b9733039216ec41f8ed31dae34bcb95929f2e5a00ac01681030676193c175862928ea393c76385650a9a3b54148857501c1532e2888539092a131ca658637168e16c40368d4aa997171c28894cb0a715ce600b9726ae6f149c55d9212ae6b3b4c76b83df1a5d5cce9d68c8b1d995cc6b9481850a2214e424a85bb096214d428b81870c5e40d42e386832742176c8a5572f9d96322c6ab572d838605026abceb71aae34e2b95cead029634bab94c511009614e426391f693e727cc04b8a8f026a2dfab93c02d07595c960a28e28ae4710c464d942d0e9b1d3435f57218092080c0fe85d90ad507860f0829f04255c7e07c928902855c7646b804901764562b8dc04702455c662268383040d5c5e1168d34ae2b0f6c22c571386fa55b2b88c05d00be0b720cdc5d703355c3e62c8366ae1b142c29084f4ae170a9c10c53a5822a4e92b84c51f0a61571692286032b895c1e08b8507295d1986b838661144e169c2d68a2314421754ab295b303d65a1c5145707943a198451384b9096a282450d85a70b5a288cb548a20a31b10e422d4661943a1984b83918d2bb227928c6c6612e0e1334a62932d231a28a2b83ca090b5216bc511965b1441463632286611436185c3248a230b46082c51085d50ada07ac08a82d10e361c9c19982d88cc313248d28649144616a450484cb0ed2198451186190c2e168c8c68a20ae0b150cab2940123ce5c0e02b9533041e07f2a2ec51128b95c0631184f509f20e2cab656ed8cd65bb23cbc51b02d21b643cb56ff8d0214d2b7ec50926c54ab618e92acadf7142480156cf896a5b3c9614c138c7e304ab7cc57f0af643aa7e1c63f1f86470ab7bcbff0b9e2e62b7ac42528594e3621d84a527195bce220837507755bc607981a702d1313e0db8c4e89030dbc1ea8481072d3ade0a8814b1d6d5bbe19d830caddb143c6324f8582963e12b75c5d722e55ba631b936aadcf176443256e585aa0c32b71c15d062d403619383169f3f3e7c8068de6adc30c94aa656df892e22c2b6ec3250fe912ae25593d687b30f6488956db8a2a464ab6cc50709155b5e0a381451b295b5638e86a90f4213f4a9756d39d6601940318ec3044e34b2b68c32705b149962eb9264ad9f1f5c3be9186ad6f1944b4986250605501ea038570ad531754b09c3a110c957ae15195a183ce0932aaec5912c6d54f62e495eaa8b71724ad054238cd24bda66ac5c919a9325e0e28c969d4f036475354218a1e584a9e3c5d928452b0602e9420956b01749e342bd8c92516a15bc2bd056e0342557c5010f991dee55d8aaf0ef62b04b548a990a2214d429c8aa50a2e12c42638a7b156a54f42808a8aaa7b1e3c23484e302c625b4b5b83212aba54f2b5bc62f0cd25b3c3414ab58c6e1f6455a8656ad532aec55796d115492aee28596a88ef72aec25884cd0992))))) (q (q (q (ReplayFast.packedGroup 6 0x36ca3cccd9b1b2d179e049886b017e009400a80270bce1d5c2be887b0286080c3ed8135044235423abc0c1018617d406080270436022c6dc80890ead179e06080270436022c04487990bce36e43abc7631b8215e449645e78d0a02fc0458025011215f448f887b0fb6050c2d781351aaa35846b5828b08820dd42dc85e70eae46a23edc57d12091e663cc857d123e24142be887b017e022c0428025028616bc09a8d191ac211041ba83bd245e1dcc6b180db0852116a3ccc025017e0304013821b0f32050c6a947998182009c10d80871ae202246d68685083636f434b851d862636ca20dc0871ae206bc0458db906ea11040148015094e137c28e8799245e0eec1e883d7075a36d21e0c0c1004e086c05f80250782191c4998143121615f42bc8d531b82129c3498dbc87830304013821b017e0d3c1e0887f125a25042be83331b650f0699b80c1004e086c06180890bea0f0420d87630afa21ec19989368ec736b42dc8dc0883737142dc8df687830304013821b011637c46b08db91a720b5c43d409388361d8c1e080931a4e21ac06080bf069e1f6c8e5834a8fb7022c48c893d1216129c7078765882a237a20dc0931a4e022c043850b09f2186431185991af65ccc33189270b5e23121e0c57510d6022c0428029002a0f0420d8d191ac21d8c268933b0eca3574b9983ae8ecb0dd422083d70856340c1de47639a4e363220dc0931a4e030c05f808b004a021c0a1852d05ea142ca79969287830f0405f802502790f062ba886b011602140148015010e353468c8d671ac2137c22381b306ea106c20b87630eca48bc36d83c1077a4e1425083d107ae34b46b28d5d092a0eba20dc08b1ac2021468c84291ac5024e693886b0112021c6f08d5b266e106c04987db1a9a0c4c6aa4cc780c2036c6634ab5a45e0ef2049c41b1b1a4cec55a80890116372c0428d2100520054ae983af0126371a55acd8d2676022c0428029002a021c1898d1b1afa574c1d78d7901273a9404947db8836022404387db1b020c4c6e647db8116022404387db1afa0c4c6e547db8aea021404387db156a0c4c68d47db8fb61d543cd916b094e111c0da8089010e35cc26f937d0666147255ac5750fb648bc22381b500c201ec043828d011e48cc06d8d7e8837022c6f880851a46192401480152ba635d41d78ea51bda024e21588ac811f06bc07b83750882129c26f87ed0fb6106c3a886d91a0205a420b823f0482023c0498ab49ab7192433191cb1ab6370c00a802704060224043832d1b16225a6e1c015004e080c04480871252362e0f98dc29ab700540138203011202146cf80c1016a009400a8221045636cc6e982eb058a509c6ad827d1b160514190811d1a79378649380150112009c043820303e6367c6e1cd6f06263662693c72d1a4e21d449e808b0112370c6f085e90b7237aa693c5e90182009c90f859a90d75cbc4358d271279363606180bf0a5935ee06080bf2415349e0458e03124e5ccc46f9737118a0e446fc486b8c92198c0438d7b010a349c06080b5002a0224013886b2396080c6d18def04ea509c13e8d8d064206040f988269bdf59841158dd490d721ac0448dc9010e35ec06080bf062637bab9dc5a3124d5cde014801511be0ec420a9735a6762462b99c029002a102c7ce8408ae63382c2bd8db6ae5f030400a8027042a36dc11082031b455cae0448dc90116380c70585b9127a518c49653f1a7e20b42165c02f005a0b2ab94c5d718c95bc628a831f28455b962e585090f41567e2e4959e9f2b3e5466a56d18cda3f062d68fc0ad4719a4341536f8bb20e9c9b7564181d602a2aebc32d2bae0d5ab13c5cf2b8957760e882cca6ff173c5b34c158c7249125d3d37f02aa054c0868ba70c5630541888cea982b5a5c6438c14aa27327ca504ff78ba23fda904d2090ab52e9e3178ba7098604444d454e78a7a3efaa65cb39022e2652a3ac5c929cd2e9e315862f174e045c4df53f5822a26ca9eac10d0cf219ec31781a112194dfe08a862b0c5e4dfc5d353b38bda17ea9bfc62d0c5e16b45d0448180821202953c6510605487611e831aa34307cc94b5143ae16513c2fd47afa1023e8416b90da8b07190c105952b0b061ebc38d5123814609fa88cc5072379426631783212285425e0f893eca0e30d0c09e44ed871213b4211502d85f60bfc0e0964102793fde0fb95c49f8b0a94172937e9f8307ccae24fb98bb215b215ed1b5057a53226eccfb91bb236a27dccfb90446087c81f4fb9a05a08a48384f9d8762131c1d64f87845608746df4f859fee3e1c0a58da89ea318bc335850d0d053bc6285851302e93b6633e868104f53b4602296a2985313fc233853f072a3ee420a8c289d9b015424c4e63a30e11948d04c0b86660c523c6c46918151e2673187890f193b2e07d80ff09e93af628a849c9cc706143c64e5f830a05fc7244e51a1a615f48394e4d97ba12dc5df4b178c32589a534cb17066629a2151c2a304993836321820b2da137ce19e869c9aef0e447dc4d75899246926afcd39212e445c2bf91229a7334e48498579213134e62be857b2231342e685818302fe398a685ce51030a3f12406c80d1c5d201e4038e22972f006c0394b7f9c6a3b640c08ef093e73b440c08ee8901b3bac0c08ed2900f3b1c0c08ede8f1b397c0bf8e4c8f13060c7e046f183e6) (ReplayFast.packedGroup 6 0x35411f8273121a3c3c76f83131e2a052c1738eb284e7089c00e864b034202d40608231011e4d9433180df1a220054012811d284e31948d280270112021413e820301aa08fc9c980872676132c48f880d02c60f9445a423f810e3ef40a88ec681ab00540128d11023a0304045808500f6009c043821505d60b942ba94010922243411f80d51c3a3b547678ed71da63ab42208375036a0a3466340d5847e0c4c06a423f81123b840a58eb481ab3b9c0a58eba811f00740d080b501820b14116822f00b6022c042807b002a0224013808703fa023c81b903d1f9e40ec736902f042a0bac172844106ea0f9406a85751efe40e41de81af051a48d2118c22d045e007432581a1018202d400a8089004e021c3318231058a07f40478fcf205e0b9418990388463192c331822f044e0c84118826904e608bc11f8015004a04740e581111dc509ce00a8025023a0214043880b0222201c77182eb1d6d08c600a8025023a08b404280870462202c120c11126ba3b12118c22d046208fe03694c5102108c600a8025023a072c0888edc803b00740d08306811f030405a8015004e0b140fe8160803b007405f80c3016a0304377808b010a01ec0128089010e21d443886630fb6050c29685f5044e41a483f8f8920f239e47e99077210615e404741a1a39620120b0c227045e08b4811412b82563dec49e8093044e016c06180c1017e007405a808b010a01ec0448087115205843778881266e0d14193906b1faa39ec8448f8b210e090411f80d5006a06bc07b844110a10586454812b127a024c117822700b6030405a808b010a01ec044802702c206841628863047a419c85190a11d02427c10a83e508820dd406a832b065215d491841a181be030405a8085002a02240138fcd0342509cb6141a186424d920b0c12b127a024c117822701be0214044802702c20c841188ed904ea09ec0d085d9241d08c61908085002a02240138fcd018202d4a13960a82c3030405a8089058a218c11e906705ca4272095c833127a024c116822f044e0304013812b042a084c32881612666218c0d9c5cd29720c04386416191520b3438d871d0f1649243a0816103660c5c9aa8325128a3f8c34e890b1232145c281846909c506ce189835482c3586c9f7894502c63f8c48c412b906605840d9812b010a009404480871fa239d48108183255e3c3a0d9c08b010a0094043902b1cfe3f640c192af1e3105860428025010e39f47eb902903064abc78b412b8b6e024c0d98085010e04ac73b8e490626058c73d891906be4cec45488f70a0e4522095c3750882090411e823f00b602fc03d8025010e035401a816104621a1c04e86bb0d4e04ac09e8f648463021c2148fda82c3057c0b092168367016c045808500f6022404390791cf23f4c83b906901aa00d40af816108820dd411f8241242d024e060802701260f04118821504e624cc68c8093078208c40d982731266175449e802701820854316808b010a02240438937125a08f41128f8711be218c36b8db90a3a105476c93330ec636ccb61891912521a5c27b42738baa009400a91cb0c9609cc8d28757010a009400a8027010e066440087cb024612542b9489d88521b0243dc57d1c1506ce11883c1018202d401280150366472c3258273058a20043abc11d10f620ac44e81110ead21ee00a8025023a009c06082151a36531448f4801864234420d9c87b062224f4155823110f622a40608941047e24cc2d48801004e085404381b320ee3f84110831318ed06ce06180c10116021403d80870af215f473c90791fa6420c22083130bea394483d869701b610a483f81b30d81346e04280871a3a4e8c4064d19816a021404387f7033220cc406857d266a201c0bf8d038306396a4a0c2311266009c0608215016a02140448087126e1fdc72e8199106521ee1188933127a009c0608215016a0054044933310c608f48ac89368463024cab281eb078245dc2a1969310f60aac104823126ae1bea43dc2730ca2030405f8085004a022404385d5280255942f481eb26724ccc13d834b0cea0c844948663255e0b84916953910f524a606080bf069602144a288a910660cb49aa8d2303021c7a43dc90d1a7a34dc1898d2e8783024c49483c1269e18b406180c1017e007405a86ef27261924326893d11be21ec2ea88052aca172c08682c504d21a0c27e91bc926f37242be8dac8eaf072c69843c1900a024c13980c3018224dcaef8647078217d43ab972a926f0c2406080bf068a009c10d8881115224cc1938e50901b394c406492d9baa15f46d74929a5f2024a3abc0c1018617d4013821b2e6215f43ab491f905616a44084897818202fc0bb834490ff186ca21487b9102030405f8085010e0d3c99b81991cc220ca435ce210ab238b23edc08b010e18642f3c50b09f1024e139809288375cd447b4273816a00548ac40938fb6179c049886b04e6106cb9d451d8112021c6d683131ae1106e2bc857d01820224013808710ea08546d68d711b82147434282e70d2e354c20d8dbc84e7030400a8089004e021c48f89332396227410a820303e60b346b78d991b2e1c74189822504e51f6e2f38093018202fc3ed8933126e472c1a5889d065a030400a8027042a080c6d982211b3d1f6e2f3809310d615f42d180c1017e009c493892923960d2c44b832d042a)) (q (ReplayFast.packedGroup 6 0x178c2f285b90d0a1a247188e370a5a13c41898e1c801306d402e82d7000e48cc38b9251001a0832003c007001204da6d9c1a90356386c17a8e2a9b5f38e405e80b9017602d46ce8d171b12367e1158e269b3b08b471c4d9b820658fa615c35f1855366621e914c9b2f38a463d8e209b2b03b42018d8d8c0219f429c4d8b803a38e26c4c06301da03426c0c4f123fd35fe0d582870ebd35f6040828d246535ee1c0928e9a0f0ef48d485750afa38ec7118d072c6d35e607383d30ee631ca6b9c3d31c5a012c1e891f69ae315f471c4d6f81da389c1158e389acf039c22f4d6585d638a26b1d4dd00e5356e147937089db113c2764d5585ca38a2679c2251c711c660718e1e856b38e4005c43b00c20f74112822b1c52388c7108c7b1c3e38ac0d582b52352002ca1242b58e3235541158e211c52387c1128e2318f638ac0d580e705120ad4127843b00c248bc919808119e53556112822b1c52388c7108c7b1c3e0d4c7154d4da4de0efa679ca071c491c661ee80e7087633cc38c4d3d9c72088465d8e209a734b3c18b4d37933e2e045b596ab15bd28a62e885cf14511e263c48fe4957f0cb45874a6994d20c9c55f4d2f95720c9c5884d27865a0ccc5334d23865a29a2562d00b1b12053c7b84a6d94da2b12690c14f02aa055c7574d1d95e2045c4c14d1b822204544a64d198a1e591a49bd3071e9924b64968f55085638ca496c431084a38c2494c353206d247e48f902f050e40ca48fc283051a40e2022c62b057e0c446538929057e24b448f8d19057e24a433d82c10572175c49b8019008a085413e8f770bf134660248d18928311544a04d198c5a320a4a0d55d0b2200bc103491f9282247c33c929f0a69339e21d83db08bd250631582bf06222502638c01b07912506494891f0c16184c31782bf05fe250463881452e36316a663c019015124a6494862b057e0c441168cea824b01340924cad884a31cc2dc84198ee2340420c4c238c5651e2494c2bf184624a2639c4252319308e48f82bf0c5651e4317815125fa31ca494c62b1251247e31582bf0622308c48f80f918e2052c653491f98460afc315891e98ef18ac6734c738c560c4462d4c23802e0b0415f893696ff11541034a4f8b5a2f724a2c4b5167d25063158309184524de8ac892d8c560c4461149298622329a48fc311194e054462d490d921a4124840821f1bd12436486822704423672486d025045a36c247bc115135d23ceb06962e89d706fc275921291cf3f2c9cf8d9491a307740ff48cf919e3fac1138d82919f08b41108d8491530664191412b9e5a04ac6a582231e391e660838172825704ac1128d3482c3376445481610f31232654e832715e522a66ec822b045a08846d748818b9e293a431c5cf1641214631e95709067173c504482f8b9e1e82415c3df07a63802413c81f0c01208e1f4911a903f03b403b43af803200bc1d7481b80aa03e409148158a0e14245b6480b8b965522400c53f0c724ee23edc63726ed16de08b911886ef44b48d39128865339645bf401d810a009400a8087065213f400e83770b6e06643e5c757024516de9b388230a0220521bbc085010e4cec11f819906ee141c6394377a692206a00ec329003a021404385b70f9622d411f819906ee20423e5c501115916de2d8801c86ef021404381990ca64d9c99d890d2d36133c5bf4329802a02d41bb8087004a16dc0be811d0ec602140888b7f098e01cc05f813d275a46f400e865306524ccc188476389621a9e28885388b6f00742db86a7010a021c3b146a7897a207a2dbc01d010a021c2db86a7033220bc40a85cb0fde538c0f5956510551a9e0128015021a047440086a68b6f021404385b70ec70664400810d0d4d1d5e26385388d4f0ca48de45b7803a16b441343778d4e007400a8025024602140438199121a16dc1bb84c3103516de26188f286ef0ddc72e85b723790dde0458085010e0ddc76a46a7810a021c00a80250246066448686a711e62324377c5cb23791a9ea57801c8d170e849368e728a3b144cb51441b8a22131c97043c1810a0224656432b898e50ea194d34d11a21982139c8cf11ce1404464423fa676009400a8122846310542e5959709c106861fb83f11e9904ae113822f1e21035612b82531df5007600e80c3005203541e395d3040d035600e812b01aa218c0d0823f1152237c118893d0b9608f41398919082a0ca499395b30a2e1754485878d2b7a249a194c8a9018202fc0458089128a0d2c19690aa84e7022c0438fe30a1613dc4a2890b0a2e0cb4a49423f90c6237c044893d010a021c7bd8833012e05dc11e94531c9625140b1823f1231068646f8231034108fe46f8f7b1066025c11883b50116021404480872676142c27b88f71216145c31e823d1d0e3a1421284b71cc508c628285010835068609585e90bb6237c49e89450b96242c31e81a123f224620d0c08b010e142c27b85170d15035646f812b127a172c04580872666175cad9894529d6176c06a933b0a1613dc47b890b0a2e1414ad240d5928a22a42e589190a020cb406a412b803a030c014820681bf186c312859281ab021404491490fde0aac0f582748127191409a9322811f0f94a01401d8126037c06080b5010a009400a8089004e04ac0d0801d0c96089c118808f26ca509c632827d0cc646941018d11023a) (q (ReplayFast.packedGroup 6 0x2c713420d800e38dc0858e1d005a020c71881d1889e04de2788422800f00ac0038e23026e0a943aa80071c46040470d81b70bc638bc253828101e2365c38b80810fd904de6cb8e2b0bc638bc07881011c3604dc62786cd000e388c0db84a700ba0a0438b8d7d1c4a0a7c0e84137800e388c16a81011c3606dc0158217001a084a003c1011c36001c16b820d1c55001e2f18e2f026e38ec2bf81011c3606dc253828101e2365c0038716841b33cc71385e31c5e04dc71d857f041a145c00482d51c520d7c1a694c9061d08362f18e2f0202386c07882970536389471582d70d9e313a09bccf31c4e0a740e881371c3d074601580811b1504de6798e271b2e040470d81b70bc638bc253828101e21c5c0a5972505aa0b5c68b81371c55042e4358e2303ae042c71d81011c360094004829d1b2e370c0858e3b0202386c0d7807f0bc638bc02e8281086e114422b86cb1c6238dc719875906ea129c64983ba8217178c717810b056a389a085c10b10d6388c0808e1b053638ac16b8d9703a1042e6cb886b1c46042c0ebccf31c4d042e0808e1b10d6388c0e88e2905ae38ac2f18e2f089206bc140807f00ba49dc3ce810b0afe0024a0741d18bc638bc22481011c3606bc140807f00ba1b2c3ac92770dee21ac711857f001f0834679800f03a2389c1de8e2107a201b43b08d168217178c717844910d6388c2bf810102ba386c0d7807f00ba0a0407882d50592042c2318d9724ee1b2c38b86f70eb212a4679820d001e07440eb83bd0df238cc03683dd046921ae015886b054a35541094db58d2e3202435ce2b06261fb65618e248f3702f41e345e38202386c00b879b1a2e178c8fb479b82021e6a2f1c4030bc51b3e367937a8e931c5c16a821685ef088c3a441018202387417b87ed1c4e0a6c715829710d51fb66798e231c520bac3f642b5856a38ca6b2c4d1084533366d78e3885ef359471582f71c4633cc7138ccd1c5136be0048225044e389c6c48d169b2f36f47194d8b849a38926b2c1011c3a00ac126886b8626389217bcd6505ed1fb6004814085ef00ac109428190d60a04015821310d60bdc71d82951b690bde435828101e200ac6cb845508ae11447198e2f1c6e38c43f6821b05aa324c17b8e1b094e313c8b696f285ef00ac43582810fda086c61e8c3b020a0bdc17a8e2b2bd6362a649c3df1ae6345a3f6cd970be615d42288e3108ae38dc22a8e2f10d60a04078802b00120934712828d1c560d3c64982d50fda386a6cbc86b0502007c012802b001203441268e25051a38ac6d78d969b8f08546e2c5892d3121ae711828b1c4a0a04015824c883310fc718892d10d616e41b884189b3306b46cc4dc39b1236ca2f2c34d0d0a17926cec1a91c3d362e1468e249a9b38bc6a685791c713536717836f08760f4467ec3bd245e1dcc3f24c339c5a38bc1b7843b00c2022c1e88dbd0012113c6198e3b1c3e102403180ed1b1232c467e829b1c463894715857f03562ad46be4c33889e002414e8c319b121022435cdbd0ea338c4496918c85231154004829d1b16362209bc2a900c60024076835f1b165abc1a6412980120a041448d891c4d02c640f8e26801321ac68b800907a230c471780cd017230ca004ce33001230c471784390ea1002670f886b1a2e002471581c10162386a004ce331b7a35344358d170012387c0948e2300be069414880b11c36070c6cc8e36816330c47178d9d026d00267198dbd186238bc0948e23019a020c03f80b11c6238741c181bb037a06fc70d8e2b1c6e002425183c7080638d26dec0e51c3d35362ba8c311c5e21ac68b8dbd080238e47168d4d186238bcb8c8e330252388c02f81a5019638c4496837108b21dcc3b7874b0ebe5bd414582851c4238949868e269b7b30c471780cd079935360418dbc986338cc0948e2300be06946188e1b038206ec0e18e2b1c3a38dc70f829100fe03946a68d1707be36626a6cdc31c6630c470d81bb1c3a01fc0d281291c46017c70f80e5038238ac14881c31c6e0f446cc4c319c6610ec0948e2300be06946e28e351c3e03946a684a71c6e07140df8e2b1c3a0a4403f9233245e052c68b8dc307a2101471c8c311c5935367198e1f01ca10ec0948e2300be069405c814b1a2e371c71581bd1c3a01fc6e48d4d246648bc1df83d100ed35366e48e331c3e10ec07281291c460a147138dcb07a235326e5ce1f0296207c68b4dc9825235c47114dc79c66387c21d80e50252388c1488d71001137160a68e1e9b8702e403b479b8f36386a6ded7191c6136e633e86009b6b35547154d9d819a02e42018c33a7a601ca094c1291c3602e40658c331a2e456400c8d65042530ce0948e1b019638a46ce82eb11ad04a661981291b671e6c68b4c338172032c109801903b245646ce8d16825302e40948e390066389c1158c331c4136766ce8e209a0f144424e486b9c7238a406582271c461e6c70d82eb1b691e6e0a58e1e8eab0b541094751a93638c23a4d1591a2d0e662278e36806703b48ac8e1b1c3e36cc71c801b00660124025886b1c5a38e471983e901da01dc2f184031c5e10ec1b78d070ea21d543a4879b073224b4ab684211c6e1344253851a9b6b084c015813e801b15d40068e328bc7387c09bc14d1c69003614f8e2501020a6471382a71c76017414080cf0196039c21f86cb0e7e) (ReplayFast.packedGroup 6 0x41c417f4cf389862ea2666c4c5097a130c5974cb18102494a656d225287d324e105813505b9323602a8495230a048a44dcf23113531c63258d74801b0bf417f82a50019313e7fd8f89029636c2621c4c922a908ce37d8232987707cc3f7445b8876116a3a6c03d072e1d3404d4c3383ee4d5a617c17b0b2930ae8cc810a979b07fc10185d725391f2e22b82a9038a1a5c2898c2b010e30ec18f81a301f61f2c5e68c2f0c5e4664b8d80ee985f0aa40e28697069e1f2c5e682a9038a1a5c2898c2b18760c7c0d180fb1886021c22b88f118661a0c3288c2f0c520b7cae447cb98760aa40e286970a2630ac18f87cb034530f626381228f971a5c0e282a90f96472c1a747cb8a26004c07d8697064a145c3e584971182231c3fa84bd116130ee15481c522a130ce34b84572c6130bea1880470bee03ba615c6a306952f3634b81c5055232a47bd834a958b189416482c710b64f324bbc111022a25da55ac53d0c8218222f9c64d0a4a17cc34c49358b3e18d492248f782e605e40df84f2919b37f42148dfa90d7220c7d647ed811a094c72147e39dda0f1a3ced5d325d91d6608888f68eab0c9c1998ad68ea3110c9804749833e01340ce473f8b7e4cbc18a47198b9e172c60041d7863a075a38bd2cb23b105d607d81748df33bb41e546f78b5a2d62374c5d30b9e290a367c5231a31157e0f9855f05a51b3636686cf1b0e087c7fc46cf845208746c246cd9fde360c1118fea8d97175c466438b871610822f2c5cf0b922e122f1c5d7057e18022c7d10b0c6e18d45e5858f2d822f222c7c6371f8217245e6455fa6c2157a254d0db21520c4c7f344a38bae1802250c50713191136016801b0239106608a811113550efe6f283bf1d7205546ac43bf829e052469d4399863e0d921c4c31f02e50e1e64582fc8013019c004436d8dd22b1219ac507022e537a17bc62327990b5e16d84a323850ad61998135097a323214fc23d18150a4625a8290852f0c9489b429188ca0e54282848285031ff4ab2420da74a1f5c89841d78bae3d420daccbb0c0105ee312861705f504de09093ac8253018c202962882170c7c1b3410989be3452058c0e519fd002e0ec931903fe55e4a00400983b235ea003c007001204f400540758b72356a019c1e123de09f2005ce1b001636ca006c1e30429002e00480631c7200740058e3b00ea02c40068e27053a17ac068400d9c6602c403a8575006638bc0058e3b1c720074031800908760f7408482a701a211440068e310ee60dd455a40b180ea15d40198e2f001638ec71c801d00c6001c61e8c3b017603b47138e3308760f740588e230b1e08ac7108e290092235c0ec82e1006237146bd836d071238b41de8e31245e35e2058ce39017a02ec00e8dae80eb38e400e80b11c4601d405d80bd1b5d01d60198e2f1c7202c4711857d001638ec00e8e1f00c600240848e27053a01d471980d11c6210ec1ee845706ea33f471b410999e6388a080c04b22b102c60058e3b054e58dc98a80191c4235bc8ac40338066002c71d80b108aa36541e640339c72002c71d82911c4e164401940b1801638ec1488e2708aa38e400e8063001203441538033844a388a005ce39003a018c003800b0aea15ec2bc8e231c5e4c6c7128e331b7a10fc0588e210092076498a803101760db41bd8383006638b471883d1195902c66b78e39001615d42bc8e2f1c6615ec711931b1c4a0074004803307a210047168419089a32c46cf403380e624d4638400b9c6604047178e390016389c40f80331c6a04047178e390016389c1ee8dbd1c3e1014716800f1a9a48bc71b877318661d42019c0b1069204047178e3907ba36f42248061003a339c3b98777245e0ef41df8375094212947188e371c3600cc22781290d9502c60808e2f1c72002c71380ed07ba36f422485db003a00242cd8cb10162042471684051c6a339c3b9922f077a0efc1ba84a1073238c2084c1011c5e176c2cd80b11c720074004800b1c4e03b465883dd1b7a387c0078d4d245e38dc3b9844f0ea102c671c800b016104062ed810108a6165a080ce39003a018c00381011c4e08941158e231c4201240ec803106f60e1cb9041019c72007400480ed196234f4711407588a20a746c440339c3e00240d681a71c6e360470e400f88760f4c617400d887635cc6b34007805a178c717810b1c3a001c21b8447088201d471b40079b2e040470d8d9d001a388c0198e2b000e0a6c0eb4007841a040470d800d1c46003c71482d5006638ac2f18e2f000e38dc02e828100121b2c39f8d7119e6389c615835f0bca38ea007c007001e38da019c1011c36003471180071c6e0b5c007c033001e38ec22b800d1c460094666400f801a388c2f18e2f0202386c02e82810afe0834919922f24a2003a03ac1371c6100ce0198e2701760034711801705ed00ce0068e230bc638bc0808e1b00ba0a0414e82971c7638942bf808124064dea006c03300ea040470d82a51c5606d40064075800e38dc019829f1c4a0a9c71d808105020a6471387190202386c02e82a51c5606d43658075021249dc0bd80cf01e200ac0048e1f06a61d240da852d0d0a04d419a4109821638742f18e2f09a213c43f18e30806738cc0808e1b021238ec0198db28213042c70e8109020e00ac61e8c3b1b8d00ce2f18e2f020200ac1098e390066)))) (q (q (ReplayFast.packedGroup 6 0x19c44f832505f2219c41c88a4913f176c45286352016019c032902110ce0be481190290d2e227c2a0889120762214452945d111a11949f9503b914a12c425a888d205f14442985029914a44e445550238aea585c4525021914a402c03388388f5f019c03287ae9cdb0574b8648a5910a39b4452501f821a127a805c311110a39b603184cd1cd91d5e2888756905720ac5fd85af16b920ae2d485a316ad0f664158e1507b2447206fc6250c36188431385992afe037a415d3f710563822800c5db23813ffe09a8c129ff319b49634ff18a2a127a7f7c54703b215b27f5c71d059a4acc0f5853b2bd13f9e66a92fb2a7939a6734818303023bba734c00702fe39a27f2c6770bf13f8e285851108f124a64948ff09fc302d40394fdb8e2638a27ecc2511cdd1e6e1bd84010f35208e1eb88229faf445488f83d322493f564b981631599117668b81171ecd027604e845c9eff3dfc0074e5580fa020c72a4fcd93be272428c89be955318dc5544b1b887210a422c809d963602727dbc511093d3916895849c9107012410185432e4121ae441886b1f6e3912641c04922b202ec98a8c8303b23f342c497209f9b3f54b8e804922b202ec7e693149f6f10c47db4fd58092456405d9315190607642c597209907320c2b481b49fa31a6c2964fcf933226944cd8e6b25313f360ec917704053f2e21f845e990701246414fc7a03e406c2bf90009f5b44bc34f424383aa0a2c1214f659eca069c0d78f6c9ecb3f1c7b2414f829e3ffa7c3c45108393dfe903917e9baf02246eb4c1d80fe30727bcc1bd0f313dc65938b6d07262e2a7aad2950cad3d36896913528ed3cb694f83029e3b142428289889e2f2c94284898e9e2343e4b7c90809e1f52d4283850513493b9e77384b709862a9a773ca91097a2a6a06ac0d5000d3b860e0836524213b660cc938f1c393b560fb89349d9f072caeb4e778bb239dc9e3885a89d723c4a1984eb0935332e0df844f23be00b46654ec78c3618942ca496fab7e29442e68bfe8f1b07cc9ee85a32a451db6226876c886b0c8421a89a48ed719fcab282690c0110d619089bf086a26cc28294cc886b0c8434084350f1a127423789a5139214044df89db0b961daa3c6c321134a0c744c189bf021a0b3c38d89db0f1a25bc4e4476b8f1a1f9a21ac6810eae0c8418e89a5137e1a044ca8ec713923b3c21a826913b610543c6871b27ba27441cf95650796275c1db831121cd10d619089db0642269418e8ec7139214043408ecf132a0e344df85cb082a1e3438d876b27ba0b3421a89d103d602341cf956504ea0f2c4eb931b076e424c10e90c88f1b11a43c5878d0a2e14644ef93272722275a763c983137e3b5438d896f92de3b1a76ac995137e4f7416689d103d60e7cab283cb13ae0edc1889659235d3b3e256853492df0c9c767896e9aef168429e8d769d9f0c9419689df1d93193c290869c9d8f4924899846f062e0574b86943513be145c31e868e9d73145c8a3459d8fc6167275bd1a50962238a75ac2cf03ca4032757d1d3059d3ab631a85a70cb13a1e4d885cb133132c60718cb09d0b169c4c84e81810a09d273bce770ad539fe08a8111136939f62d685b1159d34560b181171a2939de95e81fb0ae539d60b195ad059d39b6034840b1109315e0b18c5692e325c44c2833312b9398e28181630222062e8ce818a9cc304544714e5d859e1c8c36a806d02b5238e99f88e28d0f035c3434e5b82224fd24b8c32d064e25c272cd1332621394e77a8e4badae3de2724c799232e05ca71dc625059255ca56ccad92e0e25d271cd23f2cc91cbe39792c29a2b467468a4e379e5e40140a28f989c6b0c440064e33a6b213ca718c17f06ad34be19687f49a4f349c697413b820604ea717c6250c36188431381e7282538b6312861b0b2a0bbc34d4e2b91ee13e2083c10702f12aa631c8633155104ce2e7813299cf0394673482b87ba20aa714c5cd29711e36280878c9c4f16b48d04e258a165c22711c43f2b6937ee0158dfa88eb188c23a4e218a0e4aa2111c2232625110622093de9af714446bd46f98c1e1be26b1c0ed1ac5335e0428cd683370afc0cd4df18ca637c26c9c5d71b25387e28692ba9c3b06ec8ff4e1b8ba25452560c3d31581383e2eb96889c1717249a94e038b9e3b226fdc01722d111d623a964c8ac7173c2b14df78ba2495238ac1490e2937c631994389b270c746c94def999a57e26f6c2c72a3137ae1bd83850939379602991c49bc30474090805528a91fae22184251b4a57543f54dd980a20df41d646c98c325102344c1b90d121b226eac5d50bd60f14a604dd3a7b643a26e6c511099214c237cc6170c4a187437c4dcb82360464a1842a5854a08626e4c59f16b5371e2d68bb69b87175c84c4dbd864e46ea6d9c325237536be32191b89b3f085498c85470ad9367616192f89b2f17a4a2945298a5234226cac5d7057e2f346c94d8b8c92518c9c993eb054e235a6c1c40d189a102a6c0c31f1ea135f631e832d18be4e9c3474d7b8992126a6bcc50302c655d26b9c10d2b4d04ce28292e4825f04cc09792169ae318b49e14d6f8bae45c26acc5a10a7a173c8b38d769aab141c8ed48798c5e21e2397c72f06ad353628296ce9a7b149c29291990d2e0da268bc1172db1345608b8507031533fe04b8509227a098267ec64f05f6) (ReplayFast.packedGroup 6 0x34a66948429084a3a42694d0e108623a4a00fc01f1a5610942188d289d2b3a54877842b21c5225e19d88970679426697791dd2127149c34e5089a016492a843d1dd0d453f762938fdca0e30e347f8506b96ae12f459f506796ae2cfc5a48b250c6e578281ec38d2a5e474281dc4bd164140a65a784bd16792ad655a92090e4a407e1c6901f059d408e264958c918f19144635021864e40348d191ba85970b2c3f1459d8c46189c2ce4fdd8a2a3f74b48819ca01707dc50b4fe7a6e646527eec515093a46540ce80512e4e47727edc52706ce3c4616188fd1b92571a785c995096a262a782c63724b53c0e07580ac9c8b168ca514013802639126ebc0131bad37960098de49cef004c73b4e3b802638ea6e5c0131b9534f60098d3c958b004c5624ec5802650c2615c01318553ae6009964a9c97004c95e4df3802637ca15bc013056d0cf6009833c9c93004cb5e4dc980264ad26cdc0132c5135e600996349a9b004c7ee4d258026572242dc01310b5339600992d29953004c6724c29802632a247ec0132331233e009915e81a3004c0684031802600c2466c013225523062eb95b29173172c5aa47c79ece5162298c1cb06b114a62828b2485230a4428582910a621f1c32385290c5619a4290869d264e22bc458c1bd02e611dc72448af8a425c34b0384f6910b4ca450848739ed22832298c2910a1614c2437c5cf0b922ca2434c5070a0a261a3e3c2910aaf14844834555839604449ec4553a2ea13da2a8c63708ca15542a985510aae1f1a2aac63708ca49ac32b87d70efa4acc2aa918690a7176ca9e45318a42133c298483d8e625b8c0ce4133898604ca419c1f30a7a205ea6b94608f5f140c3f3924902c6125c3964791aac635e2150c24d05460a8434d47798ba220ca250c4ff094119564c994b716c10e5e1cb93ec8aef14fc11e831b0e661efc3228aca876312d4539429185222c8c58f8b251652172427f8c3a872f3f6c3d6429185220e5c5988b33166e15dc75c84150a02214ca644397852214141cb83b1169a19545a595b30e5a175c1929317141d19561d88b4d072a14142d1947487630e542e783b0872f2d242338397264e145c8a38b54872f2d24233850516a62d542a083971d7253221cbc4150b964d42148c291163e2c8c27f8b2516562ca42e487af0b5a0e5a2bbc469165d0a462bb8b4916622d3c2e785050f9a1dfc1488b3c8aef140440b85cf0aee2cdc59c84150a7e4b7c11e8a0b2a26175cad98b348aef15dc993851708ce0e542e785010ef2105432a84e10f2256cc3dc85d711f6285a3bccb6128da53822bbc4670ef220f45b08b5d0a7e10542e78501292215dc8a248538bb6524241ec5cf0caa37223bcc467072a173c28088530a7e30a466a883d0a2e1ea42ed86990c621de2429d4e716b520f620a8fe6902f14045998b5708ce2d542e591470a2e4c9c5a986350a8245123d7c6371641195629f8467072a141497594750caa451224bc325062d04ce0999464872f0e5c93543b1a9b253821cbc4b516410db625a8b46816f2ce4ae78b5680d307dc4c740678a421a62032c5210a65018e2908ad68043366c09e401f919a3492009c067016e00841b68305003e004c8d2864900ca048c437806310e60454467406580ce1a9a031c06700ca018c00f801308f612dc034406786da125c05b8021060a019c032801f0026133426488af2dbe21a40918115026a5b4a1b6c885004213248aa8020840312f4b7441b986de0e5a098c511099d047e0868fae8213173c55740c5863e0daa010c0211182125c01080b711fa031445891310fae1c7428882cd2a5607cc41e88b901930c746b840c5a54a130c267806500c6007c009806982461f12011c13103724c7a010c0b70bc6004c0108d4d0cfa1ebc297802306da07f405b80c900ce018caf49565121a185c950835f0d39008e00f8d4d0a221ebc29785130a1650340628ef10026008c1d880210402007c08f80c9084601a4032881710a63ac47818f011e0e3c1476280071e1610c40844d4d816e23f4034806700c6008c009802103fa0db43d7890d08120d8497b8f9c987f04447d749018c5e23b628896a291c3044c75948c7826a549a437c8ed11c2231c43748cf80ce240478d48c780ce019409a8f9300ce01940318135277a354a45dc33b060520e625b918686db018c03484090f5e008c00992f91f39031e28692e2816f0084009836d00ce018c05b80c7058a07f40b0480f9aea132430c943a86db203c25180450bae23f4b0588fd101e175c43c836d003e004c08f88172731203e1b684a300ce019403193a9187e4e644678e4a86db0db441c81cb11761a04190880f2bb60c4245dc8390396128c02285d706da23f4b05880f224e1eba455c0f709a205a2452d27105b5227e0e592b091330c9cb39912891230c8413b488d8b96496a444c53d0abd154e2a992ea8f5f01a4031840a86db1ebc0328063110a131c1b6488580ca018c00f801302464eb23d7c7af11824ebc086849700ca018c1b684b12dd222c2433c4952c451ebe4148667018e031443a834d107221d40348067092e21a4463832f0f5e198c3248e51117520e644288391132219c9ca88ab114a004c01082032d525004446888911220e346a64867a016019c031890c907315d445286532c32402c41c806900ce3c4241cc0652016)) (q (ReplayFast.packedGroup 6 0xec425886330a2214cc53785170b9e14248f043b183961cba1b6c10909ba0ec41b682010c121e5c41e91e50962214c58f85cf1e3a1c7a429c4b1096a141c431871e907b25145994797896226244c78973130e21a42e7871f8f42452491e87f90556145ca3b85330bb619f42fd436d89ba08041b68b3a876313741d88a7089bb042426e82010c72182438f92c30faa1c9c16d95f5290e072c43989888e3f265c44f8ad689bb080453f8a7712be29c4319850710a649321cbc0c5073223540e28906825b0ccc96187d70e625a1ca69831503d61c7c5074109821222b41cb83332cea4b0c3ea87270fae18e40be87f5226e112c16d88b1036e1cc431c82b5025a2d0c29f831709ba1e5a1cbc20116b22d8c1cb832510791ebe36587ae872f042c95682ab143207c42d68396907b0c7c2898b47026a46ec9928729021a20f2456c109040229fc53b8a7b0c6622b41928ffd10dd22b6956914113c521beaf187f48e3f08dc0cd4577840229fc7138a76821315dc100860910de22b41a38109056a2b2a084c17d1162008c1858cdb1b860ad450681f70e3d008e89688ef1e9a4c7c3eb87d90046112c15a812d0e62599459081090f2d22c615a8b3e915b080456b88ad097a2d1a456c639263e52240a2936a90e718e489688ef1e9a1cbc98f87d7089606b40a282b5025a1cc494187972cc921be2bb887310dd1c7e609814d0e3d21ce2898def23e623ba437c20116b22cec43785cf165921be5a387db16592106261936c8aef080453b83470c122104317830b19b64bcc2bb48419082214e2e78a6e908329c453987db14dd204609a8333102246ea400c3332266492440091c290231ca47e187311003145c18b815d28691de60b185030ef11e4608b8fae8ef31f9c92492628eab523c5a444a189421d544c4476d9e1626223aac5070a062cc2304c6090eaa2972304c327065a29fa148c76d2ad9092e0f3824a84030a4403186471ae901a616687210f72214c932406380d22d5c4628063052218bc28882012dd62d1453e8a170ba21de44ca8e9320161e443968b5d0a7a18245a7846f2a1a1ccc90e8b608c131914234860916c11e4631785112dd60c94844477980d2018c462820114fa0a445a286450c5e1444b758b570aae2d3c805846916c20b3429f8c368637175c43c4069863621bc034418786764ab2034c31b00c61de4034818711fe22d410041878522061c0fb82cd126a1c6c92487910c9a17a43968067064a59745a6479196b62d2c90e846f1cd9061e0c3862f0a225bac4a48a0f0a42019499384b11426167c395c1111d5d01a63bc82910c5e018c28896eb063601a41008811108222cc456872b117d080647f85270676193cb568fdb11fa3162034c31b0ef20a4431780630a225bac0c3820110e601a40b1879108d22d0c0fb92908f23058c3c886091daa2d6a034c98b00d2264c234880090e7061c4af8a7303ee11a43c88a790a7a56e2100c187129228344f184690f22284c29e859f0402535c25888728c1314fc11e860890e71f5432b472b82c611a43954779852218bc03185112dd60c6c2ab877910e6283c81495ee90e721cc7b48501164229bc25e94d290e7283450489e3097a551a3bcc31f1ef60cec7ed88fe86370c6c3bc47af8c5e5b6a3bcc779131e2cfc31b906b2d611de61488b3f0c6e018c33485571b860c7c5928b49142241ac2348b55047a10549c0854116a617a499394530a2e3f7453b810d118d1366437831b91722c92100c6370a7a167c55a418b8b4e2d4a049c5c916c1018e04980630a122cac04980630a120802031c0930522018c56a81cb02223a4c0c5406380c6175c18d809309b22b2c25e863702221ebc75744d989b2173c100cb210222080226cc1cb0f42307c3eb8325226252843968b4080c70c6c26c829101263a4c5a28a1702fa18bc334887308de5c342908063264e29f4327877890e70a440498e93168a285c5a7846916c21cac595477991621a7226cc09306361de426c47af8b3e56cc568472ba69623ea304d35b0c1113663d087d7226252845a087af0c9a17a40338b3c8637024c0be906b1d29024e4398093132a5b444c7409389b20b5418d82910c5e19a4979872b142e3a445a2809326e91cae26c831b052218bc33492f309fa1cac25e8a0d168627d629f92c88e57136418d82910c5e19a4979912d0fae1f5439887270e56534c4fa472b9b7a44a4506823d1685136618d82910c5e19a49798577120e14843958a1720162d845a782cd047a1c849f787b909b248aa395c2910c5e19a4979872b120e1484af8823d20421f5c8988b3d0a022c82810c7310f6a516c566c5db27060c9418a472b941a28544838637226214fc29087d50d5211a4507457793c6428c0fb9294863741ac336855720cd018e810868515a614fc2bb823d266211a418d85db159a1ccc031872b1b661a7a439c873132a263c4c58637097a49342e7898690e70a44317866925e643243bc88729ffb29f425e8a7290e74324148862f0cd24bccb3a88731ed23ff450b50c9852218bc33492f320d6284486485d3164943265ab8ffd167d22d629088b49d2705740b18e93169d42ae1c6810d2a7d428e53e913114e501962888064a143058c89d509f8a061424591509d8a02261a74acb57131e2cfc31b96b09d2711bcb864e9195aa0c9c53e4d2b9d2a) (q (ReplayFast.packedGroup 6 0x145c258820f2742004c2ed880b11e2452c3a448b580b2178c5128d970dee18cc48388b5205d152618e8d94892312442a480590bc61d5c6cb8511190245bcb4b853900b2178c5128d970dee18cc45ac4b11015124681784910a69202e92685b10569152602c85e30eae365c37b865108de143497484b11016145c41f93a10bb6452c2ff859305861524b9c916f2ada068c715480b8a1a14d23dfc1631015018e00e8ca909450166031875700b11de631788cd1d710f0e1e185fe8e331c645c846ad8b5a2eea2c4c34101a115469bc8408878749646e282c98cee1802083c6730786161c0828fe281672504953405980c601642f485ed0bd6176c1e886510ca600741888779041e25042c481070a2e22d4258852f2742183c7bb96950d5a25cc31082c905e615448b193e10f7e5c6c6c481bf033202ca3dfc4092c464eb22a8c4a310fe1efc0ff8653062215440f9892920811ab66538cd919ba338c66481ab00c2039421d845f01020a3435648b5881652648ac8c8106ff142c29c410780b21de432983110bda17ac00e890706fe048417982ef0a6a19f42858601020e071c6c493ac90ff18cc477458b916a4b0c9eb860e86ff016403189070ef216244a08653062217a42ed86510a6a19cc33c850b0c520dfc17e83250b1614da1bfc021020a02e423c801b06fe50ba3bcc653062201642f685e90ef20b2443f969505f2070caa6487f8a6e01642f580630bda1de429a850b248e19f4300890710fe12c41ff84030242194c18885ad121a34dc9a1887d1a523cda3bcc653062201642f685eb0bd2176c328801d05f60bfc64581c119f204f401681050ef236d4285891c8ef30c9429b89070b1712c489b83ad8166183a108c5ad162102ce2d6877880b3018c2fc85d70bfe55ec90886510ca6007418883ad0422362402c859308121524059937909ef04f49d6405980c617e433e8fe523d6175c2ff9211075a084429c84b1003a55ec6c48cd703fe19441e1858b07fe13dc7168d7900b20434aa1936b11df18dc307c5ad17b113de90880210ca60c4431482fd18a6019c8ad93ac875b17e42eb81ff0ca60c442ff957b2422007427b8d891219018e73e83ad00c617a437b84b10bb60cb489b434b8222072c7724063875a12c473e89030a2e018c7168d2f0ded018e48185ff0ca2183c10885f9284e03b42eb9211115a18bc288867111de194c18887e30b260d2c396806305ea58f480983879f36052c6f1434b99020d2c1c3970092071e1c45643ad915a0eb4481898d0bd21bda4c6c8ad075a240c2f685eb0bb6194c81785170a221a149f187f90e3a2634313947d09352636b4a83ad0c5e19444b9c31105fa070c7d880209207194430782110b26240c238837b10b10eb628886230a92227c1d68858928b166c2ca84532d9520f62d885ad1079240e47783c68c1f166c76385950c3a183c3f180cf11df02f4a7b46f78b621bda46ac045242122d651288b4917f19f42fc48b58ca61f5c3ec88b522f2371c45cd6e5155e26aa45ace6b0f4122c6a7f8dc6915b16b42d88b2510d22cca44fcecd093521ce1aa82ab1b1921a6282956690a7379424e4841898a2d1a3dfcaf315fe1c7c588479f897a33ca3cbc5072acd1de65dd8d5513a51d562f583c50b351c7e25e871e8e5f14648eb471f88ca045431b93d70fae1df4243855929191c1e47f845728a515de23485768c23174c67f45778a0639d223ac50b08ea38aa2a8c8411775146e28384ff138513de328829b053a30ba275c2cd1206317a26ec51f120d128608c8012847703e417f4239847208ea242c33901a1103e23281171ece12121d8c9730a122b1a1b6c95f0a1229ba15ad09f213a2632121c8691e3a2c7a049cb490a022c92034c02314fa024c121899504022d94199863f16ae01a415a8b4f03ae285c5a2813526464dd215ac3330a06058c93e8b4480d3265459c8507299601a450b900b0ba233ea034c2b5169e142c18e866b0bae1a0c30883332d7e1c6c9249263062a057411b84f90336103c0f5806916c10ad631f816308ce498c39987bf0a7e2d82121c093040207261868396825b13fc233933d059d024e0118ad504022d9453e8093295a2652049c02304022d945ab8a7d06660d1c0498ad5025a0c2c66d8dc320163ffc5a2412d80462ce4ac881098a0a2caa011c2b50212008c2bb81c9048604b445884b106da2004974871b28f90db6814833318ae14644318778856b04240e48e27131d04b696187d70faa1cc415a8333062e20040b1812d0ea90b5e19292ac856b0ad44c54243839215dc08482430eda20f416b8f1d0a0e2c7a16bc3330c72130c1b687290ff20b5c597436d8f42173c58f4243839215dc011810906da4b0c3eb87311816498c0b1815d0faa1c9c31c833305b20824477913708964c7c0db85170762090c28584f709ea1d9c23186190c464acc2cc853d0a7e2d6a121c63909422cc492694ef0aa21724121851b0f3e1c1a1d8c71d2d7e2cca1b6d2c30fae263c19991370bb649944c4894910d253ba0e4c57702121372011c10906da0ec426e83b10402182401184b10a22072429985170b5a47d20e4c511131e14cc28b84eb18ae2d2423781c880474b0c3eb87d50e62200418b87551faa521c0e5802289bb08045ac89970c722cb42e785090b5a496a1d8c2010c1229fc53b895f14ba) (ReplayFast.packedGroup 6 0x162a42fc0130baa071c2fc81071292115c22a8537077e14d427e84b1120e007434592251c964f341c689548b17004c0e385d50bf23674083894908ae241c3458573071a293c258853509fa25521dfc5d50c02005c1d2958716610bce2858940820f36742ea85f90c020074562862d10ca1944ab28dd50b160e7419c965300164e4c95382fb020e33d20e3c0130baa194c00e81c70a225a8442f8d79077e4f1c46685e30c0217e41608073062227346128879245a58dc2ea801d195209a4179856c939b144468243bf8026071c2ea85f90a220efc68289498baa4a824a0c5230a69217e00b83a709162632429c5030a122e0a358c5a7164d122eb50862d003a15ac311861d0c2e214a1dfc5d52d421944a0095650a865c0a177c2e31a25071e32980130326175424593c7038e2504aaa8a5d0c660bbc30085f9129207ac0fd8269077e0e348c294a5283e35c428586b088bb117424143bf8916004c2ea86010582252465f81fb0bf20aac3298193038e2504aaa82ef278e2cf442f845506221db4009856b0ca605ec19284cf077d252600985d50bf2176c24586530326071c4a0955505de4f1c59e8573230a4a84066876d2dc244da358c76d0d61217e2ea801d0ad6185c72596310622587a3b6d5550b6212d49d843bfa26e4b0cb0e87e127fa5a7a179c17b03820bfa177c0130baa4f2c26189cd2559071e00985d525ba50042a191852d9a283c42f92f9002650041bd91770bd655943289393190618b400e82c104d232a40e382ef18524a1493441c78ca24e4c01f922d1ae20b84179850b02f20efc29781c68917004c2ea8bf900264be415580130ca6064cb2d8a0f0baa151c59e8a5d128225241c683ab2d72012c24585b117161db42d3822d04422cd408b8d3494bb16c4121448b9be2493452e848b2ab6119408b894f0b9a26f24a4c2ab0026194c0c9965b07962504aaf81eb0ec22e2c26789489717194ca3685b10eda169c5098b270b9a33fa4a4d61d048640d45c5955b022e25225fcc02f003607f4352448b89161f5c9618a592379293e52795f2971718cca46448b8efa1e84245955a96a71154af94b3d842a58dca8d4b318baa00742b9961110b52c2e2a3821502f52bfe5d785cb16d125566f8865b0fae1df4926955b1a2e169c4aa4af38b4e2e8a55ac07119c11ac6358845d88ce119422e89b68d631ac42414a7fa02e4be253ec40119064e4a52ed2c3206a1f5ca0b955a949f2dfc2fc49499292174c4c3495592aa174c4d04a0f8baa4f34652856c939b0c941af9279226d0bfe31282fe931b00742b9856d074e392a48ed6632cb215ca17fc61705fe247417e497385320bb24a0c5b1272d24767f7891091df193c1a1909290ff12f42618ba090e7130c25e8ba290db14144d047cf8b9610543e744918a161a0a009c01300b216b42d38bf90922172c3ab8bd30fb62ed2385c6330b5a169c585832d1d9e44dcb3a89cc88671d14439425dacbe0aac37b8c530b5a12442d38b0b17f229341968c5f229208f43a090ad0e1610cc12e483d8b4e2c2a405c50916d51ebe00b92408def16b437b471f8b4e2f4a227d435089e143237bc5a717f912462d38b8a8787194c2cf8a4e82db0c7c287816d0b25062e211802f048d01662d685b10315004e1e180590026178c090831f120e144c24880b9037e164e43686a28923016400983c302425a1425889070a2e365c329947f0b260c9424887f50ded1246a3f8121120e365c00e849111fa14b42ff8dfb2b021f2a248c01d017a114c467849101f61b2a2c9d685120e00740858c2b1882114c2a884ce8787144402c8d970bc60f0c05c83390a721d5c29a84b1037e148cabb887f144a202c01f87ae878701646cb8593064a1d5c37b86a7096221bc1e1459380b2178c2888013003a164c18f89070232042c08d8c2b0586490428f91dd033d164e28887570a720f0e02c8d970dee18cc2f18a25002612c42c9880b0a3e0f0a2c9ca25089a202c20e850d88de143471580fb09f11246b11971b08110f0e328801d08de14347658e1f286a04f4a4d81271b9636042c996930bee0f0c248458b803a23f49d980d08027194c009871f00b2162cb4289730bc628946cb88ef0dee20f481a48ef8e3e01646cb858b11de178c51280130ca61034643969712e624744a04903adfe0d922c5c6530026133c258871f11de01642f18d97120614bc4a08409078a14b40df8c2d0b1525065128653190e283a481c653002601646cb84b10e3e178c512890713191c7e02c837f0bc607fc0098653003a133c38f8403078a22d429188fd0bfe25040b0471f80b20dfc3298013099e12c447785e31b2e00742048c872d2e22d428b85230a3e23f42ff85db27421ab43078115000e1c7c4e98a53012e2e42477c0590bc628940098d970ca623bc1bf8537190245bcb4b897312062476a7d95fe91df01646cb80130bc6289432984b1240223bc48e8c8122de283eb4b898d920625ce73591790a1224a628089aa923b0164009920111de12c42f18a251b2e241c29a84fd120716b49a190350d5a238c5f548ef8ca2007433588b50a46147c47e85ff059231641b3836b18520b7c077838100a23e7245ac50b0a690f0e17783c289233164b5b836305c20f0a009c491018e194402c87571b2e1bdc319801d0bc62894288849d0c4611c445a849f2a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec05c80bd069e30aa671cce3136a14144d34ce38a0e14245b94ce1a966141c282897499bb16b466b91790a1226b266bc5070a0a267a344c44b0d11332600985ad1a4d329ea87951e98af004c2d68968985b181c2b04a3d802616b45434a23ab5e28bc2e68bb68fb7008c08396a92d825004ab2838d015e07ac65687db0026256c27e927529a1256e4ad8a810a12258a4adc5070a0a25823edc7db0cc2256caad87ee92b7288c4ad96cf129d288eb5f8335096a45942e58a3c8fb71f6ca9594d10e4a466c51184b5185a315c4de4c2d822e12d400391bd012e17345bd47db802630b44b1896d12c225942e687da985b329caad8c2d1501329e08b800705a6025c8b285cd1515315e2e687cc9447556c33741079446041c2d689530a122882083c4fd0b5a315c0838538994b2b7c284897c820f12c40834c5780262a264b48509150d288e51296710b5a20dc4a9476da49a18e400986f10fdd1ac62d68ab888eb004c2d68a9486ef18dc31c8aa284872e4c5118a88804711d412186530d62145462b84750d6216c412186530046064cb7883770b4e1db425e8b4086ef090c1bb46b18b6211d412180231d0a0ddc3588509194e172c2888ca4994f090c2d38b5a994b1f34982919b0c460b340f595e898af0c846524a23944600c4570447588ea315c19082430ca6144c652c58b00b1315e12195550b4e16c41218b5b132216dc2e58b269617142c30b8b0a8edb2d6c509803115a1162ea11819288eb090c3b682430b620ddcaaa805929a207acaf4853b23a211940f78a0c86ef004c2d38a78848711d401185431f72090c2ec93c72cc6194c00983770612309443c858b04d223ca1bbc37708e909ae329826a88eb194c01196c1032616c41218c2f2aca07ac2ea85f90bd6506c23a84b10fde0ad4618c50d25d111d62d880232d82090ca00956503d6175432981930bf217aca0d8c2f074e07f491281d908ea0ad481a899714322d8c5a8823d02c64fba617cc2f1412172c50a4c2f8b9a174c5944c2d99fe0aac97c40238b62004c0114c138a022d225fcc52117f12ff6640853497f33de434e408f811e3a947028df8971758f46f183e521d12dfe284850315092cc67f781fc941f270c280899e931b140c5c042918a2211bca1a84f90a3e0a42456c01d0c9a5ab42f4872d067e195647e85fe891704840034243915a004cb60956503d6122c12185b115922cec53882cd0caa53d2121c8ad091655940f596c10baa004c12184bf096a17e48f28a7320022d1a32ac2250e361c9c8c54243915a50041c686532d82064c2d882430caa555c2e58b212d9e2cb24a4ca930a022a0245dd4d1153922a652c955689170ddc245458ba3de4ecc109448bacb622b2011c65300450dde9e5801323f9041e0f794d0806308f41bb40139292041c009803107421754b6085f92abe5a845bf958880632524083864f0cd2004c3168653003a162c24585d9278e07ecb5088a91af200c44668629167a159c45d80f91a0d22a62a1801d2d4215aca99820f038d122e2c58107002617544a48653244a077445485d50c9e19a4316801d2de21454188848b001233f2454c013020e193c4a485d5244a07741a096c10cd223bc43c813d06460cec507458b9292041c009862d0ca6162c2ea95e90bf2263431186250a8e17bcb1b88a9117604e403148a9802625242c595e90a8e041c2ea85f92c6e17bc3128623131a19a43168653003a22ec64580f90272372443c860111fa03ac4544b1d99162c741814b0b8c4614847198066958b14142808a2c94ff0c846b841dfa44a479c0fe847903bd0ade15b831d06cd013e027805303452976065802092ab150c9c9837b2a65252608380130baa17e42f7801d0c9e19a43168a5d1292159c4aa8ac5073a18a453f834300c6489455d847894ff18b4334864f0ace0074562862906825b0434e8a0f020a4a7a507d3150605255652e894900ae041c009955903fa17542fc85ef11de018a4a4c107002617542fc85ef06820074b60864f0cd218b432993cd0c4a151cac28b3d141e25544a48343186218024a4c9492799283e009810714ba17542fc8a0f16161a5c53f4b0b8ca6133c29b4a7f820e004cb6093cd0682194c4a44a0fad82175432786690c5a0cec47f92dd03be2cf453f8a0f255a479a53fc6251e5a4ab49124a5d820e194c009801d2d820d04af485d50a8e2cf4312956b12aa2524300834301a203b4188890c92ab0d043278d9d067623fc06881c3060525261888b0a928346f4a7187589177193c33488bb1c690d061a085f12705071e1cf81c690bf144c8c947798c2e189430e86230c5a003407c813d01960704585458b8a86194400e856d2a5219c41d3839f2a6a1de20e3c543074e1de2083c0130baa162c95080130baa071c34581070c5a007473b80170c020b048ac86530bc60c4461292f30bf200b42c58a4f096237c494585db08ae14d428582c5226e0c9458595e903d65a1a2c5c0130baa071c08385e3003a39dc345862d0ca6219432895651baa29f40318139062230949798136858b0b142d38bf128322f02162c5a713b1041e00985d5038e17e49458601003a2b1408382c52af603b4a8585d510ca1944ab283a5073a48940fe941b1fde29fc9c9922d07fe3f8c29c4107802617540e385f91b3a041c4a48455077e456442f8409073a) (ReplayFast.packedGroup 6 0x77e2818b68839f20f440a886c834b06944d8850513450696283850916dd05c673589291f9d00ce25e8aa0806303ec6f04023804605c401885d7006655ac031852728b900ce018803302e2175c2fc89cd254101d61d0955e806700c42f181710bae008cb0988c10c5e004c329830900660c8428a81cf0bda33241a38cdb22c6077a019c0310bc6194c009830902e2175c011961311820f4400e8cc9068e435c01980750bd617b40ef826910fa098c8f78ca91ea23a3c8529073034a491c03e80db00be0a2c86a84391139077e2eb8c59216a077c112907280eb435c2f183d1003a17fc2cd90dd05720b0443e826323de0f1421f80d11d1e429483981a500fa036c147805f044e1b046ed843108521004a4d90fc8067004c01885e311820d1c0b885d70046584c66486530612410410880130062178c460834702e2175c01196131992194c184904100ea31641368e8f0076435c06d80330bda17ac12783d1042600bc20e8b1b21a901d600980310bc623041a381710bae008cb098cc90ca60c2466d88788067004c01885e311820d1c0b885d70046584c66486530612410400980310bc623041a38653061205c42eb80232c2633242ff82c1006601d4108c22120e5081e1d18053093d05c60b880310bae008c009801d0bc608443168e77005a37ec2108207019e0334ab5834d007e4bca108c2110062178c2eb82072ad61bdc2fc85db0e15081e0188207008a05c413d866925e509ee1df82118ca6004c01885e3061205c4011801d042218b473b8dd5278e00b420e8207181e2ad4979421182e259d401882070556073c2ed88c10bc6332489b86b10d5e0842103c4a30061077e0f0821303b209da0e7d4eb006101d62ff8031057223042ba85e3049e004c0f08213005e073c20e8cc9068e435c86a90dd214a10fc03a41dd8c7218d45594171806205c405c80bd00c505c60b880cd0062175c00e81dd0962233c29b41dd804600c400e81dd1cee005c054801302e2033c0198219019a175cab585e3069a0f4446785350026553c28582c50ca6004c18481df226e1fd48028e8f20e6435c072807d00be0a4c6cc41dd802600c42eb802302e255ac01985e311521bdc3ed82070962128c2fc82ab08aa101c1c681dd2d9e11d44589506840f00c42eb802302e255ac00980330dee178c3ed80310bae17e42ed8f4d068900ce06785d70bd61d542ff914b0426331c01941718062175c011801d04f619a4ad9829706aa18b473b93c7002e00b40548207083a05c419e852722b214dc20484b1071a0eb434184fd0062383c0f5801304ba196c3eb87d50efa1c9c22e8af31282169c1bb8dbd152d0eb629396fe86ef2b642e585a716250cf600e833d25590d56018827b0bc633cc01885d72b661f6c25182ab0026097432d87e10e8a2aec1aa85ad1a6e22a41bb83270b961dea13dc031075a004c329802304f62aa42eb83bf2aca07ac25185f90556176c1e196012c1e3b9a1e1c3c3291a045445d43c3a26e5ac44b843ad80620f0c1d680131552175c66485f90bb6194c89b868d0962580421987fe8787004c1358030877f00c42eb92a083bf004c2d381de84f7007473b8017278e175c18e82bf24ca02a4151827a868b11d4b838c56852f175c00e8ca91b9217ea0efcd2314d1037e30980de80630a5c018410781720cfc365810b037e041a0eec3c30e3d041e2fb869e806300c42ea8107004617e4ab58669068a004c329914308ee1954483830f12061a4c290890d0baa18b40ee81df2b0a0efa23bc013020e00c42ea860108ee4844ab589030282194c187813688ef041c01885d52ad6165a0b8c4770a5605c427d459f900e397c6818fbc8063041c1a28cdd0caa00c2121d4e916d614045d5403180260974121887f0b3e196c3eb873119f214143308a8715be00c45c6459f848621fc5128cd684872894009859f10e6090c66b85051779335e009825d2499195600e831f120e296429385250ca92ef65de8a9715da00c4518480b99ae202a67cca95176e28bc9fd8aea99bb28941a28cdd19e716b443f4cdd91522502481c01d0c024a2c9088d888b2f004c329830d003a240c33f836b0bee23f429385969207007430085f9058634f419e890294b31a5c7ed4a3d86ca5ab419f8d2486ef004c92686050c7218d4aa98a3d293a2aca12ec63506ed041e1a2810704ba1db62ea85f92542115c48342978eae008a12ec3450dee0a5c1a2870b0bb617e42ff85c704b90a5e0838013120e5a1428b84b10ca60c34b6e8398820f008c08385d50d160d1414b8ce30bf24a8422b853709621db214bc345020e004c97c85d50bf24a8422b85db0ca60c34b2b8537096214d4340829706c926be2618bba9153194c66e480b901626b241ec815135d1f6e2d6883c8edb2964009963a8c1f25842e5896c872f119c850434580461d5c00983450eda1f6c00983970baa55940f585f92d0a12c430794d111510e5e3b684fd24ea0e5a454ca8f0a0a2a72356c32715cd183e2ed95e327410e5e1cb86ad041a183a1cbc0130fb6194c1868397199222a2456d52b13fd22a643787da86c70c341b1476d80261db41a2c5e90e5a4c9c45685270bfe0a6c1a2476d8fb6004c3b694012aca0e340f59685096222a23b6c7db2cea1db2358c0130d6122a6b4388a911751db6512876c8b3717fc8f7859a869f)) (q (ReplayFast.packedGroup 6 0x391c554420d802203d43298ee7002212c407a84bd098a083428a8a7307424b845419455021a172c54f85012379083600880f5097a12c401180330b922a0c1068501153e4ba4a2a810d071a3e52106c293237a0e340868ff081eb083407a801100460b7426184bd0c7219643eb87310bed0bde5628a1a85bb004426180f5041a18e401189f90cb207b63eb871d2a5503d600880f500460b7208fc3a105ee216207ac0f50022131425e80230c722b2c08f841a81eb144400884c5097a083407a8a0d13ea2cfa07ac023002212f40f686390cb21f5489987d7041a2894a2e8517191203d45bb8bd90f4214042908bc881eb18e407a420d841a00440118359097a130c31c8c3f13510d6600884c5097a083431c84b1004619643eb871d06b20eb49af898a875b176434543598046144431c86590fae1c742c0901f227d08360118011041a0b7631c86590fc21d143ea87270fae1c7416682cf0292054c16e821d06b1083600886532c02194c0f68515064208342c541ed8022131425e86390046194c0f68068841b18bc2ad92f328ba0d1c3359577007d07b657b80f58cb21f5c29f913f25660e341df4011804600441068a6b01ea0db44f840f5804600441068a6b0cba1f843a287df0daa1f5c38e80f503da25b207ac011041a03d454c8869151508361068011004618e432b87d50e4e1f5c38e83ad059d0836106802309ad083601186390cae1f5c38e8011041a54ac501420d8022228c01186390cae1f5c38e86530a1a2c34106947b15dd143601186390cae1f5c1aac71d27b907b60e5853102221ac4169401186aa004432a81ec86db19743f087450fba1bf42cb41ed8a1a008c1b6865d0fc21d143ee86fd03da165e1588c6b03de08d40a88fb483db07b44f3436d80460db432e87d70e3a0b3432e87d50fae07ac0f780752aca27bc4f186350a8201b4b6a89e9071a0edc3ae450d93c2008ca34436d86da19743eb87dd0fc21e9438e86fd0e8a1bc49f689ed056231acb3b82d286db1434533435586da008c2cb865d0fc21d143ef86d506aa00442cd866d2ace1b2c4b1459b80460d54008895b20050db6008859706aa194c18786af0046183c1b68961022247521b6c023200619743eb871d0a221f64b7d859b12ca00c413182cf059a0db408681eb00da59bc0639565079648049e4896a8c1f008c32e87e10e8a1f7c36a860f0d9704440e585311f6a1ac6114815a8d5f00441aa80230cba1f5c38e850d26be25a22cbc3550022008c4ae81112a963aba1aac5970046194c18783548b2f004401180f50a1a2a544348a868a1b14fc2e481f327fd0efe2318e7285034dcc97681a280230efc00880230502135e31c86570faa1c9c3eb871d059e18e426b814529110a0631c86570faa1f5c38e82810e4e165c9af813528bd128610b801923ed0efe31c80230cae1f5c38e87fd0ca60044011830f06aa559431c86570faa1c9c3eb871d077e54ac7068dbd14750efe01186390cae1f5439387d70e3a54ac4fd8c9314010d563168ced25e50d1608d81191c95083619085150b1601d473b83a1278e07ec25040118046004410686390cae1f5c38e87d50e4e4d7c286420d804608341a28011077e008c31c86570faa1c9ca5d924d06aa135e19382da877f194c1878ced19d64bca1a2c011041a008c31c86570faa1c9c3eb871d01ea54ac51c958f23764b6c16e832514a6082c3968a4c81eb194c18783210bae0d14358887924023092008c20d004618e432b87d70f4a4fb466a87b50b921f5439387310e3a493407a8dbd00210d1628a83210bae0d12106c0230c72195c3eb871d041a1abc01186390cae1f5c38e820d077e25dc16743bf8046135c27e83be89af008c2e49002841b008c31c86570fae1e9438e820d09ad1ac663b8ce925e5135e1b988ac841b008c31c86570faa1c9c26b8af7041a04d42ad8d2705b5135e011865708db1f5c3d2837383e64fb21a2c8790c3e309424e8e7325d908361068af683db04548ea40f58b9244b43ea8639068a4932008c04325ce14fc31c82cf03da4744b88837301ea004423684d720191abe9af897c8d470e4c243469388fe519a330c201167519562e685cb13c917de9fd8a2a841b0834575459b96fe258455789668b2f4d7c4bc4581a6be26e21dcc5410bbe0ee42c0455b8cd2370a0b5c13f02d60502295c5cb129514364dc8dbd12f9016602c882a81cf039c7e544fb8c2638ba204c0e508110f1607283c486ef186c1bb44a3837a484a23bc02d1bf511d61008b58827701fc72a412f85e204ea02ec05d025d04a6025812888e7036c560445d994e1eea14cc2991b3d115631c96b0889f0aac3f6443f81c635fa058c1ad016108c62808230886721cc726440988765c521e2c1ad03990f0e2828e02877f19743eb871d0f4a14fc81e8cd4875b04444de8dbd13010e8e0119002824f143420e80cd024e113a1bbc62717f25c321aad58b0a0a2a1c09a8b76869b26142848ae6868b14fc89f847d0d510cf60a38fba858b0ccc8dd4297852e271c28089a2852f140c2848b8485271f3492d87a70c0618dc31c855b15410a46289969701f61a8a147c4c72d090a2e5c8850913a505b605c816c84f712f45b3426d827e4a1c239943a84c7131ca2a8e2518620e6c20e42118422283a018d2e900620a42108c509131905c673581710a12) (q (ReplayFast.packedGroup 6 0x15b24c6c5d510f23d44760803e92d7587c94f82f885ff0bfc2b6495b8a260a4484349578eb224545e048d9848226a2457c63311b21f5c3be88ae92a3142426284bd13152236262903a8f230cec1b2425d84ba12fc18f80108d270c34824452b8a2a01d42c544bf8baa18b4b05861d2bd1097612e80232aca12fcaa9852b12b62a044468a988a571e4429584b10d2600423c8c52b04ba3332295d611002214ac6c982792aca004415f82170ca6272a295c0232aca097425f95530cae1f5c38e852b131a142401186572ab6327a295c9c7143512fe3c884b5097e12c429580110d2629ca3c8d5652c22085c00886530f220afc6c982791395251e08b89148f2314acab280232ac21e4248ac9151d5d1e463c887d70cae18d419a896a8f231c743be8d172a56251a349d5650baa1804af48d9d251617e42f1861716a617d444b880513c114aeab29611042e004434980230c7219643eb871d1f5e045ca95852b057e364c13c81608a5714ac4ab46938c72559412e80230f2206940e786931f5d1e460088791004618e432b87d70e3a5afc3be95e92abe178c1c693d1230e4d8c4a88b0b13811e460088023096a1e44ab285d52bd2178c2fc853b0bb626ec2c1894e93c3424c7884791804618e43c84951aa5625424e6c0ed04fd272e1868dd0938f18e48e9952a84bb01d4288801104ba0c742ec8d710c3a15b212ec25d1e0600440118653061a0386070955e93635ad4788425daaca00440118653061a097405780e181c23a5a12ec5110022194c18689b1184a4bdc011820d0ade09740868623093212c475749b1acb24bb4106836a824f113409343bf8a120efa4d4d3c11369027606d809c93431a0413f498daa562532486c1ef182922be457890d2ab64f4450f85cb148d0ff65708adb07fa2b1a4c2c9c113b20ff61db83fc92ff4a043ea863312fe289492d497f8422202c4008a8892e3142c27a496d8962293a0f1d56f03c5259e3278f2d293d16263ab92ec86870d0c2c449618c4615b24a4cb8f17d210545ff426d8bae09b2150d4a92ded079e33481e7054125064a089c90a0226924a0c5090a062e1a496c92d135211a44d54937984e4ab2496c46708ca26da494c4bd14712436aad85d30b9a4f445c248e1841604d447049039786141c4ed48f7a36e3a0a38bc5030e2d2276b028d8285530aa444e480793ae14245ca40b7900e02da40ac81517fd0bf632782fd253e1a72464ca3516e2025c4d948bb9a1627cc00348b99d7e4eaa458cd571dc6361c0a38f6e915f49ac32b81df834a39ac3eb87d903bd22a606a8ef887030e04a0a45638c6e18d42c78ba316f2158c5e948a38a123562435ca2910d52276a40969509e921f631b863517a521eea8284ff0a0a2e0a439c5cf0cdd21b6a8585fc90d72e442e98a5290d31ba45c0401f87ea007c0a3886a8437033c10d47df9e923ea40a2901087e70fcc3ef8d4a90a74c3c2fc47618ec21802422ccdf11ed208e199832d14bd205611e8a508e3f19ac9cd44c38e3e130c87d83e922051c7e882871f220d0f8674c9107086244021eac81507c20f5488983db221d20567eb882322220f7488643d587ce0f5488e4807900e20545dc483d91920cb4530482ba69a211240ac38f07262e3a403c39107262dc23fac52d0a6d1f0e0a68f988e3f0f4c88044c387ba0f5c87f44918cd6124213dc4c304f51c2e61c87c28b7719acb4644db834e06a426d8d0f0d850cf67af833d1c2d0fe604b9644848309046b6421f9fea087c9da43f39ca605442dd43ef8f8631b41f6c3ef0e3e0fe41f683f31bf90f8eb0e83e3203a1c2a1fac92d126e3d2a1f7c71f07ea0fbc1f38e1487eb38041fa91128e3f1c7c3fa83e907d6385a3face1307e244923f6d2472aee34223efd6d71ad10906120821f0b3d1f6e5be8b9d0a322e1a3ddd1e314b51dee28891708af71dec2bd857d21d91dee83b857921051d7687a90e508623a5a1ecc3d91b6e15e46e04755a12a42441e9909a8e3f445488883f71bfd1c3e607929306cd16462c8930e87b315ec43d408f811e0f622dcce111b9e16e470c470b87c64052380d121222e16e485746fb8e1e1c041e9870281c3038480746f797ae2fa428c8c028d972e2c365460f9ba6183c7328de28d9737a487a83df21d51ac6648930f29911abe03681588cab0e4ca538e8c8c1f4f141e98ddc8b371bec11a43b18cd6143c6b8434d856a05cc1d8834d0bee166c9ce8503134d17de5ba850313350ec62808509139626dc9ce89c4869b214c4d0430b869a0ec4185850912f24e744bf459b97122c8c9ce8b8286172b9c56d8ac7273a2b820efc30b03be26622a9c4bd16ed05ce31b858f0a0614044cd406791de193c285852100ce154c228841d115e00b40b94597a4d23b1475c45818c6e536a286d6651c620b3a26bd5e712910efe28089c6875b142cb5143778c0e12221acc089010a09f2185c5cb11710b762eb8f628527172c56f426d878232a489180d082e319b40b8420d8d0219fca03411f86ee18a207ac4f1037e4862019c46f2bf50046008803301ea12f455240f58022130c25e80330c7212c40118653174a09b432c87d70e3a0c2c16781491f4100ce07a80110ca63b9c00880f50066131425e84b1023e29ca019c20d002212f407a802314c612f44b281cb0066142454140338066172492d8c1f04ba) (ReplayFast.packedGroup 6 0x836b7e895282f7570c3f24171a68607dc68d4079863e1c7a03ac321076100ceab2800d801a00cc289827b0cd229fc12e80790046194c2ab807502f609cc0b8882b24b505ee2ea85f90c9e23bc2ab96ad0682241c0688db5062205ea006c03304f609743298079056a12fc10683410a2619a453f9659062200340139661042a3742006c39f074e193c1a085130cd229fc31696851af21254246800d1916066493992f8856b00cc32984cf2d09036e06d8b1a84f71db401941df828e3dca0b8c6370c6a2412019c25d00f205c401980750baa18b432988ef11da08341d38323062259640bc8025023a13da0bcc64f2d5a23bc65492f8806700cc0b8807502f200cc0b88075111a01e401192810fae1f5489987e10e8a1cc438e817100ea00cc0ef895126c5077e25885cb0062077c25c8ad30e5e2d320efc34503bd00ce019817100ea175403c825d0046194c13d8571041a187443c427b9be2195c3eb871d04f64d7c4d3427b84f60e346f886570fba1d6cb7d8985132d09ee6f885cb2d622772019c27b0c3a05c42ea807904ba194c0198879041b0c44106427b8baa15c4019c171073e0e3403c80231be2195c3ea87850fba1ec403a827b26c60ad42888df10cae1f743d8875b0fae1cc4019815d05761424b3283fc86171f843a287d70e621c7428642bb9be25994185898084f705c41cf838d0046195c3f087450faa1e1489987dd0f621d6c3eb87310e3a01d42ea80790ca60aec760831106720ff413d834d06ba17749ce953716450d763978b82869b14344cd427b84f62ca219cd1e9071a195c3f087450faa1e143ee875b0fae1cc438e85cb06720d141ae834d2d62264a1aec7e10e8a1f5c398871d0a1a27521a6c3fb076e109c87343458a1a26f219cc1df16262b4cb168b048577144432b87dd0eb600cc0ae82bb0b9638e41fe42bb9c725ac44c042b585760d3413d82b485770d341df427b97262e14b168b7a82f312f4420417184ba194c0bc817104f609740bc8023068a0aec19c846900ce2bfa19cc2bb0c6e19647f587d685772d9c2e58ba484f705e412e865304f605c6033817084f709740bc802304f60d1425a806705761c6c392878b0fc2196431a858f17b626ec1cb8b7885770aec2e596bf13350aeeb5f89bc84f7008c801827b0bb2008c32e87d70faa1df415d863708ca461c1c685710a761aa215dc2bb0b96251c4cd42bb928e26f20bccdf100f2008c32981790cb21f5c3ea873122660dfc15d817106722bfc1ae86a70e5e580a1aecaff06ba2ea45e285b50f9d0aee258850b0f3e0aecb01437f82f212d46f8802300f219643f087450faa44cc3eb871d096209ec1bf881b05761a043b1481bad7e27023b1c5d90046317c1558277046e51c21bfcce103be1e8215dcfb323ad077e57d85cb15b505e613d8df10bb201e4011865302f205c40ef837f15fe0aec0b18e8686ff008c32981710cae1f5c3be837f071a15c429d86570faa251c49686a882f305e4aaf42bba4d60aec71c964888671194354417988661a04011807902f2206c670876319c5206e21986811be2008c03c926b057659243b1d1f31a5d05e66f8817919c206940e78ce30bba47b20bcc38d0cae1f5c3be873124d6120c8c382bb08c61d8cb3e81788f9f11a435444338866557a3b1d707138110ce13d85d92c2210cc16092151c1d1a9e5d18b9f16ce1f3c5d2443384fe21b490a437fa7a2461c4a389b686bb2ecca4289b485772b642e58981128e2bba13dc0230ca60d74258843304f657f431a85cb06fe0aea1aec5d500f218b4329835d02e20e8e191849086bb008c801866d1482556a0efc65d03be0e8a1a2d25b0c6e18d44dd94ab17450ce615d86330c6a338c4ec94ab17810aee32c81df24b501e6ab2807900ea0aea17fc623068a3af215dc5e305760c7c03c825d06724be41af8d11063e17546ce955f2c220bfc8b7885b01f23b6219cc2bb04ba0c7c2ea95e91b3a557cb088b3d0c4a185c8b7830310363b620bdc5d52bd2584459e817a8577559415d80790baa57a46ce854512d90aee03c807525f20afc97c807904ba008c3168f030d4e048415d833b06720d742ea95652abe584424889a9071a101459e88af242613f446c42bb80f21a9c97c8f0304ba18b432985d52aca57a4aaf85f92c22258430e86250c2e4d641c68405167a0c0c17d8c8b19ea179c0b8852f11fe0aea353d2f91e06008c2ea95e90bf22ac44ab452b8962194c3538dee80f301e43b186531bde01e63298079063e14ac97c82bf04ba01e44ad92f90c9e0cec18f85d52aca58441618b3d2abe57a48b796c70c4a3b64181495b80f2194c0c947af8a2a046c0d145938f5e256a070c513063e164a03cd56525f20afc97c807912ce3c0c01180e092cf0d7c1b0898c80f34be415f807892af048485990651d563d7c12b8d1a80f301e4aaf42bb8242008c45788d882f3179cb8984f480f3255c8c295592d9a4be412e82c3057601e410a817906ba05ecaf441798baa0e34781825d004618b41b28491067605e44578ce311b1255e8c295592d9a0e3497c835f06c25964781825d004618b42ea849129fa0aec0bc803f042a22bc97b84fd11b2259c31295e891b3008c4ab931d11b124562888bfc8ef3049c063459d822a2452125c651140e0924662824b019e1672106c56f0ef208324d4c62d25e2)))) (q (q (ReplayFast.packedGroup 6 0x83e41785150a9e194c42084990c3e083c0328dc303fd083e28a849908e2187c08d862f062215dc1078d111b352106258810d23a90a5e14b806489ef019499581ff09ee12fc2a4965301461212417c25d002120ae0fb8cae85970b2c1e3473d8e7a129c361481b8862453c007445b87a6116a406c08110ed1f1609f8141002e02e48ac47158f8a3484406871502a6353a406cd21122634c23d7cc910a6d0cf62eb879082ab0cf40a481551ad107860f0944f04e91e4664389cd00ed0a6e14d91b48efb321c0d1476d854a5c2c8da422591620fcc09588e7045e08940a28d52803f007c5378987163e2c9c4708b208ec7082c09a8eb28eb73bbc6c881471ee91d1e1e683cb017a2e5a332c64b0cc916d62da83ca86972b541a589948477113408e8d7904751d0e648930f0d3115de30c8576888f41dc223907e8e0f004c89c4611856218420fcc1f90e0e39ca17fc3a105fe15aa395c8bb101a0f4c7348fc91cd2395c76b4571922258dc8da41f98bb2151c0fc85708e0f188c9b788cc8213042459c44b396ba12cc5df46c9a42255ec29646a78baa0a62118c54104611a4e32897048d130c7c3c846398df247a42b54621acaa560a2abc6510aad184e2d189d68c1b4924566460593b6045c5e1460384022b5a2fac00701aa096479045b5889a37aa17ec02b058e0bf22cec4c9238d164e08a86548aef188c313902c85f31d0c17c86c905523b1a2b1c3a9011d155e3a180f922b9029605287ae85f7304456182fa8a9b1884309960a8a77032c06685f481130224740452b878e114c48344f79bca12fe017941089570b3c6b9831684e309c4b47449ba53650ac0ce448981c2164c8ee425d8ca6122415f825d02e512262a7842783fe01921a2c3450cb10ad63a391cc852f49940ff428b8c7254b40334173804605cc03381eb2b8a172460a8a8a82e7008c033811f83d6589a033c1730066019c40582110cd6126c145811e80cf00cc0b98067133e0a5c41b8067006605cc1458b910c9e23bc4cf88d30b8e2894b568ca90bfa17a42a9887d2d610a5e033803302e6267c543842716ed0a2e032803302e6019c56f899f295a2a1c009830b2501019e0b980330912126c009828b10160844284806713a60a5c940428b8936004c15a8f0500260ad49b1817300662f645ea87e724b61ecc30184aa823f0a2c327811e891312240098065006605cc57b8637194a0ad492d4489806601940b98af712fa109c53342b5806605cc2e5849b00262f544e78637187d0a5e3ea91330fae1cc44dc96650e5e475c0ae967b138509ae1ca848882e713dc25f8511056a126c00980650a761534334864f023e14ac0b982970cb2140c3eb826b0fa9153600989a72c2a30fa29dc5c915c6268c5cd86690c9e047c2f281cb1cc514ae801848d215646f227bc4bf056a126c009806525021f5c3f0871d0e621d1429592810fae1f5431984f704d709ac4d1452b8b922b8c28689a289ef044430644bf897e0ad424d865309ee269c4d180670b923f3a27bcfc10b922dbc6aa8b7a897f0ad424d80132da24a043eb871d26c617245b796bf134512e61008b2c8673025c42642978026019c2c782970cb244fc29f83388957181432780670b1e1054a619146823f18bc2378b0b023d126e0328010891b496c3018fbe88ab14242e794aa884f12f422a440f8936227c2a6849887fb04543e343fb90ba21121dcc64107710efe2ea868a856f02d415b43b1880a3f9a1d3d26709550e7e14a8688873703946cc43998a0e103a1bfc17d08310d8e1638e3a82530e6c094420d92e60c0a032c20d004601947bd836306761c1c4778c2a86c7083401180650ca60d8c7bd831f14b2241a1b1cf7b06c60cfc18f89070a4a09ee1868d2484d714fc13d913e80cb0194106818704d60196106837f00ca07cc6cb833b1d9223fc28b8e0b126a2f6c4ea8bed022215da1bfc06503e6194c34943638d3e0776292852711fa5aec1b14065806608340328d9703ba21f41bf81ef1eaa0e5e3ab852a86bb1504234823083bb00cc106806500ce08446cb81dd03de00cc9a1887f0ac63aba0eec39712a50196329820d02ee01942f9872d0bd20cfc1868e4880cb00cc10681dd06ba0dfc0f7952b1eaa1c6c258924900ca12f44dc8bd51792058c90e437f92a624a4395435d90160dfc1ae839710fe271a1cbca3923b628ba1bfc969152a476c550435d92a626b44dc84b5138d0d362589070868b44fc19cc7d70faa09ee1c696d4841b09ec10642bb8a0a20ba15ac5cf1f8109ee32982bf1b264f2c9568c87061a0b940b0425d861a0312106c033041a09744358fc084bb389c106c03304ba08345c8827b056a145418f8a5303de21ac600952b047a1c849f783cf02ba568c12f42b580262eec2828bbb135e167213dc033041a0a2c4e9886b106d02be0578c21015a031c48a420d84ba00cc10681ed802607b4940420d841a09ec517801325021f5c398871d0fb20c7c28a8a2510ae288455782cf148604340b6819d09ba057424b8c2a84f7288428295ba841b28840098a2504190976011825c84e74d8471e425d8ca609740f9869284bb09740198ab9121a294a12ec65304ba0c34b428399096209ca12ec25d006657b44bf4273864a21ba12ed2810fae1c7401993dd25021f54393865313da2884512820d063e0c3451c8db306c9) (ReplayFast.packedGroup 6 0x1ffc39887450496589462f898b046e0aac1288a0d0bb222421c4c2ed168217745a1434b83e60bb45a0853d059a1c843d485a310c61572176c3e1071208045a38b3f05da176c5a183bd168a18cc011834b227219640f587d70f6a516c11b819b065a2b2a1dec389167e2d0c2e4864916420ef461d4451a3364f721f0c38904022d1c59f8a0d07c229cc9ba871b24920a7c5a14425802657b21f0ca0d07122cfc1008b4707c22b2c22895ed084911462d68425a3962d121f0ca0d07122cfc0fb82012aa22d1a1c4c2ed0bd2150c5a383e1141a3ee40f58b21071219442128b45077a1fbc2e58b42884b0e24009929687c30e241278692877b14146ba8b2e871329cc17685ed280255940f58389278e084c4aa8649168a008c60a438994e60bb42f48b470c7e2d0c2ed8a0d053e0ccc858434d80464d8a1a5cb430a9e14fc2e4820105f62d1a176c2ed2a062cfc5a1853f0b9207cc1008b4705f62d148e58acb09d60aac15885fb0bae283217dc02326110bb6a818b3f105e2d1432495df167e29cc1008b471686499450693750e36492414f42b783de06ca14bc0151fc1092e3a287250e721432107c3070c960c42106c6cb0695065630b8625041a5a72094cddb20e6089c86d410f8baa17e49ac84512a8a4f3206fc9bf13be35f44c1406f884a31cc1b892c080bf0a9c1768dc505c2037a021c043055601bc02f970f0621010e021810f188232ec037834d032a0bac12582970442083a087c043025242fc0a987f31e51010e6439201021e0f4420180431976320c85e8e8b2172430485d906f01ca10ec2be881a8087043c201920100de0d34643804320aa413c7389039209a412c620843105f63bfc64d82eb0d76409c917857d001d043e40f92ed00ee47dc79480b9002e051409e8f96808701bc1a68043220e42f46208f45028a3e9417582212115010e20183d1240201bc1a68c8701ca010c00982b700de017c1884043a20244148608e9907c2010c1b78c4100fa3d243ef818519360bac3a686b7211e043c35042b781ca100c1e89201190e0adc880910521823a641f0836f18823d2408a81110e990ade90083890cfe0d9c62083bd00be11c4aaf82b688e30d34238806e871348041a6806f00be321c2b983890d020d9c62083bd056e11c623882eb044242121dec34d00de321c00381451c8208841758e7a87130e2415b8e8b1892311c67a4389a17233c46778cf4869b01bc02f830c856f15642188b8e825342fc0a68f9680df321c74780d700de480486b90d1086204a471b8f2f19361afc3bb82b700ee47dc05c8d0c856f100c22d90d28253435c6438e8f2402434421892ed008e0f44201915921b6434c05d843b06de116c3b9922f0e960ef4a1685751ca24c54820405f80be04a4037c06f21b2054c3f98f2e8253017c15b90d7190e04a407692d71d1e410490090d122fe10c435d874b069a4bb420190db21a60dbca16434d80be38dc41487c4856f017c6438e8f0252410403b91590096011c8688f2f02a6436420190d721b6434c1b797228253017c333966280df1f0c86c405f80de017c09492010ed104a63b496631906192420185990a96220a02fcc8702520d3490082b7071211cc40f92ed23ee005c246904f1ce240e482582fb00fa0fa4175929f204e414c02f8285073512362ac822b217111ceae9806e871301bcae9806f02520d3490095290c92207c8fb801700ee02e49768d75027a4f9417d84c3166608ac08a8f28856f01bc09487c507120becae9807723ee02ec00c821304420ada238cfa3028a3cfa1c4c79d00dd0d363b4806e849742340a98f14825301bc2ba8c871d32415412590c104b208748478129069a441420193e482534424094814d05d63ea21a6cc871d3248048838f7f2201092e03780ed2ba601da037c06f0496207c62c92ed1b721df2125c4cd04950ade78a81451f15092e9df824a8347068c0cf80fb2e35092e0378c8704963104085830684970654498819880df01bc65d9663099a14e43408367049501be643834d0cbe480426692ed00ee47dc3a380bb0172006400b84c3042a04f43ef806f060618943cc856f1c9e263c2d1899080df01dc05c91f7002e04f405e92ed060e0adc037434da65a469432587c5032a1fdc9448539017a142c3fa4297a0a2054c77f406f8092012c00d8019190e02ec05c80bd01da01bc1b383c90cfe0e2448e82471c9e50a414b42fb9dfe05147c04297a09e40cc8268e711f02412c48f8fab08e5074e05d80bd03a5092e9df8306841f44240a98f4883a746943239638832b06540a2814d1e8d065675d81531f4d04a6884815702a605346fa8f492e3e3ea208cc1ef145d0296011882f0ca2153c0948321032a029403282bf00ae2f346e18c87085d029609481190ca60c44190862f25e6187c61280a5065647da0cac1290642175c08c85150c5e594424e41298a9e28947e0411b891a0d348014119823219d4190831f032a20bc32983110c5e16243ab962b04961fc40e084a88233046408d882f0c5e153c329820f091e0a5c188812923d637b410194a5105e15d482481d309f60bea0e9d0f921e21114854943d03a63fdc6ad41298ca6153c417820f091e0a5c188862f023614546768ded22c6080c0949049216e08a46f44129823645648fb80b502510a5e08c811b0c5e0a5c2f685eb09ed)) (q (ReplayFast.packedGroup 6 0x36e03e907b20fe10f41ed80bb07ce02c402d80011b6203b4836840120f2036c127825904a6409492f90688803016c6d88767080614da1f3c3db20f6034c05e876f08b210c4214907520f2486c3b3907d0802055c6d843dba0f602f41e885d320fa0f9c1ed907518de41da2eecf1301f641e22e9d07b017a174c84083e9243641d22e9d07b20ee0f7484040fb82fa06047e980fb283916ee7c390828b131fc47c444b3989e05449518f128907313c0a88482892f313c241c7f11e25110e7e98c8b1f11107e64d8f1287c33fec6d88c4f02a2107c78943bf9fde55a21d8cc6318c21a0a1d6c1ef2aa10cc612e832780263fda18bc3e105990bfe32484ce857333946eb8fd0825b4da48ef4059825a01620f2c66f0e721fbc0f59149062a0aac11b850c80b3295402c8b15077a3012096c1e5025a0c9402c8b1512660c9c1968abd180e3b242f885ef11de2fbc6028bdd1a9a11a45ca87bf13ad04b62eb812d00b20ae48df831705fe144c9798a7f17f601145df8115059e1c6c39192490f020c5411b850d03d62e54a1b85050b9e20e424142ff862e2efc17f89d6862f0ae402c862f03ca176c8df92f3062e275a15cc1e505720cc45df89d70bb60c5e18b835b8e364d7a18bd13324920c5c0ae816317de50d4237970d0a2e1a44603433186620ae44eb81170a0e11ecb5f87230f022f7425994bc86630ae44eb8757177e0bfe28385dc8573079402c83210bae180402282b925e6525ca0f42b98a3a0c4466c41e58bae04b62fd8059025a2c54603832d0556317c3a0871d0e62079421a89d70a2612aa0f2c04500b204b458a8c07065a0aac62f874103ca2fbc39881632cc907962eb8059162a12442aa8434825b011415c8059162a24cc33492f313ae04b465488ef0a4e2af434f8699037a18644b88bef02c6044475a412d819a14947d64059876216ec2ec862d063a17ac02c8abd03ca0ec42dd82ff180e0ccc4eb85d90c5a058c096924b177e07ac1df877b1b264dcc1ad42ff876216ec2ec831d05fe24045df42ff876216ec2ec862d063a04b41d68bee825b07944eb8059157a0ec42dd96bf0e461b8c38d92490f16045c2ec862d063a17b4127892f02c63454233812d092e489c2718317031e06b422183310b1107961d885bb0bb20c7449981e5177e145417f858a83cb0ec42dd85d90c5a0794b3a8e608b7716ec5f78bfb172a173c22845bb876216ec0eb8bbe8b772fec5ca85cf0a0a30ea228c451155d0b461688f230e4615841bbc78106ed169e141839a8763295460285cd0762201cb3844838a0a1c8439187a90f021584303826b174e120a1d8ca55180a564c39985a6844b174c3e641e580f22fba02cc059177e2f74a6685051729016611281e517f630140f98e0b0eae01620f2c6090a2a18bc60281e514aa17648b983bf0325079630482cf03ca169a112c609021a04545df85150c5e0c7cb4b819d191616ec2fa8bef0e3e031c9748051076224ac9d6822505ca042a2fac6090a2a0c7c0ce815d17ba11a42fa84e30a022e522ddc115177e182428a831f0f1e1e548cd873909560c94a9585ba8beb145c28c85f48c132e543048a550ba6201c8b286092a562952304c807172a275c08882cf0e361c8c92486e3092e058c5f781d7177e1776a668bdc892f125c2ee45f591fe301a2f6c5030bd712445f745dd831e025c2ddd2ad14a9169e11e921d062a057419285a68b5b144c18f8d93009e15222d3c10b0a260c7c0cf80eb0e920afc9204589807a1a1a138d447009e09c431082028b0704547fc919e84e309c40ff45779d2e43d46f490f70eba00d421e809c8adf0c4479c455d822a04444c443ed8e160fb22acc1ef144d152e87a930b21e2036c74b444989764722079c18301e601fc0308449051232e436d8d6502d10dc61b8842b0ea256c404d450d8bae224227dc5f5115113de00c8cf689a7325c3e540a783e601ce0f78a5080e3006c017807300e213ec05390172445029e335801b005a00bc8be94a50df501c600d8073184a006c039802f09ee13ec36b866b0c3a1854334925924f625ec80b807109a61bcc8be87c90c120c4c2cc857d057e029c11e8a1289f719c46079237042513de00d842f00e719a403980bd23f616ea261d27f1c41123eb3594f8891b51cc1674473a37600321c4c1351f663f0a176d1e7054f150c324953311ae033c15383c728c507a609a800c82f30c14344400d801a22cc0bc8acb03d229cc1768b411686150447f94530bb60d2c506831d14b10d2e2e6968083d30d2c59f85d50712283416a800d05da2d04a8185db0be25c2c0f48b430416150411e82b7123a160c1178dac87c307ac032438982f22b2c1a58b3f057e1764300400d801a28345a3817915960bb45a081ef059a1c6c39287270fc20e2453991cb1d5a2d121c4c3331b5d00365a38389168a0d2c59f82ed1682169c94b81eb00190e260bc8acb0712262c1768b4710a22d048e58a7304164d7c38d872705ae0b621c4c17915960d2c59f85d50c5a0bb45a08193239629cc1c491430416247436b92f287130d2c59f81791596064c8e58a73168e0bb45a08a0d168615042ee85cd047a0ccc39f417987c228341c48b4706a20d2c59f88b302f20044ad58b4488e3173411e967f059d0f865a183bd85620ada1c4c2ed10a20d2c59f832d071251ac34681eb0ff2) (q (ReplayFast.packedGroup 6 0x111c52e83e720fe06b406e818120e600d402d800500fa091c151824f2106026414a92388073322c7e9818106e241e4b8c859505460012010c06b02a23c4c9438c4e801f01ac0a88f13189e018494381bb1fa6070483980cb058e000c002c31320d1000e123826504ce3742000c0b50172000c30d8ffb000239e40748db1001e05f40a883e11e26013411d4001800a41fc7fd907b087a0f6c069807d01ce11643b8876f0eea1ae43768021078a026c000803b006a02c48128db1197641b4157809e804300e47898ffb004202e40be81810079039e83d843101ce41d201cd07b000a41fc7fd843d07b6034c01c818501b641d407395b70135039e010907b017a10a49c390788043003c0108fd301ce39e40c08ffa81cf00140018021286a3f4c007817d1ff605fc78980fd02490086007817d000602e43cc400f9ff6003c73c907b000a41fc21e800307b6034c0109073025e3e2406d9075028a3c4c627814d01ee41f206dc4312b6e31e2010c00520fe41ec00180b900420f141a9906d01da0186627810302790086002907f20f60f6c0bd400fa0f6001483f843d0006034c07480eb1b6241b47fd805b001e04bc8398353050e0f1420086e6801f03a46274005836e003c7fd8003017203a473c80e7000a41d483d80e91cf210c4076906d001e000c7fd80db07b631e435b86bf06f21ddc7119083004204bc7bc8db51f1222ac7e9402181da41b400780031ff6189430d80b91982330c839836906a625e4010896b1f1204d44ae400f800a41d40018ffb01b60f6c83d80d302fa06dc07680e920da39e42188c790d7a1afc37687771c46420c269907306a60732002c0031ff6036c1ed907b01a6174c6d880ed01d2012c8368e7900fa003c83e883f080a41dc030843b01e203cc07b8f13033200e400280990d6e088c3af907305121f2c84140f7880a4bb2079cffb0ba636c402580e91cf2003c83e80f1080a20fc07680030c4a186c1ed80f3210216644c893890af503ce8368ffb20e60da465040f182fa06040c28fd31e2612548e740e783021e647e940db835606a4839812f1f11003e7fd80030c4a186c05c8cc1198605340108f88800b000c30d8627017633041278253074e41a2001cffb000a36c4001815720f9001606d83db20f6034c05c80e91cf23fec00290750862003c0be818503023c4c7e980fb02ea41e42688439056a3692007c0e91cf241ec002907508620f6c0698c790d7e1ddc2304005800a1e6c83b400581d239e47fd800320fa036c83d800f20ea0014214907906fa12b40e884d11fa606040d380e702d203c407b929f1f11039e36e877719cd001683d843b1ff603a473c800320fa036c1ed80b908121dcc3b8922f1a021ae464d8f1301ce00141dd84a50b11039e0748e791ff6326c78980d30172026c1ba817d0302134401ec1751fa5003e7fd80e91cf20f6c83d80d3086200f420487730ee248bc3a586b9271a06e4240809b1f1211ec789817d22ad000e06d907b01a6039c83b806108760a0c73c81b71ff6000c83a8431007a03cc839908108b61dcc3b8922f1a021ae400783750af613446da40f39ff603b4836807d07b641ec069828703561b02001c1b71ff603b483682831cf241ec073907701b6034c05e804b080a000c214907906fa07441d58fd3092a069c78980f3083a420a001c1b701da41b41418e7920f6039c83b843b07b6034c00190252b6e3a9a001c1b7080a03b41418e7901ce41dc06d83db000608042b4860080073fec83d843b07b6034c05c8c8109a211643b886d91a021ae41ba84411936000c83c8f1309e203ec9518fd31eca05a21bac0d30172326c04d84410bb90a0e06d80e901dd088e1928353087e0da444340ef9ff612cc6d840e781ce39e407480eb11e5039e06d883f20ea0f6c83d80d30862039c83680ed1b6203bc60d908304465c646399078844741d483d843101b60f6c0698cc11986161c276918d20f103be7fd87710d72125c20f40e781b602346618cc1017a0aac073840301dd039e64887e30b1a17fa06dd07f01b641dc1118e791ff601f4030907b07b60e6c073907b087a0f6c2dd8db101da41b4141906907061dcc3b8922f1a021ae4221907906ea10a4b798751082e129c7e984d11c3a3e22221d07b083a3a9c81281db05451076218841c87070f6c1c1907a883b41d41be8f8681cf420c073906d01da06de6d88ffb0172120a073c07d00c241ec21e83db01a60a24073876f0ebe30740db84428447036c83b907f044641fc83c80831ff603ac836806120f60f6c20e85a720d1107607580e901763744133925e844741ec21e83db01a6088c22f438381a6117a111c0e900c241ec21e80d30ede17ac075906d017a0a24141908320d2107401782a281b741fc06d822320f20e0c2e98db101da128c83645d39ff616ee24b81511e25128e14485ba892f01ac05c84a2844741ec21e80b90ba61dc468086b9044641b407580ed1cf23fec2148c9b092d128e3f88c4e844741ec14390730bda39e4251907504461e6c6d844a39b4a31e426884df02fa128c7e945ed81d236c47fd8151189e323c78945d387b641ec0698459085239e40758d6720d9036e83d907f087a036c73c80e901d641b42e98db100b641ec21e80d30ede17ae60e83e7189d174e1ed8d6720f5036e06d8ffa880330741f3cc8b1fa5) (ReplayFast.packedGroup 6 0x89c1168b3d205502766c78d43028a358204ac50501234d149e0838f001901be02580070baa15ac8c7838b2802214c2b981eb006a00e429a8601120e023c27e8cab0242157400683f50f8e2c7a026c151201d012e01c8007026100f6914856c806b001c01c85d50ec215b4aaf854500961e1c1d5400780724be429b800719764804aaf400780724be42ea85f9000e241c3ab8537099a00d429a86810ce618b4026803d1bce08b41138f9f208e0004770813d020604146e29318807b00e43ab89070baa14dc266800725f20f442fc829d007a013403781211cb634ea037c03907a24be42ea85f9053a001c48387570a6e133401a8f03007a03dc01c83d125f217542fc829d000e241c3ab8537099a00d401e8095044e5b0414c8000809b37a4807815102423cf201ec0330046498465d90f51bd242a480790f701ca1f9402d8081087a06b43b7875f101a0a3400090db2c560bd446b403587a2093c1608121006a00cc0118cab1976152ca928576806b04841278e5b1e763cdc79e843d003a39dc00b802d0152456421080f71a763cd401a84290139001e01c8537099a001c2f18310800f00e429a84fd0a6e1334258890725f21d5c1e88f030a9e0484186831129fa23fc1af803d000e01f402680951de63d6c7ab80d70852289c2ac89a516e2024403792c6812b3f343dd80970fb50136019802324c232ec77a8d4b1ec23d747938f4900b60a341cd403d9a3602ac72d8e7f0b9a0d3201cc039007a1754026817f0a4a0252026c04d007200f4abb85170baa18b405c80cd037e07140e18527255a00fc97992f9055617e4950956528021dac0fd8cab01821a0c43c86510a5e02b453e83630166102a060c011061229b47ef80de815b32fcb6683ef025d013601c803d0baa01342928527012b32a4300404d807200f4abb85d502fe03340e2803f009a14eca81404d8baa18b4ab294010ed21924ae9887101ba07ec4aa84c905c2344a01cc5d500720134ad980c2809b00e42ea803d009a0254a8185f10a4e4cb43009273099a132496e86a70c5a14bcb5186970c8e19a4aef8b1d0646066464687f1032a15aa04ac6c902fe14ec2fd404d8072030401e81810a2e0134b60852700b202b4a818dc901a6025452483bd17e5025604a80ed17310256b608059024a11a4aa08501046224ec49c8a5703de0ac40ad951d09c61044209952b0e420f3c12d8261012a05940b3823882b7564c3c74125aa8249745f08a3f0a8216f49a3952a81db0ef451340ad96322c1c57e835d15c901360ad8039aa0603b42ea8c750a7655943008cbb0182115c0768c75037e14ecabb803d190230a401f80e1015a01342ea86012aca50040e1862d024a14bc468922523ce3f8c2c38038824b55942ea862d19ea32b49d6404d8baa1804ab2940100ae18b4288868b103e5a8467a83c7009a489408e86cb0f122652076c03d02d50306060852f09fa008c2ea88bf0c02115c0928cb50d9203b4b608d8307da30bc782800c824b17540608601117e115c01981250a5e1444011803d0302145c0b582c311fa30a40df87fb0f3e3fa2060c03d2aee1754060816b02fe06fc0e2803f0baa18b401981250046180467a84a882ff3204467416b8baa05fc30040c18baa00cc329801102b65b0429383410bf24c5434b80c082b71754061c6c90c010306912954c807b540c06180bf0a5a05ac06080272d82085405a8025002a145c0ad869703fa4ab4aa6803c82d7030c05f852d016a00542ea862d265a21d429784c9099a5a8ca8186010d4a0d840b541818bb6540a0bfc5250a4e23f20bdc8fd064505d62a0834a82d709a465a4169882a3c620add5650bb637240198059127a237c48c835d121504c629b81310a69053e2848224825f15746f7856e824b076c92b40ff83e607bc52940fd93b6567c4e840fb814e32da07cd28702d503de72d848a81e73b0c2be8eb281e30fa469f40ef819a02f406188ce81d33b440d140e7a6e6068a06ec5430ad6486c6c540dbacc61e42058c86527d6362c02b8c6c813f1924aef409b865a1c1a04cd2810fae1c7418b404da3961924ab2804d05d9022e0118f0480c3053c6c2404da34a1754ab294010a860e941ff8b310b3100f600e808b0612004487889190eca24f201dc27925e63b4201cc05708160eaa01bcaf90b462bda010d2d9031100060008ffa801f048408e80ff093100166b781fe80071b440ad40018002000c6d880051f1205143fb8f12800b322c0018db100020014789815320fa334490090751fa63c4c0bf929f001e0f44201907b088e039406d8c871cf1003e0008076800b000c6d880010f81000e0358151189e3c4c07c80ef20fe003c001813f027a322c2ab80cd1fa63134b8c907520f2137c3f5907a800701ac0ab907d01de05447898c4f01f2037483b80211fa600e4001812108f6125483a884906de04740268e7903021d34218907a800707040be80cd1fa641fc07c80dd10ce41d401b813f162e3464001947f2b0239e41b8842320f1000e01b817d038241cc06680cb1fa641fc06e8493000639e40cf8371064200140c590788007070483980cb00d6065c002800300d6076c6e882651dc100e60358482804301ac6458c4e801f01ac0ab907d01de41fc0a88f13189e03e406e8cc11986186c312800f1cf200d401082f1058e41cc43390750072))))) (q (q (q (ReplayFast.packedGroup 6 0x66a04ec4751422027450880ad14ee02c65aa8475053e564c39940ad8a521674599409988ea0ccc53b8013013102765ab81ed00d1021ea0095651b160dec1534085acc60cf203ac2a51b0a36ec0a9814d1a6a4a6c6a9404183ee14fc2e6823d059a4fbcae087210e3601041e787b9249237dc71485bf0b860c5406c818308560a5422281b1247501be11e82cf08e2183438d405f9eba0fac7a7405b83d6019a02bc1f3056230cc2cd40538722173c026c5af03e657da025c3dd1dd500f67b384868073396c0b99342806b53141078666804f0e84288841b098e014c007400b8be6191ca628d7510ea18ac3348543057a002c013952912aa46141708380804f48948f38479078e017ca99400b857a17cc32394c51aea21d48d2862b0cd21764432921b12aa4b7402f4009849619ba003c62d0baa001c248850b004e4be429c8abb007a55942a194010ed60ffc004861900161662004c0070a16009caed862d157600f4a00839d00121d5cab2812125f232ec02b85430a6a147c179810f0cd65a942f38eb911fa24c418793ac804f043c003850b0baa00e42798521000e175401c810f0a160024013802d1c55009e003850b0baa00e408784f30a3e0f1c01a85232d4a0024013866b0a724a2c30092a111fa3624ab2940100ae02c41d58495061a083201ac007006a142c316866b1ade1a4c01e4035806a00f431680070baa1dac248403d800e142c2ea85350a3e4a8201ac5d50012001c31683a2801318b42ea8007092201d418f8035007a0024349968280130024025803d006a001c31685d509220c7c03a866b0bf24be41b1922d2cad0026025803d006a1754003866b08ee18b4248831f00ea1864311862700725314af493cd25f2002462992112a99012e0038087010a08fc0cc403d806a001c28585d50a6a14e428f8601254200f4ab294012d4a47bc41f8619272500f600385d50a1614d428f82f30a7218b401a8491063e0d1c01385f9251618049508d8928020efc41f93930c920c245368128807311bc96e40359576001a013c007157618b42ea80070922009c18f80110cd611dc01986530a16064c3ab92f925fa32ac29a80ef03324a8404384ef06c648b2013c0070a1618b42ea84910066009c2b59701161600d491283fb0a6900d62ea856b0a8e185c312862328020c741348b3d002246442fd82a90605009e01a80230066194c2ea8121004e178c0da83111e7a01346f440278066015c32980070a1617540fe9225004e07642fc92f90a6a2aec17988cf253e147c47e950b00220c4417c40358066001c01a851f0a464cec31685d509221804134817a806b22d4003c00700721754025806f2a4a016caf4803d013a0ed40568dcd006902b6438864901624e4c63d803e806b1754025805b00de001caac8b3d015a18b4a92803d0182030c04e8035007202cc06e80df01ca0f945ad8b4b164e089c0b440e59a92129c69640df8afa03cc76f814b1a69037600683e51a8634d42be80d6815b18b4003804b00de54942ea805b007a0304aac9185006a00e406f80e501622cf4003804b00de175402d803d007200d4a9291850c5a030406f80e50162030c04e800d07ca556406e857d0af202b40a28d8481cb04343398675007e48343e8819d06fe26da060d185027a03040e0803e81bf027401a80390e7a027406f83b701bb001c025806f0baa016c01e80b12ab257a406e875881bf001c025806f0baa016c01e95592bd2157406ec51325ea07f2061c5d500b600f4037804b006a001c316842f0166203c1f980c1a30a04fc414864b05dd02762ea805b007a01bc0258035000e027421780b110a602cc80d8e0902a23d4a058c5d50c5a21c43b486490992255468982e1016102762ea805b007a012caf4806f2a4a001c316801d013a21c43b486490992255496e80b1230a31ec170803f0b2d027601c85370096001c2ea8853006a1c0c059809d101e030c96e805b0c5a197c31480dd0a9a030206ec0392dfd030e01a900702a2377a059c06f000e00e464696c4813b00d402585d5000e214c381805b00de203c6a08eeb1e664b748c2809d027e159204eceeb0c5a192c31482e30ac9016e0379525009600d400380390c5a187431286170a8a151c2a18567231e1be468986632d724614028805b027a322c902813f01965a9c12691f105d614ec04e80b301823b4c7a083131e4903062ae85a90eb102ce38080ab0165027604e80b30eb202ac7e381510b7102ce76d8f4906263c9a04ec5d5013a15f43ac80b3018634ca04ec59f013a1d644c883e51a6902762bc83d91e3e0f942ae405b80b601bc025918f000e1514b5c85430df2159c2a38035007217541f9809d27f202cc6a48d2d094e035c2be80c081af2f6c5e5841516f1030e11080c1967a34d2059c5d5045a089c59e8ef6813b00d42a180070df20274a05815103bd02760038035009601bc2b3918f0a8a5ae41f9809d02a2051c1168f6a813b175400380350096151c2a1806f231e1514b5c83f3013a15f42bc80ad028a2cf46c240ad9ad658dc6a9409d8096463c2a18039120e1d6202dc04b000e185c331806f231e18b430e86251a2646142a296b90a861be42b385472a4a00d401c85d500b602741f9405b80a2399c09e8c8b240a04fcb53813b23e20bac29d8d5f0eb23d5c6a18f431eb2016c1cf409d813a) (ReplayFast.packedGroup 6 0xf8ca14855d021d00663b481010092471c00c93e50ece0f3408d91e9079602f400d80a90242007c06491b101ad006609081010092471c00c8759039e036c25d80c9190e14e4b31881f0cfa1a049a0827f0291036ea668b34819301b425d8d4680330484064812102020064b2c87148033040406d80190a71036e09096630e29006609087150a161a0433e8121020201248e3807723ee207c06d85370176006400d836704324584122817b0ec613ec1fa89e482034cb4080417b81ae1d6410581351f263e3c7c68e3f257e3e42080c53902f6142cae98537190204048ac801b1932101a0bdc5372ba622720abc2212e2d0556b968532829307bc68d8f2b045208746a384a11e3504c60f1870e81bb048464381a28193321c38a40758c564bca030cdc923690156139937480a34d849f440498ed2471cb42800700a20124a23813f0fa61c52024c04903fd014600380512d0a45548e3805500ea043403089bb16f22f4c167850903e61c8c371932d1b2605ec51d87f7012e1bac0c8406180ea043400391c700c22a0c55085cf03e6168c44d406180ea01843fb8c4103a501861059155238e5a1403a84f7042e0144003805500c203246dd814d1aa503269dd80dc80eb471c8aa968500a2001c02a80c913762f4c08881f300e903ce2d1944a8193471c8aa968500a2001c02a871500d603cc0648111041626e4a268d93129d03ce03a803103e603cc550820b1dbe3c6c0a68eb280ab493c4989287027e5cb43e2802b23e2085c1208965137626e44e0820b03e60ccc8134051ad0a015402892152c82074a02acc87081a015208ec1f303de2882087cd331e12055c76e40d7822204544b140759dba3c240a68eb080ab003402a85a92d0a471c03680750192082c06b965900ee1d1c3e280bb04321d540a981491ed9035e08691c701ae085c015813f02a9035e6dd81531b090326088896480eb00340bf800d00da0154b4291c700ea04846a384c11522190c10581311a6a1db4199950080eb003402a85a9238e01d406489e903de0b4c003872129e22a82064c5112d0a471c55280d705a61c843d493ed0191035e2889685238e07cc064caa1021e032203ad1c722aa1444006806d00aa082c03a80d700e2059206bc00d0b5201b410593f1000e00c202ad685030a14440c5800d2d0a06142da94092d0a2de40298bd300da11341f18055023a064c18e85d91ae23d4406b84210e09064e5bc89bb184228ec91281ef012e347a0c5d65925da127a0c2c9bb26be1c8c3c08111001a2e8c260809516f1060e0038bd2830314140f985cf072a0b42018c1f3006105feb2c874707a905ee05d80bd058658e20b5c007075105a633982810e75059ea2392fc82cb0c74b94411b87960f34017821a8093321c0248548806307bc51c400f801e059c003811b006259d402d87ee8237172c2a9400f897a05ac262816502d2144401884b100462dec2e7811b16f6173c0118067137a07ac1038111001e0b4c1c690188237545c08d416b8b9205a401884b1004651d41c695171f6d05a601895fd000e21fc2e48c3a82cf0e5cafe4165897a0032018c4b12d0a00c425e8165136e14042fb41658a12140c5ba4031896200c40b280071015059655d866d00ce069467181eb0a7e0bea0adc46f018e376427c4147853a0a6a030c0611ed904ee1c985828263305c167400f801e127a097c305184904b62a781f303fe4182095c11703e60b4c2af83770e4504a68a487ef0cde0aac0f587392cd209da092c1111331043e26485110c3e21646bd889f2cb245ec49f4105800e103c30c8d7481ef3c8c07b41038cd604b207bc5d1105503cea2281e081df0e840fc40ed8a0a09aa072cabb2131037e2a18fb881bb01ac10f40d9864209b2061c0b5069d030633592f281670d1c038c66b00e25a2a056c00703fd0276a66800c8133001c0344093800e0802034c069013229dc04991cb159d024e04e809308ea0cb49948a1109b2079204cc4750666026456780b30e360b340f580c10e521cc418a8237033602b2060c0b30e360b340f58099159e11d4199863f05b208240f78a11057e364c9b98160816711d4199872708e5026623a83330c7e024c45b80990d1a322422580b10cde02cc38d871d0e4e49243a082db05b244a4b328c5f06ae06bc0ea828504aa16cc65840b3813211d4644947b1666003428c8811169102c6199863f0e8a1c9435988a506ad026623a809d0ff21ffc38e87310e8a0b348948c5f03d6226404c409d88ea263c04e8acf065a155204ec98f00d211d404e82cd0e361c9c05891cb14ee18fc19982d90412598c0ff87d3057e044409540b180d20274166871b2492263c05891c7096216745998399001902c623a8a77181608dc0cd80b1142102764c780ad08ea472c53b833303d6066c11b83150e66466c9af406988ea2d5c0348013252e07ac033847516ae01a4009929703d602740328ace815b07bc508409d88ea2d5c3198069002619643f087450fae1cc494b81eb065a51c462f848f013308dc155809c812711d40498acf065a02645ab80690c66004c32c929728e253e418581eb046e0aac128898f013b1434508409988ea024c567832d110a3c5c2eb8321164a5bb4609409389fa027418e80992e5219ac0494099813a11d45ab80690c66004c32c929701321f5c0f587312cd2)) (q (ReplayFast.packedGroup 6 0x84946417f80421aaa0aac1f302934d5c3eb803e825b149415c40ef83de4a42030c54f0d0a00141e8815500c207fc09681f301dd04b6396887102fe0b94ad540ef81de1a140aa80050b5e06141e8814902590616342800507a21ac2077c685000a06342d0818502aa07cc9db80ee831b06140c6806102aa153c5818a4503ee07fc158903e831b1a142d78004830b17a42ff406182aa1a1400283d10c8e153c0ff81f3030a16bc03080bf0172033419f8df319225c3c1e890610293418c40f83df1b5103be9f68bed28a2291a030c1850c8e1a140aa96ad01de018416181492e1d018644b880500c1061634281490e590556342815510ea0614002418991de0c1a0c2c3d10a9e0c1c0c2872d05ca05fa0c2c5d707a2191c35883d10c0235d440f856282ff191c99385e9128905eead0956f0499055634292ad0293037c00281f3276e05242f491ac82931794aca814907222e0a0a4cc952b2a2fb20a0c019260503be182833b01dd046e260813a8117132400c400581be001400382010116531c2eb8bf317d229240fb8757170e0f0c5d8408b81be00140038201298e2fa43ab95b317e62ec4ae88059179e172472294cf0f5500160458653000a0c7c7bd8513120e2964b5a852528a609ea002c067000e001412e818703fd00160f5800713862f240028bab096a0e62002c0070cd218bc28880048117024c045858f000e2e040118be70b96496c121828f0421022e0118ff70b1e19643eb871d059a07ac03380110bca022c327834111de0f04b568d4c821f008c922408b948e287c087808b146d043e29f8ac50b1e0d12077c6470d3a0bf42b8896a81bf03bc5fb810f01be0064089cd75041e310a087cbb3021e044a06fc0ef17ee037c2668b5081df03bc089c00717d503be07780cb149503be011811317d600cc0f580ef29ca2e245fa85cb0fdd03be0898beb01be2d4448d80ee81bf037c5fb85b1000e2fac089c1f32c4e2e2206fc11b0282044c0a48bb3022a2f44232815501be17640f58865071a00f20aacbd11766292c0f794e507f90526a2b811a82832fac08d8649021e35d45d9413f841616a41aa81f30465046e08d8beb03e6046c5f58bf1059a1c843d48d771711046e03683d10baa24745f885a907a22f4431c93ce822712ec5e8410f88f653940f983fd17a10416721844f04ae40da06dd5830241033e6df8e090afe386204ac1f317fd020e55d8c028103001c15040418042010203fc5cf0fdd01f6166934711f501ee8188ad480eb049c0904021917a008201fc013007d00860108023007f003c32e4021820a008403a803f111e132403d883b000e01f43b4889506920eccace945080fb008403a8080807f01d4010803f00fe01f42838113031e1b843bf8e8311250086010807b000e215401f807f00fa072c08881890dc2466c0f982d2804307bc01f807f00fa072c0888020807f00fc03d800708b901ee03d803f012a020c067882109fe2062067c5030a0e2392041c105012a13f426485330a2e01ec082803f00fe020c95b92d10e6e04343c98d7b08c613a40888820812b041403d803f00fe020c04a8511099214cc28b92b90f2a13940a48820812b025496686de812b01ec01f807f00fa033c04a88211c422392067c03f00ea01fc03e88091c42223a04ac03f00fe01f404a81cb0319025640c811513fa12dc40e4081914201d42e5888a80f700fc03d8081157620d2040c10501024b5497f4081957601ec03f807d11f2130c95b407b80ea01fc040807b11424b14399919b000e4f74490407ba56e01ec04180810e6a1cdc3dc86e325ce17141a481050c9201fc03e8e21012a35d4474409580fe02042ec809480f700fc03f8083010220b403d85d70e6a1ee497385c5104a0d2404ad3eb03d64fba03dc03f00ea01fc04092c5101100fe01f807b0e121ecc00380da80f700fc03d886100ea229c03e8007109a249203dc03f11ba00fc4848075007e229c95b87370f26025448b8abb12861ccc3bf924900f601fc040863d0632145ca1080cf11ea14148c487e71186173c73b8924819f00fc95b87370f26025448b866b02fa10d418d4095807e01fc041890908d2139c28088dc807f144c04a92f50ea65954335810f1822093401f80cf248d043e3a980830102333c65e8ccb19a5040e28995da812b043c09f85130206025403f808310964adc9688737021a1e4c97f884f1f664aaa04ac07f01020252087c4c9027e040e03f8081108e02560f793ee80eb041400c84cd0992050404a831f0a26039c03a8847023658841028505108501d6041808100ea19ac3a986f30e0a520c0814095820a05540a08019099a12c4087831d012a05fa087c07f00fa200c0bd884a812b18ac2828205092201fc03e811513fa0254410810f0f0505fe03f807d1026232c0bdc8f71c4105560828019099220640a4c11125a1050600c84c9027e050400388e8828301fc04081f727dd04fe08a92d0823702043a992670de5043e3728e20820b24ec003892525ce4ae43de41018a021c4206dc92525ce24ea065c331064e0042064c337090902a645c875a80935424101402ba4420daa00fcc5b18ba1a0a00cd68500321444080810480335a140809155238e048400c924f126204fc0a087c502aa00ac00b802d230a032c05c80cd0d02084c05483c706ce001c49b8be30482) (q (ReplayFast.packedGroup 6 0x1a8a04cc0071755021e36a86ae80f7001c5554079800e270a034c4cd003101960038bc8808b21a437485d1143d00e616a8010803f007c1644025897e0f1a00fc01f017e009400a862f27aa460409e812318a230340a58c4a803f00e400f802319d5007e00f80390c560c340098cb3008a19e433d8677027a1fc400b83b12302054461a401f807218ac33c88d5003e0c340098cb3008a070c29a404580d231fa00fc62f0cf218b433d8ceb06ca004c0de801f00ca560a01cc07b0c5619e4316867b0c5e01140ff8039014e01e460c8c4501ba068c72d8c5480f33274315830d0cf219ec317815100f231540dd813901b501ee315862d00f60114053407b808a19e431681ff184623f46828fe480f318b431781510296312c0b38c6880d319e433d86770296051461a8c41076100e6316862b03fe03ea00fc6790c5a19ec315862f0cee048401c801e801b07c4308400b80f60594315806900321324006800b0a26217c18f80790c2a039c09786c501f21b0c09a814514ea3adc538400b80d201ec00c84c90aba0b3c39187810016003438d8727058a472c03d800d099229c4741895e80d3021c04c800b001a18f40b2806903490266043807b0c9201a416687230f0235d40068ac928b21414563406982ca07ac0f993eb00d1021e04c8ad1010e2cd404e80990a0a2c9a049c2cf0e3a05fa043c00b00f602642648511010e192c0068a79065e0e22043cd7500f5002e04c80930016059403d808700f619241008069034e01ea005c0990016024e0498b5e801700340058069040201ec32581a79aea198408a81811659002e03d864b02ca4fac432876903d635d41c684b100162cec08a84650079002e55d800a834b13aca58946a82ff0cbc39491ba8133001c034809909b230ea04cc09902f319b43c641658cfe19f4338807b02f206942a7820102fe28640b28603077a2d8a0bfc16502fe2b1c0bf81a5141207dcb278b2882ff05fc2e38c3a82ff14140d281f302ca05fc089807a82ff059450581932c9e2cda0b2c67f00f619c433e97290cfe19f4338807b02f2059450a81a70a9e08040b2817f14f62d8c9ba863f0e361c9c0f482da834f153c100816502fe29ec1998b6282cb05fc33e86710b8e01ec003816500d207cc034853f059a5704180871b0e1a1ccc3db8727034e278c537823d1bee10b411241a780d214fc10081a7047a0a7c6fb85c3085612e20d3ca19066611ca0d2c67f00f619c433e972882ff472c03d4179aa7601a203dc07b000e01a40aac155105d042619684aa80f7001c034807b169e02042288b2a80f705e450b800700d207dc2e887ef059a1c743a0871b249208045b2817f00f605e450b88c5021211bc36784dd16c230ac0cfc3252cb905fe003899502f2285c03495210a122caa0bccb2b0bae19ac0bf850f0642162c0bc80690b9e30ea0bfcb2b132a14245b080070b9608042db866f16ca2ce412581d715a905e643c81088263013c5dc88eb033e18ac33492f303fe04c40c98a2f077a2eda098c62b0cd2144c07e96ad298a2aec0bc831f02fe04c414088fd02c1067e07e804f17722aec5d5819f03260064258812126862e8423485e3023207fc0c78efd060a2a520cfc9ad15762eac9a181cb2d65060e0038ba081b30a4c586404f8292065c01f87d703060d0447780fd2d5a001c28986690642036497982dd008a034402780a31799060e0cf80130f4a001c55d8a250f425794a74818327d9067e0038abb14461e841218c3305ed05260cb806703d605220c1c2430a0a13fc0fb8a1e81fb069c323864f032e001c07e8ab703e6069207ec6690c164bcc323864f032e2aec3268059000e060ca76819f29ae1c6cb5f89d10c2603f20d3c6470c9e065c3268059000e060c55d94ed014e205c0d2c6470c9e065c55d95d1033e0ff4553419f800e2aec323864f0c9a067c02c94ed153620cc5dc419f8c9e065e0818010830714f42a08bfe820b390c0828fd91d11040e003810280cb511c032417f8a263dec19f89b10215040e2f1842680e3309493d8070819f0f6406740cb8c8210ca060c28502fd02c60c181a70162067c5d140b198e22de40cb80b117be2aec2288bca81632a8c5bc8197034a2be406580b1194619bc5d185090a0226ec5e5862f0181032e0038bd3147607dc0d28af9019607fc0818057035601b400641ab834a41240d4d5d9060d040e065800717a628ec0d28af9056216bc00681a90e8214c408189ba8353001c1aa8bd28197001c5e98a3b019601620d2c1830352069400c819f1746132c0d5419f822a067a0d5c5af001906a65ed81a9034a006425884c9099a2e8c00681150caa060a0d4c1a5003213f40d481ef03e628ec5e9831d1ae219ac264887a8353382c0c141a5800e2f4c0f98059000e2f4c12e803f0fae1e9400981a4834f0164417803f0fae1e9400981f3034b4fb45ed419f83022de20cbc5cf0305064e0cb800715d607cc01a8ae9000e2bac0c98aed0b46067c2eb8ac910a601b41db90610ec238220cfc00715d627e40c98aed28a21eb4392952a8327064c0cbcaf1000e2bac577801100460656236803e83271924a628ac9000e2bac2d781f3032501be020806e83272bbc0038e0b15d50646b31905e810b0c84042418f859e231c38d85170e4e36cc34e418d8c6e12ba02ecc9f007d0086010805c830b) (ReplayFast.packedGroup 6 0x126408680610ed20e344fd80b103ee03da05fcafd000e2bdc0088023032a2bea059c5af001500de57b81f3016200dc49a8afc806f00dc0588af70166001405f80d303261324a2a838d1111034e05f818115b502fe08692ff022a064a059caf70166064c05f810d101d02fe57b803703e602c456d85cf113502ce05881f308ce20cc531864b02365314005401f803e05ea01dc01f0075029600f82708133007c1654093803e35ba03fc01f03cd01ee00f849080f3007c38f406d803e1472033c01f0b2d019600f96ea80c3007c979405b803e3f12025c01f2b09010e00f8dec806b007c8b84033803e3bb2013c1f3023100860219004800b001c0138005160200140138033001601b401a8a6500420c1c09f88711605009e0198021004e144c18f8035003203e426480e70016012c5498b9f00da04d46b485af0131012e01980210032012c258800b0a0a0e3cabe404b80420064258803509922a145b48b75022a04d49d286d100960562026c60f001500d601091cb0069012e019803980da002a01ac0050066002c0368035160600840138513007213240c58af509760edc7038c911b9900e600280330016064c2608122806b00140878033000a002c0108769096202fc08981928067008426691550042133400c81a8800b00d4019807b004e00e428a8035000a008419784c90712019201cc03500660014003807b175604540498bc8806b012c01a81f7000a008401c95d30016046cb278bae8073012c010803503ee17449db8039099a002c08d9595175900e600280350ba207dc01385130042012c9db8039009a1c94337805b0236002caec84d680b751445d6404d80420b4c08a93bf1525012e01080270a2600d40fb85d1000a132401c8c71004213243b4802702822ab430c853d1af64e2c086838d214d00e60259374806b00d451b8005006a00e44f5832f0042009c28983892376132439493a5145900e60038035000a1a14010864b148653140ff800b00da07cc01080270a26582401c80bf1b4e132451640358042009c2898321006a00cc026800b05025ca42d7842e809b0084aec8035809a0d4401a8020809b008401383210a260014342835101665ca2002c02101be0184019807b000e001401080df00c200cc1a890230041001601080df00c2191c0028bab022a13045e49495031d00e65fe80768067001c5e4801f0042009c0198a4317ce2e042e5832100721324aec92f3001612ec0b440399756090c3f44033800e0ef45f34021804e013401980df000a013c003855b0072016c31a85a500ce243c5558a43007e0d043eb87dd0faa1c743d8878517ce1504477800f120e14945e4851701a20edc2c08449077211ac0698585031a1784aee82cd03ea0082033c05b0066001402686350b4a19643eb87a51aee009c06f804f0ab63fdc50f405b804e00cc06f804d009e156c002805b0b5602947fb8a4480b700e4013803301be0134027855b000e016c5808aab14862f9401f872d0fae1f84192871d0e621d14b364039809a016c01c403380b60134008804d0066109402680330026016c0038b01001e0db2019c079004e019c190804d007e1f5c398871d00b60b340f580331602144c0844079804e019c1908079009a00fc3eb87a5002633541c685c90a7e1cc438e87d50c66009c3d096d509fa042403f4067809a001c0338a4280f3001c5f38079009a009c052803f0fae1e945c28bed01b735dc04e4079800e013401f87d717ce01e45c2407f80b601340c9813315b901e615d8bae80cf00fc3eb87a50026153c0f993ed01b5016e081804d800e2fa40f9804d170e001c03f8be8809b016cae88027009a156c06f404d970e001c5f485cf00ce002c1c8804c80cf001c5f480670e364f72033c00717d257445f9853f179e18f435484631ce60e340f995c080b75744013805b051e002a02dc00717d229240fb8b870b9e014e1c885af2bed012e38d91331f663222022c3930015009e025800b008a014c02d806703d6009c06e89c327ce00fa02dc05300f2014c097804480a701140b9801300a6019c08f899c80a701140b9803f0fae1c74088805b05a50116025800b00a6011401a404b808a012c07d811102722c1c0e58bcf0976397209cc0fb0b1e1314b58412f800e1e5c5d540fb809627242c784c50cb61f5c38e800727ba270a025c0fb00f2012c07d89b709760f4409787af138a0edc2d0806d03e60644704412f80961da207dc0fb008a044a07dc1210222012c1e8800700da03ec3b484c117562eb44518b6881f7351c9b991f700ee14e4194801701723bc2025c0450962132402580fb0396064c091c0bf021f001c58040fb899212c44d580bf00f1012e03684c90242106469883d127ca3bd40258eee81b7291c2128be6808b01140818052810f18cc02d810e808b472c0224053800e2fa4029800701f50116003808701b6011407dc9c917d22ec422a8b8681db0e5461680ec808b036c003817313862eac2db85e30089036e00380db01bb05cc55580230515036e003808717d2021c029c053013b1d5c005405380a62e1a043c019099201a400584b1010e26dc5cf8007066a0e4c5e44087810e0064034800b0962027205fc1f302750276003809c810f00642648069001612c44d58a9306fe04d49af80870e45027608a846528f65334391851b0f02)))) (q (q (ReplayFast.packedGroup 6 0x3c040402f801e013c017890313b62f0c00382a1295500be007802f007d013e0eb803f801e295c003805b03ee00fc027800500ba098c1668721079e276c0098b99015e0fe44408779024e0aac0888c6701a901760078a57000e25bc02d81f7007e0b3439187810e421ea45e1860501da2e62027c00f14ae001c02d81f7059a1c944b7803f2642276a01fc00f009e0c7c52b800700b607dc28982cd24961c840ae87a9007e0672027c00f14ae001c02d81f712de0c9416687210f520f3c08582ab04c20234b4b803f821a2e6400781812b9a02745e14013800e004a011c5a10015004e007805b012a0b343928abb000a2e64280887280232e4451083ad15bd003e003804f0022004c011800f02aa2f6431b86570fae274c60096e51721004e043801180da05540278011002601c4190803f0fae1cc438e851300ba1c6408480d880bb05540278005007e1f5489987d70e621f643d08aaf00ba2b7c0328b9080e30554002803f0fc21d143ea91330fae1c7403f80730e5e40c451c401382aa013c335806100e20c7c03f8011007e1f5c38e801300e501fe6008a53077a2c42038c66b00c2004401f87d70e621c74289804f02aa109c0398071021201ce0aa88ac8023013c32981c9002101c660083bd14a5013e0818007009e05242ad8197007e1f640118abb001e00145128aaf02aa2b7c1b68a2080db00d4213401380da171c0094029864200a2036c03f0fc21d1462f94b101350196b3291d702ba145c26a94350009004e009832d26c647d427e91f280bf0b5441186ac80bb0174b688242808f0e3c0054035800e144c01a805f190e0a44b4b8539008e30f202fc513057e488c04940358a260c7c14085ad006a017c182806504de01c46324065863e144c02f808b014a0a0403286f5085e08ac36340658a26024a02fc513063e0a042d6803501463dec1278351061a0afc085802b0936032421b80930d8a136c37a86d71612038c06040358a260314612826f0069016e02d805f13a201945dc81170a0e0a848de406580b62c3c036800503ae0194528406d93a204441508503237901964e88111059e466c0a78b8e80b7019402d800517ae11a437b808917fd019603689d10222019458781cb15760a8438b800480db020c0028bd708d22ffc4838517011101960328a5117fe25bc5eb881500da2744a9580730e360164924819f0e5901b6032806c80e719042a08a51124601cca9582b702ea03bc390871b055a0acc2ef815f02c60f3c3dc86a9030a097c2e1846b1a02025c20b4065830e2adc0328bff17ae230402c85410a222ee407e80cb00fe1c6c3fe407f833608dc03f84632b521ccc16b83148113451c5c7405b80b6300a041c0830112016c587408986a2017a017c17d005d017e587817d00be00bc044405f80be2c3a044c9490a26024c2eb82bf0b5a5014643870480f334e4167815d0e361ad427a405f80be2ffc528823d171e25bc05c816d01c200144a4815d0201017e5ff8a51047a0d4403c8685063e249c02f80bb017a0b0c061810b0492349419282e700e607fc7f68f7d028a123202fca51047a03840ae805e80f3300c587806d863e01b40838b8f157600142808bff14a21224161810b064a4c5a02fc0a727dd016e1a88abf2652294433580610aaa2742019c1171a7100be21a80298bae01e2012c50f02b6066200fcdab1b4615fc0794015a65a13340058089004a023c00f8025265a00cc266801518fa00bc00d838510ea191c33481fd02c2164402d91b4803f00940448033265a1334005808f003e00a463e401f828e00cc293852501a203ac0128089265a133400584c9002a023c6488c7d005e00b400d947f003e066402f81fd2a51009601985250a4e4cb42668297004a051c6c44025a65a13349b980890066149400584c9002a2aecb318099004a47dc97680170036007c21181990e56346c1fa894a81334cb426693e4804b026401283e907a63a8c83082592199009605f802507ba3a7c12c905a8133026405883d7218a416412c8e9c8163433c83182591d51026675090cb04b2417202fc1ff0242017c9a181710b5e418c6d483eb20b500ce01986470d3a21d4aef835f013100cea6486470d3a4cb4266800b00660224047881f013336e429a4089a65a1334264816a8067191c334953110ea0b7c0194025a0ae096474d401f8c8e039200ad32d002a1334b3184cd003e1ac42f98c6f2dce0054266801f0d6217cc012401f8992133400580070ac5005604482c1265a022455d8647099a132400a85130a5e1a74b56867d0d020d640a386470cd20d0c04c80b1003e09f2058c00b26e648540474015802a149429a4015899a002c26480b1002a00a414b83c70756023a058c1472d6a0342044c0890162191c13a80d301ba14cc26496c91576037a06ecabb0a4e04b2069d32d099202ec04480e704e902fe86383dd2185022605f91530032034c33e868104ee02240c480f101ba149429b40f181a619f4340851104ee02ec073cabb0c8e037e334801e81bb0344672959a80bf017c0d080f11a89017e02f8d4a81a714e405fc4cd00164dcc2648647000e175c1d495b30e86023a058c67d134100de058800715ee00dc05f86490ed2574c57d8d750962002c0598593032502c60038af7017e13f456d85090a0a14044bc8193000a11bc97f866b0992) (q (ReplayFast.packedGroup 6 0x6fc029402b80560582017c0070012178c053800f003e02dca884025800e00242f180a7003e013c063400d801a00242f180ac801b0094009801d000e02fc004801f05a61c6c00781810a7e00bc006809c804b001c05f8009003e3bf42f1800f009e020ca5f8721079e004ca8880b1208a009421885c10189009600485e318420374737400d88ca18f43544009804a0074027800d00e200fc041806d0086002201fc01d001a01c401280c126510036006804f28f61c94003800f194619bc02184ff00c6018402d80a2804b064c012850501310096027866f0e4a001c9ee800e801b0034027802501860102012c00d004a02040c9804f007d00960068193009e54ac3928ca30131003600e800d004a01c4196806d2652020a036c01d00e20cb402781e5016214040144025801a013c012803f80c2018c27f9590804b0e340128007001e0e5408a801301460074b27802e804b07acaaf80a6801b00340128007001e0e5400380a7008601b40278cfa801b0094003800d001d0096021801d009e00940388009801200fa012c01d0bae010c0278041004a045c19680c90251003605880830326003401f4089811e022404d8de2811f02d46f4406f80de377404b90de80df002c0478dde80db02c408b8094804b00940384067803a599a032ce590e35016e0fb805a80b33fcc6d0814b1f05012e28280790121010602191bc80773cf401d8f3123d23ccc04d8f36807701fc79b4025822e01b200fc01f008200942f1801f0082001c9a180b302e207fc9a183a920b6011402e8124804b01a4065401f863e0434b4b8907000a0dac0858f7b003e028461491aa803f009401a800703fe0c7c0869697006a144c0ce8907000a0dac0858065248202f40038a25007600747bd88f123f60c1401582e905be003c05380670d9a0164025950b02a2007a012c907021a144c18f819d2d2e00d40df801d002e009492080bd00dd01963389223192e17f2002c513063e06740df8f7b11fa001416180352d2e490400b80648083144429a810d00825a5c3ab93730a220c7c0ce8c8b015223c424e8c8507e6023404d940a8083044404585e3012602ec003800f0082004a068cf9b028a4022063c04319f502fe0f9800e816b025c87a40af899e0bfc331400b87a6002a04dc3dd0015025e1ef800a811f0fac005408d87ee002a044c3e50015021e2d4800a80ff0fa4005407d87ae002a03dc3f1001501e6260800a80eb12ec0054073876e002a037c4d10a59019626891dc800b147c00240638cd60012029c03501c101260988bba8087036433580d108de018c032804300a64cec27e806f018e4ba419581c72402002c088800f00925352037c07501b10196029850900ca034406c80af10020d6a02dd5c10025014e06c866b01a2016c0498007001e07c404a866d04c6014c005406380c60162032c0d9157601b4284807280c719b4003878d001d01761c8800a806734cc1138ef6803b00cc00a8007001e004c29f801d1576001404b80a3013a01bc23481f70a7e02bc32293b8806719a40308abb002a036400e8095000e003c00985c9106d007655d8005002a004c20a803301a6140407e80650d32145c270878f0f4e1fb4b568007001e0dcc2938015000e007403185ff11fa0172032c015157600140098007001e176c2f480590b461054003800f2a7a1edc3d3837280672aec0028015000e003c01985db0bd2016400984152a7a1edc3d380da8067144400a8007001e2aec00285010bf2175c009853f0066517428b914708c611a470d8064806700542fc8033000e003c55d80050a02002c03c864d1ab2016203cc015000e2aec3f68005002610542eb805d83fe029c1889042806700542fc85d70cfe00ccb56869b112e02d4b778a3c8067514c2fc85d7002a001c0bb80330016517434a81dc8067005432680590c622aec0028013001e14fc6bb87a30f9e00ca02dc0c9063500ce03281f700f900be039818100e100960b780048027001c04d800f004a004c017808d00ba173c04380330192175c196948b00f60012019c02f011a004c02e8509049621ca012c025011e01fc04d8509005e0234003800f10e61c4c19c402580fe004c017808d00ba001c0078025000a0cb4043863d0a321a3c61987f8804b01fc0198007001e00bc046801300ba021c31e832d08de14540fb8079249604340ae832b004900ce0278013005e00cc06a866f011a023c125805c806700cc03f805b0112141404d4033806600a60148004806700cc05f808909fe00cc03f805b800e3da40074033811213fc009802f011a01741968033011e0324289804f0fce19bc9248725095500ce044801300ba00bc046832d02c600ca007c00f00b5037600788c880b3003c02c40a7801e029a06cc00f128103560078902816f003c05b40d3801e53b2068c00f1e1d032e0078e5a8193003c21a40c3801e3472060c00f2c8502fe00795408177003c41840b1801e2dc2057c00f1519028e0078a26813b003c5be409b801e2e6204cc00f15c9025e00788da812b003c4d24093801e2562047c00f13b502360078b188113003c5e14087801e2f82041c00f146902060078a0480ff003c52b4073801e2e72038c00f178d01b600789de80cb003c51f405d801e302201fc00f136500be007803f005e001401a89db0222058c16b8d38809f) (ReplayFast.packedGroup 6 0x7c00a81170025002e00f80030752007c00d8999001601742eb80b30072209c700401b803e0484022811501663d3a001c01f006a202c001802d133d000e00f8121268600d4001801f02424d0c1d4800d0027072c7744003801a01e40e5803100050036006801f00da0004041805b0a0a5334017400d803e01b403c801f001a01b402280130102006c03480b30255006e00f800d00da023c0c04013803e01b4022801b003e01b428285cf0025006e00f806d022a01acae5804d003e01b401481f328dd004e00f959100d9003600f807100da045402c85050ddd000600f801b001a00040368013000e007402181150c76018400f806d00c601c423382cf0a8230da009c025003e0004036801b000e0154029811700fa04840448087003e017c1d48f4e8003007c0038013003a0084006801b004e4d0c4e98001065a0194167402780c200ec0438085085d00860108033003e05f400a80270005008e4718028801b007c00d8023002601f400e800714a6012402180ff022a0ac416987210dfa0224043800c804700ac011832d000218ec34693a50ff100ae003801b009e00040ba8070804700ac00f801b000e046200dc01f003601b4011863b000207cca35402b803e01b4000863b28d5008e00d8022804f022401c4023803e00740158b728037008400981150066009c336803b004601149f487ab0f02006a013c02101120454022807929bd006e0228487004e537a001c1cb0005002e00f800b003500c603d8ef4805b011c03c957c8057173c3c64001802600ec01c85db0056004c2ba803b0062021c01680cf00020cb46fa403180ee207c033402b805600bc03980870aea176c01c802d1c12207c2ff402d879a214c2ff85d7011900ae01d80250aea022a013c66d08fe11f402882ce804b0b54009400185ca0002010c07d0025006e00a894c8027006c000400b8002093c00381ff01260224009800b02420ac401c8019285207c408c81cb00f21b4c63540199df6207c6994017806e0002009c0010016006c0f7803b05a61c8c3c0806d00f200bc2328e83007a011400380548017023c00580ab0562093c0038083268605c401c80412892425a005c759000e0ac4127934302e2168ca2887ad0e8a1bfcb3c40018062009c03f8001004a002c00087c50025002e1e583cd005a03340a14001804a0064013802b002e002c06b875900fe0084105800080434dcc3a78c831ac6041413a8d1a8017009c0158017024201fc0058019804e00ac09b8017804e01fc00e801726e601dc90092ed120e06648fd80f51a5600640104017802e009c015807f015e00fa00bc017004e00ac03f806f015e3244483401980320244547405f80da011402380588033006402f401180320042049c019041d024600c8822811f00644bb40059d6e0012046c0192af5022e00c9632811353140024083aba60012040c01919c101fe266800480fb192c00240758c920012038c019161901b600c819280d700645714069803225d202dc01915c1016600c8ade80ab00644be40538032299a027c01913fd013600c89f680870064588403babb2001201bc0190352001201ac015135900ce25891a5000900be00c8036805713240024017800a005c6f18829005d005e002802b099a4bb48fb80771e6e005c05c813d01a100c64148004805f40240358151070e4a1c79b402b800a43cc332802b1e6e4a1c7cd814d201100ae0a99008804f4554002401f8032044c002401b80320c1a00ac0050032006c00a801f107a001400c8015153a009c6d7809f1781009e394871d27ba001c024401f803e0064a568192803f001400c801b000e027c54a8a97003e30ec2e78a80803f001c0bc8a94803700640c981cb000a57640038015003e00ac013801b1cfd00ae00c819300924d0cacc402783e601d401c91b305a5007e00f850916cd007e0c181f302224dfc67d401b8032064c1ab83550e81006600280690bc6001c00c801b004e011c08e401b803207fc015802f0242006c020807f1e0d006e0ff802b005e048400f8f0c803300140ff802b005e048400c8031007648041d7801b1e1a4d0c02a8d1a8037001401a801b005600bc0908305008200cc1178c0f1df500ee015802f02423c04020905a806b00ac01781211a6601046d44031800a00bc00c84b1004e0cd4a14402f800a006c182802b063e01a401a851301f20a0401c8007075207fc0178d5d00b21bc409a8030805f001400d8035000e07fc0348039005e0c7c2898281060a03e40238045023a2a1c5bb81351aa100be0028035000e009c00d81ff005601a41d4831f0a260a0418280f9003e00e40178d3328fe14aa013c02b004d006e002802500d200ea005d65900ee47dc7988f37017a006c00583c91e6500ee021802b003e048401d4043800a001c0158043075221c418f836b103e241c648804c808701a4002403382ae00ca020c0b3000e4d0a01fd1e9002500be7c2805900f601f46d1402b81160012009c0891bbe022400990ea800704549d28002804b21c40024013811a43a2007c769000b001c002400d807208d2002c0050026003c004c0b32b3d00163ab80250012001c2f181ff014e007c00696971da234cc786801f045e3bec0028906801b001c01280090a26004c18f85e3001a07fca3f830d01d200bc483855108a600ac7bd82c311fa))) (q (ReplayFast.packedGroup 3 0xa42898061010a00cc016842f0d8e14641158d7c802b003400180b30072015c0048015010a10bc0304001801a000400c801b000607cc059803900ae008401187ef0b9e00aa011c0290002140401540198032011403c8115059e537c39087230cda1ea43c084870c0e07cc2b04019800601e408a80230002045401c800d03fe29340f782b105a6006439192ed005e1e046d0804b0061007e00f81188067007c0524031803e3dc2017c01f230500b600f8ba08057007c5b64027803e28ba012c01f176d008600f8a308037007c5da4015803e28ca009c01f1789002e00f80488007007c00183a9001a04840058015008a) (q (ReplayFast.packedGroup 2 0xa408a8004801700240228001001e12c4001800b00524f443c1872527b9002e004800b022a011405992428017000400784b1001201140058505022a0b3c3918781090e119450e400b8002003c2588009008a55f2004c01d001a002c0048012801b003400a80250032009c00f82b103650066001800d0642) (ReplayFast.packedGroup 0 0xb80070012007400580010022141451295908003000400480750006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35012 : (runProg 6 (evenMask 217) (s35012,get4 s35012 0) p35012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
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
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h29 h30 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s35012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3966,(R (R Z7421 u80 80) u116 116),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),Z5242,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1848,(R Z5859 u117 117),Z1848,Z1848⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6861 u116 116),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,(R (R Z7595 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5454 u102 102),Z1129,Z1129⟩,⟨Z2151,(R Z6228 u116 116),Z2151,Z2151⟩,⟨(R u126 Z3209 126),Z6971,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4602 u107 107),(R Z7774 u116 116),(R u65 Z424 65)⟩,⟨Z1392,Z5626,Z1392,Z1392⟩,⟨(R u62 Z2356 62),(R Z6636 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3519,Z7087,Z3519,Z3519⟩⟩,⟨⟨Z654,(R Z4987 u117 117),Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z5726 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z6776,Z2634,Z2634⟩,⟨Z3713,Z7206,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4091,Z7489,(R u65 Z26 65)⟩,⟨(R u20 Z974 20),(R Z5262 u102 102),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5988,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2960 121),Z6887,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z284,(R Z4455 u117 117),Z7636,Z284⟩,⟨(R u71 Z1169 71),(R Z5475 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R Z6300 u80 80),Z2194,Z2194⟩,⟨Z3317,(R Z7017 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4679 u117 117),(R Z7832 u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R (R Z5654 u102 102) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u112 Z2430 112),Z6719,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3568,Z7107,Z3568,Z3568⟩⟩,⟨⟨Z703,(R Z5007 u102 102),Z703,Z703⟩,⟨Z1752,(R Z5755 u107 107),Z1752,Z1752⟩,⟨Z2669,Z6798,Z2669,Z2669⟩,⟨Z3763,(R (R Z7255 u28 28) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4208,(R Z7522 u28 28),(R u1 Z44 1)⟩,⟨(R u29 Z1041 29),(R Z5284 u107 107),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u7 Z1990 7),Z6040,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6908,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4506,(R Z7703 u116 116),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R Z5504 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u12 Z2257 12),(R Z6410 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3382,Z7049,Z3382,Z3382⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4720 u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1597,(R Z5675 u107 107),Z1597,Z1597⟩,⟨(R u57 Z2518 57),Z6741,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,Z7138,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R Z5028 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z5782,Z1791,Z1791⟩,⟨(R Z2743 u61 61),Z6817,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3824,(R (R Z7297 u28 28) u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4247,(R Z7550 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),Z5433,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6162 u116 116),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6937 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4554 u107 107),(R Z7742 u28 28),(R u7 Z341 7)⟩,⟨Z1369,(R Z5603 u102 102),Z1369,Z1369⟩,⟨(R Z2316 u61 61),(R Z6548 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3454,(R Z7070 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u29 Z605 29),(R Z4955 u102 102),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1643,(R Z5703 u117 117),Z1643,Z1643⟩,⟨(R Z2585 u58 58),Z6758,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3663,(R Z7170 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z849 65),Z5209,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,(R (R Z5812 u107 107) u117 117),Z1826,Z1826⟩,⟨Z2838,(R Z6842 u28 28),Z2838,Z2838⟩,⟨Z3864,(R Z7355 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4071,(R (R (R Z7448 u28 28) u80 80) u104 104),(R u1 Z13 1)⟩,⟨Z917,(R Z5247 u102 102),Z917,Z917⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5871 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6867 u116 116),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4426 u102 102),Z7599,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5459 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u58 58),Z6244,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3231,(R Z6982 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R Z4615 u107 107),(R Z7792 u116 116),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5631,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2368 62),(R Z6656 u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3527,Z7091,Z3527,Z3527⟩⟩,⟨⟨(R Z673 u30 30),Z4992,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1703 65),(R Z5731 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R (R Z6783 u28 28) u80 80),Z2652,Z2652⟩,⟨Z3722,(R Z7217 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4103,Z7494,(R u65 Z30 65)⟩,⟨(R u20 Z982 20),(R Z5267 u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1928,Z6000,Z1928,Z1928⟩,⟨(R u121 Z2964 121),(R Z6891 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4464,(R (R Z7650 u28 28) u116 116),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5480 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,(R (R Z6312 u28 28) u80 80),Z2209,Z2209⟩,⟨Z3323,(R (R Z7029 u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z493,Z4692,Z493,Z493⟩,⟨(R u29 Z1555 29),(R (R Z5659 u102 102) u117 117),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2441,Z6725,Z2441,Z2441⟩,⟨Z3574,Z7119,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R Z5012 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u102 102),(R Z5760 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u20 Z2676 20),(R Z6804 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3780,(R Z7263 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4216,(R (R Z7529 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5290,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z6068,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z6919,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4516 u102 102),Z7712,(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5588,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2280 112),(R Z6454 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3388,Z7056,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z550 12),Z4925,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1602 u93 93),Z5681,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 Z2547 121),Z6745,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R Z7143 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u12 Z759 12),Z5034,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1814,(R Z5790 u107 107),Z1814,Z1814⟩,⟨(R u62 Z2777 62),Z6822,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,(R (R Z7302 u80 80) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,(R Z7568 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,Z5438,Z1113,Z1113⟩,⟨(R u57 Z2095 57),Z6178,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6941 u80 80) u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4567,(R (R Z7749 u28 28) u104 104),(R u71 Z361 71)⟩,⟨Z1374,(R Z5608 u107 107),Z1374,Z1374⟩,⟨(R Z2321 u61 61),(R Z6556 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3470,(R Z7074 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z621,Z4960,Z621,Z621⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5709 u102 102),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2605,(R Z6762 u116 116),Z2605,Z2605⟩,⟨Z3670,(R Z7178 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z856 65),(R Z5213 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,Z5826,Z1830,Z1830⟩,⟨(R u120 Z2856 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3874,(R Z7393 u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R (R Z7459 u80 80) u116 116),(R u1 Z18 1)⟩,⟨Z961,Z5252,Z961,Z961⟩,⟨Z1873,Z5964,Z1873,Z1873⟩,⟨(R u121 Z2952 121),(R Z6872 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z264,(R Z4434 u107 107),Z7608,Z264⟩,⟨(R u7 Z1146 7),(R Z5464 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2173,Z6260,Z2173,Z2173⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6993 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4631,(R Z7808 u104 104),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5642,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6680 u104 104),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3533,Z7096,Z3533,Z3533⟩⟩,⟨⟨(R Z678 u30 30),Z4997,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1724,(R Z5742 u102 102),Z1724,Z1724⟩,⟨Z2658,(R (R Z6788 u80 80) u104 104),Z2658,Z2658⟩,⟨Z3738,(R Z7222 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4113,(R Z7502 u28 28),(R u65 Z34 65)⟩,⟨(R (R u20 Z991 20) u28 28),Z5272,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1937,Z6016,Z1937,Z1937⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),(R Z4478 u107 107),(R Z7676 u116 116),(R u7 Z309 7)⟩,⟨(R u20 Z1193 20),Z5487,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2242,(R Z6336 u80 80),Z2242,Z2242⟩,⟨Z3337,Z7039,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z499 12),Z4703,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u29 Z1564 29),Z5664,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z6733 u80 80),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3591,(R Z7129 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R Z5017 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u102 102),Z5766,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u20 Z2686 20),(R Z6808 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3789,(R Z7273 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,Z7535,(R u65 Z68 65)⟩,⟨Z1077,Z5301,Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z6110 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z6924,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4531 u102 102),(R Z7733 u28 28),(R u71 Z333 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5593,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2295,(R Z6476 u104 104),Z2295,Z2295⟩,⟨Z3433,Z7060,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z557 12),Z4929,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1606,Z5686,Z1606,Z1606⟩,⟨Z2561,Z6750,Z2561,Z2561⟩,⟨Z3644,(R Z7153 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),Z5045,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5795 u107 107),Z1818,Z1818⟩,⟨(R u62 Z2790 62),(R Z6829 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3841,Z7320,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4332,(R Z7586 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,Z5444,Z1119,Z1119⟩,⟨(R u121 Z2117 121),(R Z6194 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),Z6950,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R Z4575 u117 117),(R (R Z7757 u28 28) u116 116),Z387⟩,⟨Z1379,Z5615,Z1379,Z1379⟩,⟨Z2336,Z6572,Z2336,Z2336⟩,⟨Z3475,(R Z7078 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z638,Z4965,Z638,Z638⟩,⟨(R u1 Z1666 1),(R Z5715 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,Z6766,Z2611,Z2611⟩,⟨Z3690,(R (R Z7192 u28 28) u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u20 Z877 20),(R Z5218 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1834,Z5831,Z1834,Z1834⟩,⟨(R u120 Z2860 120),Z6850,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3878,(R (R Z7401 u28 28) u80 80),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4083,(R Z7470 u80 80),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),Z5257,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,Z5974,Z1894,Z1894⟩,⟨(R u121 Z2956 121),(R Z6883 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,Z4450,Z7622,Z268⟩,⟨(R u71 Z1161 71),(R Z5469 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2183,(R Z6288 u116 116),Z2183,Z2183⟩,⟨(R Z3258 u128 128),(R Z7007 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z473,Z4644,Z7822,Z473⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5648 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2413,Z6714,Z2413,Z2413⟩,⟨Z3551,Z7101,Z3551,Z3551⟩⟩,⟨⟨(R Z699 u80 80),(R Z5002 u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1735,(R (R Z5748 u102 102) u117 117),Z1735,Z1735⟩,⟨(R Z2663 u116 116),Z6794,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3753,(R Z7248 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,Z7513,(R u1 Z40 1)⟩,⟨(R u29 Z1025 29),(R Z5279 u107 107),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u7 Z1981 7),Z6028,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z6899 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4490,Z7697,(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),Z5498,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2250,Z6368,Z2250,Z2250⟩,⟨Z3373,(R Z7043 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z531,(R Z4713 u117 117),Z531,Z531⟩,⟨Z1585,Z5670,Z1585,Z1585⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6737,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3596,(R Z7133 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),(R Z5023 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1782,Z5777,Z1782,Z1782⟩,⟨Z2735,Z6812,Z2735,Z2735⟩,⟨Z3806,(R (R Z7285 u104 104) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z87,Z4235,(R Z7541 u104 104),Z87⟩,⟨Z1088,(R Z5309 u117 117),Z1088,Z1088⟩,⟨(R Z2052 u48 48),Z6120,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6928,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4540 u102 102) u117 117),(R Z7737 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5598 u102 102),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2304,(R Z6534 u28 28),Z2304,Z2304⟩,⟨Z3443,Z7064,Z3443,Z3443⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4935,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5697,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2576,(R Z6754 u28 28),Z2576,Z2576⟩,⟨Z3651,Z7162,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),Z5050,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5806 u107 107),Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R Z6837 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3860,Z7326,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4351,(R Z7591 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1125,Z5449,Z1125,Z1125⟩,⟨(R Z2131 u107 107),(R Z6216 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3205 126),(R Z6961 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4587,(R (R Z7768 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1388,(R Z5620 u107 107),Z1388,Z1388⟩,⟨Z2346,Z6592,Z2346,Z2346⟩,⟨Z3508,Z7083,Z3508,Z3508⟩⟩,⟨⟨(R Z650 u93 93),(R Z4982 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1678 1),(R (R Z5720 u102 102) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2619,Z6771,Z2619,Z2619⟩,⟨Z3703,(R (R Z7200 u80 80) u116 116),Z3703,Z3703⟩⟩,⟨⟨Z897,Z5237,Z897,Z897⟩,⟨Z1838,(R Z5853 u117 117),Z1838,Z1838⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6856,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨Z3882,(R Z7412 u80 80),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,(R (R Z7442 u80 80) u116 116),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5243 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1853,Z5862,Z1853,Z1853⟩,⟨(R u57 Z2939 57),Z6863,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4368,(R Z7596 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5455 u102 102) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u58 58),Z6232,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6972 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4603 u107 107),(R Z7777 u104 104),(R u65 Z427 65)⟩,⟨Z1393,Z5627,Z1393,Z1393⟩,⟨(R u62 Z2358 62),Z6644,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3521,Z7088,Z3521,Z3521⟩⟩,⟨⟨Z657,Z4989,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5727 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R Z6779 u80 80),Z2635,Z2635⟩,⟨Z3715,Z7207,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4092,Z7490,(R u65 Z27 65)⟩,⟨(R u20 Z976 20),(R Z5263 u102 102),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1923 u117 117),(R Z5990 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,(R Z4456 u117 117),Z7637,Z287⟩,⟨(R u71 Z1171 71),(R Z5476 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z6304 u80 80),Z2196,Z2196⟩,⟨Z3318,(R Z7020 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4685,(R Z7842 u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5655 u102 102),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u112 Z2431 112),Z6722,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3569,(R Z7108 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5008 u102 102) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1753,(R Z5756 u107 107),Z1753,Z1753⟩,⟨(R u20 Z2670 20),Z6799,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3775,Z7257,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4211 u102 102),(R Z7525 u28 28),(R u1 Z45 1)⟩,⟨Z1046,Z5286,Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z6044 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z6909,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4507,Z7705,(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R Z5505 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u12 Z2258 12),(R Z6412 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3384,(R Z7051 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z545 u107 107),Z4731,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1598,(R (R Z5676 u107 107) u117 117),Z1598,Z1598⟩,⟨(R u121 Z2535 121),Z6742,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z7139,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),Z5030,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1794,(R Z5784 u117 117),Z1794,Z1794⟩,⟨(R Z2744 u61 61),(R Z6819 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3825,(R Z7298 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R (R Z7559 u104 104) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5434 u107 107),Z1103,Z1103⟩,⟨Z2083,(R Z6164 u116 116),Z2083,Z2083⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6938 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4556 u107 107),(R (R Z7743 u28 28) u104 104),(R u7 Z342 7)⟩,⟨Z1370,(R (R Z5604 u102 102) u117 117),Z1370,Z1370⟩,⟨(R Z2318 u61 61),(R (R Z6550 u28 28) u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3456,(R Z7071 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u29 Z609 29),Z4956,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R Z1654 u128 128),(R Z5704 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2586 u58 58),(R Z6759 u104 104),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3665,(R Z7173 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z851 65),Z5210,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R (R Z5813 u107 107) u117 117),Z1827,Z1827⟩,⟨(R Z2848 u56 56),(R (R Z6843 u28 28) u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3866,(R Z7356 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4072,(R (R Z7449 u28 28) u80 80),(R u1 Z14 1)⟩,⟨(R u20 Z926 20),Z5248,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5956,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2949 121),Z6868,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4427 u102 102),(R Z7600 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5460 u102 102) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u58 58),Z6248,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6983,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4616 u107 107),(R Z7798 u104 104),Z436⟩,⟨(R (R Z1443 u76 76) u90 90),Z5638,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6664,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3528,Z7092,Z3528,Z3528⟩⟩,⟨⟨(R Z675 u30 30),(R Z4993 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1704 65),(R Z5738 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R Z6784 u80 80),Z2655,Z2655⟩,⟨Z3733,Z7218,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4104,Z7495,(R u65 Z31 65)⟩,⟨(R u20 Z983 20),(R Z5268 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1931,Z6004,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6892,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4466,Z7654,(R Z296 u102 102)⟩,⟨Z1182,Z5482,Z1182,Z1182⟩,⟨Z2210,(R Z6316 u80 80),Z2210,Z2210⟩,⟨Z3326,(R Z7032 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z494 12),(R Z4695 u117 117),(R u12 Z494 12),(R u12 Z494 12)⟩,⟨(R u29 Z1556 29),(R Z5661 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2443,(R Z6726 u104 104),Z2443,Z2443⟩,⟨Z3575,Z7124,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),Z5013,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u102 102),Z5762,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2680,Z6805,Z2680,Z2680⟩,⟨Z3782,Z7265,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4219 u107 107),Z7531,(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5291,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6102,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4519 u102 102) u107 107),(R Z7713 u104 104),(R u71 Z330 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5589 u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2282,Z6460,Z2282,Z2282⟩,⟨Z3390,Z7057,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z551 12),(R Z4926 u102 102),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1603 u93 93),Z5682,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2548 121),(R Z6746 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,Z7146,Z3635,Z3635⟩⟩,⟨⟨(R u12 Z770 12),Z5035,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1815 u107 107),(R Z5791 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2780 62),Z6823,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3837,(R Z7303 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z141,Z4324,Z7569,Z141⟩,⟨Z1114,(R Z5439 u117 117),Z1114,Z1114⟩,⟨(R u57 Z2097 57),Z6180,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6942 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4568,(R (R Z7752 u28 28) u116 116),(R u71 Z363 71)⟩,⟨Z1375,Z5611,Z1375,Z1375⟩,⟨Z2325,(R (R Z6562 u28 28) u116 116),Z2325,Z2325⟩,⟨Z3471,(R Z7075 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z626,Z4961,Z626,Z626⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5711 u102 102),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2607 u116 116),Z6763,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3671,(R Z7188 u80 80),Z3671,Z3671⟩⟩,⟨⟨Z864,Z5214,Z864,Z864⟩,⟨Z1831,Z5827,Z1831,Z1831⟩,⟨(R u120 Z2857 120),(R Z6847 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3875,(R Z7398 u80 80),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4079 u102 102),(R Z7461 u80 80),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z5253,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,Z5968,Z1876,Z1876⟩,⟨(R u121 Z2953 121),(R Z6874 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z265,(R Z4435 u107 107),Z7612,Z265⟩,⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,Z6268,Z2175,Z2175⟩,⟨Z3254,(R Z6995 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z453 12),(R Z4635 u117 117),(R (R Z7810 u104 104) u116 116),(R u12 Z453 12)⟩,⟨(R u29 Z1461 29),(R Z5643 u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R (R Z6684 u104 104) u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3534,(R Z7097 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z683,(R Z4998 u117 117),Z683,Z683⟩,⟨Z1726,(R (R Z5743 u102 102) u117 117),Z1726,Z1726⟩,⟨(R Z2660 u116 116),(R Z6789 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3739,Z7223,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,Z4116,Z7503,Z35⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5273 u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1939,Z6020,Z1939,Z1939⟩,⟨(R u57 Z3019 57),(R Z6896 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4480 u107 107),(R Z7683 u116 116),(R u7 Z317 7)⟩,⟨(R u20 Z1194 20),Z5494,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2244,(R (R Z6342 u80 80) u116 116),Z2244,Z2244⟩,⟨Z3339,Z7040,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z500 12),Z4704,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u29 Z1566 29),Z5666,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6734,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3593,(R Z7130 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u102 102),Z5767,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2723,Z6809,Z2723,Z2723⟩,⟨Z3801,Z7274,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4230,Z7536,(R u65 Z69 65)⟩,⟨Z1079,Z5302,Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z6112 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨Z334,(R Z4532 u102 102),(R Z7734 u28 28),Z334⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5594 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2297,Z6484,Z2297,Z2297⟩,⟨Z3434,Z7061,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z559 12),Z4931,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1614,Z5693,Z1614,Z1614⟩,⟨Z2563,Z6751,Z2563,Z2563⟩,⟨Z3645,(R Z7156 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),Z5046,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z5802 u107 107),Z1819,Z1819⟩,⟨(R u62 Z2792 62),Z6830,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,(R Z7322 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4334 u107 107),(R Z7588 u28 28),(R Z190 u84 84)⟩,⟨Z1121,(R Z5445 u107 107),Z1121,Z1121⟩,⟨(R u121 Z2119 121),(R Z6196 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z6953,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4576 u117 117),(R (R Z7759 u28 28) u104 104),(R u1 Z392 1)⟩,⟨Z1381,Z5616,Z1381,Z1381⟩,⟨Z2342,Z6576,Z2342,Z2342⟩,⟨Z3501,(R Z7079 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z646 u93 93),Z4979,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1668 1),(R Z5716 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2612 u116 116),Z6767,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3691,(R Z7195 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5221,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1835,(R Z5833 u117 117),Z1835,Z1835⟩,⟨Z2868,(R Z6851 u104 104),Z2868,Z2868⟩,⟨Z3879,(R Z7403 u80 80),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R (R Z7472 u80 80) u116 116),(R u65 Z23 65)⟩,⟨Z969,(R Z5258 u102 102),Z969,Z969⟩,⟨Z1897,Z5976,Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6884,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z269,Z4451,(R Z7623 u104 104),Z269⟩,⟨(R u71 Z1163 71),Z5471,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2185,Z6292,Z2185,Z2185⟩,⟨(R Z3259 u128 128),Z7009,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z484,Z4648,(R Z7823 u104 104),Z484⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5649 u117 117),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2423 u48 48),Z6715,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3563,Z7103,Z3563,Z3563⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5003 u102 102) u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1740,(R (R Z5749 u102 102) u117 117),Z1740,Z1740⟩,⟨(R Z2664 u116 116),Z6795,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3754,(R (R Z7252 u28 28) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4203,Z7515,(R u1 Z41 1)⟩,⟨(R u29 Z1028 29),(R Z5280 u107 107),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u7 Z1984 7),Z6030,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z6900,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4494,Z7698,(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R Z5499 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u12 Z2251 12),Z6380,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3375,Z7044,Z3375,Z3375⟩⟩,⟨⟨(R Z540 u76 76),(R Z4715 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1586,Z5671,Z1586,Z1586⟩,⟨Z2507,(R Z6738 u28 28),Z2507,Z2507⟩,⟨Z3610,(R Z7134 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R Z5024 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z5778,Z1787,Z1787⟩,⟨Z2738,Z6814,Z2738,Z2738⟩,⟨Z3808,(R Z7288 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4236,(R Z7544 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),Z5312,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2053 u56 56),(R Z6130 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6933 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4545 u102 102),(R (R Z7739 u28 28) u116 116),(R u7 Z338 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R (R Z5599 u102 102) u107 107),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2306,(R Z6536 u28 28),Z2306,Z2306⟩,⟨Z3446,(R Z7066 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4936,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1633,(R Z5698 u117 117),Z1633,Z1633⟩,⟨(R Z2581 u58 58),Z6755,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3656,(R Z7164 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),(R Z5052 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R (R Z5807 u107 107) u117 117),Z1823,Z1823⟩,⟨Z2825,(R Z6839 u28 28),Z2825,Z2825⟩,⟨Z3861,(R Z7327 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,Z4352,(R (R Z7592 u28 28) u104 104),Z194⟩,⟨Z1126,(R Z5450 u117 117),Z1126,Z1126⟩,⟨Z2136,Z6220,Z2136,Z2136⟩,⟨(R u126 Z3206 126),Z6962,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4588,Z7769,(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5621 u107 107) u117 117),Z1389,Z1389⟩,⟨Z2347,(R Z6596 u116 116),Z2347,Z2347⟩,⟨Z3509,Z7084,Z3509,Z3509⟩⟩,⟨⟨(R Z651 u93 93),Z4983,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1689 65),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z6772,Z2620,Z2620⟩,⟨Z3707,Z7202,Z3707,Z3707⟩⟩,⟨⟨Z909,(R Z5238 u107 107),Z909,Z909⟩,⟨Z1839,Z5855,Z1839,Z1839⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6857,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3883,(R (R Z7413 u28 28) u80 80),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R (R Z7444 u28 28) u80 80),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),Z5245,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1859,(R Z5864 u117 117),Z1859,Z1859⟩,⟨(R u57 Z2940 57),(R Z6864 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4422,Z7597,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5456 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u58 58),(R Z6236 u80 80),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3211,Z6976,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),(R Z4604 u107 107),(R Z7780 u116 116),(R u65 Z428 65)⟩,⟨Z1427,(R Z5628 u117 117),Z1427,Z1427⟩,⟨(R u62 Z2365 62),(R Z6648 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3524,Z7089,Z3524,Z3524⟩⟩,⟨⟨Z663,Z4990,Z663,Z663⟩,⟨(R u65 Z1700 65),(R (R Z5728 u102 102) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,(R Z6780 u80 80),Z2637,Z2637⟩,⟨Z3716,Z7211,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4099,(R Z7491 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z977 20),(R (R Z5264 u102 102) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1925,(R Z5992 u28 28),Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,Z4462,(R Z7643 u28 28),Z290⟩,⟨(R u71 Z1172 71),(R (R Z5477 u107 107) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z6308 u80 80),Z2198,Z2198⟩,⟨Z3319,(R Z7025 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),Z4687,(R (R Z7844 u104 104) u116 116),(R Z491 u90 90)⟩,⟨Z1553,(R Z5657 u102 102),Z1553,Z1553⟩,⟨(R u112 Z2435 112),Z6723,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3570,Z7111,Z3570,Z3570⟩⟩,⟨⟨Z705,(R Z5010 u102 102),Z705,Z705⟩,⟨Z1754,(R (R Z5757 u107 107) u117 117),Z1754,Z1754⟩,⟨Z2674,Z6800,Z2674,Z2674⟩,⟨Z3776,(R Z7260 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4212 u102 102),(R (R Z7526 u28 28) u104 104),(R u65 Z62 65)⟩,⟨(R Z1070 u93 93),Z5287,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),Z6056,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z6911,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4508,(R Z7707 u104 104),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z5508,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2262 12),Z6416,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3385,Z7054,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z547 12),Z4732,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1600 u93 93),(R Z5678 u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2541 121),(R Z6743 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7140 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),Z5031,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1797,(R Z5785 u117 117),Z1797,Z1797⟩,⟨(R Z2745 u61 61),Z6820,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3830,(R Z7299 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4252,(R Z7562 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5435,Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z6172,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3120 u128 128),(R Z6939 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4559,(R (R Z7746 u28 28) u116 116),(R u7 Z343 7)⟩,⟨Z1372,(R Z5606 u102 102),Z1372,Z1372⟩,⟨(R Z2319 u61 61),(R (R Z6552 u28 28) u104 104),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3458,(R (R Z7072 u28 28) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u29 Z615 29),(R Z4957 u107 107),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5707,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2592,Z6760,Z2592,Z2592⟩,⟨Z3666,Z7175,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z853 65),(R Z5211 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,Z5823,Z1828,Z1828⟩,⟨(R Z2850 u56 56),(R Z6844 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3868,(R (R Z7357 u28 28) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4073,(R (R Z7450 u28 28) u80 80),(R u1 Z15 1)⟩,⟨Z943,(R Z5249 u107 107),Z943,Z943⟩,⟨(R (R Z1870 u104 104) u116 116),Z5958,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2950 121),(R Z6869 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z247,Z4430,Z7601,Z247⟩,⟨(R u7 Z1143 7),(R Z5462 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z6252,Z2164,Z2164⟩,⟨(R (R Z3233 u61 61) u64 64),Z6986,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R Z4620 u107 107),Z7799,Z440⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5639 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z6668 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3530,(R Z7093 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R Z676 u30 30),Z4994,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1712,(R (R Z5739 u102 102) u117 117),Z1712,Z1712⟩,⟨Z2656,(R Z6786 u80 80),Z2656,Z2656⟩,⟨Z3735,Z7219,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4107 u117 117),(R Z7499 u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z986 20),Z5269,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1933,Z6008,Z1933,Z1933⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6893,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4472 u102 102),(R Z7655 u104 104),(R Z297 u102 102)⟩,⟨(R u20 Z1183 20),Z5483,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2212,(R Z6328 u80 80),Z2212,Z2212⟩,⟨Z3328,Z7037,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z496 12),(R Z4696 u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u29 Z1557 29),(R Z5662 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2453 u107 107),Z6731,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3579,(R Z7126 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z714 7),Z5015,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u102 102),Z5763,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u20 Z2681 20),Z6806,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3783,Z7266,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4220 u107 107),Z7532,(R u65 Z66 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5298,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),Z6104,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),(R Z6922 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4520 u102 102) u107 107),(R Z7716 u116 116),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5590,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2285 112),Z6468,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3425,(R Z7058 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z553 12),Z4927,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1604,(R Z5683 u117 117),Z1604,Z1604⟩,⟨(R Z2556 u117 117),Z6748,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3641,(R Z7147 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R Z782 u48 48),Z5042,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1816 u107 107),(R (R Z5792 u107 107) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2781 62),Z6826,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3839,Z7308,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4328 u102 102),(R Z7578 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1116,Z5441,Z1116,Z1116⟩,⟨Z2105,Z6184,Z2105,Z2105⟩,⟨(R u62 Z3191 62),Z6948,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4570,(R Z7753 u28 28),(R u71 Z366 71)⟩,⟨Z1376,Z5612,Z1376,Z1376⟩,⟨Z2332,(R (R Z6564 u28 28) u116 116),Z2332,Z2332⟩,⟨Z3472,(R Z7076 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z629,(R Z4962 u117 117),Z629,Z629⟩,⟨Z1659,(R Z5712 u102 102),Z1659,Z1659⟩,⟨(R Z2608 u116 116),(R Z6764 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3677,(R Z7189 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u26 Z873 26),Z5216,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1832,(R Z5828 u117 117),Z1832,Z1832⟩,⟨(R u120 Z2858 120),Z6848,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3876,(R Z7399 u80 80),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u102 102),(R (R Z7463 u80 80) u104 104),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z5254 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z5970 u80 80),Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z266,Z4447,Z7614,Z266⟩,⟨(R u7 Z1149 7),Z5467,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z6272,Z2177,Z2177⟩,⟨Z3256,(R (R Z6996 u28 28) u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4636 u117 117),(R Z7813 u116 116),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5645,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6708,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,Z7098,Z3546,Z3546⟩⟩,⟨⟨Z684,Z5000,Z684,Z684⟩,⟨Z1729,(R Z5745 u102 102),Z1729,Z1729⟩,⟨(R Z2661 u116 116),(R (R Z6791 u80 80) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3741,(R Z7228 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4119,Z7506,(R u1 Z36 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z5275,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1949,(R Z6022 u116 116),Z1949,Z1949⟩,⟨(R u57 Z3020 57),Z6897,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4484,(R Z7688 u28 28),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R Z5495 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2245,(R (R Z6344 u80 80) u116 116),Z2245,Z2245⟩,⟨Z3341,Z7041,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z503 12),Z4707,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1578,Z5667,Z1578,Z1578⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6735,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3594,(R Z7131 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z722 7),Z5020,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨Z2726,Z6810,Z2726,Z2726⟩,⟨Z3803,(R Z7276 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4231,(R Z7537 u116 116),(R u65 Z70 65)⟩,⟨Z1080,Z5305,Z1080,Z1080⟩,⟨(R u71 Z2022 71),Z6114,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3079,Z6926,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z335 7),(R Z4535 u102 102),(R Z7735 u28 28),(R u7 Z335 7)⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨Z2299,(R Z6488 u116 116),Z2299,Z2299⟩,⟨Z3437,Z7062,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z561 12),Z4932,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5694 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2566,Z6752,Z2566,Z2566⟩,⟨Z3647,(R Z7158 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R Z5047 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R (R Z5803 u107 107) u117 117),Z1820,Z1820⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6832,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3858,Z7323,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4336 u107 107),(R Z7589 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1123,Z5446,Z1123,Z1123⟩,⟨(R u121 Z2126 121),Z6200,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),Z6959,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4583,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z396 1)⟩,⟨Z1384,(R Z5617 u107 107),Z1384,Z1384⟩,⟨Z2344,Z6580,Z2344,Z2344⟩,⟨Z3503,(R (R Z7080 u80 80) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z647,(R Z4980 u102 102),Z647,Z647⟩,⟨(R u1 Z1672 1),(R (R Z5717 u102 102) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6769 u28 28),Z2613,Z2613⟩,⟨Z3692,(R (R Z7197 u80 80) u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u26 Z881 26),Z5235,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1836,(R Z5834 u117 117),Z1836,Z1836⟩,⟨(R Z2877 u117 117),(R Z6854 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3880,(R Z7407 u80 80),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4087 u107 107),(R (R Z7484 u80 80) u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z971 20),(R (R Z5259 u102 102) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5980,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2958 121),Z6885,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z270,Z4452,(R Z7633 u28 28),Z270⟩,⟨(R u71 Z1165 71),Z5472,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,(R Z6294 u80 80),Z2187,Z2187⟩,⟨(R Z3260 u128 128),(R Z7011 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4675,(R (R Z7825 u104 104) u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),Z5652,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2427,(R Z6716 u80 80),Z2427,Z2427⟩,⟨Z3564,(R Z7105 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z701 u80 80),(R Z5004 u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1741,(R Z5752 u102 102),Z1741,Z1741⟩,⟨Z2665,(R Z6796 u28 28),Z2665,Z2665⟩,⟨Z3756,(R Z7253 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4206,Z7516,(R u1 Z42 1)⟩,⟨(R u29 Z1032 29),(R (R Z5281 u107 107) u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u7 Z1986 7),Z6032,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z6901,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4495,(R Z7700 u104 104),(R u71 Z322 71)⟩,⟨Z1222,Z5501,Z1222,Z1222⟩,⟨(R u12 Z2252 12),(R Z6384 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3376,Z7046,Z3376,Z3376⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4716 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1588,(R Z5672 u107 107),Z1588,Z1588⟩,⟨(R u57 Z2509 57),Z6739,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R (R Z7135 u28 28) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5025 u107 107) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z5779 u117 117),Z1788,Z1788⟩,⟨(R Z2740 u61 61),Z6815,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3809,(R Z7294 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4239 u117 117),(R Z7547 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1100 u30 30),Z5431,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6132 u28 28),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6934 u80 80),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4547 u102 102),(R Z7740 u28 28),(R u7 Z339 7)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5600 u102 102),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2308,(R Z6542 u28 28),Z2308,Z2308⟩,⟨Z3449,(R Z7068 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨Z1634,Z5700,Z1634,Z1634⟩,⟨(R Z2582 u58 58),Z6756,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3658,(R (R Z7165 u104 104) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z845 65),(R Z5053 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,(R Z5809 u107 107),Z1824,Z1824⟩,⟨Z2836,(R Z6840 u28 28),Z2836,Z2836⟩,⟨Z3862,Z7332,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4354 u117 117),(R Z7593 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,Z5452,Z1127,Z1127⟩,⟨Z2141,Z6224,Z2141,Z2141⟩,⟨(R u126 Z3207 126),Z6964,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4590 u107 107),Z7770,(R u65 Z421 65)⟩,⟨Z1390,(R Z5623 u107 107),Z1390,Z1390⟩,⟨Z2348,Z6600,Z2348,Z2348⟩,⟨Z3512,(R Z7085 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R Z5723 u102 102) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6773,Z2623,Z2623⟩,⟨Z3708,Z7203,Z3708,Z3708⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5239,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1842,Z5856,Z1842,Z1842⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6858 u104 104),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3885,(R Z7417 u80 80),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4064,(R (R Z7446 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5246,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5868,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),Z6865,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4423,Z7598,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5458 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2160 u58 58),Z6240,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3230,(R Z6977 u104 104),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4608 u107 107) u117 117),(R (R Z7789 u104 104) u116 116),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5630,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2367 62),Z6652,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3525,(R Z7090 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z667,(R Z4991 u102 102),Z667,Z667⟩,⟨(R u65 Z1701 65),(R Z5730 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z6782 u80 80),Z2651,Z2651⟩,⟨Z3718,(R Z7213 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4100,Z7492,(R u65 Z29 65)⟩,⟨(R u20 Z980 20),(R Z5266 u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1927,Z5996,Z1927,Z1927⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,Z4463,(R Z7646 u28 28),Z294⟩,⟨(R u71 Z1174 71),(R Z5479 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R (R Z6310 u28 28) u80 80),Z2207,Z2207⟩,⟨Z3321,Z7026,Z3321,Z3321⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4688,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u29 Z1554 29),(R Z5658 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u112 Z2437 112),Z6724,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3572,(R Z7116 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R Z5011 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R Z5759 u107 107),Z1758,Z1758⟩,⟨(R u20 Z2675 20),Z6802,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3778,Z7261,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4215,(R Z7528 u28 28),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R Z5288 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),Z6066,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),(R Z6912 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4510,(R Z7710 u116 116),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z5587 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2279 112),Z6428,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3386,Z7055,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z548 12),Z4922,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1601 u93 93),(R Z5679 u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 Z2542 121),Z6744,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z7141,Z3620,Z3620⟩⟩,⟨⟨(R Z754 u80 80),(R Z5032 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1813 u107 107),Z5788,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2772,Z6821,Z2772,Z2772⟩,⟨Z3833,(R Z7300 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4318,Z7567,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z5437,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z6176 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6940 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4560,(R Z7748 u28 28),(R u7 Z344 7)⟩,⟨Z1373,(R Z5607 u102 102),Z1373,Z1373⟩,⟨(R Z2320 u61 61),(R Z6554 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3469,(R Z7073 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u29 Z618 29),Z4958,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5708 u102 102) u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2596,Z6761,Z2596,Z2596⟩,⟨Z3668,Z7176,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z854 65),Z5212,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,(R Z5824 u117 117),Z1829,Z1829⟩,⟨Z2851,(R Z6845 u28 28),Z2851,Z2851⟩,⟨Z3873,(R (R Z7360 u28 28) u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4074,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u1 Z17 1)⟩,⟨Z958,Z5250,Z958,Z958⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z6871,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z262,Z4431,(R Z7603 u116 116),Z262⟩,⟨(R u7 Z1145 7),(R Z5463 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z6256 u28 28),Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6992 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z444 12),Z4628,(R Z7801 u116 116),(R u12 Z444 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5641,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2384 126),Z6672,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,Z7095,Z3531,Z3531⟩⟩,⟨⟨(R Z677 u30 30),Z4996,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1723,(R Z5741 u102 102),Z1723,Z1723⟩,⟨Z2657,(R Z6787 u80 80),Z2657,Z2657⟩,⟨Z3737,Z7220,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4108 u117 117),Z7501,(R u65 Z33 65)⟩,⟨(R u20 Z989 20),Z5271,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1934,(R Z6012 u104 104),Z1934,Z1934⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6894,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z298 u102 102),Z4474,(R Z7671 u116 116),(R Z298 u102 102)⟩,⟨Z1184,(R Z5484 u117 117),Z1184,Z1184⟩,⟨Z2214,(R (R Z6332 u80 80) u104 104),Z2214,Z2214⟩,⟨Z3333,(R Z7038 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z497 12),Z4701,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1560,(R Z5663 u107 107),Z1560,Z1560⟩,⟨(R u112 Z2481 112),Z6732,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3589,(R Z7128 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),Z5016,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,(R Z5764 u117 117),Z1762,Z1762⟩,⟨(R u20 Z2682 20),Z6807,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3784,(R Z7267 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4223,(R Z7534 u104 104),(R u65 Z67 65)⟩,⟨Z1076,(R Z5299 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6108,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3057 121),Z6923,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4524 u102 102),(R (R Z7725 u104 104) u116 116),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5592,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6472,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3427,Z7059,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z555 12),(R Z4928 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1605 u93 93),Z5685,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2560,(R Z6749 u80 80),Z2560,Z2560⟩,⟨Z3642,(R Z7150 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z811,(R Z5043 u117 117),Z811,Z811⟩,⟨(R Z1817 u107 107),(R Z5794 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2789 62),(R Z6827 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3840,Z7309,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z180,Z4330,Z7579,Z180⟩,⟨Z1118,(R Z5443 u102 102),Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z6188,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6949 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4571,(R (R Z7754 u28 28) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1378,(R Z5613 u117 117),Z1378,Z1378⟩,⟨Z2334,Z6570,Z2334,Z2334⟩,⟨Z3473,(R (R Z7077 u80 80) u104 104),Z3473,Z3473⟩⟩,⟨⟨Z632,Z4964,Z632,Z632⟩,⟨(R u1 Z1663 1),(R (R Z5713 u102 102) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),Z6765,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3689,(R Z7191 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5217,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1833,Z5830,Z1833,Z1833⟩,⟨(R u120 Z2859 120),Z6849,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3877,(R Z7400 u80 80),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R (R Z7469 u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z5256,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z5972 u80 80),Z1893,Z1893⟩,⟨(R u121 Z2955 121),(R Z6879 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,Z4448,(R Z7621 u116 116),Z267⟩,⟨(R u71 Z1158 71),Z5468,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,(R Z6276 u104 104),Z2180,Z2180⟩,⟨Z3257,(R (R Z6999 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u26 Z459 26),Z4643,(R Z7821 u116 116),(R u26 Z459 26)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5646,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3550,Z7100,Z3550,Z3550⟩⟩,⟨⟨Z695,Z5001,Z695,Z695⟩,⟨Z1734,(R Z5746 u102 102),Z1734,Z1734⟩,⟨(R Z2662 u116 116),Z6793,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3752,Z7239,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4120,(R Z7512 u28 28),(R u1 Z39 1)⟩,⟨Z1023,(R Z5277 u107 107),Z1023,Z1023⟩,⟨Z1977,(R Z6024 u116 116),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6898,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4489,(R (R Z7695 u28 28) u116 116),(R u71 Z319 71)⟩,⟨Z1210,Z5497,Z1210,Z1210⟩,⟨(R u12 Z2246 12),(R Z6362 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3372,Z7042,Z3372,Z3372⟩⟩,⟨⟨Z519,Z4708,Z519,Z519⟩,⟨Z1584,(R Z5668 u117 117),Z1584,Z1584⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z6736,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3595,(R (R Z7132 u28 28) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R Z5021 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,(R Z5775 u117 117),Z1773,Z1773⟩,⟨Z2729,Z6811,Z2729,Z2729⟩,⟨Z3805,(R Z7278 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4232,Z7539,(R u65 Z71 65)⟩,⟨Z1082,(R Z5308 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6116,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6927 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4539 u102 102) u117 117),(R (R Z7736 u28 28) u104 104),(R u7 Z336 7)⟩,⟨Z1358,Z5597,Z1358,Z1358⟩,⟨Z2302,Z6492,Z2302,Z2302⟩,⟨Z3441,(R Z7063 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z564 12),(R Z4933 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2572,Z6753,Z2572,Z2572⟩,⟨Z3649,Z7160,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z827 1),Z5049,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1821,(R Z5805 u107 107),Z1821,Z1821⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6833,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3859,Z7325,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4340,(R Z7590 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1124,Z5448,Z1124,Z1124⟩,⟨(R u121 Z2128 121),Z6212,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),Z6960,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4584,(R (R Z7766 u28 28) u116 116),(R u1 Z398 1)⟩,⟨Z1387,(R Z5619 u107 107),Z1387,Z1387⟩,⟨Z2345,(R Z6584 u104 104),Z2345,Z2345⟩,⟨Z3505,Z7082,Z3505,Z3505⟩⟩,⟨⟨(R Z649 u93 93),Z4981,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1677 1),(R (R Z5719 u102 102) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2618,Z6770,Z2618,Z2618⟩,⟨Z3696,(R Z7198 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u26 Z882 26),(R Z5236 u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1837,Z5837,Z1837,Z1837⟩,⟨(R u120 Z2908 120),Z6855,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3881,(R (R Z7409 u80 80) u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4088 u107 107),(R (R Z7488 u80 80) u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),(R Z5260 u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5984,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2959 121),(R Z6886 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z271,(R Z4454 u117 117),Z7634,Z271⟩,⟨(R u71 Z1167 71),(R Z5473 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,(R Z6296 u80 80),Z2188,Z2188⟩,⟨(R Z3261 u128 128),(R Z7014 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4676,(R Z7828 u116 116),(R Z488 u76 76)⟩,⟨(R u126 Z1542 126),(R Z5653 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u112 Z2429 112),Z6717,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3566,Z7106,Z3566,Z3566⟩⟩,⟨⟨(R Z702 u80 80),(R Z5006 u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1746,(R Z5753 u107 107),Z1746,Z1746⟩,⟨Z2668,Z6797,Z2668,Z2668⟩,⟨Z3757,(R Z7254 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4207,(R Z7520 u116 116),(R u1 Z43 1)⟩,⟨(R u29 Z1038 29),(R Z5283 u107 107),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1987 7),Z6036,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z6904,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4500 u117 117),Z7701,(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),Z5502,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,Z6404,Z2256,Z2256⟩,⟨Z3380,(R Z7048 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4718 u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1589,(R Z5674 u107 107),Z1589,Z1589⟩,⟨(R u57 Z2512 57),Z6740,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7137,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R Z5027 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,Z5781,Z1790,Z1790⟩,⟨(R Z2741 u61 61),(R Z6816 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3823,(R Z7295 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4240 u117 117),Z7548,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5432 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6160,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3107,(R (R Z6936 u28 28) u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z340 7),(R Z4548 u102 102),(R Z7741 u28 28),(R u7 Z340 7)⟩,⟨Z1368,(R Z5602 u102 102),Z1368,Z1368⟩,⟨Z2310,(R Z6544 u28 28),Z2310,Z2310⟩,⟨Z3451,(R Z7069 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u29 Z602 29),Z4954,(R u29 Z602 29),(R u29 Z602 29)⟩,⟨Z1637,Z5701,Z1637,Z1637⟩,⟨(R Z2584 u58 58),Z6757,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3661,(R Z7168 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z847 65),Z5056,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R Z5810 u107 107),Z1825,Z1825⟩,⟨Z2837,(R Z6841 u28 28),Z2837,Z2837⟩,⟨Z3863,(R Z7353 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4356 u117 117),(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,Z5453,Z1128,Z1128⟩,⟨Z2143,(R Z6226 u116 116),Z2143,Z2143⟩,⟨(R u126 Z3208 126),Z6965,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4592 u107 107),(R Z7771 u104 104),(R u65 Z422 65)⟩,⟨Z1391,(R Z5624 u107 107),Z1391,Z1391⟩,⟨(R u62 Z2354 62),Z6632,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3515,Z7086,Z3515,Z3515⟩⟩,⟨⟨Z653,Z4986,Z653,Z653⟩,⟨(R u65 Z1694 65),(R (R Z5724 u102 102) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z6774 u104 104),Z2632,Z2632⟩,⟨Z3710,Z7204,Z3710,Z3710⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5241,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1846,(R Z5858 u117 117),Z1846,Z1846⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6859,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨Z3886,(R Z7419 u80 80),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35012 ok35012)
