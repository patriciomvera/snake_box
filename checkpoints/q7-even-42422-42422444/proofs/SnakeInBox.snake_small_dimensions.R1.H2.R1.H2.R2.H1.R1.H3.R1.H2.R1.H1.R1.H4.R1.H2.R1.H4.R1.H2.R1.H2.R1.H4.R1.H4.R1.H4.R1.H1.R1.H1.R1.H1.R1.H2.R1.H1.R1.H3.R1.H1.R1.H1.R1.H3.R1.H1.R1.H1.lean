import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33844 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060024331) (lf 1044916486805815308) (lf 90117)) (node (lf 125905692565667) (lf 819740902544556060) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1035927978309894198) (lf 1679437) (lf 1679437)) (node (lf 1958094) (lf 1130517865612050452) (lf 1958094) (lf 1958094))) (node (node (lf 352267) (lf 981884783385329718) (lf 828753600967917590) (lf 352267)) (node (lf 8707709976289488437388) (lf 105557411659816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 105561572851776) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 138001058676774) (lf 2105589) (lf 2105589))) (node (node (lf 10403094675) (lf 15301959780) (lf 936839987327451174) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 819749697295401004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 123159932829786) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 1130525565012131902) (lf 3244315) (lf 3244315))) (node (node (lf 14832345243) (lf 1026926274868150296) (lf 14832345243) (lf 14832345243)) (node (lf 15235326147) (lf 1008916274136809524) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132963) (lf 134701314785288) (lf 130307766132963) (lf 130307766132963)) (node (lf 3260747) (lf 101165136265224) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597573) (lf 126452897726488) (lf 855785093665898508) (lf 1597573)) (node (lf 100066766635142) (lf 864776898818342940) (lf 100066766635142) (lf 100066766635142)) (node (lf 130305886871693) (lf 981896874993221690) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 134700241305622) (lf 2007251) (lf 2007251))) (node (node (lf 112711552835717) (lf 119856096297018) (lf 7674728322658879438870) (lf 112711552835717)) (node (lf 91880723694654925561987088) (lf 8456192040) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51132995625029) (lf 954875278302806092) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902398014) (lf 1130500274902138922) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108525670547) (lf 85765396856856) (lf 882802288686039088) (lf 117108525670547)) (node (lf 35738356244535) (lf 918828890439909420) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304989) (lf 1035951066711900256) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 138003608223814) (lf 3244331) (lf 3244331))) (node (node (lf 1302679) (lf 119855223881752) (lf 1302679) (lf 1302679)) (node (lf 125907840344261) (lf 116556688949300) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808365607) (lf 138002668584968) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440987) (lf 91264163037192) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 100059182333963) (lf 1044925283435839508) (lf 4630585349)) (node (lf 94569476931722) (lf 119857237147676) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 14630469690) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 1130511268944838682) (lf 958549) (lf 958549))) (node (node (lf 1187975) (lf 109960491778120) (lf 7674611236765148987428) (lf 1187975)) (node (lf 12282388627) (lf 981901273039798312) (lf 12282388627) (lf 12282388627)) (node (lf 1827027) (lf 125358016593996) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 1103489672657010736) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 327704) (lf 936859785516154954) (lf 819742003734659206)) (node (lf 12819284126) (lf 94566053920812) (lf 12819284126) (lf 12819284126)) (node (lf 1585320401457348688) (lf 983146) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424567) (lf 1130534363252768862) (lf 3424567) (lf 3424567))) (node (node (lf 123155906789520) (lf 954848888546983964) (lf 123155906789520) (lf 123155906789520)) (node (lf 12027736546106405347334) (lf 1032244) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108541542600) (lf 1103478675124649996) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391851) (lf 114361557975048) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 94567329103916) (lf 7453367392674450538516) (lf 188423)) (node (lf 97318390292621) (lf 10470015004) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 8456699962) (lf 44535523156041) (lf 44535523156041)) (node (lf 206716307161204) (lf 1103489671851704356) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187981) (lf 116557293273172) (lf 828759099599880230) (lf 1187981)) (node (lf 101717107957927) (lf 125352379449384) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 1008922872817385556) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 138002266783818) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 426008) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559225) (lf 125351036928052) (lf 12953559225) (lf 12953559225)) (node (lf 6913040483) (lf 138003608412254) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 675621309442588680) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 864776894657495068) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 8265060179407863906358) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 1103464382010146836) (lf 7315742765) (lf 7315742765)) (node (lf 3506553) (lf 127557308121096) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548871) (lf 123154362793995) (lf 7453160222693544607756) (lf 548871)) (node (lf 1026915284114751620) (lf 981870486714007580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 12214796342) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 1130488178931875862) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 100064618692662) (lf 765694404723032086) (lf 1400971)) (node (lf 7449485359) (lf 125351036878888) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 116561655005256) (lf 6107586579) (lf 6107586579)) (node (lf 2007277) (lf 1130511269750145062) (lf 2007277) (lf 2007277))) (node (node (lf 12013723795) (lf 126452897874022) (lf 1071984265803972646) (lf 12013723795)) (node (lf 12886417590) (lf 981879282807029804) (lf 12886417590) (lf 12886417590)) (node (lf 6510321749) (lf 1026940569861783642) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 138001863196740) (lf 3440925) (lf 3440925))) (node (node (lf 14832345237) (lf 105561572507672) (lf 14832345237) (lf 14832345237)) (node (lf 1613893) (lf 954875276826345524) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 134701985955848) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 127553415331848) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 85770967089180) (lf 127555697999884) (lf 1597575)) (node (lf 1035927981061849222) (lf 8412634117704157593628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 13690830906) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 1130517865746268182) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 475147) (lf 127553415725078) (lf 7527046280383705464964)) (node (lf 11215908654132547092496) (lf 1026926274868150312) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12544308438262509879364) (lf 8265123241897275113548) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3187075) (lf 1130511270018580522) (lf 3187075) (lf 3187075))) (node (node (lf 116558702747794) (lf 1026906483658555416) (lf 127555160555568) (lf 116558702747794)) (node (lf 69823350956063) (lf 8265123224305089069100) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 15033417824) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 1103496271471706186) (lf 3522861) (lf 3522861))) (node (node (lf 12819095707) (lf 125352782102552) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 119854821228596) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 134706147213320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 101166478606344) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483200005) (lf 123154362794024) (lf 747678906701889556) (lf 2483200005)) (node (lf 1417261) (lf 1008892085552283676) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 123153356161082) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 1130525562596212762) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 954875280517398604) (lf 7674638258362913259556) (lf 1695883)) (node (lf 11363716796102272647188) (lf 14227767336) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023575) (lf 13691076684) (lf 2023575) (lf 2023575)) (node (lf 3211529) (lf 1130514568956166192) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 94565113888792) (lf 127558248497246) (lf 1269787)) (node (lf 175926223028272) (lf 100059450884148) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321437) (lf 16845283336) (lf 15101321437) (lf 15101321437)) (node (lf 3440955) (lf 693631310173929480) (lf 3440955) (lf 3440955))) (node (node (lf 123158188490896) (lf 10469310492) (lf 123158188490896) (lf 123158188490896)) (node (lf 40136939708425) (lf 954863182198292534) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638249672) (lf 1103486371706159116) (lf 15638249672) (lf 15638249672)) (node (lf 3309935) (lf 107756837699592) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 109960223064116) (lf 936830091722801172) (lf 1368199)) (node (lf 130303739125901) (lf 94561892663336) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 112163071557696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007723) (lf 1130514568150859812) (lf 1007723) (lf 1007723))) (node (node (lf 1712273) (lf 14630838362) (lf 855785095410728998) (lf 1712273)) (node (lf 101717107859607) (lf 8456585256) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 1026937271729553492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195157) (lf 134705074077790) (lf 3195157) (lf 3195157))) (node (node (lf 981870491076804746) (lf 100062672109592) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 17248559289) (lf 8456192052) (lf 17248559289) (lf 17248559289)) (node (lf 15369789635) (lf 134699569741832) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 101165002031112) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 1008892084880834588) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 8265096208204882935862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 1103473178103300116) (lf 15906676941) (lf 15906676941)) (node (lf 3375485) (lf 5682263784414951669772) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 9060122648) (lf 7674584201973245181964) (lf 286739)) (node (lf 1368103) (lf 10469457948) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 981890277923356730) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 1130494776001740822) (lf 1007699) (lf 1007699))) (node (node (lf 80999653353768227677749252) (lf 12214951990) (lf 855785094336987158) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 112155286781992) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 13422641224) (lf 14295916739) (lf 14295916739)) (node (lf 1941693) (lf 1130514568285077542) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 9329115242) (lf 882798990151155754) (lf 1220629)) (node (lf 32439015923739) (lf 94566053527596) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 14630600794) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 1103503967650562116) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 981901273039798296) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 112157300195380) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 138001460477960) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277139) (lf 792723697592205320) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 828744804740546580) (lf 1335443)) (node (lf 26940786647049) (lf 8043735265026314502172) (lf 26940786647049) (lf 26940786647049)) (node (lf 8117504253868195217548) (lf 1026937269984591930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056371) (lf 1130493676758532122) (lf 2056371) (lf 2056371))) (node (node (lf 647185) (lf 9060728890) (lf 828755800259641370) (lf 647185)) (node (lf 11879678096) (lf 13422362664) (lf 11879678096) (lf 11879678096)) (node (lf 14295916741) (lf 981896877006602316) (lf 14295916741) (lf 14295916741)) (node (lf 3252619) (lf 1130525563669954602) (lf 3252619) (lf 3252619))) (node (node (lf 30238247673875) (lf 85770362912792) (lf 127556101013566) (lf 30238247673875)) (node (lf 96111964126363120197550110) (lf 8412724198492798189612) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451359) (lf 125352782151780) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309873) (lf 1103512764146368586) (lf 3309873) (lf 3309873))) (node (node (lf 12953313437) (lf 868376) (lf 12953313437) (lf 12953313437)) (node (lf 8412634141899923931268) (lf 123153356161076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608643239) (lf 666609718919331852) (lf 128108608643239) (lf 128108608643239)) (node (lf 3514795) (lf 882802288551657480) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 1138728) (lf 7674638249566820237332) (lf 11074117765)) (node (lf 59926403964965) (lf 125354795368476) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448523) (lf 125352782102586) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 1130494776941264932) (lf 8523800679) (lf 8523800679))) (node (node (lf 927828394321723526) (lf 112159515033676) (lf 936849888569327652) (lf 927828394321723526)) (node (lf 30239992635415) (lf 119853881704488) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745097) (lf 13691240524) (lf 1745097) (lf 1745097)) (node (lf 3326217) (lf 134705745100848) (lf 3326217) (lf 3326217))) (node (node (lf 50029859659795) (lf 3892740120) (lf 936856480001867844) (lf 50029859659795)) (node (lf 12953575613) (lf 100062672109620) (lf 12953575613) (lf 12953575613)) (node (lf 17248821471) (lf 137999716098084) (lf 17248821471) (lf 17248821471)) (node (lf 3244351) (lf 792710503452475400) (lf 3244351) (lf 3244351))) (node (node (lf 6644080675) (lf 8043555121041219354652) (lf 6644080675) (lf 6644080675)) (node (lf 1477224663142137864) (lf 12214288438) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61030076801067) (lf 1130514566540247052) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391859) (lf 127556502716424) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40134926016521) (lf 1105972) (lf 8191291198819703324692) (lf 40134926016521)) (node (lf 130304007577741) (lf 1008900880973791272) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 954868682575216704) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007725) (lf 134705745002532) (lf 1007725) (lf 1007725))) (node (node (lf 1812111379) (lf 119856096591962) (lf 936849888703545382) (lf 1812111379)) (node (lf 100617327796375) (lf 864785690750517292) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 116556286476372) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 138004682702958) (lf 3277079) (lf 3277079))) (node (node (lf 51129237069845) (lf 116553870163992) (lf 51129237069845) (lf 51129237069845)) (node (lf 4765294659) (lf 981890277923356724) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 134700106678280) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 909808493555515400) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 85769960456220) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 981884781439172662) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 134702523645972) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473789) (lf 6493920523659648335884) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 112159246352408) (lf 828755799320117260) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 7822284264148849655836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 105561572507706) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 134702523662358) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 112159514787898) (lf 855766397270605846) (lf 95118293082253)) (node (lf 26941189365801) (lf 126450682773544) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728659) (lf 13422805064) (lf 1728659) (lf 1728659)) (node (lf 69826975096895) (lf 1130525563401519142) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 46732801155093) (lf 1138808) (lf 855785096081817648) (lf 46732801155093)) (node (lf 12953559213) (lf 8043699245025388494892) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 14630764634) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 1130534361507938372) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 116556286296088) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1026937269984591924) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 16844898312) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 127554354970632) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 10470121500) (lf 6125057704176870785044) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 116558702215196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 116556688949306) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056518695862450) (lf 1130500273828397082) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647199) (lf 918844284206678088) (lf 828753601907441700) (lf 647199)) (node (lf 3959857203) (lf 981896874993221672) (lf 3959857203) (lf 3959857203)) (node (lf 14832804037) (lf 1008918473831350348) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 134702523875376) (lf 3318163) (lf 3318163))) (node (node (lf 10256632912558071889926) (lf 116553870016536) (lf 127556503666756) (lf 10256632912558071889926)) (node (lf 105565935550622) (lf 1026915281094344748) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967070927) (lf 15435907174) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 1103512764549021776) (lf 3473717) (lf 3473717))) (node (node (lf 15100780689) (lf 1032216) (lf 15100780689) (lf 15100780689)) (node (lf 56630151028807) (lf 868404) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365787996386) (lf 1130493675819008012) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3457381) (lf 104465953177608) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 954857688062918700) (lf 936849887495585812) (lf 13221798021)) (node (lf 59926403915789) (lf 1035913684658733084) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714443) (lf 868410) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 134702523777060) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 116557561544788) (lf 936838887815823396) (lf 5435957261)) (node (lf 65424633159703) (lf 15033172008) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 981901275053113428) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 138001461477438) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 116553870114840) (lf 127557308121158) (lf 85232590831888008332066826)) (node (lf 12953575601) (lf 105557411708980) (lf 12953575601) (lf 12953575601)) (node (lf 1843409) (lf 138001460928574) (lf 1843409) (lf 1843409)) (node (lf 3375425) (lf 76970511663112) (lf 3375425) (lf 3375425))) (node (node (lf 3422904355) (lf 94568469331996) (lf 3422904355) (lf 3422904355)) (node (lf 15638077641) (lf 8043645207327418089526) (lf 15638077641) (lf 15638077641)) (node (lf 109412288167125515646877738) (lf 134705744805900) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408249) (lf 15569829896) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760605864921497911300) (lf 9060728884) (lf 693636810684973078) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 94566053412904) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 123158187999296) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105595) (lf 1130496976098770982) (lf 2105595) (lf 2105595))) (node (node (lf 5570224147) (lf 123154362990688) (lf 855775193363628070) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 94565113954348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 116556689244244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490073) (lf 138001460543550) (lf 3490073) (lf 3490073))) (node (node (lf 1279072873654419468) (lf 8053538840) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5570617411) (lf 12885426228) (lf 5570617411) (lf 5570617411)) (node (lf 13134604257418382426180) (lf 137998775795720) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457353) (lf 1071938082556772360) (lf 3457353) (lf 3457353))) (node (node (lf 55528357437477) (lf 7527091322972686172188) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 123157516910646) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503584176538181550126) (lf 137998641971220) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3383707) (lf 666609715362562060) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 94567060045835) (lf 8781316788803793485836) (lf 155653)) (node (lf 125905692565637) (lf 864776894657544220) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 12214681654) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902862) (lf 134705744871444) (lf 16040902862) (lf 16040902862))) (node (node (lf 614411) (lf 981884783653765174) (lf 7010510428015306260502) (lf 614411)) (node (lf 3288719403) (lf 112155286732840) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 12885884992) (lf 6107603027) (lf 6107603027)) (node (lf 2105581) (lf 1103486373450989606) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 126453166194790) (lf 999890383050162214) (lf 12013707411)) (node (lf 12886417590) (lf 100067101294636) (lf 12886417590) (lf 12886417590)) (node (lf 6241869909) (lf 1008926171352268890) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 138004280098878) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 105560230330392) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 109958276907060) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425541) (lf 137999849668616) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293515) (lf 882787994900283400) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138823) (lf 1105944) (lf 882806691430170636) (lf 1138823)) (node (lf 126455045701766) (lf 7822338307344378200092) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510062301381) (lf 1008918473160097850) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 137998776188950) (lf 2007219) (lf 2007219))) (node (node (lf 112711552966797) (lf 126452897726522) (lf 909809593067552790) (lf 112711552966797)) (node (lf 11215841098488869093392) (lf 900825483422728232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995624981) (lf 116561923440716) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248821441) (lf 134702523826218) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670533) (lf 85765799510040) (lf 7674728336952530599984) (lf 117108525670533)) (node (lf 69823350956091) (lf 954857686116761644) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 15033253984) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 16443572294) (lf 3260715) (lf 3260715))) (node (node (lf 1564831) (lf 15033171992) (lf 1564831) (lf 1564831)) (node (lf 125908377215173) (lf 1008926169741606964) (lf 125908377215173) (lf 125908377215173)) (node (lf 56631493189671) (lf 138003608223752) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211615) (lf 936839987327189000) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1409392645) (lf 109960223064104) (lf 6494001592850987663380) (lf 1409392645)) (node (lf 11544125578) (lf 981870488727535644) (lf 11544125578) (lf 11544125578)) (node (lf 7449747535) (lf 119854821228602) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 137999044624410) (lf 958517) (lf 958517))) (node (node (lf 1302673) (lf 13422878792) (lf 1044928583044513828) (lf 1302673)) (node (lf 100067571941522) (lf 1008922871206674472) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728663) (lf 1026932873280389196) (lf 1728663) (lf 1728663)) (node (lf 3547567) (lf 134701986136112) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 94561490010136) (lf 127556906319946) (lf 13745439023113)) (node (lf 1581121) (lf 94566456573996) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 1032298) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522871) (lf 134706148212846) (lf 3522871) (lf 3522871))) (node (node (lf 123158188507292) (lf 981870486713860124) (lf 123158188507292) (lf 123158188507292)) (node (lf 12027736546106338197510) (lf 8456699956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638249700) (lf 1130500272888872972) (lf 15638249700) (lf 15638249700)) (node (lf 3457387) (lf 122058139484168) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 100064618266676) (lf 7674728321559367811092) (lf 319495)) (node (lf 130304007577771) (lf 85770363666460) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412361) (lf 7822338327135587500096) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924212) (lf 134701180829732) (lf 25233924212) (lf 25233924212))) (node (node (lf 11879456909) (lf 1008926172627337306) (lf 792724798580326438) (lf 11879456909)) (node (lf 101717107957911) (lf 126450951569448) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905947) (lf 1008922873220038740) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 114361558278224) (lf 3260687) (lf 3260687))) (node (node (lf 711654513434574986) (lf 8053489688) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559217) (lf 7114014772) (lf 12953559217) (lf 12953559217)) (node (lf 7181475939) (lf 16443572347) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 738671705165299720) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 918820090991247388) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 8412634131997808754742) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 1130485979774369812) (lf 7315693645) (lf 7315693645)) (node (lf 3539321) (lf 1071971067906097160) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 1105931) (lf 7674521151578461880332) (lf 155659)) (node (lf 125355399856260) (lf 1008892084880883740) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 12214845494) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 1103472078725873686) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 100062672109579) (lf 828759098526138390) (lf 1663115)) (node (lf 3154468903) (lf 426024) (lf 3154468903) (lf 3154468903)) (node (lf 12470404363979179180050) (lf 119860189937736) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007261) (lf 134701315047462) (lf 2007261) (lf 2007261))) (node (node (lf 14161207443) (lf 126452293746699) (lf 1044931881982099498) (lf 14161207443)) (node (lf 1573049) (lf 1026915279751823404) (lf 1573049) (lf 1573049)) (node (lf 6510321741) (lf 1035947768177016922) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 1103492972534120516) (lf 3473693) (lf 3473693))) (node (node (lf 12684861581) (lf 13422362648) (lf 12684861581) (lf 12684861581)) (node (lf 46734412161093) (lf 981896874993221684) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132933) (lf 138000520839176) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211601) (lf 84667093172232) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 85771235524636) (lf 882782497476739084) (lf 1204363)) (node (lf 26940786663461) (lf 918820093004709916) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 112158239719482) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 1130525562327777302) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980976582794) (lf 1138746) (lf 7674755344256643710998) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 12885426216) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308438262509879316) (lf 8486484170782192386124) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3195139) (lf 138000118366250) (lf 3195139) (lf 3195139))) (node (node (lf 116558232961156) (lf 85769020735512) (lf 882809992917844030) (lf 116558232961156)) (node (lf 69823216705591) (lf 8486484153190006341676) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 126459138850916) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 1130517869235929162) (lf 3178801) (lf 3178801))) (node (node (lf 14966579355) (lf 15435874328) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 119855223881780) (lf 125907840311429) (lf 125907840311429)) (node (lf 65427854647335) (lf 138004682096648) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408225) (lf 882798990016725000) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 126450682626059) (lf 7674593213570546450452) (lf 4630683653)) (node (lf 26941055131685) (lf 123155772080156) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 123153758814266) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 138004279803930) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 981896878281670732) (lf 1044931881579446308) (lf 1302663)) (node (lf 1387172460461588500) (lf 116556688949288) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005335) (lf 112158239965260) (lf 14967005335) (lf 14967005335)) (node (lf 3227913) (lf 1103496269726875696) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 11543085080) (lf 130857454469230) (lf 32437673631771)) (node (lf 21475369008) (lf 864791188308672564) (lf 21475369008) (lf 21475369008)) (node (lf 15101321425) (lf 16442679304) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 738667307118723080) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 774704901304713244) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 981884780365168694) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638233288) (lf 1130507969470382092) (lf 15638233288) (lf 15638233288)) (node (lf 3342703) (lf 909834881834975240) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40133852209157) (lf 116557292929076) (lf 999880487445512212) (lf 40133852209157)) (node (lf 97318390243469) (lf 864785690750451752) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 8412670166292385923136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007707) (lf 1103496268921569316) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 14630871130) (lf 882806693175001126) (lf 14027202705)) (node (lf 135802102669479) (lf 983080) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 126458065109076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162391) (lf 138003608961118) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 12214255640) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 17248559281) (lf 900825483422728244) (lf 17248559281) (lf 17248559281)) (node (lf 15369789603) (lf 76974068432904) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 855765297221763080) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 1026906483658752028) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 8412670160794827784246) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 1130494775867523092) (lf 15906676909) (lf 15906676909)) (node (lf 3391869) (lf 6051198665889813790732) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 100064618266648) (lf 1044925282898968588) (lf 548883)) (node (lf 56628540153895) (lf 85769960505372) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114947140) (lf 105560230330426) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007667) (lf 1130496975025029142) (lf 1007667) (lf 1007667))) (node (node (lf 81000833945388945089052676) (lf 100064618807350) (lf 101165136658454) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 116553870164008) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 109959216709704) (lf 14295916691) (lf 14295916691)) (node (lf 1810621) (lf 1103496269055787046) (lf 1810621) (lf 1810621))) (node (node (lf 29139004465171) (lf 9060728938) (lf 7674728333653995716650) (lf 29139004465171)) (node (lf 11585104751532957909034) (lf 8412580083304722071596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241755165) (lf 119854821359706) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 1130525565414785092) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 1026937269984591896) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 13690830900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 134703328296968) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375445) (lf 101166075904008) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 954848892238331932) (lf 675621312663830548) (lf 1597587)) (node (lf 1400875) (lf 8265096193911231774748) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 116555346772026) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 1130494776270176282) (lf 1859795) (lf 1859795))) (node (node (lf 385035) (lf 9329164346) (lf 936849887898239002) (lf 385035)) (node (lf 12886352016) (lf 109959216431144) (lf 12886352016) (lf 12886352016)) (node (lf 14295916693) (lf 981896877409255500) (lf 14295916693) (lf 14295916693)) (node (lf 3260675) (lf 134705745051690) (lf 3260675) (lf 3260675))) (node (node (lf 30238650343447) (lf 94560953106456) (lf 107764488126532) (lf 30238650343447)) (node (lf 96114251527134608856825886) (lf 123156845821996) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913153249393756454942) (lf 15301804132) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 1130534361910591562) (lf 3375413) (lf 3375413))) (node (node (lf 15100797085) (lf 8053932056) (lf 15100797085) (lf 15100797085)) (node (lf 8412670170696942895236) (lf 15301640244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726957799) (lf 1130484879725854732) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375461) (lf 96761721257992) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 9060679720) (lf 1044931880505704468) (lf 13221601413)) (node (lf 59926403964941) (lf 1026906485403975708) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966989007) (lf 126450951569466) (lf 14966989007) (lf 14966989007)) (node (lf 8523800631) (lf 1130496975964553252) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 13691314252) (lf 127555698196516) (lf 1187857)) (node (lf 34638307581975) (lf 14630469672) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843401) (lf 8265123246295321624660) (lf 1843401) (lf 1843401)) (node (lf 3178765) (lf 1103512762401538096) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 105557411659800) (lf 127556502732868) (lf 50031738740763)) (node (lf 106115691389105) (lf 12214255668) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305041) (lf 134701181263908) (lf 15101305041) (lf 15101305041)) (node (lf 3277119) (lf 101164465094664) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 8264916049926136627228) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 100063611666486) (lf 14027399365) (lf 14027399365)) (node (lf 61030076604459) (lf 936825696159399948) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473779) (lf 1071964470836232200) (lf 3473779) (lf 3473779)))) (node (node (node (lf 40134926082057) (lf 1138740) (lf 1044949472692011028) (lf 40134926082057)) (node (lf 103915460010125) (lf 1035922479140667432) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 8265123235300205346880) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007709) (lf 1103512761596231716) (lf 1007709) (lf 1007709))) (node (node (lf 5570207763) (lf 1035951068658057312) (lf 999900283486847014) (lf 5570207763)) (node (lf 105015642742935) (lf 918828887084269612) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 116556689129556) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 1103489673596534846) (lf 3293463) (lf 3293463))) (node (node (lf 51129237069837) (lf 119852807700504) (lf 51129237069837) (lf 51129237069837)) (node (lf 5033730115) (lf 1008911876090232884) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 81372115009544) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 936830091722391560) (lf 3260743) (lf 3260743))) (node (node (lf 29139809902627) (lf 85770363109404) (lf 29139809902627) (lf 29139809902627)) (node (lf 120410416439491) (lf 119858981978166) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833839) (lf 138001058529300) (lf 61030076833839) (lf 61030076833839)) (node (lf 3506557) (lf 828743704692031500) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 116557292929048) (lf 7453250294686092181516) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 8043645193033766928412) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849541) (lf 981894675969933370) (lf 121509793849541) (lf 121509793849541)) (node (lf 111830139851395718072385586) (lf 138001058545686) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552868493) (lf 116557292929082) (lf 8781505945485701529622) (lf 112711552868493)) (node (lf 35737416605737) (lf 7114014760) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 8043735291414593568844) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 134705745018918) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801187861) (lf 1106046) (lf 101166881488944) (lf 46732801187861)) (node (lf 12953559197) (lf 8265060173910305767468) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 119855224127578) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 138002265882694) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 116556688949272) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 116555346772020) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041038983332) (lf 111058526748680) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539285) (lf 101166210138120) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 94560953106439) (lf 6493992585651732906004) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 954848890963263516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1008926169741606970) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 134702523695130) (lf 2007157) (lf 2007157))) (node (node (lf 647215) (lf 918844284475113544) (lf 747687702794911780) (lf 647215)) (node (lf 3557187603) (lf 1008918473160097832) (lf 3557187603) (lf 3557187603)) (node (lf 14832803989) (lf 123158993305676) (lf 14832803989) (lf 14832803989)) (node (lf 3326211) (lf 138001058758704) (lf 3326211) (lf 3326211))) (node (node (lf 10256632915856606773254) (lf 119852807553048) (lf 114361557975110) (lf 10256632915856606773254)) (node (lf 12886466742) (lf 1026915281496997932) (lf 12886466742) (lf 12886466742)) (node (lf 14967070879) (lf 126452293779558) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 1130534362313244752) (lf 3506485) (lf 3506485))) (node (node (lf 15101075613) (lf 8456699928) (lf 15101075613) (lf 15101075613)) (node (lf 12027628456416746422278) (lf 8053932084) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108013067185963174) (lf 1103473177566429196) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3506533) (lf 107764488110088) (lf 3506533) (lf 3506533)))) (node (node (node (lf 882795696851353733) (lf 94565113888779) (lf 127555698065428) (lf 882795696851353733)) (node (lf 11068532857727317475340) (lf 10469851164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 8456585274) (lf 16040845519) (lf 16040845519)) (node (lf 2023607) (lf 138001058660388) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 14228185172) (lf 1044949473765752868) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 123153356161064) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189211) (lf 981901275455766612) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326221) (lf 134703329247300) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897477251082) (lf 123151745187864) (lf 127558247759942) (lf 85232590957989897477251082)) (node (lf 141300197744817) (lf 112155286782004) (lf 141300197744817) (lf 141300197744817)) (node (lf 2105569) (lf 16845283398) (lf 2105569) (lf 2105569)) (node (lf 3408193) (lf 909804095508938760) (lf 3408193) (lf 3408193))) (node (node (lf 6644129827) (lf 774704906270769180) (lf 6644129827) (lf 6644129827)) (node (lf 127557309112516) (lf 864791191127326774) (lf 127557309112516) (lf 127557309112516)) (node (lf 1941613) (lf 127552745070604) (lf 1941613) (lf 1941613)) (node (lf 3424633) (lf 936859778536783880) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79791760605869319544422404) (lf 900819990092513334) (lf 828752501456273430) (lf 79791760605869319544422404)) (node (lf 8707655931444491223180) (lf 94566456066088) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322190992) (lf 125357211287616) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056429) (lf 1103478676869480486) (lf 2056429) (lf 2056429))) (node (node (lf 3422773267) (lf 123154363039840) (lf 882796791127900198) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 11543150636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 8412724223781565628506) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522841) (lf 1130514569895690302) (lf 3522841) (lf 3522841))) (node (node (lf 10537361557) (lf 8456192024) (lf 10537361557) (lf 10537361557)) (node (lf 6644359235) (lf 105561169854516) (lf 6644359235) (lf 6644359235)) (node (lf 13134604257418382426148) (lf 137999044263944) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162443) (lf 738672804676943880) (lf 3162443) (lf 3162443))) (node (node (lf 55528894308389) (lf 8264961085922410414108) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300426) (lf 1026920777712959542) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040902862) (lf 1130514567077117972) (lf 16040902862) (lf 16040902862)) (node (lf 3408255) (lf 7453151215494289850380) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 100064618266635) (lf 7231799293808627335180) (lf 286725)) (node (lf 94569074278532) (lf 918820090991296540) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132727140427) (lf 100063612059702) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040902862) (lf 138004279754772) (lf 16040902862) (lf 16040902862))) (node (node (lf 1155211) (lf 1008906381149601846) (lf 747680006213517334) (lf 1155211)) (node (lf 3288719399) (lf 116553870114856) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 12885934144) (lf 5704933395) (lf 5704933395)) (node (lf 2105565) (lf 1130507971215212582) (lf 2105565) (lf 2105565))) (node (node (lf 14161191059) (lf 15435874315) (lf 127554489466918) (lf 14161191059)) (node (lf 12886417590) (lf 819749698637578284) (lf 12886417590) (lf 12886417590)) (node (lf 6241869901) (lf 1008926171754922074) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 1130534361105285182) (lf 3293467) (lf 3293467))) (node (node (lf 10537312397) (lf 12885426200) (lf 10537312397) (lf 10537312397)) (node (lf 15235375299) (lf 13422362676) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425509) (lf 134701583253512) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391821) (lf 82468069883912) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204359) (lf 9060679704) (lf 909828289194442764) (lf 1204359)) (node (lf 1035927981061849222) (lf 8043699236229295472668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 1035940071326974010) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056439) (lf 1130514567211335702) (lf 2056439) (lf 2056439))) (node (node (lf 6346382602072256233604) (lf 9329000506) (lf 936831191234428950) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 918839882200645672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 954875279242330188) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248813248) (lf 138001058709546) (lf 17248813248) (lf 17248813248))) (node (node (lf 85771907383428) (lf 864776894657298456) (lf 936845484885590064) (lf 85771907383428)) (node (lf 69823350956087) (lf 116559775957036) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832803997) (lf 123153356243040) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 134706147213382) (lf 3309867) (lf 3309867))) (node (node (lf 1826975) (lf 125351439925272) (lf 1826975) (lf 1826975)) (node (lf 125907571875973) (lf 119853881704500) (lf 125907571875973) (lf 125907571875973)) (node (lf 65428391780423) (lf 16443572232) (lf 65428391780423) (lf 65428391780423)) (node (lf 3277151) (lf 127554489204744) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 112159246352424) (lf 828753600833699860) (lf 2483134469)) (node (lf 94569476931722) (lf 981870489130188828) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 119855223881786) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 1130514567479771162) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 109960223457352) (lf 828759099465662500) (lf 1695889)) (node (lf 1387172460461703204) (lf 1026937269984591912) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2023647) (lf 126457528238156) (lf 2023647) (lf 2023647)) (node (lf 3383707) (lf 138000521019440) (lf 3383707) (lf 3383707))) (node (node (lf 153933305790484) (lf 954857684640038936) (lf 127557308973136) (lf 153933305790484)) (node (lf 175926223028272) (lf 11543707692) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 8456700010) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359035) (lf 666609712007053320) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880251736208) (lf 1008892084880736284) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1646665) (lf 864791188308705334) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 134702523580428) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244399) (lf 15570763784) (lf 3244399) (lf 3244399)))) (node (node (node (lf 581639) (lf 100064886702132) (lf 1044942875622146068) (lf 581639)) (node (lf 95119232770189) (lf 94561490010152) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 8043699256020504772672) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056315) (lf 137999715713060) (lf 2056315) (lf 2056315))) (node (node (lf 14026940557) (lf 1035947770123173978) (lf 7674638259462424887334) (lf 14026940557)) (node (lf 105015777091751) (lf 15435874344) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1026937270387376212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 134704134553680) (lf 3293455) (lf 3293455))) (node (node (lf 8043492070650799079562) (lf 8456142872) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526449) (lf 475188) (lf 12953526449) (lf 12953526449)) (node (lf 7181492323) (lf 138004682154094) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 747678904554258440) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 954848888547082268) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 112162400469046) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 1130488178797658132) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 130857453862920) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 85770966892568) (lf 6272586616372495335436) (lf 286731)) (node (lf 1026915284114751620) (lf 1026906483658801180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140421) (lf 100064014827574) (lf 51132727140421) (lf 51132727140421)) (node (lf 974899) (lf 1130493676490096662) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 100064887128118) (lf 792716002487304214) (lf 1155085)) (node (lf 4228243499) (lf 8053489704) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 125357748158536) (lf 1745107) (lf 1745107)) (node (lf 2007229) (lf 137999849930790) (lf 2007229) (lf 2007229))) (node (node (lf 14161240211) (lf 1106026) (lf 936849888971980842) (lf 14161240211)) (node (lf 34638576115739) (lf 94565114003500) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321693) (lf 126458467762266) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 1103496271069052996) (lf 3490077) (lf 3490077))) (node (node (lf 14832345229) (lf 109959216431128) (lf 14832345229) (lf 14832345229)) (node (lf 55530505183301) (lf 1008918473160097844) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 16443179016) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244369) (lf 999883785980035080) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 819740903416971292) (lf 7674728317161321299980) (lf 1335435)) (node (lf 22542605918217) (lf 112160655638556) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 112158642372666) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 134705744887830) (lf 2056419) (lf 2056419))) (node (node (lf 7527046286980775231620) (lf 9060679738) (lf 1044949472826228758) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 918844280247222312) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726246480931749908) (lf 981896876067078220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3219847) (lf 1130514568553513002) (lf 3219847) (lf 3219847))) (node (node (lf 954848892909928580) (lf 10469212184) (lf 104465953243198) (lf 954848892909928580)) (node (lf 69823216705583) (lf 981879283881033772) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701855) (lf 15301689444) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211569) (lf 1130525565817438282) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 126451891093528) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 1026943867054456884) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 666609718516678668) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440993) (lf 936842186350477320) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 9329000488) (lf 828755799856988180) (lf 4630814725)) (node (lf 26941055131661) (lf 1008892086894460956) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 125351439925306) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1130534358689366042) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 1008918476045942860) (lf 855785095276511268) (lf 1695879)) (node (lf 1499191) (lf 1008926169741606952) (lf 1499191) (lf 1499191)) (node (lf 135254830104726) (lf 112158642618444) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260681) (lf 1130517867491098672) (lf 3260681) (lf 3260681))) (node (node (lf 50029725442067) (lf 94566456066072) (lf 882809985267433534) (lf 50029725442067)) (node (lf 106115691421881) (lf 954863182198259764) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843423) (lf 137998105485324) (lf 1843423) (lf 1843423)) (node (lf 3162431) (lf 747674506507681800) (lf 3162431) (lf 3162431))) (node (node (lf 2617548835) (lf 7527046286976412385308) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1026920777309962294) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030211084331) (lf 134699570216972) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 936856480001851400) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666230281) (lf 119856096297012) (lf 127553281507348) (lf 22541666230281)) (node (lf 130304007577765) (lf 954857684640038952) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502292496) (lf 116561118134336) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007675) (lf 1130517866685792292) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 119855828107354) (lf 101166210400294) (lf 1204243)) (node (lf 105015642841255) (lf 1032232) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825607806998102042) (lf 1035944470984310868) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211543) (lf 16443572408) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 100063611633688) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 918839882200645684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 137998104625160) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 882786895388639240) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 85769020932124) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 116560447045686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 1130496974890811412) (lf 15906480301) (lf 15906480301)) (node (lf 3416479) (lf 6124985642184786214924) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 100064886702104) (lf 828753600296828940) (lf 548899)) (node (lf 56628540137507) (lf 85770363158556) (lf 56628540137507) (lf 56628540137507)) (node (lf 100344827939109294114897932) (lf 12885426234) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811091) (lf 1103478675795738646) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 100064618856502) (lf 936849887629803542) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 119852807700520) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 109959619362888) (lf 1794259) (lf 1794259)) (node (lf 9445858999802391134396) (lf 1130517866820010022) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 29139004497941) (lf 1106040) (lf 936842186350706730) (lf 29139004497941)) (node (lf 11585104751532957909018) (lf 105564659515436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 119855224012890) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 134705745264708) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 116555346771992) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 112158239719476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 138001863180296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391829) (lf 882795691481792520) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 981870490002604060) (lf 7674521155976508391444) (lf 1597603)) (node (lf 58827026571307) (lf 8412670146501176623132) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898132620) (lf 14227767354) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 765696606900404250) (lf 1859763) (lf 1859763))) (node (node (lf 253959) (lf 1008911878707740736) (lf 127555698114586) (lf 253959)) (node (lf 1466419) (lf 109959619084328) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 8412724216084984234060) (lf 121510330785989) (lf 121510330785989)) (node (lf 3285391) (lf 138004279935018) (lf 3285391) (lf 3285391))) (node (node (lf 84022336846697872777953286) (lf 3489988632) (lf 909834889216999492) (lf 84022336846697872777953286)) (node (lf 96114251527134608588390430) (lf 1008900882987483180) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357382577569822) (lf 15301853284) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391797) (lf 1130525566220091472) (lf 3391797) (lf 3391797))) (node (node (lf 15101075615) (lf 8456585240) (lf 15101075615) (lf 15101075615)) (node (lf 8412670172895966150788) (lf 125352379449396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777063) (lf 1103464381473275916) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391845) (lf 936845484885409800) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 9329115176) (lf 855785094202769428) (lf 11074183301)) (node (lf 26941055082509) (lf 1035913683316555804) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 15435874362) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 1103478676735262756) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 981901276328181844) (lf 882795691616272420) (lf 1140957193)) (node (lf 65425170161703) (lf 119855223881768) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101239497) (lf 8412697198885266473044) (lf 15101239497) (lf 15101239497)) (node (lf 3195149) (lf 1130534360165761072) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707987) (lf 109955995041816) (lf 8191291225207982391364) (lf 50031738707987)) (node (lf 12953575609) (lf 100063611633716) (lf 12953575609) (lf 12953575609)) (node (lf 1843421) (lf 137999850315814) (lf 1843421) (lf 1843421)) (node (lf 3309887) (lf 855760899175186440) (lf 3309887) (lf 3309887))) (node (node (lf 3422871587) (lf 8486276978811053899804) (lf 3422871587) (lf 3422871587)) (node (lf 128107132035269) (lf 7527136373262611120182) (lf 128107132035269) (lf 128107132035269)) (node (lf 58830516477995) (lf 1130517865075179532) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 114354578571272) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79790579942186610048679940) (lf 9060679732) (lf 1044957169273520148) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 94565113888808) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 981890279936835648) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 893021) (lf 1130534359360454692) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 15033491552) (lf 127555698212902) (lf 1812127763)) (node (lf 135802505322647) (lf 954857684640104492) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 14228062292) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 1130511271360757822) (lf 3326231) (lf 3326231))) (node (node (lf 1279072873654468628) (lf 7114014744) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 5570601027) (lf 1026926274868150324) (lf 5570601027) (lf 5570601027)) (node (lf 55531981545509) (lf 137998641561608) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293511) (lf 999880487445102600) (lf 3293511) (lf 3293511))) (node (node (lf 55528894275619) (lf 819740897981153308) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982156300482) (lf 981884782781349942) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438291535) (lf 1130507970007253012) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539325) (lf 7010429357724455305228) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 119855827861528) (lf 1044928581433901068) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 105563585773596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 13422362682) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 1130507970141470742) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 116553870163979) (lf 882787995034877974) (lf 95118293049477)) (node (lf 26941055115281) (lf 475176) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698569875) (lf 8265096220299510841420) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 1130534359494672422) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83417800140907063963435012) (lf 9060728952) (lf 127555698294832) (lf 83417800140907063963435012)) (node (lf 12684992669) (lf 112161729380396) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 125359358771296) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 134704133701702) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 14630469656) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 14227767348) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 138002265882632) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 855775192826560520) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 94567328481320) (lf 738671707447132180) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 954848891365916700) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 1035947767908483130) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 138001058578458) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 981894679258415176) (lf 7674593222366639472676) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 112157300195368) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 1008918474770874444) (lf 14295802005) (lf 14295802005)) (node (lf 3350935) (lf 1103486374122078256) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 125351036780568) (lf 122058139484230) (lf 12282159251)) (node (lf 12886466718) (lf 126455380754476) (lf 12886466718) (lf 12886466718)) (node (lf 1008928926708908190) (lf 15436021862) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 134705745477726) (lf 3522869) (lf 3522869))) (node (node (lf 15101075601) (lf 900805692213231644) (lf 15101075601) (lf 15101075601)) (node (lf 98531217785703672605851654) (lf 8456585268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 1130494775330652172) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 12348604424) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1105927) (lf 94567328989228) (lf 855765297758978068) (lf 1105927)) (node (lf 11068532859376786243596) (lf 85770363551772) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071978771065200842) (lf 983098) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 206716307161204) (lf 1103486373316771876) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5435957257) (lf 14228217940) (lf 1071984265669754916) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 125351439925288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398278219) (lf 8412724220483030745172) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162383) (lf 16443179078) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 125351036878872) (lf 1044949476315889738) (lf 85232590957989897410068490)) (node (lf 17248559295) (lf 116553870164020) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 138002266234954) (lf 17248821457) (lf 17248821457)) (node (lf 3440961) (lf 936825693675814920) (lf 3440961) (lf 3440961))) (node (node (lf 11208532131) (lf 819740897712701468) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 105565330604086) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 1103512759985618956) (lf 7315742821) (lf 7315742821)) (node (lf 3449251) (lf 127556905418760) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 954863185621057590) (lf 738672806958759958) (lf 106507)) (node (lf 8707709976289488486540) (lf 100059182432296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 1035933474525855808) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056413) (lf 1130500274633703462) (lf 2056413) (lf 2056413))) (node (node (lf 5570256915) (lf 125353654567012) (lf 7674728331454972461094) (lf 5570256915)) (node (lf 9076626847213796245654) (lf 94566053478444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 8486511200076538052698) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162395) (lf 1103496270666399806) (lf 3162395) (lf 3162395))) (node (node (lf 10537361549) (lf 954868679756480536) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 105561572507700) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 134701180551176) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195211) (lf 747680004065902600) (lf 3195211) (lf 3195211))) (node (node (lf 55528894341157) (lf 8412535038512355262492) (lf 55528894341157) (lf 55528894341157)) (node (lf 981896882577490058) (lf 125356540198966) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958118) (lf 936830094205911060) (lf 1958118) (lf 1958118)) (node (lf 3539327) (lf 7674512144379207122956) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 548869) (lf 112159246352395) (lf 675616914617319436) (lf 548869)) (node (lf 125355869642914) (lf 954848888547131420) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162635) (lf 100064014712886) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007735) (lf 1130534358286712852) (lf 1007735) (lf 1007735))) (node (node (lf 1269899) (lf 1008906381418037302) (lf 7674593214670058078230) (lf 1269899)) (node (lf 4228259887) (lf 123151745187880) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 105561572966464) (lf 6107586627) (lf 6107586627)) (node (lf 2105533) (lf 1103489671985922086) (lf 2105533) (lf 2105533))) (node (node (lf 10403111059) (lf 15436177510) (lf 1044949473899970598) (lf 10403111059)) (node (lf 1515702) (lf 918828887084318764) (lf 1515702) (lf 1515702)) (node (lf 6241869853) (lf 125358956118106) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 134703328313412) (lf 3391773) (lf 3391773))) (node (node (lf 12684861589) (lf 105561169854488) (lf 12684861589) (lf 12684861589)) (node (lf 1017928978064244931) (lf 109959619084340) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307497681093) (lf 138000118136840) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457357) (lf 936831191234035720) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335431) (lf 9060728856) (lf 936849886958714892) (lf 1335431)) (node (lf 126456052375686) (lf 8265060165114212745244) (lf 126456052375686) (lf 126456052375686)) (node (lf 114912724033677) (lf 112157300195386) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 1103496267982045206) (lf 2023651) (lf 2023651))) (node (node (lf 7526974222789667537028) (lf 1105978) (lf 999881586957139990) (lf 7526974222789667537028)) (node (lf 11215908654132681310224) (lf 954868679756480552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995510293) (lf 954875279644983372) (lf 51132995510293) (lf 51132995510293)) (node (lf 3162371) (lf 1130507971483648042) (lf 3162371) (lf 3162371))) (node (node (lf 954848892909928580) (lf 981870486713761816) (lf 999895880608301104) (lf 954848892909928580)) (node (lf 69823350956079) (lf 954857687458938924) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832738461) (lf 15033368672) (lf 14832738461) (lf 14832738461)) (node (lf 3391789) (lf 138004682096710) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 15301640216) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 14630469684) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780391) (lf 16846225416) (lf 65428391780391) (lf 65428391780391)) (node (lf 3318163) (lf 792726996127137800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 116557292929064) (lf 7010510426915794632724) (lf 4630618117)) (node (lf 11476942986) (lf 8412724189696705167388) (lf 11476942986) (lf 11476942986)) (node (lf 6375989323) (lf 15033172026) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 1130517866014703642) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 954875280248963148) (lf 792723699068698660) (lf 1302667)) (node (lf 1387172460461703188) (lf 116555346772008) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826967) (lf 1035940072937799756) (lf 1826967) (lf 1826967)) (node (lf 3178761) (lf 1103492971191943216) (lf 3178761) (lf 3178761))) (node (node (lf 153933305774088) (lf 1026915279751708696) (lf 1071971072872398928) (lf 153933305774088)) (node (lf 21475369022) (lf 11543756844) (lf 21475369022) (lf 21475369022)) (node (lf 193520556802128) (lf 1032312) (lf 193520556802128) (lf 193520556802128)) (node (lf 3391803) (lf 675616911396012040) (lf 3391803) (lf 3391803))) (node (node (lf 123158188507280) (lf 85769020833820) (lf 123158188507280) (lf 123158188507280)) (node (lf 44535120453701) (lf 918834384642457654) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 138001058463756) (lf 128108541542600) (lf 128108541542600)) (node (lf 3285391) (lf 104458302767112) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 9060171828) (lf 909808493555925012) (lf 1237127)) (node (lf 130303739125925) (lf 819749693805658152) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 8265060184905422045248) (lf 53331750363153) (lf 53331750363153)) (node (lf 1040507) (lf 1103492970386636836) (lf 1040507) (lf 1040507))) (node (node (lf 1450129) (lf 119856096428122) (lf 1044931881713664038) (lf 1450129)) (node (lf 105015777091735) (lf 868392) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 125358553464916) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 138002669437008) (lf 3326223) (lf 3326223))) (node (node (lf 981871590655615114) (lf 1026920777309929496) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 141300197695665) (lf 8053538868) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 76973665779720) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 792714901499052040) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 981870486713958428) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 918834387998048310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 1130493676355878932) (lf 7315497005) (lf 7315497005)) (node (lf 3219847) (lf 5534689831825006821388) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 9060024344) (lf 828747003226963980) (lf 548875)) (node (lf 125355869642884) (lf 85769020981276) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928820162629) (lf 954868679756480570) (lf 59928820162629) (lf 59928820162629)) (node (lf 1007715) (lf 1103473178237517846) (lf 1007715) (lf 1007715))) (node (node (lf 42334217805837) (lf 12214919222) (lf 7674638250666331865110) (lf 42334217805837)) (node (lf 7449468971) (lf 1026920777309929512) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 126457259802696) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 1103492970520854566) (lf 1941725) (lf 1941725))) (node (node (lf 7748434236364146507923) (lf 1138794) (lf 127555698245674) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 11543199788) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 1035947769519194202) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 1130517868833275972) (lf 3195173) (lf 3195173))) (node (node (lf 8117414155484147122316) (lf 13690830872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042054213) (lf 1026932871938015284) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 16845832200) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 765702099425329160) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 900805696709787676) (lf 936825693676290060) (lf 1597579)) (node (lf 26940786663433) (lf 918820094346887196) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 981901273039798330) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 8053538827) (lf 828753601236353050) (lf 253969)) (node (lf 12886352044) (lf 954873077803057192) (lf 12886352044) (lf 12886352044)) (node (lf 12544308438262509764628) (lf 119860458373196) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3227907) (lf 1130517867088445482) (lf 3227907) (lf 3227907))) (node (node (lf 116558702747780) (lf 85769960259608) (lf 936853188446388286) (lf 116558702747780)) (node (lf 69823216705567) (lf 119858310889516) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 125352379498596) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 134705745313866) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 126452293746712) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 15033172020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777123) (lf 1103463281961631756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490145) (lf 101166881308680) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 1105960) (lf 792714902975676436) (lf 10000375941)) (node (lf 24741897609229) (lf 1026906484061798428) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 15301640250) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 1103473179177041956) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 1026932874287022156) (lf 101166076182564) (lf 1695903)) (node (lf 34638307680295) (lf 1035947767908483112) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843413) (lf 13691191372) (lf 1843413) (lf 1843413)) (node (lf 3293449) (lf 1130525564072607792) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 100059182432280) (lf 127556100079678) (lf 50031738724379)) (node (lf 106115691421873) (lf 1026920777309929524) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321425) (lf 137999045009434) (lf 15101321425) (lf 15101321425)) (node (lf 3211583) (lf 765688905285599240) (lf 3211583) (lf 3211583))) (node (node (lf 2885984291) (lf 7822194192156302082076) (lf 2885984291) (lf 2885984291)) (node (lf 1477224663142154308) (lf 100062672142390) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 59930564976683) (lf 137998105100300) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 999906875724562440) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40133852274697) (lf 126452897726516) (lf 7674755343157132083220) (lf 40133852274697)) (node (lf 103915728511117) (lf 981879282806915112) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 954868682172563520) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056411) (lf 1130525563267301412) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 119855828156506) (lf 909828290939273254) (lf 1543675923)) (node (lf 105015642841239) (lf 819749693805723692) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350171) (lf 14227947604) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 134706147819630) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 105557411708952) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 954868679756480564) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 81371712356360) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 81368558239752) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 10469408796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 954863185017077814) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 1130500273425743892) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 6272559594774731063308) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060171800) (lf 747674508655378444) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 7527136358968959959068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 105561169854522) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 1130500273559961622) (lf 811059) (lf 811059))) (node (node (lf 81000834017453136398098442) (lf 109960491499578) (lf 127555698081814) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 125351036928040) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 13422755912) (lf 1728707) (lf 1728707)) (node (lf 69826975227967) (lf 1103503965637296166) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 46731190542357) (lf 983051) (lf 1044949474168406058) (lf 46731190542357)) (node (lf 11585104749883086422042) (lf 7822338316140471222316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853205) (lf 14630715482) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 1103512763743715396) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 14227767320) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 112158642372660) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003056068993060733092) (lf 16442245128) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424597) (lf 936838887815544840) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 85771235967004) (lf 693635711173345300) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 954848890023739420) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 116556286296122) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 1130496975293464602) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 12886007872) (lf 882790194058133530) (lf 385055)) (node (lf 3691421747) (lf 954875276826345512) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 8486511192379956658252) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 1130534359763107882) (lf 3293443) (lf 3293443))) (node (node (lf 10256524826167014998022) (lf 3892641816) (lf 936856486981271620) (lf 10256524826167014998022)) (node (lf 96114251522628260181950494) (lf 125355869110316) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321435) (lf 125352782266468) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 134705745363024) (lf 3424565) (lf 3424565))) (node (node (lf 12953297041) (lf 983064) (lf 12953297041) (lf 12953297041)) (node (lf 56629748359235) (lf 15435874356) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805324288167) (lf 1130488178260787212) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424613) (lf 127555160375304) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 900814492802809900) (lf 101165002440724) (lf 13221666949)) (node (lf 59926672416805) (lf 126454307012636) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972619) (lf 126452293746746) (lf 14966972619) (lf 14966972619)) (node (lf 2023655) (lf 1130500274499485732) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 1026937272333533268) (lf 7674728330355460833316) (lf 3288473613)) (node (lf 65425170161687) (lf 1026943867054456872) (lf 65425170161687) (lf 65425170161687)) (node (lf 15034122440) (lf 119860995244116) (lf 15034122440) (lf 15034122440)) (node (lf 3244301) (lf 134702926594110) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 112155286732824) (lf 1044949475913236548) (lf 85231410240267290920763402)) (node (lf 141300197744825) (lf 100064014286900) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305041) (lf 138000118751274) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 882782497342062600) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 774704904928591900) (lf 6644097059) (lf 6644097059)) (node (lf 15638012101) (lf 7822284278442500816950) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133265261609034) (lf 1130525561656688652) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 122052099489800) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760533807327459983364) (lf 9329115188) (lf 828747003898052630) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 11543085096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8265082710607389065360) (lf 981890280339488832) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1711434936395595868) (lf 1103475378334548006) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3422740499) (lf 15033524320) (lf 1071957877524906022) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 1008900880973856812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 14228111444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 134702925660222) (lf 3424537) (lf 3424537))) (node (node (lf 10478164980977407000588) (lf 475160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033746499) (lf 105560230330420) (lf 5033746499) (lf 5033746499)) (node (lf 59930162274341) (lf 134700240912392) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342663) (lf 127553281097736) (lf 3342663) (lf 3342663))) (node (node (lf 29140078370853) (lf 7084369465202851627036) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 1008906379203444790) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503516619794991923246) (lf 134700107087892) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359103) (lf 7231790286609372577804) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 123154362794008) (lf 1044931879968833548) (lf 1335429)) (node (lf 127005875298467) (lf 864776898415689756) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 109959216431162) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1103489670912180246) (lf 2007267) (lf 2007267))) (node (node (lf 112710479093893) (lf 119855827861562) (lf 7453367393773962166294) (lf 112710479093893)) (node (lf 35737416572945) (lf 8053538856) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 8412670172889455689804) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529086) (lf 1103478677137915946) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83418980732527781374738436) (lf 774704900767711256) (lf 855780690921766960) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 918828890037256236) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1026943868799320160) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 138002668585030) (lf 3195179) (lf 3195179))) (node (node (lf 1302683) (lf 119854821228568) (lf 1302683) (lf 1302683)) (node (lf 117111747322053) (lf 116556286296116) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808365639) (lf 134704133701640) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391835) (lf 882796790993436680) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 9060122664) (lf 7674584206371291693076) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 8265123215508996046876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 119853881704506) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 1130507970409906202) (lf 958565) (lf 958565))) (node (node (lf 1187979) (lf 1026930675263766600) (lf 1044926384021225508) (lf 1187979)) (node (lf 12282388643) (lf 13690830888) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1008918475173527628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 1130507971886301232) (lf 3449251) (lf 3449251))) (node (node (lf 12282224791) (lf 7113867288) (lf 15570763846) (lf 12282224791)) (node (lf 105565935550622) (lf 11543593004) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843297) (lf 15436071014) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 138004280361054) (lf 3359031) (lf 3359031))) (node (node (lf 105563720745104) (lf 918820090991149084) (lf 105563720745104) (lf 105563720745104)) (node (lf 12027736542807803314182) (lf 983092) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608659657) (lf 1130496974353940492) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457383) (lf 111063023042568) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 11543863340) (lf 882786895523250196) (lf 73735)) (node (lf 97318390292645) (lf 10469965852) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1032250) (lf 1712209) (lf 1712209)) (node (lf 206716307161204) (lf 1130507971080994852) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5436219409) (lf 116557293224020) (lf 828755801064947750) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 15301640232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398278171) (lf 123159530176596) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211535) (lf 16845832262) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 7113965592) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557171377) (lf 119852807700532) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 138002668888144) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 127552744161288) (lf 3506497) (lf 3506497))) (node (node (lf 11476967587) (lf 85765799706652) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 864791192066850870) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742797) (lf 1130534357749841932) (lf 7315742797) (lf 7315742797)) (node (lf 3473785) (lf 999913472794427400) (lf 3473785) (lf 3473785)))) (node (node (node (lf 221195) (lf 954863185889493046) (lf 7674584207470803320854) (lf 221195)) (node (lf 8707709974640019669132) (lf 3892740136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 12885770304) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056381) (lf 134702523793446) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 15301927012) (lf 909818389160575014) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 8412535047308448284716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1008926170412744794) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 1130517868430622782) (lf 3195163) (lf 3195163))) (node (node (lf 12684861595) (lf 981890277923356696) (lf 12684861595) (lf 12684861595)) (node (lf 14161584323) (lf 918844280247222324) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382180388) (lf 137999715434504) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3244363) (lf 792716001010696200) (lf 3244363) (lf 3244363))) (node (node (lf 88253503491431971867082756) (lf 100066027552796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 981897982089117834) (lf 1026920779055136822) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040902862) (lf 936830094608564244) (lf 16040902862) (lf 16040902862)) (node (lf 9059893259) (lf 8191020978444014092300) (lf 9059893259) (lf 9059893259)))))))
set_option maxRecDepth 524288 in
private def p33844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c36a51eda3da0a8a945c2cd23e545de71985a91c851b1630d867722ee1f3a350c6c50d4147f62bd861b23fa1eca944c0e5250f01440525285859a0d02941c08100c6074c92f823b0e2a4a063f3871ea49f493c38b527f80c6497a93ec15318a949ee36e87e50da549e63378d0d18aa053c52b527780761ae403c82190d8e0054354876d077947e622891f8a4eb11242268f1aa4871ddc35ec0bd0d7a1b9a35cc7130e361aa435c86c70eea490a939c6b124e31b8405e526fa47e0a2433792411c6e3aac6c3844d1a1a31540a9926d817a1b7437086a90d621b1c3b89243a48601e2935c0bd077a1b84934c7d50ee1499e38d87a70ee9499603180651d19498e04082890cde498c2218d391a1a315411b82a30e561aa436e8713017a497c0a98e32a4c73a5478f925f089a1c6c35c8775078149860e58246a4bf074c10c525d8b52495a8fcc0850cde47e292dc185037d496611b8c54a4af0ddc1e152558062091a918c063042e47cc0e582471d4147c604391f0837b48c490e91fb241206f47524ebb8dde04d26e3c0ed01ea481471b41bd9d763bc49189209243a068c19e8341059a0bcc0de8dc6a49301d40018134837b386c126828f010201a492a819301ea06f242ed249088636820dec06101ae0934147808110ba06f4068843b249906f633780c5037a14f47758b47165e14ac599485d811621742e98ee0a4ab0d0c71e91d3241a0074018816d040a396c06b8045245e48f604882a10daa1f9c3964ebba4123aea91ac08b08a20342918c0692462077491a81a32479492e92580bca4a71f5437752518dde493e3ea86e0a4971b8c923d19d026948f60709231010a48b40348ef1067a0d04068834305e6489491e82492482491c75d924b1c35493605e86e10d621bbc09d524b80c210ec31786252492114c2665249851248fc05e86e5054a1cc635c8730a48f386c0c98e3ca48b064c0cb8e2aa487001c1de524180fe020471b523f81be036c6d0523d83ba01441025231810a48b40348ef103460cf41a0834305ca0bcc07080d1244a48c491e8ea51c363aec71e828f032601fc21d806123de036c6c7523d9d7648f472d51e9810a06148f4523d84963a9291dc7e50dd548e60fd8afaa3d747ac363523780d248d61728220a4671f1c381523186820b9472d922f9d7608c46c74a99846e2a842f88a98a45b0794123522b86a60b9419d5229859a0d0c8d25227850a018c05e91ef0dc20d0c358833b0e2e0b3410b51ffa3fe1c4a912c17d2419469615091a5042d488e3f28712a443483c90e521f8fce1bfa90ec67f0cf6486e13e92198502484e0449212a42f0a04909c1df048d1576200866f083e10647938f191e76019421f8371078e484c7a084570a7a14fc2ae52158fca1db2909c43f00ca065c908c0bd0dc21e06358877107751ad637f86ad8fce1b7a004c1590dfe1c0c35686b50dbe1e0405e800907cd483e0d1835906793bc69048ef0a41b19bc905c08702cd4796318862500ce01a417e91e4a413068c1aa833ca40f02f437086b10dde04da902c1a923a5480e07f8140a40304d403a86eb23ff1f9436346e98fce1ba28fec7f90f9d47ee0448242a3f310641fd5195811646528fbc6b90e351f063f687c0a3eb1c6c05e86b90dc947c633791f0841f46147a04207840e007c10740b5816e02d48f9c1d3042d47c6083816aa3df0a848f6c0bd0e5647ae3f286dca3d3013c05251e788963c9a8f2c0cb0681478e0618340a3c301a48efc1dd0441477625e812aa3b701a40ee8222a3b3192c34f91d7a2ce19728eac021006a0812362c7f70d8a1fa63f48676a3a719bc8ddc08702d545a632591688e87140c8dd46c38d861d0a8e8c3150e8a1b143eb865ea37f46fc3a241e783ce07a431c466189561e6433086c18d821f828e7c50d0a8547360a78174a397192c8e051b9a3721d128e4c7d9238f1fb439a46bf8fb61afc3ae83448eb31b143ac51c583be014410451c38ca61a8239fc7f90e7d470633386a08e6f1cdc1a386bf0eb946fe3fc8732a37b0b1c8ccc67723321cda8ddc48309551c2638487978fba1e5a37cc6c10df11e763c987f90f3946e63fc87d6a36f1c248dac7dd0e6d45f6316861f22f946ce18d8694a363148c2f483a7085d46be2a0847f8fb61f743d6447588ea031423f51ad8ca60c9416d51ab803a00cc1d751a9820604928d3c0ff0249469638987e50e551d363f2874ca3470c6434a51a1818a033c0e0519f8ee646763e386f0a337032406680368f6f19dc3db91998fba1fba0f1c1e103c618e28cbc08b1b46465622b83fea327116c06851918a3e10d28c7c0ff024d072628f84388387072406181c2a31b153c229847ca317039c8c4c365056515761dd84690eda1f943c445578aba155c34a51879b3a13946d14549834a06fc0e086a30a921a528c0c08b06fa46028c2c1a52307153c229853ca303105c22883f6a2ff149c18e8694a2fb0c6c2938694a2f7141433583e10bbe45e627486770f3a45de3fc87e88483079412051758c7a197c2bd91738fb21ed63f687b4a2e318bc31085ed22df147c34a44ed8cd614bc27684490d3945b628084eaa2d718f432586670b7a17bc8b4c65f0d3e459e3eb91658ff21fda331c63d0cc5458e31e91618c9e1982249c491092600da8afc66d057a0c84189422983ca08a232ec63d0cb9) (ReplayFast.packedGroup 6 0x121c17d432d8c7a4bd20b3c489065a396c39a91f1065a122470680870cde067c0b3817b1bce050c39a819f25ba394c4af894925ae27b2244c7350606122410291f10c62189401881dd240a0c02276c29b06951226043866f003a067c0b54487860248b48c5827c865b1cd40438ae703e20cb40cf91d3244a00c42768bbd03ee2d0a196cae7132a18f497a87db0fba1d7411881f10e6a47c40438303033e12248e99225006213b496e832d03ee0d2c5bb92d706ca3a82196c735010e07c40cf922523a600c4276866f15ce265431e92f50fae1fe43fb87d90fda1e7c3a3864b007e017c3328af9165a216c58681f305720c5418b832f065a08ec243806d1291265657381f10e6a021c0cf91d3244a00c45dd81f7168213b633f867b048e09fa244c6310c4a0bec907922e890f1c8438f87d50fce1abc36f80bd09da121c244801692d31fb43a3475183520cf23a1c0c305651cd66bd8ae70606392c71c8e3d12d238fc1178e3305d238240cc8287132a37941188e3100aa017c6a782cd06160d0c62c8735066a26d43a880730faa325437784d1027603b409547358cde1cd44d98bbb1a2601cc9718c930e7a13443b18cf10f361d0a39ac66f0c964bd43ec87ed0e6a4b8c4af8ba500e619845c184d11735392e60392e5180e0c0c31886251c9646fe1b282fa9c97301c18186310c4a392c8d6c36505f1392e18182e91c79378e3c78c138eae1b6a36cc7a70db1301e07382b292d30b949078968980b0214071826b250d2fc69078e3897b74bc43ae46bd8d7a1e3a4cace3d132a0c2a4f6c665136a25d44c18323237d26566bd83031c7a2b9c4d881431c120ba41b289699c6608bc71c492b9226257c5cd811713d9244e4898115023228da489c995023624aa445c3c91c81197e32f88898cee1f643f687ea8607222c489830318b222244b48de523e2067c8e98de300620b4c602496998b20c0c44492e118262b9c5ed91f1033e474c018896917e20d946c781431c352fc66038d7917e2385a603c14305a608846c14bf7817a47ac03b488b9116244c1818c5911124b846098ae717ee37940cf91d3006237cc1b28def045e30161108dea97ef0c0c62c89691116301c44492e118262b9c0a18e1b06ca2fdc7048e39034208bc0a08e331c9600c426382250b6a4b9a5fbd1f1033e474c70b803117e308bc1108e1091170c0c62c8c07065e0cb4446866f17e2222c9708c131af647c40cf91d3244a35e40b380ed1ada06ec5fb852b1b1e368c1b2853d1b1610ec06b924c922719bc5ed8087020205ec0b4488992260cac4444bdb860e38f24b4c969065626d25a8c06701fe1d660d081408cc318f424185030cc11b0636087988e8311fc2a1430395ce1d043ac8e3f1db20c0c1b28b630cfe19ec75f91ad033e489472f828103ee2c323acc33b25b60d5471e474586a60cea3a0c7450eb21d045a8835517b52d468e887458e822d446ac8741180e199415c83150e8a1fe43eb8c0525eb192c32f52f38346483c90292250062007490e8204a3a30d040d48e3ca35b021c33f866f0cf60a5c0cf816b244a00c400e8205048e09f26a2c7ed0f3d1d066a28653057a2b9c33291ad0c860c543a287490ff21f743998741058a0b6c11683071b1d46b66a28bbb0ca6199431e865f0fb21fb43a392d09a8b0af43328d450c7a193c8e8475986860cec6018d430cca0af418a87490fba1d043a287f90e6635645738759235a08ac1628bb8a5e31f743ed52ef8dca02f2976ce3f23e2387270dce1b25d747c471e47958fda1e52974c64325c70ae416352e186864b8c9708c5a98274b8c60952e79c9a1a6c72452e586a638f2971d2e306420cac64052e3980e0c8c5ed4759a5a20d143ac8744a5c30c945e745fba4be16742fd52df85720b1296ec08704854b6e0d48340a5b3072c12252d784660d9491286b11b86093c72b51f1834e47c2969c0870cde4b4a96ac0870cde00ec01e8dcb1bea4b4e080818302d14b4615e832b062947a607091e8a30f11543004a7b8ff21fdc8e5483b907629da537ce370ba6391241dc297107606f49048a6e90774824968883b14df3a041178d8e94d3461c6bd483ba3f6068c31286310682482496882fd23e24904963833d068619bc53d8a6914de20ec300843b08b2115422d853123de037c79a8f2b09ca391a298c1530a623922968c1a306820bcc967c6250c5e4b3626692cb88b61802964c45501a14b1e14182851cf14b1622d853c9b8f01847588dc7033604ea961c377002d4ab61188e50a52b040490251bf8c8646fa923c0cf0c0146fe15c91be8beb491c03186e30e3202f42fa821c8d634ab494a8dbe8d53018c14480bd0dc21ac438b86dd0d521cac96152278112090c12382490396489a961d1f3059a0cec960c343054d4afe0e985a904394af603191f3043616a475552bb817a4ae692791f2a56f1f5438b52b59c2637b46c392b3828604d2958c0db01ae35b2957c22b045e35fa956c255049a394a365c7d50d954a4e031822f25254aae0d682e706814aa6166924ca54f018409b52a58ba63a42926c06124994a8e06f80bca37f0b148df8314a5431fe43a2529f81d24a762ac81c6a537033c1a052998cde022c1fd8dcf08323c7a94bc643058a472432f5295849636e2949c03d00e94a4631886250346482417e8340a51f3a442d48f1aa51b)) (q (ReplayFast.packedGroup 6 0x3bec1a0833d059a4d449aa8e90a53b1b8c3e38753018a3ccc1478197061e1a6c199834325394d6606282b2a6a7008c2728f331c1a065c03f935301b603547648b831ba14d5e11786a8a69f139479580dd00463ccc26d84e31c1a065c03f805f26a63ab414780bd0dbe1b8437187e70faa1f1c38f87170ea64a1c9a78efb26ab483c0de5287851e4bec74892871df60d0419e82cd26a14a1e74881d3051e35740cb807f0cca0c3c34d8239047e0cdc2f085d1250d4d4e02f8089245a091c74881cb03be0a4c734822d251e47d29a8c05f23e608bc77083531d914d3e799830f26931a6c62f4023a682461c011860082a310f402f837702a14aee02f815187960ef2011c0231e5a3cd40648f2106ee0f2c9a48f0102a23ac495d9345a68a491299fd1f3267a1ae295dc3cb00463cb41bb843d00be4aec99f4eeb86a63baa95dcf2d087a037403f805f0ee21f5437080bd05064d0a0a8d2fb06820b3479a80dd00fe017c91682471d32072c0ef8e6f045a00fc03c86c70fca1a9c00b815125754d260118f2107960ddc064843d01ba01fc02f819526623ac414680bd0dc21f543b8933f877a4cf62ce85fca663017c91682471d32077c14893311cdd4cde06d80d51b854cbe99780bca6371e2423540238c02008c27286250c5e116499f84cca587483c7644023a30e008a0aac089048e009c99e4023a6820554146934909ca065c011807f00be4c6c79580f501ba110405e86dd0dbe1b843f287e70faa1e2437f871f0ee2055c9a78f2b0882037406480cd018a3c6c1e58e53266e08e20aac4e5032e01fc33781552586022c22c802907fd4d268c39348a67b19fc33d80890486091c06881df26794d26033802325860a349a084e5032e01fc02f8f2b01ba110405e86e10faa1dc49a4934f8c0a167478d934d88824d2e02f83cb07814d2603f84e51e5603740cb805f088202f437087d50ee21b7c3f3871f0dfe1b743f2878900ce03240628f1b0796394c11c933702ae4d1e00983ba9ca7017c0e5801503a60ef47298e90a66f05b433e867b04924cdc05280ab00a610ba99bcf2b088219f433d84351ba2023c616852b08d14b0e272819700fe055499d93371d550556795844126663c6a011c15302aa008c9618f0124123baa99cc02901a1008e9a08022a60b092c41d40238046139477d92091dc1008e272866f061e4ce40138023005203341239304a68b4aac77552bb9e6a01fc21e93451d620a2c95d53459e6a10f403f92272687483c76752c380fe0c3c7588089245a4cec1238e991e5a072c0ef82911cde00fc96191871e694b0e02f80dd087a02f436f87e70d564b0c790534188b2180299fcefb25563b8299cc4e5061e4ce4755933b1e354cf60728280a677022412380350cde11641ff5339861e054c8c393378896139403f92fb0cfa19bc33d9333011611641fd83ff06fa10e499ac0e101a14cce02f8ead1e56022491680dd048e0f2c74881df052239a4998c0bd045a00fc997c6e10d9601e2996c6011e4d4cae2ac847ca653375c8fc8f34a64f377c8fc8f3aa5eb3c0477f8dcb09ca4bd2992ceb11b7e3abc27291f91d594c8e7178f0501ea4c86187815ca63f48ac752531d8dce02f297fc507061e19942e984e509ce4bf462d823d047e0fa46b0869725fd4c6e71584e51c491abe3ea86aea633395c753828f1e093bd61ff930906fa3bd229ac69b0a694c5e25e84d6a62b10041fd5313828604da988c0c305610cc611382ad059a0d0c1984de580be02f437187c70ea61b843ea87710dbe1f9c38f83c906e20ef42ce8223044e072c16682391bca0cc2987c167261b29bc726530b8ba60fb272bc28d1cad4c2637087d50ee20dbc01a805f0792394c1de5307859a0882982c3ff1d594c0e9158eeaa6031b2c3c652ff83b607642f386c4a5fb0a341878013002a05741f2823ea5f7189431781a1034a1332936c05f24d94be692183c091170dbc1be888b07753aee3ea8ebaa4eb49d479384451e654bde36e80bca5eb47e477d52e7a3a20a1c75352e3a48238dc0e991f4a5c34b8414982951d094b8674e82911e094b5e12482a2a5a719bc7538ead0d361394687528785aa0b3c36251f5a3ea086293dc5d31d4d1f463f687d10c351b6636c871aa49f074c1878249047131de294924897eb19bc5fa8321064a31125ecc66f17b231dc1958c10a493189431784cca46f0154092522f80be08b401f8074a4030c3c19851eb8d961cba8f3ceb704be39d28e8c28d05063afa72dc03b007a36f49698dea9caf0a5475b4e538b3a088a725c05f1c961e9c38d8217002200149004e4b80be1b3c37992489c1b113c8f34e09a49e086a5fac66f17ea0c8c5e543358d360cd26f3c7c70ea537961a18d1384920ab2356c017017a1ab435547258f4e1c92678ce5724263a8264acc951c99097e0ef825e992b0c3c75b4b77832a01fc5bb47698faa1da2649c20b1777077c13e4ba58eae1dda5cdc35305652e0e042826104852dde19881570eaa1e9c3824b41a4f602f24f6c05104ca26ce0ef8204932b1b7c05e46b5861e02f435a815692bf3a841878ebe92930224916485b97b60d2a12fc08904be09123fbc1dd246d1e7e02f80d50f3d1f6e0a18df28f3f024403b87478d961b5a244c30f0471121e040823882cf0c0c39a816723e2021c33f86310c4a19ec0cf92252442) (ReplayFast.packedGroup 6 0x375e1fe88b1880211aa2aecf411e42113402f8e990b520f021efc023012e3d0412b8f21089a022c03f8eb1245a3a6414985a90aba0f7c7808195116115762ae82569163022c9168e9915d23c84458926d1ac308bc7674ae98cde3c841e483cb1e26460479a48b19e42022c97d93311e0a0f2c79a42578046025c7a08f2d04ae036c06a8ecf1bae483c7808b831d621f4e2e9830f18b114c62d48c5284af008c04b8f411e5a112412b8f0107be3ac42e985310d533a6498181bc8a63008c04b8f4107be3ac403f81490b4e3b3c1178ae90d5214c454d45a7a5f63bac19e43dfa5f6017c044922d23f63a641238341067a092414981cb03be0b341a18e6f045a085c38987e50e560a849a142578046025c7a0844900fe017c0ca8295017a1b7c3f386ff0e3e1df412b89491d62174c18792ff047e00440ab42578046025c7a0844900fe065402f8295017a1b7c3f3871f1d32095c75885d3061e074c11f4257812e3a640118f41089201fc0ca805f052a02f427084e707be3b3c11782568b4316a41e1425781120a5405e86e10faa1c5c6b0866523da092412281cb03be47d410b8e6f0b4e168416782570d890f7e04486df0fce1aac36e87e50da6025c03f805f1706090c1238dd70492072c01d8333a58602441ef814d829a005a04bc0231162025c3e9833323be035406e935525e9477e04b802311621f4c1998dc7051e022c706819700fe017c33780bd0dba1b843f287d50da61e243b89279037a3afc77c859f1dfe477c97a4c57849a315a93cc0231c1a01fc0cb809711621f4c1998dc7051e017c05e86e10faa1dc436e87e50f124bec782928724f2167e045805f0b3d4a1e77f922b1dcd25ee05e86dd0fca1e2437087d50ee2022c2cfc66f079611ac20083bb06de0ff2199c19700fe0c3c19980d501ba4c9c34d8aa100da25ea199c28d04660ccc9a48e0d051a017c05e86e10faa1dc436e87e50f121b4c7938ed5250e167c62f5287811619bc9938f3b23bf09342288c57a62a4b0a199ce0d00be02f437187c70ea6315c34d833706660b341a180690cfe19ec15980e323be09fc1574c57a5f63c14706805f017a1b8c3e387530dc21f543b886dd0fca1e240348f271e76167c19b82cd18ae16741134c5780be02f437087d50ee24d323e9c8b118ae4a1c06d80d501ba4bd490787d2a50f025c0118c571b8e0a3c33788b1011638340cb807f25f6017c05e86e10faa1c5c955932526a64a1c22883ff00524d729a9ce0d00fe065c6e3828f00be02f437087d50ee24d4c2d4934ca6a73a149a7d2091d014c966e38ef91d1a4d5c76252ab8046383403f8197012e315c6e3828f00be02f437087d50e2e22c497d8f05264a01fc0cb828f00be02f49559308a6733be419e83531dbd4c969438f1ea5574aac93c5309a5f639d67428e7506794aae37087d50ee216a49a54f05811619bc7825287851e4bec02f8e951dfe074c2d48341059a087293cd20f1df1315e01188b1012e065c03f830f2692315a939c37d01c610e262bcc5701aa03749934c579d3a074c14686250cde18b42de808b1c1a017c05e86dd0dbe1b8437187e50fce1f543e386c70f121c7c3b887530472315c76a830d049a0df46ef841f07f9315e3378f270116383497d8c570b3e3cec782c45101d63aa699c83fe8b3f017c1e5859e98af315c19b82131541167e045866f0a560eec234836f08020ff204bd2fb0c4a18bc04b859f12923a9c6abc34105e613322cfcd570046025c6e388b125f615742cf92e105120a4c19e8e7d1ceb0d4c740459f8cde022c123803507fa10041ff845103be090c12486250c5a16f4706819700fe017c05e86dd0fca1b4c3c492c3250e107c051859f0a5649e42368e950b523c7a6e3cef11e09355e04b88b1004638340cb807f00be3adc73c8ea70526157493986ef25f60d041668dc71c264aac75247d3a66e47e4766459f8cfa19ec21c80a3269e2982186c05f1d3a3c9c76a8f19045e01041e48078812f22c404580231c1a065c03f805f0cde157404b806912923aac72b80bd061a46042288ea926120ffa186c4e309ca252475b869b18be252475783cb1c1a01fc0cb805f1cae02f437087d50ee21b743f287891d6e1a6c6ab8665061a4d2c2cf85a50c361f4c3e687c31a8611ac2ef85d88abb022c97d80d301b6035406e9325048e009c06884511d9a2e0c6ea409780460c7c970866f1162022c706819700fe017c05e86dd0fca1b4c2ae869b1cea090c123803503be0ffc1fe8451012e4d3e0a78c5ea58700ec04a40978802092402f80bd0dba1f943698097250e028c53052879baa36f46e78db9079616a4116926c9ceb1a6c0118e0d00fe065c18f92e100be02f437087d50ee21b743f286d30c4a19bc458862d0b7a022c7558e790b52315c0a7934b1d5e4c94228803b262a024a2aec08b00fe4bec3378eb70486091c124803503be0ff473a84010aba00fc04a8dde916702f437287a70f9217e2458d34f0046139479984db09c638340cb807f25f6017c9a98ead051e4d6c4588efb116602f436f86e10dc61f9c3ea87c70e3e1c5c3a99355250d22ce06d92c291633ab4187869b116622c49aec0e901a14d6e01184e51e664d4c756828f1c1a065c03f805f018a4d6c05e80db1d920acc1b28ee0a6b7008c2728f3326a63ab4147934f25f61b843ea8717253a))) (q (q (ReplayFast.packedGroup 6 0x189431685bd03b2371c97d85d318a616a473a526f83b2008c22d8dc7029a0a3c22b843b00fe4bec02f8153017a1b843ea87710e2e4c240e985a902a208749428efa829b008c22d81d9029a49bc4a481bd1d4d49be011845b08a605341e581d91b8e115c21d80c9029218b431285bd184a090c1248e8902a63c4c62a4e899e1e01fc02f8e891d923a4411791ec9e1f0a241498e7c984b017c7508e79045e16a4937414d83b205344a4931f1d4d05360ec802308b6371c22b84530c5a18942de814d266230947878b83241e3a9a787c1d9241e372a612c67d0cf602342048435184e30b42f88c24829b076421d807f25f6054c0a78f0f07c605345c18ea7067a0d4c752414d83b2008c22d8dc708ae10ec6df814d1b793c3e0ec802308b6371c22b843b1d5a3a440a6c29302990f8e01d83770812024c36b87d50ee24aaa0ecc0230cde0f8c06e81d91e1d4ca62298f1e83b3008c97d866f03b249e62a6853ca3cf01a406841d98046115c0ec517b8cde461476651798cde4614729cdd517063aba273ceb71706377a0ecc3e301ba035406d80b10046017c22992ff1e563b346ea837717063abc18785d303b21f9c3b783bb00e22a6a0ecc6ff0e3e1df40ec43e387c6139c729802308ae18043378f2708863c3e8c28f1e9ca7139c01183e3089a10fc72984570c01394e33792790045139e337802325f60f8c22b853d0a7e022c1ff837d06de0fec20091e7051a065403f805f017a1b7437087e50faa1b4c3c4877109ce3c240208d551d8a357494c824d012935761e684689aab022c33783ff06fa00a41fd867b1e0a034407181c89a9b095c2638e2289cf017c95583bb0792152c78743e38046139c6a68f1b23ce139c18783e318b1353633792fb087614f4222843f1a99139e8f3828d032a01fc02f80bd0dbe1f9c37f871f0efa139c6aa81d91e3535562738d550045095e0ca807f04ad3556996869788b63c9a273d1e7051a01fc0ca805f017a1b843ea87710dbe1f9c3be871f0dfe0c3c011852925f619bc332932903b23574273853d1aa21a5c1dd4d51879635362a58f2a8d2f1c7c37f807f002600541bc8157047e141c2e6917889cf479c146807f032a017c05e86df0fce1bfc38f877d265207646ae8d5500d21b843ea87710dba1f943c4830f004614a42298f2b0796394c11f8f13077a11ac1bc917a83b7031415841d9861e0a340ca807f0cca139c27092fd0ba60fa411f88a5047a316c20085e70022073c0ed81d904921a5c0ab816d011e1b146a68d5100a202b26aad3290bde479c146807f032a017c05e86df0fce1df438f86ff061e18b431285bd1aaa4cc69478c549aab17bc312862d0b7a0c3c146819500fe199427384e125fa174c1f4823f18a608f42f381d303b607642d28d550d894ca6011932925963cca994d1e7051a01fc0ca805f017a1b843ea87710dbe1f9c38f86ff00464bf49559327a5f6017c33792ff0a7a0f0c2ce8605264b152c79d52ff88a6116c79d52ab80be4bfa8f3c195004601fc33791e70116115c1ff80352556091c755844d26823ada955c66f08ae022c1ff8035048e19bc22b808b07fe0dbc02f8eab264a1dc43ea86e1017a4d0472b51e780464b2c93a91e7052a0654011807f00be02f437087d50ee24aac4a48ead1d564c0e4a4805f06ee4c0c992d2fb00be19bc29e83bb07961aa2981c4531d5e4bfe1e583baa557479c14a819524ba0534955819500fe3a3414a805f017a022412182490dba1f9439582951d8a4bd611782a2a5570a5403f819500be02f437087d50e2e1dc47448e91251e3b241178219002a0f0a744c07f00be02f41bb83330b4239f26dcc54b1d29168604486df0fce1aac36e87e50d8e01fc02f8247003e00c40e581df1ca200fc118801700f203c41e48deb23ba3a22199c37700be02f437087d50ee216820a6c08900fe017c05e825f1706090c12382490396053478d86df0fce1aac36e87e50da601fc02f8e651b9e00fc199414d80fe017c05e86df0fce1aac36e87e50da636e401f92871d2236f41bb814ca50f017c2d4822d23e936e636f87e70d561b743f286d300fe017c7348db906ee00ec0a6c14d0121497614a807f032a017c05e86e10faa1dc47568e791d56017c92e51e780464b2c3378f3323ce10f493cd1851e75479e75b8089245a0c7c970819500fe017c05e86e10faa1dc479391dfa5f619bc1bb91df0796460c79d51df80be0eea79fc6e10faa1c5c75b8089245a3a7418f92e125f6017c8f3822d039a091c10b802700620b3416981411c5d3bae1698e4a9cdf39bc78d843d230e3c7a737c445087e461c7954d61850e0a4473e4ae980be3a347558ec50112091c11781cb04311aa62a58eae87bf461c999425781ea025e169924c8047008c04b82571e420f7c574855d1e024d142d3cf410d520a3c226807f00be074c2d385a91ac247d22aecae900fe0654187855c95d3035406e93288abb3d041478ae91e42113402f80bd0dc21f543b8855d1dd63b3c7378f1398be17c462c4e6f80be02f437087d50ee21b7c3f3871f24da0ef4118801506e23cfc73782391e2607742c7805904920822775cae91e823c84226828f00be02f436e87e50dc21f543b8855d00d21b8c3e387530dbe1f9c38f878925f63c1479a8eeb25761674111822703960b3411f85f1066d3bae045866f06de) (ReplayFast.packedGroup 6 0xc3c0e98c3f188a056c0ae8239187a1a6407880fd01f609242f085a30d8a381c0b991e91bbd0f7e11e83df25c239940ca807f00be02f437187c70f4a008c31686250b7a498c0ca807f00be02f437087d50e2e0324011866f249e16a461e8d0f061e0cac34d8eb124c20872927c19500fe017c05e86df0fce1df438f86ff00464bec33786651e82359479d8f3f08a24a7418792fd187e3c26622815b02ba0f9c2e785d50d320fae28980fd01f61b121efc195047a01fc02f845908aa3cac74a8f1f06ee0a4405e86e10faa1dc499e83c2847b304c1f58e8507be4bec3378f090a7a180429f8ef9079608f43904f09804601fc22d84571df2371c77d85a906ee05449378e698ede373e3f3877c87d70fac609c43b087e110c99643eb87be0fac30092e11825353604480d09827180403f819500be02f437087d50ee21c846a68e8c8eef022c1fd472180be0f2c3bb43eb832a0f7c03f805f08b6115c97080bd0dc21f543b883eb1d1a1c8474843eb80fe065402f80bd0dbe1f9c3be871f0dba1f9436984570192008c60983cb0d2e3c6c78483eb07ce174c0038dce982701fc0ca805f017a1b7c3f3877d0e3e1bfc36e87e50d8e116c22b80231cd23c6c7848c1307cd39a603f819500be02f437087d50ee21b7c3f386ff004639a4187934702b939a603f819500be02f437087d50ee23cfc92e85a904be49b40a8822d1cd10f7e1ef924f1df14c7e2208f20a49f493c1ef80230c024be2984c0e701a14be63378f211e4e1a6c68c52ab80be02f436e87e50d8e01e400291f4a51f039c0e0524f87be493c77c4405880a1b12937d30b07ce3a9c2048b831b95493e1ef805f0046493c73252639d3214d474e4e65804619bc7908e8d1e4e1a6c622830f1d56097c732822d15a9493e0ca843b019201fc22c8f1b1d1a0a4405e86dd0dbe1f943f386d30dfe1c7c3be8f0907ce001c97e8dcf9d562e0c1218dcf04920252784c291018a032403f8401080610247848dcf1706014c755924f0151304e0ca807f00be001c97e80791d5608b412f8e6487bf01fc02f843f07960f7c30092e124c63c040cb8c12a4c70f7c30092e1079610fc03f805f032a304e05e86e10faa1dc43bbc3bb07820dbc1bb8ee1251e3cca1efc3cb087e01fc02f83df1e023a140cb87771b8e4b842d492f88eef10fc011807f00be116477d83770eee2b9699e81508eef1dbc3b887e70faa1df437083e7017a102414585a59b962e0c75343df887e117c03f805f032a0f7c970845d017a1b843ea87710dbe1f9c37f86dd0fca1e240ca80c501920f2c21f802300fe4bec02f866f07760dbc00983fd02b210040b684690a7e07021efc459032a03241e5843f00fe017c0ec80bd051a0a441ef8e7906ee2e0c12183bb1b7a09243bb840918264b0a0ecc05f0dbe1b843f387d50dfe1dc41dd814d832a008c03f801306ee057418783de8047008c0ec814d01b60374373920f22f50fd63008dc6829b05341fa860115ca06f42d24ae5a41e16921fac3f500464bec0ec92631b8e169457284e18c5a189474684e11d892b963188625067a0d041a984c705f916961fa81d91df10fd6011866f25f6053429e81d90b4a0fd49378601037a2b92937c3f50b4a05340ec802300fe017c33792631b8e11346ac8f0f0ee21f5437080bd02a64614312862d0b7a3a542d48c548dcf19bc3735263829a1802572c54b1dfd1b9e8c28efe87eb1694337802325f6053429e853f03b201fc02f843f07960fd44a486011b8e06f4753828f08de1e343c787d50eae1dc437383c1017a054c78943f5879610fc2d2866f00464bec0a6853d0a7e076403f805f0c02371c7878ae502a602f43c083f495cb3c4c57245a5804607642d291e4a4570bcc1a046a9929219bc354853c8b4b4bec3378023029a14f46aa81d90b4a4c22350c59d0d4147963379185241e3bfa6acc44d0cde4bec29e805f1ab20dbc1bb8ee1251e35441e04ee18cde39d604583fe9b7347940684d59889a19bc97d853d00be0f0c2d48db895cb1134350c23d07810fd6226866f0dba1b843f287d50f121dc423483bb078210041b783f5251d16961e581d9029a18046e3844d0cde008c97d853d0a7e017c1bb83bb047b1db43f2878908dd05360ec80230c5a189422d8dc7029a3be411e8ec5037a3a34270c5bd045e101e5728ae70be22bb211ed2fb03b24ce40a6c1d90046116c6e384530c5a18940a68eff047a3b340de8e950b7a16a41178ae4847b4bec0ec802308a6053477f833d06a63b9a0a6c1d90046116c6e38457087614a403f805f0cca0f2c0a6828f047a39d40de8efb1ab213842e98c591a86054c05e86dd0dc21f943ea87890ee211ac0a884070b4a1a8273ac02308b6114c11e81d91b8e053414783cb08ae10ec03f814900be18b431285bd1cea174c3c080bd02a6316273ac05f1d923a44947822f24c51e0637087d50ee21c861e5805f24dd08f60ec802308ae39d411e8efb24563b8211ed2ab1cea0764011845b1b8e053414783cb08760314066807f00be0ddc2e9823d0446072c11f87810e4108f62ce81510ede0ac43f382490e3e08f2955c02308ae07649559309a41e3bea955c43b00fe0764011845b1b8e0534147805f02a64a1605e86e10faa1dc41e5926f86ee0eea73ac1d90046053422b92fb24de39d477d833d06a63b8273ac02308b6)) (q (ReplayFast.packedGroup 6 0x1c5c63b93511d2131de03f805f25092b960b9845901920f2c0a5807f00be31dc12381df1aa2357c1428e911ca200fc11880790d8e1f943b68ae49abf052c02f8e7d1d9233c41bb803f045a01e46aac6c70fca1db41dd4d5181920f2c97d833d068631dc121824908b2017c05e86e10faa1dc438b8d510bfa47bc2ce822f02a23a426a8d2fb06820b340648e7d19e208b49184c779d4239e4142822f267a4aaa478c30f152905ce22c80c90796052c03f805f18ee23c412381df02e63a1475f8e5f050a08bc01f932e82e70f2c0a5807f00be35840b94c7788b2052c03f805f029b47440a680bc91e311640ecc14b00fe017c7508ea7050e05ce0ec80bc82974bec0a5843b02e623c43008e0d24c23c82478c1730876111422583311e0a180493a43318cde3cd47958d550a7905ce21d866f087e10f498f853d1aaa3c6a0a5c14b02e6065490791e51d4905ce9078331029605cc4a4806900464bec35486011aa23d044788c769aa33bfc6e380eb1e0a4972478c66f11e131de3378eb71d4e3abc34d80eb249d1aa69948eab07d63be479085a78cde0c3c34d8c4487d73c9c22a8f1e8663052c0b9894900fe4bec1988341059a0bcc1f586011de2357c07a8c770b4e1aa4147924c87d70cc40b992fb06820bcc0a58949004601fc02f83eb1de231dc2d3845308ae3abc795828f1aa1306e60d80bc9abf0cc40b992fb06820bcc0a58949004601fc02f8e291c263c141478e251aa302f47048c1b9b9e1b7a1f5c6250c5e306a198c14b02e62524011807f25f6017c33783310c024c6405e86df0dc21f9c3ea877d0ee20fac6af8f2d0aba14f46aa927b1aa20ddc70493269abf01fc02f81731292052c1988601263202f4034802325f619bc79f88f1861e3114450869b01a203ac79d4331829605cc4a4807f00be0cc41f19319017a23c477f84531e0123c636f87e70efa052c1f181731292008c03f92f90aba114c22b92ff1c123caa1f1c45b08aa3cd2198c14b02e62524011807f25f6017c1989319017a1b7c3f3877d07c60fae7538eff1b8e3c147048efa87c701fc02f80bd0dbe1f9c3be871f0dfe03140a5817300d2008c97d866f0cca3cfc1878c3f188a37940ae815b0d361a6478c8013002203f407d8d651e76460411c929d0bc2175493183e6866301fc337866508b211547958eff1abe3abc1bb828d061e02f461f8c450dbe173c2ea86990fce1bfc3be815d07d6056a0a5c17300d2008c03f92fb0cde0cc44788195241e039c06880850116228477c8dcb1df6052c1f148f1a41e0cc40b98ef511e2180477c8f419292008c97d866f1e4214f47938d551d560c3c61f8e1d8ba63c6a478cef51c3a23c477c4ef5866205cc4a4802300fe4bec02f866f07963bd43009319017a1b7c3f3877d1e5a3a9c6e38f011c1214f46aa8efa9e5b1b843ea87710dbe1f9c3be86ff02e62524011807f25f6017c337855d0a7a35541dd927b00264c822aec02300fe3d04758855d1c123cb277ac33102e62524034802300fe017c3378e1d263202f436f87e70efa23c47538dc71c123bec0458ef491e30cc40b9894900d2008c0a492fb0cde039c06888a111e21a6c64a4e1d8c020cc690783309c130ddc98545a78b4e3ac260dc45b09990cc61988ef902e6252419880230cde1d4e755830f18810cc67048173004601fc02f83cb066206540c98ea51b8e387422b8efb06ee49bc3bf87d50ee249b2198c1731292382498c802300fe017c05e8c1b0dbe1f9c3be83311e02371c22b8efb06ee49ba198c1731292382498c807f00be02f437187c70ea61b843ea87710dbe1f9c38f86ff18360314034802325f20c3c0ae801300224aec11c859d04920cc297cc9491d62115c93dc6e10faa1dc44a493031d59306e1e58e0902e601fc02f80bd0dc21f543b88c1b18ee49b69368ed8983701fc02f80bd0dbe1f9c37f845f0a5211741e580c5019205cc03480230cde3cfc1878c451bca306c0ad815d0d363c640b680ed01e20df470383fd00ae0e7c0934f3f8dc61f1c3d280230a6a3cfa936c06905d2089c2ce83c09c1305cc4a4802300fe017c337866508b611647528e091df2356c7558f211e360c3c1468c3f188a02f42e785d50d321b7c3f386ff0e3e1df40ad815d25fa0fae1f583e69d4b06540cb8f009c1301fc02f926d017a3824752828d1db13a960b989491c123a92936ce0908b20f2c0ec8ed89c1303148c4414da67a1b843ea87710dbe1f9c37f81512576053477d43df9c1202f20b9d20f02e508f614591f282e705cc011823d0c020f7c77c525d9df6497406852638a261b1292ec66f011249ec47343df9b8e3a14337862d0c4a0f7a11ec23d02e63bfc74280230cde18b431284551df216f47328dc682e708f4011817308764974300926324c319bc21d92fb24c1498e337843b25f614f42269324a4bb23bc7068f41089a4be2477c43b0c0105ce0b9823d11de065403f805f25f6180497080bd0dc21f543b8925d1ab219bc930c53d0a963c7a92ec66f25f64c9429e48ef804619bc316862508a6116c97f93291d2a0f7e2de8e6482e708f401192fb0cde0f7c30081731d323a5474e869b01d623bc927c8f101a105ce0ca807f00be0f7c30092e1017a4b84011866f0c5a18942de92f902e639962d48d0c82e71b7c3f3871f0dfe0654011807f0cde19947a08d651e7e) (q (ReplayFast.packedGroup 6 0x1b8c3e387a50dbe1f9c3be80230cde461429a855c82ab03ec2ea807f00be173c0a5814d12924b9c05e86df0fce1c7c37f815502b63bfc22a86050b6a3c0a0adc0fb004601fc337830f114205740ad801101e205b411c8249049a092c8c38e011baa39b43008055018a02920aac9491d5e115430285b51d69053607d85d50b9e01fc02f814d25c202f436e86df0dc21f943f387d50e561bfc38f871702aa0c3477c802301f608cc35492e10baa01fc337830f187e05740088239049a4a6420285a1a54a3a72202c0fb0baa01fc011830f02ba03b4337889f188a4bec02f822f23e6497c166840502824c8a186c1551df20554746815501f6175403f805f029a4b8405e86dd0fca1cac2e780230cde08bc18681731e4e2b54202c66f0be230fc19182a6861b05547554173811202f436e87e50e560f7c8fa82cd03962fd412282490541055607d85d500fe017c0a692e1017a1b843ea87170dbe1f9c38f86ff0dba1f9436385cf00461c840aa8173061e3a146e3822f0b52497a0b9c6250c5a16f40a5802300fe19bc61f8c45114205740ad8c3d002203c40b685f10472381c1868249049a015c6ef80e5014905560a692e101f617542e7807f00be05547428ea71b8e08bc04485a90809055601180fb029a1c842ea807f00be4b8405e86e30f8e1e9437087d50ee2173c0aa8e9d1cf205cc6ac85351d3105ce22885a106ee3a420aac023029603ec0a687210c4a18b42de85d500fe017c97080bd0dc21f5438b85cf25f608bc0b981550cde3adc95e85a9187a0cac6874173804603ec0a687210c4a18b42de85d500fe017c97080bd0dbe1f9c3be85cf0192114c2288753048e05cc12147539d6e15742d492d28e43189431685bd0cde3a547328f3a829b03ec0a685d5832a1b9c752414d8baa05340a591d10b9e008c03f805f0cde02f436f87e70dfe1c7c3908e85061e22840ae815b002205b411c8249049a092c6de92891ca11c8637087d50e2e115402f822f0bf505362e780fb004619bc74a814d1dfd17568c385cf01f63a547578eff052202241238243032a05ce0e5824902e5173e07d814b00463b342e785d50d333b140de8e7d1daa19fc337862d0c4a19ec2d485bd1a1630f4567822d19e208cc2e982371d922cac8fc827c8bab173c18f80fb02963b342f7845507e9173e0a58ec502963afc0ca807f00be173c76a8295017a1b843ea87710dbe1f9c3be80fb1d9a008c97d866f0baa25247508d51230615722eaced51d9a32542298d588b9f052c07d91871d9903ee60980fa89c30c3c1698bca829b08bc47840fd845e4d3a07dc14d029603ec07e81bd09c23bc207ec14d004619bc07e89490ea63be207ec0fb029a008c07e4405a3da47d412492d882e701fc02f80bd0dc21f5438b8023045e47bc10b82cd17e903f631686250d423c9a07dc14d25f603ec1a080fd05ca3b7a07ec14b1d8a180497d8341059a01fc02f845b1d1a3c841178285032e489c05e92b91d5503ee0a6814b004601fc02f866f0cca05cc39089490c024b9c22d84591d4a356c78d8f211df23aac05e830f0dbe30fc62287e70b9e175434c86ff0e3e1df497e815d07ce03f407d84048e4305340b98601029601fc02f845b1d4a3a3477c8291045e02f437087d50e2e4cf4746805f24be2ba20b9c14b1d8905360a580230c5a18940b9814d037a3bc4350c5bd12bd05360b9814d0796008c97d805f0cde1c840ca8ea51b8e14f44af853f0d411c860b9872112924c64011814d079601fc02f866f017a1b7436f87e50fce1e243be8c251b8e3a9c70488eb08d64c5477d4c2582e61c844a4931900fe017c05e86dd0fca1e24011814d07964bec6128c77861e31da612c66f1d6e3464237869b0a7e14f4758472182e60534011807f00be18b431292e10b7a1c8461280bc8e431b843ea87710e413256312862d0b7a19bc75f8e7d1daa3b3c0ecc69b0b52343a0b9c601029b052c011866f02e625240a681bd03b206547528dc71d4e115c77d85d31a210766011814b02e625240a681bd26320f2c03f805f0cde02f437087d50ee2076463b830f1b8e346468885f1078131de01187818cde31020ecc66f1d4e3adc68c8d110d3617c4758815108ae3ab20a6c17325f6116c0a68ea5245649120a6c45b02e64bec312862f1aae11640a5807f00be053422c817312920f2c0ec4173804618b431281730b7a1e04612c1951b8e257e3378d191a2217c46864781829605cc63b807f25f6017c05e8c250dc21f5438b878106823bc416692bf269d1e060a5817318ee3094119807f00be02f4312862d0b7a0f2c0118d5f12be325474c8e851d3a115c18787812661257e312862d0b7a19bc73e895f1daa16a461e4d5f8466052c63b80231aa2325474285a71d39325603f805f017a1b7c3f386ff0dba1f943638023029208bc95580790b52000c6e38c9502b9354675f85a71da931de9708f0f1de130960a580c90292117c1e58173184a090c1238249006a01fc02f80bd0dba1b843f287d50f121dc463b845d1d12477c7994c77879619bc6eb4c258c4a18b42de8c251d6d05ce1e5814b25f6017c22d8173016e065c7528e991d9e0cf41a0822f06860b34572933f1d612b9606482470486072c12491a482e7052c572823302e64b1c1458e7c82e72b9497d817306820b3419e845900fe017c05e86e10faa) (ReplayFast.packedGroup 6 0x47c433780c90d2f4bec0b580310c621894110918b05f50fae011816725f6391c7268f0514dd03ee01185a50baa03240b392fb0cde03ec1f58e4302d600c41238eab0ba63c6c7828f1e8bab0324011816725f619bc22992ff08ae391c795816b0ba600c41238eae81f718942d2802325f618bc2ea8f0501f51756011820f012e4b84064816725f619bc31886250baa47c40b58301006203b4080824712e6035434b87530ba648946e846978c4a18b42de8eb10dca1aa22eac43b0192008c0b38e4d1c663914537808304be2e0c1238e311b6e072c06a92868b4b10ec06680c9012e008c97d805f0cde03742ea85a5041e1a5c4a48e57121647c40b5803101da04047558e231bf202040a180bd12f7088437082cd1d751a5e01185d50b4a083c04b92e112f51696064802302ce1a5c22b8e1d0b4925ee06e843b01924bec02f866f121647c40b5803101da04041238eab1d1a388c6fc808105a6050c92549738876008c0b3805f12e6020405e86e10faa1bbc4bd85d31d2238943c08dfa92f7017c7178e070f023a724b9c43b0192017c2ae8e791c26020c16980bd24a24ad2485c0231c85175606680c9012e008c0b392fb0cde17548f8816b006204041238e570b42088c2ce890b08ae23c41e580dd0876032402f806d0aba38946fd8081007a050c5fb490b812e1dfc2ea45a1819219bc97d816b0062091c08080ed23e2008c0b386310c4a0c043bf84570b4223c60cc8e2f1c4a17d62e98e128b43395c06e843b0046059c02f85f50dca020405e86e10faa1bbc2d0805f0b5238bc703878185a64aca2fac6250c5a16f406e843b0192017c0368f331d2215747128dfb03a602042fa477fa3e249223a9d2251bbd17d616981430bea3002372ceb70b5239e2354ceb71cf2384c34d82d31801175606e843b0046059c02f8e4d052a17544a4924114de115c107897a8bab008c72682950796037421d81671c6616a42ea8a6f08ae173a2eac02300be097c5c18e311b6e08b493b45cf8046393471985a90c4a18b42de829501ba10ec02f820f1c921a6c48580bd0dc21f543b8934a812f008c97d866f230e1a6404b8e3f1dfe021c0b580252612008c9768e3f0cde021c97d816b020237d40a192d500be10ec22c8efb1df20ddc2e740978c02461c01186250c5e116c2ea809701f703ec72345d58046116c107843b019a03248c3869925f6017c33785a51c86020414691f102d602f471180ed02021b846fc87d502861bbc09a85d505a63a3204bc02308b61164312862f012e391407dd1f10999025e04b89490046116c107843b019a03248c3869925f6017c33780fb23e205ac01880ed0202088c2ce815100da1dcc14687c71c2637b4378931281f7025c4a4802308b6083c21d91870d3238dc14680fa812f008c22d820f08b210ec06491870d324bec33786a91d22157472282910102025a354c02308b6083c21d80c925f619bc354816b0062091c372828d0e430a4473c46e586ee020c1e591870d32017c90846a98046116c107843b230e1a64719829101f51a86043816b004a4c2234cc02325f6035406e8dd5244a391a302d3131c01175601192fb00be19bc72191f102d6388c01880ed020237e40a193070269025e8f8816b1c4a03b404b43e5804638dc8f88e130cde021c97d816b020237b40a1803d02ce017c22c855d0b4a0f942e7c3cb1aaa01da2d3d2150d8d101601192fb0cde38fc75380870809169601192fb0cde390c2028eaa8abb008c97d866f1c8a3ab4202d25502d5083e0cc819d1c5647c472440fba67a01b602f808324860542011d2fb004603ec06980db01ba01b410793371d9a021434c833188aa48246dc420fa41e01b607d80dd01b6008c202806d041e45ec6a88ece841f01b497d802301f6036c06a80dd080a0cc43378f05041e371c77d85d315a201fc01180fb016201b4202820f1b8e037497d8ef901b603541988f051df638243bf87d50ee20ddc02f80710775139e7428dc70cde18b431285bd1df216a4685420f8cde008c107806d804603ec06d80dd080a01b499b917b1d4202149168c951d8901b601180fb01aa0374202866f09ce45e42d2855d12923ac434d89a100da2b522aec0fb01aa10142738023080a18b431286a0866319bc7668eff1e76394c18785a7187e3cd42e98f2b08ae0cc2202d18701f6037406a80db004619bc7668eff1ca6083e1878a9501f6008c337806d12e5056e0b681be8297093458440fd97ea2f6207dc0fd0cde052c70680fb029a11348c28f20829b19bc10740fb81fa383407d8f3b1e6a1134930414b91de03f60a580230b9e05340ad8ef1037a03f4337862d0c4a2b5456885f10b7a2b3a186c05f045e2b920adc14d01f64bec1a085cf02b60a0c1869187059a01fc74a82f31c520f8e07a819324990c362e7815b05064bec0a68341059a03ec03f805f045e47cc38d87a70dca02f40cb83e30c01056e2e780fb029a461c0aad2fb06820b3419e834300be3abc044922d23f6091c74a8249039608bc14291a4829b008c0ad814d061a3be20a6c15b02aa03ec2ea807f00be173c0a5814d12924b9c05e86df0fce1df436e87e50da6008c33784051dfe371c7048efb011647e42288c571b95101663b815a861b0c3c3c0415b829a2524755814d129203ec7578ea702aa3adc2ea807f00be173c0a592e7017a))))) (q (q (q (ReplayFast.packedGroup 6 0xcf41a081cb245102d611780231c8a02cc04b92fb0b4a38dc1a082cd016a1c6c30085fd0f4e11542ce87751c8e054472140b3812e02cc05d814d080a05569a081bc817702ec04b414d866602cc09b80970046017c31686251c66390c71c822f050a0cbc77885bd089a16a4971884b244d02ce04b80b301770fac90784848167025c0a692fb06820bcc19e894900d219bc1fd80bb0aba021c906929502da10140de9225036e487406883310b3e02cc141883b1bda05541f28299028624ea059c0b30046059c6f78ea11b863b14766803d028608d41e5879e8b3f385c1418e128abb4b3c2d243fb812e053497d833d00d2017c33783fb010e48340b5929501da06dc068843b0b3e02f404080830ab9167e04b92fb06820b94166805f0dc21f54377859f0fb604d22cfc09725f60d0417280231c351016907809687f7025c0a692fb06820b940118e3c829b025c3188625029a0fac8f884850ea24b6c1a982fc87d7036c04b802317e1053604b814d07d60fd68f8929087d7025c97d833d004638cc14292e51c7105360a68333a3e24a4404b414d826e025c18f80231c723914719814d087611241fa414d845e008c7228083012e4bec02f80bd244e1b8471b87d50e2e4a2c1a04137812e008c97d86310c4a0cf41a0835325d60bf204bc02325f6017c3378097029a38fc976808723e205ac2428031006603b408081371df60ffc1fe8ef90876116422884570802101412393191e0202040cd85f5017904de011814d25da38fc337808725f605ac0808df5028603b40128031012e12140b38083026e3a144a48ea707f6174c6e383eb0666066c9658f008667017c19980bc87d7111477c433380be25ea09bc083004605349768e3f0cde021c97d816b020237d40a1920d02da025c24292d51d7e4a4c36487e70daa04dc0cd8f010dce48946e58409012504de04b814d1d7e008c9768e3f0cde021c97d816b020237d40a1848525261b1c3f286eb01da017c09b414d812e008c0a6833312920fec9a085cf0cde022c01192fb0c4a18bc1f585a11c850fae337808b25f6189431785d507d6167a2fac05f0dba1b843f287d50f121bbc2fa86051c5117d61e5846a8b3f008c02f859e8bab008c02f91f10b3f38e49208e4d01b6113405e86dd0dc21f943ea87890ee2167c4458ee08b3f008c726844d1c72036c228859f1c8d0cce0a680230666173e10784570d310cce04b8d610cde0534045802325f60ccc7628e431d1a036c8f8816b045e04043504333812e0534337808b25f6189431783330b4347c41f5c16b00660ffc22b84cc86673584197802300be393471c8e3322ee113406d822f06663b841be8e4107924aac35c800d04310cce011845108ae173c723432f80464bec02f845926763b84019837d23a6390471c8e431c6638dc02083c901b608bc03c86c70fca1c4c2fd414d8046059c1f5814d129216948f888f1065e3c6c1f5814d12921694337808725f605ac08080ed012e12148f88e5700be020c199927501790cce01181671292168402f86e10faa1bbc19985d30ba90cce37087d50dde017c378414d865e242c8f8814d0332388a0a6c09707d60cbc970890b0cde021c97d816b020212148f8814d0dca3b120a6c3eb25c2025c197890b066617d42238449087a053479d45f5a5ba0924041866f010e4bec0b5810101da48340b6848523e2017c05e86dd0dc21f943ea86d30d8e1bbc2fa86a91cb638446f58091028636f403a826525591aa6041805f017a1b743f2872b04924bd22fac05f1c2e37bc3c08e7c86671aa4793432f87d6025c0118167065e25242d291f1090a23c472b85a50cde021c97d816b020203b48f892750046059c02f8333010602f437087d50dde16842fa85d30de34c4c70345f580be17569898dec8b4317d4717433380be3ab47128dfb0102050c903432f87d6025c01192e1065e0ccc10786990b421752199c09707d64b84197866f010e4bec0b5810101da00c48f88485066649e41f5809725c21dfc1974333848e25ca197c6250c5a16f493a80231c9a391471985a9066631541978d3e8667020c0118e3901b60cca350ce230d4237e2372ce911c4a37ec11786a185a6050c725469980464bec3379279041d121697d9225266d0fae1f5860087f747449738ea087d7025c22d877f0046116c10784550d3210ec02f8e391c8a391c721828701064a1207dc3772421025e011816725f6017c337809701f638fc9768dc7010e05ac96a8033020237d40a183eb01020a3c2e98efb07fe3be421d845108ae1a6477f8f010796066c5fb43eb880a03ee04b92fb0cfa19bc33d80fb090a252435083eb0b4a117c04583fb07fe49cc8f34485890a03ec97d86a112151aa6337808725f605ac08080ed23e2008c0b3805f010611242e98e791bda384c0a182d3026a1bc43e386e3017a03549128dbe890b025c97080fb00464bec02f866f0d52022c1fd83ff080200d4019836f06fa474c7208e4d1c6645dc02083c9089a0f0c3b6876f0eea1f943f387a70eca1aac38d83950726091c01181670bba158c6a7805f0cca490471b81d324be4afc00b822d05aa0b3c24291fc8d5303ec97d809725c21a8493a802300be39347198e450b4a16a41bb825f078638c43ba81cd045a1e9c38d82188d4319bc35045a580464c3a07dc5a501f6033404b894907d6) (ReplayFast.packedGroup 6 0x1548d443f781160fda056c085015902a604280a88b2b19142ca422180d208821fcc08b07f10ff604583fc844b01a4112422380d2088a113c069044d09060448240848b022412244f98cde13e227dc66f09f513f633784fc89ef19bc27b414180ce0502053c085014d029604280a48157021405545938c8a164a2cdc6450b35165e32285968b3319142cc44bf8c8e12fa0b2c08702c9058e043816282d3021c0b442478112091a114c06904511a5e0118da28ccb008c6d04605804636622fdc0231b2917d60118d828bab008c6bf45cf804635e22d2c0231ae916860118d6c8b3f008c6d3455d8bd21a52298c067240514be06d929289cf0da434a85e9041112160708085014e02940df84850bda0c6413c44e192262d8a242c0e1010a029c05281c1037e17b413986a322dd1016033875887ff17b413c43fb8bda10ba14fd24d027614bc379829f066d0f960d2854d03810cce25d812e866314f424a84fc854f03a423c429f8f4e1d5214ec6850d260db2121c173012e0d4c3a1833c84731b4c07ec7e50df902f603e80d704aa0114048409781fa025c0118d9d1b22020c0cf920d02f605b491291f1004619bc6c58d79256235b46ba828700c20664021823901221b543f386df07ca02f46d08447230a368a11cc0230492093496e8d8681fb03f4034809723e2021c337869682d700cc1da40fd812e021c337819f02d600c4123809723e218c43128301004636440cf922502920c0c8f880fd02e7008c6c740fd86ca03f4011867d0cf6360c6ce8d791b0e0b4c1f085d302e636ac8c3843482e70a745ea414b83f645d204bc20f02ce090c1878239012e2524011867f0cde19ec6c5817302960a9c54a8c1105362c246c7827903ba0a7a153c023259629a20a5c0970cfe19e41b6829f003e052a0b9c0231b3a05cc6d5414b9292052c07080850046362c034867f0cde19ec14f81dd1afe09e412580a5161206c48c98a68853f01a4312862f04420ba4966414b8046362c6ce867f0cfa19bc33d827d1ada052c1269185161a2c2421a83328487025c4a480b28473039c159802306ca363a0ecc1dd041504de05e86e30f8e1e942994097812e083a05dc95f0b5249f204bc1670046367403f8195012e358405d866f026e4614121832f089207641fa82390cde461414f80e1034a15340e3429f8046368433e867b1ada10d42048c290646334214ec33106462f9a0ecc0bb03b1090e33791851ac2065403f8343065e11240ec83f5047302240118d83247e018c05e885d0dba09243f282450e56077c95782a683b30cbc0b9c0230fa6361a09bc0231b3a025c05d8023026e360c19783f500c605cc0118a691b461a6c3378ad513da4aba0b9c44907ea35840ca807f004629a46d192b1017a1b8c3e387a50a6904de05d813701650556044867f0cf6485c12140bba48e19ec33f809701760224121824703be0a0407080271ac2065403f88ef01a2115422d926507ea022412381df0046360c534923f255e4cf40b940bba48e008c6ce809703b202cc1fa830f0cde461404b8d61032a01fc0118d8302aa29a46d1806303a6111c05d87e70dbe1c543a780bd047203f460882cd053e47ca11cc067061e065403f866f06864804166814101da057438187c70e4608e414e8a948297008c3378a69029635b21fac0231b150fae37180bc83b3025c0ec43e5887a4a8a199c3e1160d07666b0819500fe008c6c18da11b0e362c03180df087a0c3c0e980bd0dbe1f9c37f871f04720924126824b1ada35fc042805123d203846ba80a501e205b40ab40978046364404b81a503b10cc63378bcf17960f845e3432f804636aa04bc097041f008c6bd4097812e059e0118d90812f01fc0ca816724ea499404b8089048e009c12182491706097c0ec820f061b03ac14cc45301a107660b386250c5a16f4011866f1b0636ac6cc8a6903b2368a0b3c0231af6008c6c8807f02ce461c04b8089048609245c1825f24ca39bc1074235802e1abc36b420f804636740118d831b4235fc6b68291008a102406c814d9682025204bc62d0c4a025c0b3814d032a3bec7428ea71b8e174c2de8ef909ce16a40a98c5282cf059c71f92cb041d059e9658ea482ab18c43128301004619bc6c18d791b2229a427040978166025c09b814da61a1cd209bc0230c5a18946c18d911b3a36ac18785d30b7a14c46cc40978c02008c6bd845b004602d404b8da2816b008c6ce4097a4ca10ec0598097248204dc3f386df0ede1e8c05e84e524ca10ec8c380231b4236641bb80b50a6504de21d80bb8efa1c7c37f84e5004619bc3328d831b2235240e9830f25fa3c2411f40b588ce0eea059c0231b0d025e04b828d05163a1204bc7211d4d008e04b920f0166008c0aa80968167025c01192fb129202d42029225243a02cc41d92f30d6102ce0118097080a06f497d80b5010e01a4906833d068206dc068845b05e602cc70b819b1d9d02d604b802325f60d0417989490ab9008e04b83f5016a022c09b80b3015e02dc04b802325f619bc7198e39017638dc19e8341048e0d0c1668035061a0ffa05dc137004638e4719822f016a390c05980b9015e02dc04b816700be18b431293411de216f48bb8a9914e6497c90e86b923f20f2c72340b5866604dc05980af016e025c01192fb00be38cc71c822f016a02248fd82470492)) (q (ReplayFast.packedGroup 6 0x37be3f1865c9bdb07941114deb80a602a23f4c5e1046e1fa4950831283d707ac0f686389bcb020414192ee87db11141bb83c31cd20fb2353c063039a1a9a6efc44906ee16a41e14dd78b520f026eac291033a49c26e8c22d039a07fa6e5c6510d3d371e07381a301a1370e28f841d0d2936fe0738dbd834a03426dcd11b225a068c1ac833894f70d941aa911e862319b418887d0919f29ec3eb48bfa2e6197245cc8bf11720e3c46748bf87220e2c45f4db78812100c7fb4dab8c7a369e44491629b4703a40708ffc96c710fc1e58b630781368601d84090125367627283e682af03c40a181569b3301540954d958da602426c8d30108d5363e3a380909b171c3c35d478580c2481a380c58f0415055e0c987850e02055a6c3c059006d360e2b686590c711bce2cc85e90bd602b220ac50918ee15020bbc513011e105437981769aff133c26983ae9af709c407180a89af346d43ae4d7583121a526b6c32b22c6459c8e04d65842643a26b0c5610af5357e32586609abb04040b14129825e00740944d5b8e1a1aea6acc52b0a02150a608c5dd182118563ca87b50af218542544d57891e12fa6aac3a7097d354632d84cc85f7196c17d437f8c6616542c9805906fe0eba6a7c3a70b3135263a491b525d134fe29484f89a1715ac01b47a18f4233c63cb84aa992b1f6432e4c778f561eb43ca8c57a5e212ac305865c988b31141634c55824612fa629c56b0ad200da622c60d0cb930fe24a84f8987b2f6c1a34c2585720c5a609c1df0489304604180810e153006978865c8e17158c2ec46f38de61c2a5fbc0630eea49a48fb9271001a08625fac08308921c8a5f8c08526692f9e00e820497b3014c0534337861e0cda5eac7771cea0df40e44bcf80aa082a5e5d28d0edd2f1e1de8b638b4e01e214cc1a501d20a623b0c0610ec2467c09d4b2b8c8a082a584c04107920ef42d38076960f041c2024ae98a72125427b4ae5834e041c0b14ad58bda10da567c0c50c012a660cc82d302692a5624a85150a6e13da539c101033e05ec0b14a6f81b2011c208809494d3039c4af925a934306841ac81c684df257c8f48185009e09c413781c3025e191c2ab497b86ca21724b9c5710c71257e07391e9030a013c13880a7025e148c32388ee9277149434a4913974a0eea35ac081051a1ad2485c55908e923c60c682b311df0dac1b186948f3f09c43cf488ba56e085a42ec0eb0565212e36384410e4520ee3a787f9806204921afc35f0d291fd601d83cd082201dc3f9c74701250b9e36886e508dd06b60d6835305cd1fc628086b08fdf148c34a47ed861e06540ab47eb835e464a3f3c37107751f960d6806725911f7622d860285eb0bd417786388fb71ba408f47d585720c4a3e9c41101251f3e03381ad01a11f360f1820a8f974a9c8ce86aa84e709d413986948f934a843f4435786ae0c2a3e3c59d0b911f0e1ab86948f7f00d41d847b98e464c743638ba500f2001c1dd47b18e464c6a3d7c54b08f91ea60f1820c847b01e48ff823c8f4f156c34a42e785ce0ce23d2c37107791e7e21480a88f3306b4298427b832603d4953427784f61a4413b479180a20384139818b01491e3e018820c8f0f163c1d94785a4a64a9a1c0c38106fe18e23c0c05104ea10b4054477f86aa068c19c477da4764a9a3bdc28504561d9e06b804504aa1d9a3bcc0e908ed1dc638c919d02751db607f9236890b013c0c2848485ff196c17c42f785ee18ac17f476b81ea04ea14fc19d053d002604180088ecf01f491e414d80fa05323b2c06323e90f7e03183de80db111403646b980ca1ae2244c08109111d8e06e8d5c8a6b113c29a42578522095a3b0c44724ad1d6633391688eaf10fc95d475580fa4b0a3a9c28b25051d4633692d08e9f0154102474b8cce47623a1c66723851cf6337919680f3017c03c407580be01d203dc05f00f501de02f80768bb319a42ec45d78cd2175a274c66b09d115f631f857c82af01fc0ab421780c6085a04ac07d012908ee040823a82b301fc0ac415d80fe05721dfc065077d0ef603283bc812301f404843e981060fa21ddc06507750f0e03283c2878301941e0421d80c6087210cc0630431086e031821a8277018409d413980c204e209ac06102690f9e04183e6812701f404942c98c860b22163c643058d0b2e32182ca895f190425744ad8c8212b2255c64109550b1632182c4847f020411f43ed81060fb234ec6670d390c4e336831289d719ac27547358cd645b218bc66d062d0c56336831489531904254469f8cce1a7a2bfc63f0afd15e631f85788af718fc2bd46f78fba1bda35bc7ed0d6d1ca63f687848e4f1fb439347078fda1c1a388c7d50e211c8e3f292f68d4f1f9435347218fca1dea38fc7630ec11c6e3b1874a8e2f1d8c39e47138ec61ca237dc7630df51c3e3d887ae8e1b1ec43cc47038f621c3237fc7cd0f851bf63e687be8de71f343c346f18f9a1de2377c7cd0f71186e3fc861a8dd71d5c3e546e78eae1ea2372c7570f1d1b8e3ab876a8dc31e9c3e4448b8f8e122a36fc7c70f491aa63f386a88dbb1f9c3b346d58fce1c3a33bc7f50ced1aee3f986768d6f1fac33b46b38fe219da358c7ef0ced186e3e7861a89171e4424540178d76005a357c6b7002d1aae35980168d531aac00b46a78d4e005a11ec06304791a8632192de8d33) (ReplayFast.packedGroup 6 0xf1400b84671f7a3bfc744931720ad3a2600b84671f7a019c7669092921b163c744426b8b1e09ac104446788ce0f3423283c5121a3c7c06580c103823aec0e3818906d2234c26b864711fd37de8a68257216d234e32286950bd2234a486c82308ce0f3400b83c51e3e032c060806703823aec0e383691bee050c71090a9121a42726fbc01708ce032c06081c706d23aec0e083cd078a3c7c356906d1bee243626b890d0a4a3cee2c58694921b191c78f80cb0182070475d81c70a4a0da447fc6950bb6243448a88ff0ac639243314f3590021c8a6aac48d0a463552799c64b0d39119e00b80691f42019c7c2846308ce032c06081c1038e0d547e3819905a60a4412b8f8b02fa05ec7ac8f6f00fa03bc9264f058bda028c21c4017922a198c3f0870f002e3c1446d4f2da4860f0a00bcf2d08ca234c1e383cb08c60f1400b480b86aa071a00bc01700ce202c7c14017922a198c3f0870f0fb2471c3da801710e24ba4453480b874e172a00bc48d0a46202c02e811101de12fc2a183a70cea170447f857f0af2167400b4f2d922a198c3f0870f0fb21ed423288d3078e0f2c7e88f2b074e23fc2a186750af2158c4864f2b878a135a793c32323953c86065802523753c7e06680cb0cde14f434b4f1b8fb23c668e382c49c3707ec35041d19c36198a00bc1d106f6012400b8ba50785201e03e8083100e3d4c20f8fbe9e1f1ffc3c24f099dfe3ef2782c5090a852f1e00a8005178d3c0e0338f889e030f3484e46ad8d5a0f2c1e6905e8d5b3dbc1e38f6c826304cc09886ac9dff0f2c1e691329df71b1c90a83ba97972f2c0494ef984163bd62f5869496130dc45844edf80d23e8485d823121c53b560348fa3217a08c48724ecf8e720b12766c14310453b2641f8119108d1dc63b8821c9d8b009400c812a9d7f050c84a4ebb8196030475bc1c70636070275aceaf0d293ac61158fb69d5f006401385e91d5b17b41064eaba38e0b1a753c527038120a606082b2902320443508816901b20a44064ea58a361a52717ce2f25d13a86117822d21893a7600a83c29d33032c06081c69d2b08bc4074e9180d220d2746cfbd045e446a744c019004e082a742c0cd018211f2711c68d1c4539f6366877307960eec00380769cf30a143b246b98d72086211cc0d9032e05bc27287d304723992737c293043139b620f8e6986fa0fda732c0f102de056272fc1e70441396e272815c8ed7064c3b54e5781c205f40524e53892e0e1431c4e51851608720c1c1831ab9264e0cc813a87df14641f78ae8925330f433148319062264c49481191469264e08a811b132520c64ae89eb022e2e62406c80d1036046c40848299ca220a408c88309ca3045c08a886a9c9701a4111802d01a139263ec87b50af138f62468e318cb618e246ec5e311b9384e35191a29c030e3c6d3c5630af123de305860d1c6123ae24a84cc91bb0e342bc482d8ace20b2468c31d0bda028c13e4891872e0e9401b416b803a05aa446c053015921b63218e4890a33e6c87583c921d920e60168221060e032404580890bfe22444288907121e084c41bd0df21de174c87b48358ace16ea419d08b21c20b4c88c425384a622aa416c5bf0b25094e12989188d8b158431f86c4902b2054805840320092056204840b21411f261458722873f00b411042599b16150a129c8911c020c1c42f8259073e1f2441c88eb0c7a0214044802d010e141c0a782bd0cda42c4807907704a619dc38d831505a6088485747c990be0964183839f1072205446e82370bc20af4042802b0036022428887c9203205bc093904c902b236412c839f107219b4288864f0c7a384c32f470d8e1a12a235dc0850056006c043812b031d0e7e0dd88f684b3217c446881504b238ac31e866d073e20d428091610fb21adc2f08836873f38ac29f863d0cda0214043831b0a4a063c08886bb0a02369c29280c9017e022c04285db0bce234421b839f08691aee31e886d1c36458212cc81504b21aec27f85090a02382446a46bb8c7a19b404580850d761c3c2a3845f22c61f6435b85db0bce2344415c5270869096618388150c9e18f43368085011220cc284882b0cba1f648e386b70d4209641289018902b14fc416831b102922360b6853f1c791aee31e866d0fc21aec8b1888c9c7b031c05f81c09c371f648e392e8873f0e7c23e4c579bde0b1a443c08500360224016820b04fd220e042808904fa09dc2f58e1a8e731bbc39c487f856e04541634865856e0b1a40ac66d0c7a22344328887102a38f49748c570e2e21fc33b8e2b0a02220a3acc63d06561d62724d1990d4123ae71588ea9c8f1f64720d1c70d4138fe2b1857a98af142431e86bb0d621c3462b48d18bc2234271ec085010e044408c818f0a4a21fa715c08b010e145c7154e39890612aa71ac50b0d6138c625582c71c5f1c5c3cd4e2b891e13f2714c01b005a0812712c2b304ed16be2d786388f9319b40448087062e38d43e44e23965609fa70ec6b30dde15e270dc01b005a082a70bc66d0d6d384e48785e110bd1fa633687e8920324042ee890e9c2323bc13682b09bdf1c5c6f746c38d861f8a446c5e11119383615c91bc89d714ac2754e098116021c703c49509f9380601580c702811b0636084aa9bf702fc1584cf199e21ac26fccd5b095137d631e865d0fb21ed435b860f0af5))) (q (q (ReplayFast.packedGroup 6 0x10542948137078a019c6b984d70966133432b8b9a826f0f2c1e48003078a0334060906522ae35cc23b400380320f1401480031d8a0ebc25884150a52019c035c4cd0cb60c1a001c025003247740eb806b00061564839400383ae0e2400183d10de21f7c331891480073b1420a813703ae01ac10a819b0a3e112c1e28fdb00d2169435e8809084e107c8258dff1bfa4144837808306ee000a404c5591ff91af61e28fdb0896100428f8215033616942ac880920a116962d282ad81f223ca10ac0670ab240d2035c1d70b4a105409b844b1d8a0f147ed806900ce0ab435e8e85206a412c6ff8dfd0336234c7fe842b083e10b4837837711e641440418003850a08bc06d805d000649c4035926901ee0f0c00882152499234e2d283c51fb63a14200880920a203e446988f390520d7e1b3835e91a712e426b480981aa00ec034904b00ba0064013822f050a0ee40a6903f0492163c10446bd819a030480c42ad819a030440441d7882a04dc2258ec5078a0f2c47983a703ae14fc26b41d791fe0e9c0eb80671ec2066c2d28401078a032c060805d08da036406f8f451ece10ac26b855b06ca0ab4469831d037d11b635e846c91ff01f40418f45083e3dc2479c137079623cc7bb41379d8a0f147ed8389082a032c060860520ae3ac483481370a7e11940e384d71d760da425c88d311fd04de7b7906d209e019c819819b088203740349049078a017409b914d24e24adc2e5858f207a08b40e68217059a0b4c182835520b904de26c8f6f209e019c819819b0882037402e9037026d419e1b0817f037d40de060801900fa020c03f8ff920ce40dc0be841f014d413e0349049050a0a44827905d06a620a28a6c0cd00fa020c7fc8e6d20cd446611b915ea1cb019c86cc6330c4e133285ec71705953b167629057878a3da62ac8e849d8b3b1425e8f6920ae0f2c82c4ec59d8a3ac482c4ec5a17a0f2c76250bd9d62415a762cec51ed142ee31b862b099942de06580c103120702001c0db045e0a1439187850d8e000c03a50b1819a00a4770908ba412025a83bc1d30ec941d6145927ea02f41c406d80692176405c01f82550eaa1d1c03a5071852e08bc76f4eeb83323baa467c8cf065941ae0128019030e0492826c51f075d1cb60b18f8a8dab1b5439643b9850a073412a814d012a0ee436b92b7043139e61158e78a05f009c1248245205e3d2c1258f4e9bdf37bc432502f849a09547c74fdb80520064323864507653e2698280b29ef310fc02e8f791f56020414587230da6172c06680c1005200642f485eb0b1a02a41fc8f951eae3f2c127840901293de601382450bd6172a71cc0250032191c09548d79fb6102c7ae48b99172231c1c688d68983140c71c4415898235cc20a4f759bde4ba27b5c02900320ecc2f483ae9e3f15648aa4eb1897a3b126b9c4cf1d8935be2f485ca97370f142e44415882a23d2479c3c50b951ebe3ec91c710c913063d784c11ede10546b747af8982153483544c1878a033406084c1079623cc83987af20e923ce2608415078a23cc7428b9a909308bc4244b9b87920f2c5cd90629adf207c039884897372e6c486903e973701a4825822d109123ce26083cb0a9a156483844c19eea1054260480988fa3dca260c4c1098a15347b483c511f2211c7b98f77087e35bc6b987c710122e6c4794d738196030406f8f6706ca071a6b7c0671ec2032c060819910163daa5cdcf6903ae35cc0348f6500ce3d846b78d710b4a017475882d91ef20ad42d741d780d23d940608291050a3dac5cd8f6683ab075c0ea861a85b349c493483c300260dec1bc924d05b21eb2758c5a9052649c493483c300260dec1bc924d05b20b443d6c65d0c361f5a20ac53f08291bde2b185dd0af5105620a84670a8a1eb497886f7028e211633188248f57159c2ca45ab9d623e922d1c6031fc504c62e585c90ace166207cc0c10b9617ac15840f7850a01744ca92ef1cf21aa48fb85ab0b4603dc07c82170c3604c43eb865d1049105623383c51f1210543d58f1f07924c5c422502d8196030403490fd1d3207041b28185068605b4891877b2059211606680cb018201a423e90fd23163a640e08185045a448c1a1816d108a40b278fc0cd01960304034847d220208b48c58e9903820614892834302da40bc422c2850ecd1eae20a83c51f12135c25d8647209a119c78f80270f560f244228bcf0e9e0c2c2c6831906d21a52422c0cd018211f486c47ab882a0f1498b8467019a030483b8415078a3e2426b84bb0c8e4c5c82684671e3e009c5e78585108a0c1c3d58e3d238e0ad4164881100e620fa83bc47d21ad211678f80cd018201a40128019004e2f3c3a7830b024a163418c869506ce150423e91230a163c1487e822f10894136233904d078a0334060847d22b1413623383c5019a03041e4904d08fa455a826c415078a4c5a20ac467078a03340608415203311f4839500fa38e0b2a20ac467078a0334060841508fa41a220ac467078a0f247429063082a172c034904b074e163c81f822d10a62114331850b235d10561e283c91d0a418c034904b0f0e40fc11684149f13119c1e280cd01823e2423e9058a00b3a1479f4f8988ce0f1406680c109ae12f423e8f3e9e8344e41e4913e9e7f44ec744c3c9226d211e1e28e848f0f00a400c8786882b214c20a884688cf) (ReplayFast.packedGroup 6 0xf2c033909501de0f14374928d007a032c0148025003214bc1d78705093e409c08f86ad02da119a297c0cb004a100420f9027012605b40b7846782c642ca231c003026a0f2c033909501de01a487886c90dd21b1c01e83c500ba00a400c914101060ddc35386bd21a244343c3858f093e12e41d8811f02da1cb4757843488c303bc953434983364a9a0e2c13507960f2489b8559026a0f241e58847226d04d61e280cd0182118c23081351dfe071209ac461026a44fa0e2d32b227504d6001806708c2424c231814300d243b41e28019004e3da489d80dd026a1b1c9178701219d04d623084630006019c849814301de0f147b4913b01ba07142a6913d03361104233831f247604d41668db900d243b402e822f050a3cd20e2c46308c20f1400180672126050c7b4913b01ba01a4876805d069244f40cd8441038a446c40482850a5e3cd436341c588c2118c00180672126050c07783c51ed244ec06e8349227a066c2208467019603041ac81c502da4a9c2318461078a000c01e80672126050c7b4913b01ba03bc03490ed0dda467437486cd023e48bc24f8787219d119e033909300d243b402e82f7225a0a44169880524950d2623083c500ce424c7b4913b00d243b4294846711f21c441a4831f05a60bdc4424349a23644b41ac88b506922f6c331471188c611841e28f69227614a42338069109243b2382c0c10052006405383af02da234a230c3c5122a3f6c0018463105200f430280671ed2212c48687c708c2050c03790a5211a41f438a90990e22401c5cd870502fa03c483c471180ce01a40a19085007a030402e807d04aa1d9c0b6811507ca37448538711088237523b3c1cd050a1d9c40c83430dae4adc10b82cd06091c160338069210a0a141e286051fb63da485280c100ba00645cd817d14f641e4382923300fe065439883eb087a0a8c8518249083e02a25cdc0cb018200640df81c1014a029c2aa842d1c2529ee0338069210a0a1430280cd00ba009c0b6817d20f201fc0ca87ed02b2422426c8e6d048a428c1248269087a47bc1a188f28e2b019c03490850c0a243483e81cd050a3f6c06580c1005200641aa877f037e0b340b682170e2a4a3440c900711e6162c534c42d0761206612a809088c3118c0018829078a24547b4884b121a1f1c01e806714d2037403a86c72476118474a908d01de2a6453d911f1d321dfc2a682cd224e066c09a4461878a3da4425890d105200f40348067210a438c077806700d2421406e87ff00ba1f1c03a86c724762e6c87c828703321c8c230843d1032405c20f90fe9737019c034908506aa1dfc74c82cd0a9a04d40cd910294d3118c1e28f69105201a48808e952249212e4148a6902861ffc5cd83551d3215340a1806900ba44148ac912922b60a1406e852f0336212a5cdca6900d244148ac9129229e0a1406e822f1dd529a603390a880d71494035491588c6000c82b8ecd00ce3c0485248ffa2a60f348ac482986ca20a2479c0cb01823a640df85550ab6062c34a48d3893e047a404c0691d1a43b23e4c4b9075d1f1e8388edf045a431a231c00308c63ef2396c0c10032099405246bd8102074c354446380ce3e1407783c50e5a118c7428fd488c73a640338f8506aa3f1c0cc80691f420d947d9828505a61af406f8463249a095c03e8f8b02fa3d62231c46311e91cb635e81bb06151af60348fa100ce3e1406580c1004a0f940df81c11fae0d941aa85591f663f1c7ea80df0882095c39646ad808605bc08f45a58052006428e904c89671f243694239809608e209bc633097d000e1e280cd018204dc23e800281f3148c035c48d097d000e07c800300d63ef47dd83c71f8110567ec8fd1078e3f82035c4150a52019c07c80030d5a04dc1e284d7096601aa2d1c3c71f45154e7ae83c71ead11b67d883c71f69099e03e805d050a035c81791ee826f03e400184150196019c02e853f026e1f1c13385530b4618147e48f851ede15642d2819b1faa20242208f5900fa0364208918b1f660a1423645a38aa6099c1e280cb00ce1af42d18f6d1f06066c2ac85a51f9a20247e88f5701b23de40228f950b1a172a2d1c55906e20f1c35e844b0aa6099c06680cb00ba1ab43d3819b0b4a20247ae918b1f6a22e45d283c30b3a16a42d148b980fa0a1406b931c901329a48f4826909091f1e07c80031f7a3eec1e385591f81154e01280190aa6147429081270d591e9e0338f83078e3e1a3a7c3c511711ab63568f728d7b14a4033924884cf009400c8647025635c209bc0f900d235cc7b240f981f2156442380f981f20f3409b84150a520f14834826722b1169683587a684cf019c0128019025612cc2e486570999085612a809481f304dc0118003082a0f14033913320be3c1c84e819b20ae454406e844122a6085483585550ab61a54133806921f603e4890822f050a16943e3821884cf01a487d802703a6073488890d504ce1d3a2d2c06921f60a1402e92b723ee49c46f2807d222240ac13491e8842b454422080dd00d243ec033909d019603040e381c106aa05ec6fb41d78fbe198a09bc13707960f2400182150ab204de09b83cb0792008c00183c50b4a075c71c80cb01823a1481690d720d642dc0e383691d6916961e29004842b35cc83141d79d0a418a09bc3cb0792000c1e28137019a030423c9062826f)) (q (ReplayFast.packedGroup 6 0x29a08fc3c51ade156c34a81c906c223ca04ac111078a032c06084d7091a12fc29281c0809300040998049078a000c7b4890d02fe00f40a18095099e01c6038847f108902561c4880f2316025408f8ed482ff0f140008133121a3da4024838900d20f447d18f970de21f7c8c586631f6a08ac429415b8a06120c254407181de207c26b8545093e151c0388348826701241e280030266050c7b48fe082671ffc02483c50712000c077813500520064412863d02fe0ecc26b81330cba1f7c3eb86f1104e199c0ad8e9110420edc1e8803d038a066c0cc88ce838b017495386ed0d523da40348067220e07542a684810999056e412802900320f140bf83b302663dac32e87d9238e189c0ad859482ff012400180ef00ce12c4267881f108a1f643f089690e1e15142a3852903360d242868501099a1bb432d921f1026209c0ac8751102d056e0f8881082771f642818483038904ce324864d1d22208207bc1cd1cf1012609a843f07960f14000813300923f6c06580c1005200648588e9903823aec23380f7075e0ec425c86950b1617ac0548f5e81ef0d541b290b11fb601a400c80270a4e1a54216841d0bd217b47a68f5f1ea23d547ad84e70b82037c142819905a6020c7a5859d04560f7a024c133026a0f2c1e28fdb00021694858855b009203dc7af8b9b085a06ec47940f79fb624340ad90b1087e032c06080690d2a0ee41b081bf11e60c740bf8f4d1ea20c148178f4901be0a14166880307c501262a6855b00020f142d2813507963f6c001802900320ec409d8f5f121a03dc0248f4a827742c40608019173602a40dd85eb11e503de1e2802900320ebc25883b1000242c409a843f07963f6c034890d0b16106c34a84f707720d8479088f31e923d6c7a68d6b1ace3d2c7a8807f03260ddc0e6822b01be03da099c13500060004021813b0856133c25c83c51fb600a400c802721623a6475d846706ca1a544118463076210042f684e70b9603641e5806900ba3e947db81331f31118e06c83cb00d201742c585911f4a3f747db8f99081204ca215c3c508c610ac01480cd1dc2000c09a8001027612e47ed8ebb09671a54233c3691d31118e0668029083a0fe2215c003026a0004267813a883700a40668ee11fb6032c060801907620fdc2c584f920ce1a521dcc35f061504ce0e68285045608541dc86d70266222a09dc0d9008602341e583c51fb603bc0148019075e106c7958029019a3b8420080cb0182156c2a68dc306c206fc0b6817f01260c1436b82cd24a61dac09d819b1f19106e1e28f6b005200641d7845f0196030420d91911d4d106e0148019075e3dac21a426b9b16151a133c6210c3a133211acfe3078e3f4a106c0690b463e7a0e2c7950951047e11690c8812b0a5c034822f220e3b543c390fc80e314343ed86ec802f18dc18040018006000409a83c500ce005c7c083cb1ed23afa00bc0030002050c00b8135078a3eec1e38f691f81005e03880010006050c6c68173026a0f1406580c11ed23f0421f8fc5002e3a640df85a50ab615347e1819b012a1004403811f0d2a056e2c585ca823f05b40348f9b00ba009c0c5831d1ea6091406c809309663ea204ac029003235fa00bc0690002000c0a18f9b078a3da47e080951f2607347e28071005200640ad811f075e0ec425c858b002d056e1a180010006050c1e281731b1a3da47e080951f2604d421f80691f3616942a681bb1f862e6c0cd8f5302b623bc7d7822b04cd056e2678f6a823f000400181430802201c07781350196030402e81c102da149c00b842d083a3d4c7df80d901260ddc11a40958002000c0a183c51f8a1e1c04a84cf1d31025600c83c50052000400181431f8a163c1d887870972009c75680010006050c6c68173002e00640138e130419005e03480010006050c7cd8d8d02e6019c75d80170d2901c603480010006050c7cd8d8d02e60f1406580c100ce010c02580491ea63eec7c9842b0f221e0434a855b038e005e1ae82f71f720b4c4474001826a000c0338019004e01c47c080ef20ae3f041e3843f1f8a3eec00b819b038a3ebc000804300923d4c1358f928003056c200800100e20f1400180671f0203bc82b8fc1026a10fc1e38fbb002e066c0e28faf08c61bb4374928d1f8a01a47cd8d8d02e6030402e811f1ed61e1c7c981cd0d520ddc7df841b083e23bc7a980d91a26025208fc0671f0203bc06580c1093e047c0b684cf0381056e03883c50006019c7c080ef20ae3f0409a843f078e3eec00b819b038a3ebc23186ed0dd23f146c68173019603040148019075e0ec424f84b90b16163c4778f930092056c08f400188c61bb43748071026a415c7e083c71f76000c0338f8101de0f1403e8001100e3d4c2008704838b019c7c080691f360a1406f8f0e802f01c409a90571f8201a40338fc30a9a005c47c8467110a0bdc18f81c488cf23e40338f8100d23e6c16981c488c701c409a90571f82000c0338f8101de01a47cd8a9906923f0c2a6801711f2071646788fa80e30714038880e885700a400c842b0f91071609a83cb00d2071482b8f3f21e24514917890d21a1071609a83cb000600f41e280cd018201a4033805d004e1b2494681c51e8243d484b91450ab203bc23b8401082e109c8a1902906ee025435e8249048a443a0e2c6c9038a415c2318003026a) (q (ReplayFast.packedGroup 6 0x194434e47ad856e1eb26fcc3910c2937de0fc91749bcb18341624dd78a0614245d14dd58a06143c2848ca89ba304643b54dc381c202926dcc5111add366e08b89649a17166c2ca83ab1a15363e3208df89a27344c8b14d8b8c9a1972056c051015935de0fe8d73856e0b1237fd0bd0ced1ace35986ff1ae315942f885d695e717842ef8af2900f201c2de4d6f82361daa519cd6f1ae2288c2858a329ae314342898c9c9adf143c2848511144d35b602880a698c7318c2898a188ed723dc3b54737864a1cda6b0c3850ae11d9e0fd8d60895b1d9c2564d6b8c86197a6adcd5b095d359e2ee86b68f6f1edc2bd4d13856e3c6a647c56718ab195c31c4c3d88a211f2422c8450cb9300673a8451087115160458037024a15125edc0cf067d2f1e29183a918a91d263a4864b18012ef631e863f17692e6e19087f4918b00044624b63864a1fd254cc1310b3529ee067814094d300c412349a18292309248ac033004204aa486c111058d241608c82c691ff192c330485b90b61972330c1190cc11c2e2ee870a91f70e1473a48f98cae16f2479c6690aca19343d648d38cda22e63218e0c916b0c8c19691b90fa9223e97491c90659222622c888891170e141be859283db07b40ef85949113091c01a8e74905b0e844164165834e041c0b2476b8cba1f648e387950ed52216074847c8e6f1cdc43248698fb2198a429c6b70d621f648da8c44909717c464748498be233aa423c11b023224c2422d00f0fb120a624c8638903f17c43a54819827a204624c810e8f63037c3d8480f8ac6052a404c0210415201e30e8694900b04644ba4803804e091a3ffc2ab050111fe23f86628f5f1ebc8b147f5987a458a3edc3ab0fa7080c2cc47c994be046c67a47c78e9246d416347a78c7a19045cf479f8fb20cb23c8c00110d11e1e0ef820a8ef71774673476b89561d9e30c82c68ec3199c325865e8eab2224331474f8cce19a45de473d976617745dc472d8ca635b235ac1950d691c563448e228e23037473e41778bce05da382c0dd16c51c060cd8760866f0a3419b406d81ba01b2168c45f05a11b9e07389a0842b011410a46bd80c61af236cc1971cb51b362ee8e008d73191c71e46ad889a375a353c0d90fa5188606c87f489130a342444535833a14d20bfc43d02fd173e2938f048b4b0c943a145a381ca1e7a233c0d50ea9008e011873c835301fc0418e451c86020471b89491c664cec726862d0c4a119a066c66f02d200cc90580cf1cea06a404b402980ce00a433780cd1cea01a494880968b2316c409a446d884209a4236452fa22a444c1e48fac88db11b429780a88aa71ddc1fc848f0a8b0df425f452f803e0912273c5a907bd12ce03f8081184911b60628245006a0fe2233c5a90b7a2412231c1fd04b510ae018801d041510760ee8224883718d42dd441581b60f7a1f3c63705f90f8e1b883be87bf2f1c35c43d183a6394216cc50305b10ede1b08d2d0bc633221b0c5df0bba330216cc5110a1e2892168c3cb11fd01d601d8074855b123c27c4235835635720a6c0d908860532106c5072399075631c8381039b15bc01b41c58c96475c34e417f86e6100c1f3407581aa363c03a413b8cae16e209ac6270c3e18b4319811f83ce088a04ac371087e29bc36b9269077501c60e08e13037d01762f18578809319342b08e490cb9000e2d48e6e8003019c02485cf000204d41e280cb018201a40148019000602540388d771efa3da42338e99038201741a1836502da3c0c7bf84d7121a12e47bd86950ef6162c5348f4680e3019c2e783c5019a0304014801907920f2c038811f08ee017485683af0762119c25c8f3a823f0f1406680c108fa0f141e4813b023e01c403385cf00ba10b4259413b81960304753411f878a0334060847d078a0f2403883cb00ce173c06580c100d2017484390ad2016243474c81c1055a41fc1a1816d0ef6423a04ac0031d7501c60338fdb1c3d000e2ac804900e2019c781813500ba000c4868f7a8007019c0248071078a00042e7813500ba3f6c2d28f0300060ab47bf80691efa08ac40784cf1d9101c61e28135009201740338001000600f41e590ad00ce01a484385a51fb600a400c890d0ab641fc11681cd1052423c06d828500e2162c1d885c1080210b42ce900b04321b6410a407181b6019c0349087045a173c06580c10d2a0d840df88f302da1d9c805405d80ce1e9c1e483cb2141012609a804900ba0f241e580710a9a3c7c0cd809480e304d402e83cb0006050c01e83c500e103de29184be812b14fc001805d028604d41e480ef08960d2426786f510361b9c41285330276198a02ec049000602542ac800300920254033854d04ce04d40248003000202542a680f7019a00a408f83f900b903de7e783c71fbd017600181350002012408f80950aaa156c07784cf216203dc02e865b101a06ec18240f78896066c106869507720d8423688f3050a154c182807d01ae4aa202ec1350896066c0018049041a000404a84cf0a7e01748c5846d050a03dc2a9807d01ae22e45d286e70a6619ac0bf8135009208340cd800301de112c04a924d05a21534872806900ba08d42de85a91bbe24246cd82d882ff033430040f7882a0f140608019015217ac13482750e9e17047e68fab1f2a167406f808101ed047e04a8555082a42c408f413382fa) (ReplayFast.packedGroup 6 0x1adc27f84808d831b0432e50858bd604dc2cc504b83d6091a388c43f0e210cde0ca83369f17028c7c545d78bba175a3edc5ed0fb5369e2ee8da69a9f17a46a7421581ae085281ec51520793e1628d8f84a06717ac8254d758cce40ca5dec64317790a7e030829e91e30c6c6ba443381ca23c2218c4330d1e10c210dc5a91bbe499c10d507f879a010403b4d5b8c82356a83ec2ab01a141e628286b0a0e3046c974506d81d24b22106c20d236e4ba2835c11518ad41a62838483022e1c26255870904193d767ae8fdea0cf35042ef8ccea0cb091c13f505f8a561d0a3ffc0990ffd415e042808b086d4146043808b09f9413e09e82fc9fab3f3c7ea4ebf8c6e0bea087c6290c56043a5c6cebf171940fe281850f11952ba628d8ae8875f166c2ca8569075d3e1e28d903e95d33e1c27e8ae903560342826c6590b75412e2b582010b2907b60f68246a093067c8dd503f9c123f0c01b4fe39fc6321a7a4c65b1e9140f629b8c3ea06f0ae48164d7983ee35e281ac24b068940ce336866918b540be1ce8491097d30ee8178c3b0a0a308a817c5010a163082414c65710513f5e0d18fd7038d40660459018a05319bc814502d86460c527c4c3f5012e3e242ea4a919522143c549502b86160be2814cfcf1c613e160b08f849c63125471846a7866213ea023c0470d4d2f9e0188be6a0330df401b501787fa15a41be85989f1347ec7c4500b8ba608ea803c035006219bc8dd9205019e4016770809687070e0c1fb44e392d21f4427183148f4f190c3d34b77851a0c3c5bb4fe398c20c846064fdf86460d1a6bcced51af21a827dacfb522460f248924fc38a3612740b08fc31fbb3c8427e4fc38a363e1c27c83f902c2466a0afc15f09f1210e0008ea110851c1601f87049f5319647e786389f433e847e14f93807a01da750cfa91f263a8485c4fdb83ee1a827ebc0c306793f5632d88289f9f0afc7e74fd385c618e27dec4c9098618e2479c63d11e53ea67de8fa89f9f0b0401b4fc9861605ca2a3c50b0a8d3f1e0d28eb09f87305c1958bde8a8f11942a34fbf8a523e1a7dec23104563e6a7dbcfc5223a3ece11790f49f63196c24c82c10c713ebe61c86a117413eb6051882a9f570c8c1894fa9a1c23a847d74fa585860e027d1c05702553e86192832317a53e7e09f8d509f2f040c08286389f2b031406781c69f1b068c19e4f8b8a4e2b527c3c51b09ed3cae24b83869c8f391c1964f1b9e56142478d4f85893a13e25b5cb6b1f07158c46e4f818c96193c6054e4d83fa39327bfc23307ba17622ebc5630bad3df63258d1899e7199c3348cf29963335c2828ca28f17373c3c54ca59962140c2828ca4996333642878cb096ef03c45bb4a7b9e9a29ea7bdc5051971390e721857a9ef3195c31c81cd8ada07321ccc399097d37de2b185dd1bed075e0eb857a9ee714245604f6d8bba3db27b8c4970ada3152377c0df08d504ee31a813a83af1bbc0eb4e3f9c7e198a7b7c0df051247b23d6c64f0f593db632e8e3fa2e638fa7b5cabb0a0a2b32754c08b1d51241615b89049ed314245ce478f80aa1e3a728ce510bc2177459b4cd58a12140466a479d8f3a13027b0c1f912693d7e1c7815a9d9f3b3c71f4f5d9af20b1a2d6c2130b593d6607481c7019e11ea7aac00111853d4e31e87609e9b115c3bb4f49892e18e27a3c46519113d067818f3f80a6063a79dc38902b53cd61d285969e57337c2878cba9e43115c1fc4f1f8cd21ada78dc50b19453c3e2b3813a9e0b04642604dd5856e3ad264ec5670b2d2e466ea8c9c964719a47374b17a35e197257ccaf90bce177c5914af99942178458b4af395e62e4457c4f03831e03840544cd3803e00d41d74c9d993a142c2808c9a993b32742828cd29e03182c6c74d158cd23452275c48309d53bae67785e11649027e29385e90042027c1d58c009dbf0adc32782da9a0714242818d029dab0a6c1a24ecd8a023362764c63d0d6d3b1631e87549723179c5c84ebf8a1614045c54ebb817e031c0e34eb58c8646f253dc77714f61332758c18f01c2071a600cc01086d3abe1be83f89d5b192c62b4ea79d4e177c2f08b209d4f2d0c2f38ccc9d2b350c2f08b46967f2cfc2ef85e1163924366a085e116891206240861912193a462fe91469d1b07dc162482d8bd220b2486c90d097d3a160f892969cfb078c1024d158cce19ac68a4e7983ee35ca737c64f1ad52cfe66485e7167d39b6286850b1455396e1be83fc9ca334b42f28b3e90a7214c303861318ad39361968e45a2ea1f6430b8f189c8718347674e3d8a1614046564e398a1a05d2538c1fd03f629c271bc1150e6d32f671b85050a0232f271bcd030a1632c265fc52b0ca132ce32c856f0c712e8e0fe81fb14f12e365c68505174531ce039814690a718f44294c6798ce14042858cb298cf32fc2828d048a8311942a04c6598ca319c2828c7298cb14042858c648cbf18f432f47418e821972719c0570761331e325864d198d2b5e0fb8ad6996b0e2408884be948f291c285850d1451271628989c4948f32d42898a469c47388c65f85131499388e285850d145d27a67118b8d0a2627a2711c50b0a1a278a706c517091e380602c8055097d37fe32186b68d7f1afc32e48bf8bba22fc6d347bb852e0d2a386c70d0f7529ae0fe81fb14d537f608c84aa9bcb1c5c6f246518be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d147f48ff501ba095a8d2d001019e030c8cc51a3a2ae3fc28cfc41708f1465e2258ff8a313036c7a2516da28e3fd2375d16d04450cde7a283370dd6400a4bdc1a11fcd1bae8cb90008dbf1b7c3b9451d8a3a12fa19bd0630342067c0d18fe71fd23fd419b8ff31fda095c06d80dd1fe225ec7fe43379fe60184061833701b6462219bc1a31fea0a540d28fff0d36113c0cf8fe900fe06441f5931d1bce1bac2fc859d044e37b416683371fdd46661ec932aa31346247f85197819e16d42ff5191a11e02047f75183859a0882484c0dd121145fe0738ff0a2f7066403082d30ee249c492692b7002208723b8c00b001a1dc28bccfe705e63fd28bbc43f1ff145ce0a08fe6a2df066c0cb8fe7160e3fa2114d147045245b62da9000a2d30f2c2a58ffca2cf020414692709b0f0e046c342a39fe208c406f82891bda0a8c1258feea2c3368c7a29153046200fc8aa515b86a63fca8abcc0706ca3fca8aac0dd00f1454e1e58f448f8b44cc7f687c524d2453c2ce91daa2a30ba47f9514f8796453622683c0a28f0b947f95077810241da89ec22f1e8944ce7a2912981be0a4c11783cb09cd418e2268ff89fc710140838d499fd2065c4e7c4c71ffd16ce6a488628b5f16cc2d749cb9f423f8a4cdd16317fd25166378a1f02362dea423c8471335247e48f8945139e04644e54945822a045c57a491f928a247c08d894282bf146c0af4db79b6e418a837d12920de102c7fe51298822100c7fd41d98c8a0762893c059076943fe02986450c8e0df487f4adb83f62b6a6f1cde308d544961858d8ca08f004c1dd4d9ba1a643d41168fc4908f211c6cd89f28f43120c3d084e8a07f14f435380d097df2fbc61c832118e12a065408a6b15513f461e583c71fa131562468c548fd30af419087e8a037143c6b5500d8cda19a445248cd8bd22332255c483022e12aa7d3d1632372457a471c237011602140448087011e406c80683e1029e229246ac11510a5233629183a720ad2286450889907c22292465c8d5119a140446548d58a0a142c47148c9a07e235428288c88d4f19bc06480c70116021c3534f918bda45fa7c7c14320a93d7615c8f5c9ea3082c13b4f4f8286411a7a5c6d724d223a2487cf4f121e3d2c1258f50921f09341278f90883718ac20d48ab8192180a42fc85f121e08dc4554f4f9e9e3e3c12a8fa69a1717a468551238bd2164a09bc523074e04dc6a74f7b8cd2177c28986b6900709fc4018d4c9c7b19d47ea4d059a0a141c2818a069a0b28242888c2e948b29142868d049417142c2898a0a99ff38f47bd8cfe8fa717ac1d687d2a23f09fc07180a6a23715ac1008d4e82270aec08982c6a22b143435b4f198722369a5d6cda51e6e1c561e58f22805b05b45e5401b805a022400d80850e2a094a2bec7b51e32185c2be4af78bc61eda56bc0dd01b63b2a09cc0ef02712a1e5438bad03f22bda538ca7115ae2cc2889c6170589443632285caa20b169c4745103883203942288478a1a3179486851018b4e01ea87fc41f076943f62138bd8979703644748409179543ee2b08e1ca0ff037483f50f9947604644f850e7857208dc18b465583f6391a2d6c6550b59438e0cf928e9277191c18e893aa1af04440e84235846a13da868c1fd0f6d185630a8c94a17f18e42de81e7217d1efe00f87bea17f0bb41104fd583f61eda36ac5eb0b291b0e7ea80368b57116c6df42db8656193c16d86c306590b6e10982da85430a842d58f9885430a84117822d21950a8685f823121cd07fe06d8283039e00fc125823105421b540ff4bcf83ba2f3a726c64b0bca3932867d00506fa025a189c32b057a0c4a863c5e90b3542f629284bea0db022483644e7889a139a5dac0d500f12a3632085110d6d29e65708a8d03fa29e257fc1f703f22ed2577caef169e07dc57f4aef83f607e4577439f873e034285bc03b012142ce2828a40a1633e5c09250a981ea0562853c1eb048939a626c84571cd142968f582a0841f033410750a386ee11141de50a1807601da84cc01d2131427615e8314a1372bec9748b0ea13300cc1d84fa5806a00cc7d2509381020a0c12591eea11f07941104e4583423ac2007c00f002a1d922c8c59123b61662721c37d1e410b7e030806305bd37d6288865e8f6f1edc3048e428f6f391432e47ad8c861eb23d1c63f1bea182430387b6870b18cc27c84fd070a3c821fbc45707ed14ce2998159243e1e8a846c5070d6d1d8631e85130ec11d5631e85130ea9420e02c9018a0bb16a489f4415850a1052782cae71b97177c55f4d65833e058a484c05f265d20f6044808504ee20f2474c44506ee0eea1a8c35d06a21a52437c86f0eb50ab628b82ac9187036c03c48a78a161ada437c96910c5219e08d886490c70ae418a42db857a0b6a41fc1490ea120361e491568e8301a4033909b210616a484c44c5898a000426888c28c9314243a044c58cae196c262890910ea237c0128019104a04ac08c8893123a032c03488ad06824ba41958733208e41748b285a91b95131632b865b019601a4262886310f221bc1a08867065620fc1838d64898b23d432d84c510fa14246e88812898b192432e87d912d2471c40684c511d21f643ca88db1e0a208a262c4c50a3630fc0a488a725d21d444708119104d20364068864a11318d431382fca10f471c33682b90c36) (ReplayFast.packedGroup 6 0x8247fe92351ff6020c7fc82a3088a0ddc11881ad1fd63fcc80191db0fee478417482890b3a3fd47f381991e590a8e1048ffd00d20cdc1518fff08a635340688fef035a16ba151c2091ffa468c07d8337035a400c151828923123d1402f8bf50e560cdc14492c1253d0a8e1bc819b22e5082680091a31e8a0cdc6d98daf1ff210fc151859d0b6a16dc2d8900305120dec10482311fd63fcc3e287f723c20ba42fc8ff505c23f9c34d863903323ffc0368ffb08ae13c47544209a3123d141f58039000e010401f87571fee3fac3ba858f03ba1cc496b820886f73d143639215229d0a8e7fc91a3052e3d1419b91db1fd600fc11883eb0d9e1cc4151822306f6392a2d7d0030ba62132087c479021e11f42f68e128a6b0f548cf4489859a3f8c7f34415a11e478413f43eb87964552173c2e722a90ce621f83c70f490b3e7fc8fed050a01944bd843b2266400c22c845b1ff63ffc041837722a6484407d833703363f9c7a288e90eea2e948fb86d106720b3a1bdd00308b23fec22d8fff22a60ddc041806512f610ec0f28fef050648448b78379833606748bc4339859a050211fc0831ff508760a084c309923f4a0d6d00102bb03a422a9198821f11e428f847c821703ac96440fb80663fe40858fe901f610ec22584451ffe3fec2798e7481f700940158337021e3ffc07d900308b603446d18ff9035a3fb48a9802b004a03ec801810f1ffe16ac7f8815d1e8a10542ce87dc82bb03ec80181ad1fda043c7ff8025005616ac7a2822f1fe103ee0878fff047e3fc407d8fe7035a3fb40ae86eb1ff216a410e423f9ff206b47f6810f1ffe009401582991e8a44a47fe41ad835a3fe407d8fe701da00c47a283cb238216741e08773233a0884166899322d906b60878fff004a00ac14c8ffc82bb0094015833701a625ec06884531ff9043e018810f1fda460c0878fed01f63f9c0cd86eb01da0574926808112923fba0aec03102ba1674111410f81f63f9c0d682d3021e3fd20d6cff9035a400c2d480fb1fce066c37580ed02ba1dc4926410f821e3fc416687451fe508768bd915a835b043c7f880fb1fce066c37580ed066e08740d6924d059a0ce20d6c0310359003e2d4913d001d043e8c48031021e06b6040823e821f03ec7f386eb03363fcc076924d059a0b4c3bf8ff4801f2fdc00783c28217043c0859003004a00ac19b821d2612042c80180fb1fce064c03f8ff900c21bac21d845908aa4c747fd8ffd174a0ddc8a983ba821f03ec7f3810f1fda06b41698ff5059a0cdc1a041ad9ff20094015833706f23fc48c4837a82173fe40878fed0b5203ec7f38337035a042c8c4815d1fe20ce61698ff506723fca085cff9089a043c7f685a901f63f9c0c9807f00c21bac977931d23ee2e941f58ff1227a042a1f5c0fb1fce043c7f683eb1fe60b4c7fa81ad066e0ce21f5c3eb1ff106b67fc844d021e3fb42d480fb1fce064c03f86eb01da0b34926815d9ff203ec7f380ed004a00ac19b80d312f603447fe845308a23ffc3808ffa821f052408780fb00620574112410f8062043c8a38220821f03ec0a4810f006206b44bd91891ffa3fc4110885d058246fa0d6d0010b6a06b47fc900307d711341bdc0fb1fce01fc0c980ed0dd649321bcc43b087e368c068433986a60ce2167c2cf00f10b5611791b7059f001410b41ad8062460a0aec2c11021042e74e800281f73fe40ae9003021600ac012833701f603448de8fed0dd6034c6d1915309ce3d120aec60101f703ec085d1bd1fda042c7fa8f45045e3fcc0d68ff081f73fe416a8ffd237a3fb41678a691fde10ec03181071fd201fc375815d2006116c22c8fff1ff6065c8a980fa82bb074c21d81071fd21bac00185a90e3a41dc5d2819702ba3ffc1bb84571ff50b561678a691fde10ec062810b1fea46f47f681071fd21bac01587e508a63fe48018fff0b52065c83b42cf82163fd419b897b1ffa3d1406d8ff106b24a7a0aec7571e89042e0838fe901da00c40ae82cf2466042c22d845905aa3ffa085c15d021604246d98daf06f216bc80043798bfe057216acffb0db20c3c11f42cf82ba08740838fe9032a46f47f6806300fe1bac1f5917702ba041c7f4819500fe1bac8de8fed00c608741f5802b004a0cdc21d91971ffe1c640188ffd061a3fc47a2822f0bfe167483a823e843b0094015833701a625ec06884551ff905760838fe9237a3fb4012802b066e400c0ae80d312f603447fe845308a23fe47ff8ffb09ca087211fc2471fdd08766ef86df0a69057680181071fd206548de8fed00c601fc3758dad1b62057483192ef24e247dc9348ff90b521ab41e1801506f60de43b2821d05aa0b3c30d8f450fae01cc32e89ac82bb195c2ce9003020e3fa40ca91bd1fda018c03f810b02121bac0768033003a00c46d98daf0c72159c1238fef03a60c3c8e18489047e09242e98ffb20c60fac83b923302ba082426c8feb232a07e47ff869b18a1470e03f86eb2502418c4ca51bda2a246f28e0c031044546f601882208dd746f40188221237a1bac801829522d91bae8de80310dd546f67f6828b14d23fba8dcc443052a49c28dbc22f118546be38e9223174a1b1c1de800700f5456e7fa915b180d46a62ce83c0a0170a3c805497b81ba3d1219bcff9066e25ea8d2c3c70fcd0cde8d28ffd087e0cdc7f6819f0346)) (q (ReplayFast.packedGroup 6 0x35bc5084db199de36e452d4daf8bbe2ee26d6cd652079368e5288bb319ce35bc6994d9d898e2b9461f4d3f829234fa6c5c62b0c4618c431b904a9b0f315c5b44d4d8d5a13f26a4c32b0e851f962f187e4866b067419a44ab8a0612aa3d0c5030f4131563238c548ddf110c3774a69806229a23ffc31b0ffd340e21f91a486f3195c1bc4cf184ca4712670c1a1253d0e662918398996b03548504bb580762ed2053c185014d32ce07290fc89c719b42714095878e0252574c49515d1303618c906497ef17747674bf588863dba534c01d1f85273e3378e3089d7140c27549ad857e32ca4c9c0e117b104ce070813292f7093485b462980a60df420f83b0866b0a5419a434f869e0d6c34a43e78c520f9a459c19d0d3622ca489cf092275217633187d90f6a4bc431e8853196a11ca30ac50b07221852426c47f239d21062b985c2902318f488a480b8446476c2b585948c1f197c32e860f1c9120062b392cb0b7107be10f81ee8ffb159c6a747e58a1e37e2360c1170d811f3e3228ef48f8b052481e404980920e246c587d9210e1f5a3dccd3d0be235023d2c5190bd20fc41cd84368f130bfc0a0453b98e2046c510415f8a76057a2b7c56f048d0ece25e83b28eff039c0e34771823e0bf21d4c56107511d9621f846a8eaf17940fe87b5238e1cae889857a8e3b0cb4380c7010fc51c663fe87018e3e3f7a169d0b9219a0b4c83d45418a161502375c3d908e91b7e08a811914311b661d090c6866f115c19b46ad82c605a40d584f68b6f3f342048fca8b5f205484f43b380ae24541d9453581c202aa058c76f0d920eec058807689eb111c6ce44f187d610fc77d448980aa01440c744738d62183c2bc4235846a381a053c0e1009e029a0e2c5bd0bde0712231cfa11819114e629859687bf442486e822d1fc90ea61c8805c81ef0ea407b43bf8c1e45d21c1c5670b7e3cd21bdc60b0c0e144467843798ada16e219ed131221e0c3c85a433786fa39d2175c0330042049216ac2d5022e04644f742d5947204545ce42cf822e04644f342c988a210643bb42a38116115c6de400b8016407c809824b2039095e52f8115177d08fe341869106d9072623981c88453425482c81431f81086e247864b097e0e2445f4219857217740fe90e7046e118c0b782c8842f0adc83542118bd61662104c237062507966818ecd19c106b607280a481f717b47d640118c6a189c17c400f88820674391400d883e396a005c00b2216093c865400b84aa09348614007800e003c0738ff1050e3fd41418fef0512400c14282291fd9001e0038ff9001e10fc6d14007800e3fcc1aa83370679001e007917f00163d140038231045e08247f581dd1fd9001e00780d31e8a017c0038fe71fea06640069271256e494c07d8fed05a60844008899281f7002c0038fe71fea06647a2805f001e034c00687230d8e478410c8fea801b002c7fa80071fce003c06080fb0102020c0068fef1ff607947f581df21063fdc10481ad0d8e488c10891e11fd90846169821684133d1411782211fd906b60078f45035a368a0f2c00b000e3f9c7fa8f45046207947f682d3108107968c8800b9fea08247f6821104363fdc07d80811fde07940418ffb001e03048418feb00160b340038fe722ae3fc410c86c72476264a10cc219001d086e007917f042201fc7f480831ff602047f7800f1b46086c90a823f1bd9086e7a283cd001e03146d98daf0f1240046f68ff30b62196417086390dde13d420083828423001c7f38199001e034c7a2805f0e4649c436392690436455c1088ff11fee06b41188feb23b608fe7fc859d0671086e6d1800e8423001c7f381991e8a017c00780d30e461b1c06080bf01f636cc6d791571fe23fcc17082eb04223fac10cd1611ff108460ee8d868413003c0038fe704223fd40cc80d301f60cdc32d825706023fa431b91bb1e8a003c0738ff1045e368c00380d31ff235441e5837b09e608fa003c00f01ce3fe47f8821b1fda0a147a2822f000e1b1c90a922304120a8c1bc8219002a0efa151c0070d8e48541048ff104363fb41428f45045e488c07d8ffd087e0eec00a8217059a1012104c0070d8e086c7f68f4507963ff41bc84c704123ffa003c0fb066e05047f8821b1fda0b344e782851e8a08bc007844b1b46454c1f582d5000e244c38e421b81f60cdc8a881408413112c90a800f1e8a0f041e58da2835b01041e69154801f3fe40d680b9001d06b607d8337035a0b348b9800f035a0a8c7fa8f45234608247f6822f050a0b3c7fe837923120f7c19b819b1ffe3fcc8b4880a835b0b3c7fe8f45234646241048fed050a08bc1bc81ad20060f7c1e48ff72002086c7fd84510a690de62d481ad2005003e8d182091fda0a148c48379200611340074379859e06b47fe42cfa34608247f682851e8a08bc8c4833722520b3c1e5843f20060f7c2ce83791fde022406880671fce1224400837a86f308247f68f45234608bc142843f23120f2c1ef859d2252400c16783791fea114c2448fe70f9e021c6a4448983361f747ff445384123fb4040843f1e8a0f2c8d18285045e46241bdc05f0f710de61048fed03a6020421f8f450796468c142822f2312017c3dc843f1e8a0f2c8d182091fda0a1411782a3042e1c7491186c7236e001c48942a383321222104c069234646247a2805f066e) (ReplayFast.packedGroup 6 0x24ea406c53711d51fbe190903522bd1f1e33590788f670c7405185ed05011e4605780768c2b178c30a40018002134c74c43e780d2019c1f38d508003231445b80010f661e4443d47b380d2019c17b831f12511e463c891630fc61c7c689834b03e20a5c3d947bd897a3e8a3d9c06910851c4e02b8f3e84331ecc3de92a10e261c5c10c42d185a23f84406915885a30b447e88fd8821b043478147b98812119a3d8c94904ed1eae5388a868f432d1c14d8c848bf3110c14485f88f370a6c5a24793892612fa3aec37109391b0e7a486c2893b0194226926a8937127424d80368b5f20542d79009082242aa39aca5b0bbe28b2384c44308dd1bee028820a8517142c4e2423b897a04a20e9c1d3051608ea2a5c54b08e91a767c78fb88c1b1f1c516850d1975154e04491928a77030c067847c89d34304808824d2191130632387ee88c7452c82e90f488930b54496811b12c10d1e22187b0850702041419270865303ac23e43278f72351a18ac0a30bda3002182c2eb0aa50b5e2b088dc828b05240a24169973a41a44b0416582d2059408684cc859f25a46a283150c321cd215dc1ab24150a7e3068eaa841b16fc3d5414799de177c651414590de0d1a037c31900de381a089c5df1725035e62c85df185101be16b831d099e0c14106806f13de035c521892f14761cdc50940d78e3a34146c38a0680df083418284cf09a60b5c18e806f01ae254438e896281af035c0898b670e122d7a089d0690e3a2ea206bcb9f0e3a2d72037c2cf022a3d742318e371a0a0c9c194806f186e2274617864b0cba3ab442d87d90fae1f8430c82bb0e0e35148b286f902f2051406b829f249a3ccc22484e880df0ca41938e37022a3d743b588f7115e307c62184c10f261e6c8b286fb0e2e051c0a2811300de0a7c926869d08921e82231c115108e1d741a38c430eb61e5426042cf859e24bc08d8e9d0a76053c4c842cf859e26644478970859f14443b5899f12f2130415c814f0f264a84816420d899e0b5c18e82cf08c60834288811b0ed626ec63090691a3508364ee8c39041a336a423c1150eba30dc1068cd88ebb0d1c3ad875d238e4bc46224463973a2da45d5906912c90b3e18e89ef063a133c16b8a3d08c6290c4938a091efa0b3c7ba44638a06118c6c38a1288c71cdc231892e8e6f38bc26044638a061dac08c892c860b133c16b831d06320c142318a1b1432287c4f089250a063742231c4cf16fa321c6dc8c70860b0c6418e830508c62dc45b78b7b12a61c2608b8d5e88c70c142318c7518de305c834898688c70c14325846312fe25f44b786df8a06120c08d870888c704542318f750cea1dac60743059436286450f89e111fe249216bc31d06320b5c6fc84cf060a1cdc5108a1f1406278449282b90dbe3ab239bc4cf08c7118c39b851112fa2dbc6078c6f022a223a39bc6670f4e1ac48da8f531171118e638886313122df428888d4860b37e4267903d02920c7416b830508c61cdc4918a63108e14ec74e4923822e04544fb8ba08e6f248c4a28e9d023214ec51e4463860a37e426787a7063a40f457282d70e6e118c4a2c94513e5118e18e8df9207a052418282d715ca133c3d387370a6e27d450a8f750c9e118c50049f59d5a14ec15b89f50cb623aa491c931124214ec4914a6392ca25642888f528e6f133c39b89f716d22e84336837b1be927de333871d0c9637d45ae4737899e14dc24a88530a2233dc38e87371aa22f22182c31d1bf2133c81e8ae50a6e0c6416b849510c63544182492f925e43e408b8115173d0c16094833b060a3e8482a89f7125f2664497811b12c527de82a8ae52122050c7dc49dd822a211a45cc8b9182d253e325865e928b1c744ef48b9928a4ba45bd486394c62f0c6308cf90cda1a4a41fcc230a1a28123fac66d1d89095e12b89b68f8f142c2898a4a8ebf0c8484e47498c6a1dc2349c511023622e22d2ccf70a1234a216bc31d16920b5c231c4950d260c742318c3e8a771d2481b446395ca354216bcddf0cea0c7418c82d70a761f1c2d28321064628045f7811b0ed6118a2d2c319063a377c16b87c7057214ec33a84950d260d1c3ad875f238e25a438782c710c6052481e84f90a52150c3fa811b149a16944fd47f599c616945f447c78a760c6418e8ddf05ae0cec3fa8b57064627745a68129060a1f1c4a747f58a760c6418e8ddf05ae0c843fa853b06320c746ef82d706420cec094896313e227dc5cf453b863214ec5bd83190a762d2c5be831d1bbe0b5c329832b0d26233c32e85290fb230fc4b4883e93ef0c143e3c11720a914ee18c831d1bbe0b5c33a84950d261f1c29d89f71ade2f5a3e3c319063a377c16b8b59190e3e843e34b59863a2d2618c853703851f1e18c8ddf063a25145ef82b90d2630fc0a487c7213914ee327865d1eea1f643eb853b12d2459419587511a7e1d0a16bc6931b3a0b5c60c8bc50ca62d6450182b712de41ac60b42d78cea0cec18282d716922f245e98d879d3a1daa16bc2d716d22d8c5b342d782520adc74e903120aa0b5c1928d8718c13a7674e8a070232248a74ec11b022a25c238ccc351422046c5b245a58e3216926a1cd430bba34d2724cbfd0bba300a718c9a70bba26c2148cc7b189e1c7469a428d85220a3486f4e07863a070a6fcc31d0632070a6efc31d063236f626781c29b67))) (q (q (ReplayFast.packedGroup 6 0x28a650785111865287e33686070c2219a45078c330d8225d246dce6d11b6144c65c4a178cda19a44918ddb141e023c61344738cc61f643da92f10c7a3b142398874821b1a3c33d86391f2e04321b0cd2d18f6339c1b08bb2822f18f408b8df48d0f1a0c343827891bb140c46e48e1943623842848a169437286c71889b11646258250dc63d22c624943ec8bb90e7a3c7a50cc96b1a26258250bc925175d05860b0903c9427141c5f94a03995e177c6884a018222210a4fdc507193527e62808a2693cb27e44f2850f13c527e62888513171126264c48a370a1e28aa4c4c5110a2632824a2c945131127de5f1851313f927d62898a5093c3278451c850d19bd27862848511149527765a98db913fd27162d390a29313328c2898a38913f262444f48c78c66231c40e489f913e28d24dfcb210a162cd24cfcc4b0a1630b24bfc97f0a1a144c5f04999933228f42878a2e933314442898ca69323318c288850f142d0a2e1458abb0a1a26fa4c4c5110a1e28a2459c44f1165261e2f08d3092ff27e428589fa91b739b452448d791b6144446b48358cae20d24bec5050a1633f245cc8b904f125c6070827c898317b4260496f92de42cc516496f8a26141c65749659aea2cfc5b28c290a1639ba4b1cbb915f62d941048bc092a7348c63c8bf916661eec62342d392520b4a4a8c64f1cde37bc334811b14b52516288850f145924a630884a8924f125441247bb846e3e9a1b0c64f0cd2458c6dc8d130fc629440f8871f0f7633041b0901a924b193c15b811918ad12c632285890961248e3368669161924761cd91229237044c5dc48ff9ba2250247bcd390bbe331247ac1210246114a46ac39d11a923b61d391228fd719144e7856b0fd523ae29086a32365126e24d84f691cb17ac70948e1934614244cb48df936217844a548dd8a1e32ba082c1051f45236e55b85131381235e28789be8f872b642848ac8869b0d343e148d58ace0eb41a248c7824242f20d7c1af0a79231609e8300896312c431c48b99ada09f2405c60b0d710bf631a862710160bf2359c5df07c21aca45bc50b0cbd22be0f58278915b178c45348a38a2a1a5244fc513193d227624684cc91370ab422b889482bf12540af4895891e145c11a4893a4d2459a448c6470cde123c31c43458c8e0d1441042f18c6e0bc4266488180de09fa43ec2790df609f243dcf7b0f8e28c21bdc64b0a0214ac58b4117822e0dea43cc3230e9521d633386691a6121c624b882490df0adc74247fb813a0ec2167c32b20be14ac0a782cf0ff51d0e195916525421d0c294909d02920ab23a9c7531dbd0c161828f2080931584326863d009121ae6468c1d192e198c3ec91c7170a386c5584863818a033c0df440b8816218c20484032045218e89a8411204900a601488d7080610447ad440ba04e4504205913690b741240c748599ae607c43dd484f8712120624087ac908f3e941d847bb8f761eca419c2c71702142c5bf48279c7e2ee2095c31d02551e4e5838e448157038c055400180021e4a2a9c0010aa5126e000849a8d87000436144538002114a151c0010545073600081cc904b00047bc48238002420a085c001021520860008fa8903b0004629481b800240fa40bc00120d90e7e000839e9027000483e45ab800216aa3f5c0011f0d1d060008ae88e6f000480c470d800240a2305c0011f9d16de0008d0a8a8b00042a241d5800207522a1c001112113160008dbe892700046e343e780022fc214cc00105310e4e00087ea861b000418640d18002034201bc001006d0d16000849285b70d14119829711a10b4e6c7860b0cbd017628783910c2a1824305870d00b90af63f28c94825717b4051827e81971f9443440c18cda3072034c19f02f606fa033c2e5211d00a62db8f56804f0dc41c940018002213a00bc1191ee900067aa882310e2005c268800109fe236c08c876b115a1cdc47640178002134c28d80168003134400040258456360200cd19d0e21000600084d3002f030406581c08003134c47a80190002206c41380250a5214ac00b8813103a125440b40258c961922000c01909a623d4000806900ce00a4470889b065a1f643f091c70e1e0094467872d0a860c7c43e850b05ee231c1b28369004e21ac3d982b91d1a2162012c02911c2005c012887c8053134c47a801900ce04ac15e864b0c9214a429580170052220215ec8f50a12225400b854318ee046443c4017800201a4033852907ce196c6a88355002d04ae26988f50032193c324891b004b134c47a852900ce14ac012832b113e00a624a84c50999009626988f50a5614a406582cd06820064034874b0bde009444f8c3f21ca29cc47c88a304261d047a78f9c804b134c47a80190a56458c3eb873f0a52032c16683410c9e0af416e80250d3a29cc8728c3f05b50096166830680330004014836506d2237c4128025003204ac01388750232211a014c00100d2019c014889305ee0d641ae80271d4100a6456891d000200a406580c100d2019c166832b06823b5c8748fb9045a08bc1698e111065009e00c802710b6081216dc06905b60cac472865722d5205e03384cd0cae205c16d8820908f01a442388631eca08ac7b34863845a08c4821485b80020c640148019004e2cac77c484780d240e47b1822f2075210e28b8d5680030c2c00048158bd6) (ReplayFast.packedGroup 6 0x1afe28889fc8d5f19a45348ec48d5717742ef8be28903044424040c18716030230ac089010a09fa2ebc7590b9a0c4a2d6c563117e297437b45658aca17c42d644ed8bbe21ea26fca2f19aa140c67d44dd9c56232a250c5e115f5122e4f1850513cd121e4f78507174d12061c4884288930e9c42143258cd227e2190c6690c7a359a098c5e90262431a14bc48f1fba0ab20fac64f0cd2197a079c0f3180603cc0fa8983127e193c32e87d70e7e1f648e3897506420a5c5dc41f583ea03cc327865d0fb2471c26f8bb883eb07d4192864f0cba1f8c38f87d70e7e1f644b491c701e62ee46b98449052e39e451e444994ea1fbc54d41f581e607d45dc437586763b620fac64f0cba0c943ec91c70fc61c7c1ba830903ea03cc57343758c9e19743ec91c7064a1f5c39f80f306ea0a5c08b832118990dd6192864f0cba1f648e387e30e3e2164079890506ea0edc29292f10c7a2b7455e87c715a2123c224885c86eb339408b8ac6864b03cc63f411783f635ca079c11701e6302c38e8bd0822f2f74079c325022e03cc327865d0fb2471c31e892d1ef6263c1ba899710ce25821bac961143221940f88111026d0d862b38c54864b045c327865d0fc21be43ec91c7064a070c1b084cf05aa21946398b8486c3045c26981c2864b272443f8a8a822f045c4c289410c9e19743eb873f0fb2471c4dc832512c20a5e3278d730d7e08ac76f4117852e045c327865d0fb2471c1b0890509b90a5e08b82968697301c3d942978c9e12846364117899e045a0facd7303e207d208bc11701e6193c32e87d9238e0a5c1a5836197362d921a5c64f0cba0c243f1871f0fb2471c6b9886503e2044409b81f512a62e6c4b241f5863a17ac0fa834a852f19a456c8a8b1ae621940f88111026e372c5128abe822f133c08b41f5852e3a848478278822f2aac29280f30c9e19743ec91c716f239e458a8117091621946b983a7022207c4842411796f231e4079864f0cba1f648e386691cde21946b9850b022207c409b8c6881e7045c07989a70c9e19743ec91c714a221fc5d9411781e6193c32e87d9238e1ed433485dd0dee07d408b898112422a344ac411783ea03cc327865d0fb2471c3da86f7130217743348b9d022e27ba16fc3d90b9503ce0fa80f3090e339a079c64f0cba1f643da86f70bba03cc0fc8fd503ea19743ec87c115f629b45ce41f5899e07d2079c2df03ea193c32e87d912d2471c26780f314ca1eea079c64f0cba1f643e087b51b4e1bdc2ee87d70e7e25a48e3866901e6267a16fcc7b03ea193c32e87d90f6a369c1c486f703e2158c2ee87c1238e175c52182df03f62db43f286af09a22dba16fc64f0cba1f643da875f09aa1aaa0fac1c306120b7c0fa886b0b96185426b8525109d0b7e327865d0fb21f043348e3105be36ac4d38df71faa250c7ea8a6312b6142c4ab42df8c9e19743ec91c70f6a19a449e89351b4e0dd4240893883eb0b7c327865d0fb21ed43348a1b09a20d8472884ed1b561bdc0fa85090f550d864708361173a1dec7ea4a6d857a298c5c94a1b89a2286a532c64f0cba1f8c38f87d90f82471c42c8a631511286e3e18a1b1591213e56f884f15150b7e1848a65130a0b7c43585cb0c2b01cc7e242df89a2193c32e87d90f6a471c2eb87c10c2a0b7c6354a658c9e19743ec87b5238e175c3e08aa90c2b298c30a47bb8f7629944828a6d22322a4a532ca65223229fa540c1371a9e24de091812110391eee49b87bb126529ce09b8d4f02460484466881c89db193c32e87e30e3e2e6c58584ed152d29ae2e7873701f5267e54282bd150526060fd8375127221fc4e040f39ad635dc1ba80f28f5b19a476246158ac6177432786af09a21d7c0a58b7316da18545b7475f954e0af455246af8ac61774355814b16d62db2355caa51f062a8a2ebc5d715522c4c73c8b748baf1bdc5358a8103f22bc226fc9b110fe296a224c4cf17362d8c4cf42d588920b544cb44dd96c633da250c98516f2005c60a448b8bbe31a2243c64f0cba1f648e38bb3120a269a1bac5dd22c61f5c334864f056e12846b542df8c9e19743ec91c7130224145ba41f58cd236ac327865d0fae1cfc3ec87c112d2471c3da8da70dee07d457a911916b907d66bb80f3809a30442b186690c9e0adc43281f50f5a0b7c1ba80f30d5e1aac392848b09ba137c2eb870b0ebe0a3c2434a7187923f12531c5dd14c529a62ef8be494c73db42b188bf14bb07c41c48a42944b142c6d549f98bc24452240cdab09fe1202315c9f9144915d64d8821714b5120668983890aea1202178c62b05e11c2606f870892f703544bd43bf8c0e0efa2dbc4910b6d20d62df8f0e896f16fc41a4105896e041248ec03314d112462b4891c873312441cc4a4d831212ec0944a498cfe19ec8324a458c86421a338c5090cbd0d1e14483468a67065c29944f1879613c21dfc671077d085e327821689cf0a4c273486d8cda21b2521c12b1efe3e2a51ec3211619213e33187d9238e1ed43348563109e369a4b3c967022a27f251dc5071715226e01080a100ae300244ac89507f2033c6ae889a943f287c7624a3780ae0ed230dc8cb1d89128631e8563117e128430d499d933a14044d149278cde382449346c18c2219a46798a5d0d8226d251aca450a02141c5264337812e0cdc2664a319aea3b12517ccd519b9)) (q (ReplayFast.packedGroup 6 0x1d163a287ef967e35d430647c78c8a165431686948e8b133c0b146fda02e025a1d7c5c91532014c1d746f98bd60c64255c2790b920e16819824685fb0bf42ca416389ae06ec0b1437f827a20320b1c16306fe0e1468a85970c4e191433d85eb0c66429c2e485db0a6a002c255438582c6165c313837f0d1e0e14572880c89571fbc255437f82c617242cd41638376334c0b185eb0632091c13c4163911a46ac66981630b1636b4122800b0fde34544d74163a35617242ca837f075e00840b18d15111a334c1c4824505b2002c5a341638a2a058a16cc64b065a1f643ca82d885f30d3c1af82f889db1d3c5798baf114e2e4a0fac1f509da1be45f28bf9181615962858f5289db29a460141f58df235d432781f506f63c1432f447f88fe142c2808b1886f72b642858abe83eb1f1c27681f501e60dec45b864f0cba1f5c39f85650bd6405c3a286fc8fa31494108893721091f1e1bd81f50cde13b407988b70aca17ac37eca6310291596327865d25e2288c4918b3f0c7a2ccc71a8b1c89db133c1bd447f96521f1c58d437b83ea03cc51685eb0c8a22dc53290170c9e19743eb873f0e8a23ac68a864f0cba1f642f582b70c7a11fc1c482110abe159c1bd87d088ff193c32e87d90f2a11fc276437b8c9e19743ef86fd0aca120c67b837b1945159668c8d110aca3432276c4ed195d11fe327865d0fb21e5453887df0dfa0dec0ad8d011a221594686820d08fe322a1bdc64f0cba1f7c37e8cef19be335c2b2837b19d608347a34a03828e056c5014745812e0c7c76f8173255e1d141fa4a719a32056c67b4a6d8bd615ac40e809d181929960fa8a2d063a232c2f580f314c70c741b5827912920dac1b48ea0945b22dc51186f9167e193c491897f964a19c459948b7916e2e4a4a8c3a314b122de32786f91772044c5dc8669116e2eba37cc1f50d5f06ec07945758c223b120fac5750df215d44a286af19de051c0fa46af8c9e1abc32e87d9238e1cd4433891a8d5f1abc2ba894514791abe2ba894512a115d6267857512fe1abc60145758c9e298c2ba8669145a18363068ec494c727a452ecbb90cd2044c7624a598b7e327251fc4cf175d28f63a78ec4947717ac140489585d62252517cf531d8a19b45504a2d94d2177c15b8a2d20d6263a513cbf9188e1d0c694495997722e745d78b530cd22562512c63d0d6e3d4c3348ccc852744b489783cb1f710536149814c93c7198c3ec879505a7278c1694a2383ee344a169c8d705a6254a254c4a915f23d4c67b492992521ada505cafb13b22c0c43f894a9387091c4c24989938631b241ec583107a207216cc2d913122be40ad8b190bbe2cb22cbc5c90b2d228e35188a2907f282c41f4a1b85a20f6c4354a1996661424592479b8f362baa41ec0c7011202fc0648e4b107912c62588842907b021441e4a138112021405f8e24907b002c150883c82c70e146a68163019e0fe23cdc79b190528261cd813092e7078c4b9448989123c0a4e8c9d11ed511262248ade93f7044400049f98bc6328a4f3c5e317c911262f18abe8003112400049e394ee179c55f49d18a02142c55c47bb8f76141c2888ac0939b033c0b1498995f2179c2f0815b19590c56293831491f735042ee8d32917b44fc5389138846b08d41fc8f21019e357427c43818f7e0e042b844ed82b6328a0d6c8bd13150296600804f035a029421780c511f50b6631e865f0cba262416c87d925e213b24d7cb3f1d890fae01f83ea8f2f28cc76244ab8c7a3d4c358865f0f2e193468789af19da12ac52c49c399ee18dc43c8c349383284c4ff45e5989e179458745af988e142461a453381ea14ca297c63f21f500a62978029028616ba4dccc3d086d212642d80a9018646ea31bccf7109233ba1c3c637070d267e3378ea4932f34cc2f18cce930b447c13c48a38cde228a3ccc50d195106be3cc929b035e13324c1d0d910510fce0af83f30e8125f64be894a930318dc266497d8bca269a13bd04b04ed1a7634e909092af19f4337867b012e433c4ab49658b96167a4adc5c11269117622e80d092b3193c33848e38bfa212c8a548bb8b9622ea46ec657039a16f2438ca7b00660ff2414c82910e200da297d06f1b6e4182274c65711ba13320ffc90f09d20f341e59121222207fc86a44e9921e3ed429781ff09d1230656c8465157d22f645e89a287e70fcc0684897912e3e6a425c84b192122f6232898e9177244c4354897a1da0f2c878485788ea0b42417c8c11176225c42b882f11c622f2127d0b9202a093c86f495788721dda4a9cf531595001e01e803b000d24fe33285fb078e1812489d1451f8a0f3489c48e1922623847448fc092730e9c23a49359f8a45141e5913e870f18d41c34921a4b22cf2425c84b193124162328cce91c33bfc1e38fba91bb4b2c85f48cb8cde146c3e748c791ba32c243dc81d101521761d681231085216646683a7118d00060008136909f25f46558501196d039628585050a2628fa000c8cd074e148c2f4902f18020144000911b014a03140728e75236113b627689fb1445122e245851314751fbe3f785130a0a27423f7c9cd0a0e2c623f2c7e50a26141450447e59842141c50247bb9386140c4e047ab891e0a5c1be84fc8ef7141c2828a268ebf412c09545478cea35c432883dd1f7d11fe23f85468df327fc5f68db916a5) (q (ReplayFast.packedGroup 6 0x2644c2409d813a2cfc0868d150565043610e80c1013a254433187d9238e016c0fa85670cb20c2c59f82af1122210c15a8111058e1d3c0868ec4843b030404e805b03ea2cfc157861b099e0872159c6630fb2471c97884cf06cd043627f8567091a196471588910c360ad426784bf08ea04444708832813b030404e820d070616fc52c805b03ea0abc18590d3223a0c2c348868f071216fc32c85670cc61f643ca8fc5209a08c410f810d05a5027602d80c10ace07d432282af0616027446382b31e36273c54a853705e223e4567845908f223847508aad0a1e2aba159c0c103ea02743228567118e135c4e78a950a6e0df41fc82f108b223e20e2c50f0716071204ecb3f013a198c3ec87950aea12a20f6c7370935030606082f9063a17ac02d81ed042215ac123827f013309e404c82b283db016c17c81f505fa0e94509864506a607b440e435385fa0d4c17c41ed8c4e07b217cc2fd09a20be21eac1f721890be617c8590875f04f43b843678c7a3b1461d8b8d08fe3f6c4e842fd85f2030402d86a505fa0d9c02d82f9096a0ebc61d84dd18ca0c8c63343af81820be40fa82fd123a1be442e881d0cde198c3ec91c70c7a1ae405582b51086044416384ec86cf14942f5831d0b921f1a17ec2f900b603043528591063a232c5c886630fb21e5468a85eb1d8a280c1c48a9885f3133c26980c100b60be42f58a990bd60bf418e852123563e8c1d7885a85fb0c742ad88ca85f326246ba8b3f1d8a143c6638c290b362e4a0ffcc290a0a31020f7c04f13850306060805b1b7907b609e830b0909071631e81c50fb219743038f00838b1e5449441638c5a1662060c0c102c5041632d85151b3a2032060c67505f9027676286070cba1f6432f8a25018233ca02dc1f500b607bc04e856714b216fc1c1820d0daa0412086c6bb072e1914305810d0a850416347867b072e0e8c32c85670636191435d88210c1604140868f41124e212204ec05b09a202720a3c633126e42f204ec1ef0b2e027402d8147038a0c6c1ad81fe838b17ac32288eb0c5a0d4a0a3c1ef0b2e17ac18d805b04f20be41eb81ec813b016c0fa809d0b2e17ac0f783d506ce07140a3851b0d4e12aa1b3c31b06ce07fe46581478cc61f643ca8f1b1aea3b140a3891b11ee07fc50180d71ba20ae425288f313610f5618d864511d6228c37e409d80b607bc2cb85eb063609e44418281013a37b40fa85fd0bd61ffc322865b0c1a08442ca83970956396c1ea860b060204fc04b863909961172306c65b0c6a2314536459b8a1e005c4c7459780b6134c2c8cf1b096912ae1d28397095512d659f8a3085f317ac18c82f904f11216319862d0e9107be02d84d1090a058c51982fc82c707bc3038162890b134c02d435384220f5c36a42fd828e246c0ff811b0e690be6108856b048d07be4a281631ea61b02055c3ad073a21ea02dc0ab0636016c0fa84850a4a12d42f58a99075a0e742c8901705f20214130860b03de04f417e835306c10bf632285c90b3e0d7c17e41ef94da00dc36a81ef0b910be62f5827f05f217240f645918bd62a641ce83ad0c8a19bc48e8e2b091e29b441088a6896b02ac25a805a89d3149400e812310b512d60db82b08957182c3f54353812e0d4c0b94485895602aa0ffc1470ed6246a055c05b03ea02ac2b381ff055608445ec848505f317ac18c827f0112159c10886590c8a1f4c1ce860b181a25244489017048607ac25a82f8890b07fc2f583190156159c108805b05562f6416c827e83ff2cfc6ba860d099e35d459f81628157016c05585eb06320aac54c85c917b207fa055c7ef099e02ac2f58319075e17240ffc1ed04fd07162cc859b0b220042055cb3f00b602ac2e48a1702c72514762405b83ea058c2b3865900b60c6c0e285eb04f20a041088883013a0b641ce860b1122396c0ff81730d7107fe1b48355012e20520e2c1f502c6165c2b38645038a07fc54c867b047e123417a84e883ff07d40b1805b0b2e06ec37c861a838b016c0fa81630b2e06ec6ba8475167e19642b383430c8a18f433187d9238e1be430d8a990cf647ec0f781b1091a315485e82b505c20b8c08881230b1614a40e286b7058e26fc5c3848503fd1be659f821c8c370eb41ce86590ace182c4488e5b1f1223548fd81ee8b2f016c255c1bb09ad016e0b1856700b617ac18c82811326084216cccd3048d0876715900d0c35016e6ba805b167e183202dc4cf167e35d43cb81630c8a07d42b3821d167e0b6433d823f23f607bc09484ab0a6a016c2ac8fb11b5a165c75082ed11c220bc361459791ae28ba10ecb3f043a28cc50f421d83ea058c2b3864505b219ec8fd81ef095604a459f86590a6a06d402d8fb11b5a153410e858b1192287a0f7c2bf03dd162e4c08828895704a41c48cd3111a162c4f182450016247c820905304623dda16cc1630ace35d459f8599071246ac6d682d91332287a0b1c6f90636058c2f584aa89bb33fc633881f109d058e40586f903ea058c18d85250b9213743418a990b2a0bf41d6883d0242041c7a044dd8df2058c18d85c903ea06ec6ba8b3f0a4a18f43e386630fb21adc26e87450b2d202e37c81f502c606ec6ba831b167e149431e86630b921f6435b84dd0b2e1d141b487c68e8b19ec1ce83ad0b0e202a2cbc5970c6623d485e46f98df21d12453c5c90da9) (ReplayFast.packedGroup 6 0x1e2c0bf460d887a100c3b14607878e1d922dfd23b242a112c8238348891309cc24445418a82063a2cdcf95110903060608597874e431a2c8c137018115fe22d85bc8aef43b422590f285372b7c14d8b36892f125c79584cd08ae14f22bac60b006e1b0c066852a8adf17ac00f8203014230321d7c65b0c160ebc01b45658bd6080c1d68a988abb17ac2b582010b31150e4b888b88a83067c3bf448b8cb6122a299c3a70fa114ae16088188a4334f46a38d17199e0c146a043ed82361e741f6451b891e146a28ec3a70261146e33786471c1a39f2289c583028d13ee293855c89db0e6c1d5860a89d7171c6cd44dd8c7e22b226acd270997142467a44b5a51e0db2256c4ad1586140c56644ad8a023dca255cf69175d12a614d8afa894b129491c8a76894b07e40fe8a8a893726e423a4329865224cc0fd894289170b048274487827e069475f8d5085d70bac1cc44859ca60ff223fc52502461c4c85e44659a4e142c667444f8cda19a44ba438b976214245cf421983fa08621a9cd27120a325a181c1eb130903960728302865307f47b0430387160d4c3cc42b38cb6073410f858a843b0224042827c83af15bc4a4904c82e303cc085c1170ae6075c085864702e217b415984d504390ace33187d905660e243da8da712d2045c0eb85270216191c0b885ed01460c6c5dc8329031e052418188ef11a208cc6128c58865304448e38bb9201e07ec9748a9a8567045c08581d702e2173c7c5845109a20ca4232421d92ca23aa0b8c10b0ae639440b8866307121f643da8da70afe2ee43ab821d03f62c341598b0082e3042c0eb80f90222198c22781710f5e2f02227c7d9238e113c84d446591a2484c3d9410b822e0c6c0eb85270d7611942f680a30ae60c1c33187d9090a0dac20a917d021605cc23f8f910b863bb2242c527014615cc46887b3046607c42158d99031e05243da89690dee2ee48078c25100a30ca085d24702164d0407d448187ae0f642e7446588ca15cc7288d751f022564868897e88ff201c31285bc88f3375c5ce44658376045a1e7c3071dd9075e33187d9238e01740f881d70f6a0f3c39541d780ba07c40eb8bb887e700d440442b3865a1f5c39f87d912d2192c19582b300921d4c3ea417182e22d5a1f6c14f09d50b5e4f785111739045e08b80f283a71c940e942b38ac61774159865c822f045c5e08c0b1a2607ec576421da1a22d0a0b8d0d11609045e16b864b022e22fc1c483ed065a08742ee87d912d2471c3eb86671ea62a34286817108ca289c1f944658c8e0c642f686a322e21474451811113821ebc2434171986a2e745f6875102e24ba216bc1170bba0b5c4f7411797720cb43ec91c71806045c573445d83f6271a1f6c45d065a0fb43ec445d8c9639345dc8df71515113e19687d912d239344b18b5287e70fcc280850714950fce680850d14810fb68e38a0a879f344c4f343a58c9e21bc108421d843a08440f88d13042207c44f387b68433086437b421d9726087428985e3042207c43d1421d93de08440f88af68423084410e805b19810876108805b043a0e9422784cf148e214c1e7811507da19a44d243ed843a113c267805b0422291c76243cf8422016c52387ad149d0e96108805b13d60e945dc86690ea90a2e08a89a8843b084402d889f1b4507be0f79064842308441f6821d089e11747ea83cf0cda0a2c76243cf907e0fcc1e7848110a511765ad89e90fe9113e02d83b687e71f94762866b18410fb6267821d843a2664108821d172e016c1f683b71faa214c08d8ab687db28ac2ee83ec843b08441f98675043a27921f9c32d0fb21e548e38f530bba2ee4650821b14550fb63fa8a048437046c165857709590846108805d07da0fcc289821b089e117445f864b099e388a22ec4cf11b5086e50a87e50436283a1f6c3ed07e6144c28789990e3a281a1f6c5e313223d4c60c8a2118e2320478c873920e108465dc85e307da08443fa8513091627cc10dc8950435113e1c484cf1c460394500888e87e7178c7ea83cf10a60e2408883f31086104e68a8ec487e7178c1e7839112a508462f189e51ea608441e743ed93be1d845b443cf8c7a183c30486071c390e966d78b8e871b00bc1f9438b81ca18aa1b3c5170f550a5e28b829686a714043bd43058cd21aca17ec45706090be614a88b28437145c10d42d9a1a229da169c1f7166d075e2b185dd03ad0ace45f87d90fae0e24522405d85a60acc02e82d91faa2bb216cc5e319a10b4e159805b1a690ace02e805b065a1f643da82b3076e0be416c856505a50be61db8d1d0aca330216ccc470caa2b62159c1bb05650af628782bc85a72afc32a81fb0dee309a159c05d00b60edc15982d31faa2afa16bc64b1392203c52d42d39faa3d4c28989c8856733044fa82b2857b178c6ff42b38c96199c1db865e843b3f5446b8f5284230e445d0405d97822e4c15e82b300ba0cb43f0870f0fbe1bc43ec87290f6a2ebc108821c857b0acc5c984cf0c960af202ecbaf00ba2e7215ec2bd17390ace02d8bb2843b13445c242118bc60b5c285854108ca0e347c1852b08260fb41e741f5889e14ca086c31b060e0db204ec087011613ea04ccbb903f62b8a02dc1f500b6030404e80990ace1f4c108839d1426182c7e48360813303042b3809d042217ac106805b00de334c832805305b2))))) (q (q (q (ReplayFast.packedGroup 6 0x14c48228b07215e05bc0a080ed0062054c87486b50189054e0d0814100560d645ed84928047405405d90eb017a054c0c0816d208a010c06c807d08be3e6c02f84c3098e43b444b90f30aee2f2c877808b06fa06a490790e90046067414680590e46093c6ca41a98cb639fc740904a8303411424582cd0342030c0df834306b243a43c48d65057e42bc0b78b77018900b67cd803b00ae117c1be90ef21da225c01691a682a702ec07f90ea817b117c44b818102da40547cd803b21c2054c85c8ea1017a1d1c8aa4153830205b480a80bb21d63e6c01d90e101b201640d990ef06fa06e40a986c9251a25ec0d48090837301641eb858f040e0ec43c388d0836706040b690151f3600ec204843d020d06a686f8249136503fe07f87bc830302ec87590f507ae3e6c0c0819580e6005a0c0c0c307ca43cc2208f9b21c2405422f8897007603648aa89bd0d9e1b4439886e508d611bc29f808f03860d0c154410781b2378c04940bba02a10441c4845f0176041c90781a8820f03a47cd805f0822036403e8e7f1d02483c87481b3049229bc36d928d0dca1d8c29f8c0706d60d8c083928f032206844ca9081051a050c1319045149a1a52083c36306d6092453786d321d203a473f8e810362204c083828d052a098c87b869511e216ac22c8181208a43cc8778239215d041e87480d900fa030c391800f033206548799081215e115c0838741209106ce06182b0835343a40438089011642bc86f8431061e226205dcf9b21c240540d484110dae119c10a8249017506a693480fb9a0643b2074c443088243dc2d590f281c349a43f340d384c20912062c24721bd030e070901501d243c4876843f018603ec06280bf1f36131487081b3035206f406981b921d5074e0e986d681a703a487880d30c0e1e340e9d2691a0506f687090b902ce1d1c10a41b987ae163c43541b38802030c070901501d243c420490ef0822390c87540c3818643b20d4c0fb01d243c40698d9102a5030e06180c501d243c487983e7202a06e487781a9018603141f3901501ce43840d980c3018a03a487883e7202a3e6c07390e1088203ec23386d724d21b2c0a981671a060f04875859d0b1e0f5c2e241b981d243c407390e1018603141f390151f3603ec0d98f4b0f7106ce12482550177093405d90b8835310042088eaf21d5059e7cd8ea107d642e20a9cfb3176905361e68f9a81f703a444b40bb9826437a05ac4c72101018e7028e030d2901163e185af0b4a1354022832d0fb2471c7ed84aa808b02d40f2804513c23c6c50c838500c6137a05ac9e1008a3c6c50c84ff0d4e028c2f6831b0362486c1f7881281670a8c14c80fa808b011478d4081831e08cc4d040458102132c02240638cea02ca022ca19008a0204692806307160ae456d8bf6816711e47ea84ac810328644f080450cea0d2c0f8860e808b27840aa804480c730dc2848c48808b339c2848d1c8047182c17f400d8b3e02040068201048d0036040894902aa03340d4867f0cde18c431686250c5e10042f5824907ee0e6c10785d50bea018c00682810b42090c02284171112008c332832f032e0532006c9490bea018c044866f08020924006809b084e098404b80b50cca0fd421e80df04560a14059832f0726181434b837709ea065c60d40b397ea2b4c0a98a9c810318b43ed867f0cde05542f5808104fe1bcc1ff800d0485020633f867d0bd6163c82b92fb010209f456a843908a203ac06840818b1e19bc0aa84010492301404091f9230a025c2fd820f016602d434b9187037a0dcc27a8ef10bea1e0c2e981d2810317ac33e858f085e06e42c78155180a17bc05d81bd0bf6083c05983f502ce24fc302923f061e065404040bb8b1e055460284010bde189431685bd24ca03340d4820f07ea18142fa80bb036506e69a0832e81033c4c04041b3927e0d1c332415585b6055401a803300421564535415585b6028c18e85eb0c8a05542388557244240120aac0a30bd620ac16d85270a0a06cc322831d070a4d6446881550ab613ea0d9c1b903660c742f5864517aa267c2a88f850d76200a16dc3851f2a0b6c05186450d4a3e447eb8ee112ae1244240859a85b703ec07482da870b0e14299858f1f16173c22881bb09022212299c7250a4e028c3d98533063a17ac32288ef0c5e189431686311492401c1fb80311f46063a392c08b017e03240dd82da870b149c32285eb070a23442cf88ee85b703ec7c583a108f905160a2811125d21ccc8e392a10eb60b6c3ea41458a4e028c18e8145031d16a63218e1687ef19142cc867b0c710ef64188171125d005627983f6800b007c3fc4003889a16a48d78003002a001488083bc8e2730240858bfc8dff29e437f8aff17462bf237fcae115fe2ce237ec98716751be6504805a802f32644358b85192e0cb43ec91c7002e07c43508c1c802f2e1464b864b00b630744478111026e322400b898a8de319dc6f2865e8c33471c3ca861884371e548e38a8d0a22086a361c1f100b9186616386191bf91b060f88e4085370a6c63d46bb8406080401b4007800e01da359c9bb065625e2348c0e11ad90206040828f0eb918fe0328083088a49c2315c411078f0f1c36b876924d20dc419c83950b3a210230dc05900a64192307c7b7104d1416042808b08690c1628283048c1b190c37f417f8c1a) (ReplayFast.packedGroup 6 0x1e44230402da10200b4878840107a6242a016c401000e43bc0618409080640548758053132637ac099816d215e00b4021c0dd1f3500b60c98019208a03bc876800721de00b43769253243e18fc0ac84e521e606941f3845b21ee0a2414790e104c2437a016c1930032411400484608027073c805400f81864632003c0c3000e405400784510832156423d400fa1e2003c875800900261b1c0164013801e02dc8754007811a3e6c06a8f9b001e43ac00c9045001243b442880070d8e485491d87e7017215dc23080b4801f004c0079014804f441403b401583a6011a009c41f00a60df40048d7f0026440c03f400f801e004e1eb90f4801f003c8788451082e0a9a007cf9b01b2009c876843f00324114021837d00121c4403b92330d8e1b243689215251a1b941dd8013002a420426390f3001e42bc0cb816f1cca024c26c84011cb5003e1be90ed004e03640048019208a010c03b86d10dca10fc36392150776004c00a9081034e131c87984c30116030c583800f08b20342007d0ed00120064822804301b201dc363806500fa43dc87a805721d20a5400740579cfe3a0417a858310d500560048711233a10fc13d8349215e43cc4588014804f117c44b4019803203840138185202900b683f8f9a804f3e6c01d806b21d6015c0b68019001205ec857807121021564878802d112e009c2008d7e80e300240c980710a9e43cc13d86ed243e42a426c84e5230243ba038c0f5032600243be90f11f3600ec06a86d31b42024c877840106fa35fa035c01902da00247cd862100e1009e65a80d50fe5006600c80a900d50066878806b078a009c00480c3015e43ac02b8f9b21da02ec1f28127231e43cc076908100320d2205dd0f11f360374876800902da06140bd9015215e00ec65a86c70d9203f494680931b42100487787bd01fe03b484081930b7e056473490f2815f3e6c0138129001205b40c280ae816f485407d40af8c42405203fc1ad21e101ae26b802789a201ac878807f00d643c425e90eb029a127c0048f9b008241fc36486dd004e43b203fc4bd21d60444004840d081e3e6c1e6895510a62632035c06b09a211d2035c401093e002474084bd1f3643ac02090ed10a2009c37186d1196a01dc80a80db04de4382011c377088a3bec65a4009804643c405480c3004643c42ac80090a760702004c02321e2156400490151f3600ec06a80c302da02bc2cd847d08ea10ec2288455080243b4877809306ee1b4c39083e921ea20dc8fd83850b9501a603584d680133e6c01190f100fe10648778429080201a40be90af030a4114078818d02da39fc74081432102338405e84c706a223bc87990e921c2111c272828701b6002203fc07f004643c423a80af804643c4054c3d921e901fe01180718ab243c2034c02321e2030c0348559038101a67cd805f004643c465990eb1d0206440cf81a50346068485790f321d2420403f8143208a09bc05390e10802106406d828721de0dcc2238c1b09e9008e7cd807100d2030c01185550381008e038806900463a040d181a101d242040e18143053a257c822407180d243b421f802308be030c05d853f01d206fc0548897015e03140618069017603a40df80a9015e02dc35183431d0239fc01190ed049201c4139827121c23a84852816681d3068484080691f36050c82280e1899e04a2054c0bb0a7e01a4876843f0046117c7cd889701ba02a4062c5351b861004029846921d603843c640a99d0239fc061802300d202ec0da8f9b01ba1a8c1a190ed087e01941398071217209a413880a8817743b4061806903820684840819f215e01fc0d190e9032246840e1843f00ca008c22f8e811f36225c06e8143208a029c4af840121c20d1c14390f724e2180c93491a880d343b421f80650046117c0618e7f1d0205b40c2817d031a411485780f11f36225c06e8143007a42040d08069038e02f405d90eb06e2131c87980c521d20eec03f876f24d2487c8dc815921ee13941f3845921dd03160c6803d06a21b9c1ae84c9098613c47db8ea100a2163413987a8817b065c26390f281770d0c7cd80dd00fe39fc74080bb06a223bc87490e10d6a0a1c86f89091f6e3a842c78cf08177014c0618781085a42e46f58d7b04d202a68708ea12126437a034c0231f3603740be90af03160634876843f00ca030c73f8e810a9a156c8798695032e01a487580530f0210b46bd80a902ce438413486cb0506437a034c02302fa42bc0c290451f361534879855b0a7e00f422f889721da01a405d90ef09ca05fa05dce810046063473f818b0d2a3e6c06e8185208a05f485780f102da43b421f8065084211b424490df1d421ad490790e880d3037421f82e680c347a40278185014e0ccc1fd402380c2008c84080bb21d63e6c0a19045097a02f409481b1180d018605e80232102018480a80d9018639fc7408f9b0286411490790e9018a06fc3bf806902da061c0c4854d0ab642bc34a90f301ea03a2062c0bb21d6008c8408f9b0286411425e8057018a06ec09740c5817a0dac01190811cfe030c7cd8143208a483c874819900c2405406c8e81038205b40bd88f1215e03d406290f301d3110435a90df04c647ea062c0d900fa030c876843f0d6a437c2a982a321ee43bc14a8b411b41008e80a81a1004602f40a0802b01d2036487680650342)) (q (ReplayFast.packedGroup 6 0xc428d80af074e005c061894901aa01cc07d8e57121e129459b40d592ee25844db80231c8e053a057c38900ba0d4c0574031803a01bc01883a701aa161c4c24031806242642f6887c813708ec29581ab0a72482a015c935002d003e1eb802b001e196c24c813d099a13441e9802b04760e240b581790a5613cc29c84ef09a606ac40d801d013601146ba8dc3086a176c239892f1ab633d204dc03100de17b404d906482f3196c24c813d099a08ec15d852a80570074018820b047600cc00e802b006219142c4857482ef362c13e408781160224043833d1142450a0bac6771d6a1c5c15c82cb153e07dc588411f823e2eba0b7ceeb1ba2237a032c2c500c905a647d906702aa24320b3cdf11be61a520b2c62b14dd05760ee86fa82b310ac6cc4153884a11d20a7c93112ee25344d48219136905361fc8d4c8297272c14940a585d6029209ac48f108618a427e412f819207342bf41278542030a08fc6a1188d047637b8bb882272ef46618d091a5e0c1469b40f181e205f4431409381262584718864b134e158c0a580c2812725843cf8093129625dc723888f03e2044402d813702aa0b52049c96912ee08244b5863d064a24b419686690c7a178435b87d722ca142c29f80450f820924089848f0a8e024c4d3898f1356196428d87fc8227113c2f0863d133a1ada07fc1fb018503f62ee894e81f701cc7cc40f583e2044409b805a818b165c3fe84d10b91030e5758a9d018604440e88a8a81872bac0618a9d018a0dec545866d1d8a198c22487d90d82016a061ca9d01ea2a2c57586630fb2471c4b486a103e204dc56f84a5007a030a07aca8b15d60314564804511fd03c60cf83e681df068c24340e98ace04d2070c047177d036632b858a81ab19bc25840d38576059204ec09d03d9031657580c515562bb438e8a9c818b06ec061c94113922bac545811503a22a7205ec1151c7102ee31e86f0817317742d640b78f422bb2034c069038502d66a38323190502c66d28f2307923c52057cb45199e297c12b81768153353c02d40938eae2582042c6c30ded020e02a883a8103196c815407f8c8a323a03ecaef14fa299c0fe8a8e80470ca4011407b8dfe434a03bcab3119e2ad2025c8ed074e23340a34043860e010a023cbb900ee044c02389ef16ca01945d3804b02d101de0258b9d00ca2e9c038c6630fb2140c3358ec880d719144724065977219a402b891b00962e745c9850f1d89015e5e08057175e012c33187d900ca27bc16b87070a322e7432586490a5230fc0a482d502e9015e5dc804b16ca019416b8a3d0942146402b85e90cde19147098b790e3a2f02032c6630fb21f044b48b65177219a402b804b173a05540238afb046e01941ee85d90c12185c33883170f8a2eba032cbb90cd2012c54a8bc1008a253a02bcbb300ae2ebc03284d3002d01960258b9d0cc61f643da86cd1771015e0258b9d0a122ee439e87ac8097012c5c984cf175e142c52e4051917e2ee2025c05700961cf40288bc080af012c39e80571781012e032804700962f02032c4cf000204441d385e913de148c5d7850d05d6198c42687d90a521c1c0ba8179029202341568c0080af28fc4f7850d1ea5014619687d90f821ed43258bb900962ecc37b85ad0949012e2678873074e051c6a781f102aa2bec323832d0fae45943ec87c112d21c9c5dc8baf16ca3d4c10482370a022d4c12d8ba7011a19bc2478e0d0f4a151c4108bb6808f2ee439e81550941010e1098006807b149c18e80a3010204aa016c14f0ea1009e2e688788047251c4ae81f7127900661038019166e2ecc18580268033008c252802d00322bec3db86630fb2471c70d85e48033008c01684a5040e0abc01e8b790952006201ed0d1004500b616c8a8a804f0abc14d83d515bd008e157879b040e1bfc00cc30b2189003e36c805b15d6008c52c86d90c8a016c00786570706159c25b8835072e083433d8027093200644008601248e076c26182b3068200b44e58309226100b6183823e804f208472f40238db2016c013802309a23292013c6450cde125419385fd07be089c32d811e80471b6402d84d10f4e148200cc6d900b640cc36a856704462bac19385fd07bd003e0448085001617ac440400b810a02246fd800b10c100260378a3a800f00b4013816d001e068400c9045018639fc7408f9b007a001c1e2885121ea156494f815d1d6e0d0c87b80090046405402184010846109404984c7031e0d4436990f3160e43a43a682cd0669010e01690f50ab21baa011c559084e1baa004c0d5202a109c23a40078032411401e802d004e05b400390ef21da0ddc0328083001239fc740802311d202c480a8ba50dd205f436890af00f63e4c07880db0d52047487081f3086642e402885a2805b225c8788043000e43bc87688e9174a1b4400c904500123e4c7cd4027a1da001c8778019208a002401690f11f36225c01e80dd004d00b62ac800f0342030c0e0400fa10243b400390ef003241140048f9b007a003c02388e8801f00648228f9b007a00b484080ef000e43bc8768377088a01940418009078a225c87a815d21ee003c879819b06921f2c37686f50396373c5d283e9078620dc2f9878501b6035487080d3202900b600c90452102001c87790ed088a002401690eb1f36214402587e7008f1dcc5d2919d0da2) (ReplayFast.packedGroup 6 0x46007809d091a014c337862d0cb605cc00882e505d20cda029c67d0c5a196c24684bf179e00462e585ba801f1344017848d0136133c0508053001e42f407c84bf0cfa1ae410880730422007417483530021003e02980a10136133c04e802f0156003c02e89650d720d4c008847505d24512008d0d90a9641cc7f090ad028626da007c0110156087c050805300de00bc04d84cf013a123432385230bda03dc1cc8615006e04f4057806905ca18a40518097001e260a057c5ed0a4600bc037864702e60bec260834f048e1a1a055c0110142014c04e806f005e026c267865b091a191c00e85230bda03dc30a80ab02e6122c0ea40ab80de17b430a865b12ca0d3446281d480d30a044b2835e80a7028404d84cf091a014c34784bf02a60c2c01540538136133c03484b900de0044017809d091a191c055828100a602bc33c8d8307621ecc6de40af9f921a52055c06f013a191c0558629015e090c34a40af80220274029802f099e123432386791b060ec405181c28157028400881d71101029e3fd90bc802302742e3809b099e0274017865b00de123432380a70a4617b41cc859f0d7213042b881eb03d209e409581c306be0d6c00840a7899e027423a859f10d60274017865b0c8e1ae41c082d08137026c2f6867b013a00bc2468647014e360c71984cf08ea028401840a7813a026c2f685c1002e133c1d988568137026c037809d005e196c2468647097a029c35c80ab015e079c2b885b1097602fc17d8247077209e205fc2e5019902be04d865b005e0c0405386b9211201bc32384bb06ae1a52055c02f014e1ae404d806f0c8e00d42b684bb0d2a02ac844865b005e02fa055c0a7005e1ae42b680350445029e04e8964813712f4050859f015604f432d806f091a191c04d85231b3a029c092409b813607ba039c47500e502ae05084cf013a131c05580af1f16031a066c8bd002d031e23a8a1a815f133c017865b0c8e02bc05182c9090a24fc00b40af827e196c037848d0c8e2204140904b02e60d943bf40ab8246149409f813d013a00bc32d848d0c8e19bc448892709ee0ab46b0818303d62202053c523113502862e5809d813a134405385eb00de1854050813d01562a62050c06f005e027435c80a10ad6123403f865b015e12e43e780bf84460d5c18040af89a2029c2f58a98814f00bc04e86b90b12133c2c2820309a202842b4856b00de02bc0538d551086031c35d919b017e11dc01840c78cb6034c29540af8b1217ac3238525028e0ee410e40a781420c2c017809d091a01fc2f5865b0c8e1db425d834d23b60c02050c4d10c8e00bc246809d00fe1ae42b585690b9215941d780e9120e22ac231409d813a0284268800d0cde17ac1fe85c911150286316800d0cde196c2468173013a3d343bb84cd08b20ba42de409da11605ca04dc01f060500be15f802f0142134404d80530139026e15f802f0142029c31a87d309a2170426786310cb601bc2468647015e1a3c700809b09d2057c1118277003a1dfa057c2bf005e0284268806f0c360272050c06f091a17b405080f700aa4192053c4d1005e18d43e985cb083604ec96582f0813701bc15f802f013a186c341805300b212f426784750c6a1f4c5de83b71aea0b04318865b091a191c6b281c30422026c1b3827706a632f41b2822904d6268a04ec02f099e18d43e98bbd076e35d401082b500de123404e84bf022201540918235042203941a9826b1d6a2eba04ec4750d1e149400b81c31b16150c1b280878b96244a017c4cf005d01de2e088e2805f01dc185802f00ee029c15f80870d1e1344318806f09823d647ca85eb0bb60b040578d751f1a180406385c1226245148a5914906a6212c34d8ec518ce027448940c785820bc446e40af814e17ac15f8d8b00ee021c7ca81a507ce13147a840a780ee18c4017893b038501de318806f005e130415f80a700ee24ec6c5820b130901de05782bf058200bc318806f091a1a3c03b85450d5a468404d80ef066242ea03bc0af014e18c4037802f0982134423a807704da01742e5807280ef021c15f868f036e1344318806f005e130423a81b1015e029c16080370c6a196c246864706da0c7c17a82ed071a03448248497217612f4294812f031e170413a82a1126a01da057c0a7057e0b04043803705c20d941f984d10b96049a053c6350bd6021c160863101561664037802f0982205434886472436039c2a4809b2175021e017863100de031c26780870bd62054947821c810f18c4037802f0982133c75d8e2b09a2172c441835906ca021a017c4cf0d0601bc017860b043a0dac75d402f8d0a1a0c318806f0c8e00bc47780a705d6362c2a140a78c621a143418647005e23bc053902f0d060afc037824710f9029e32386850d0618c401788ef0cb601bc2468185209609f2017c2bf005e033434186350c6201bc32381c3014e02bc0c280d5027e06940d182f701b2476a057c68503860334341806f091a0e6405780ef026603563bf8176814f1a1415f81c30d0618c432d806f091a191c832875f014e03c405740cd86d20c2a057cfc71f3e3ac204dc13f05de0b8c25a407386a64512018c2d1002d007602e835308ea436c7f09107045a030a007c23b0a5606ac04d853d058204f432d8301047614ac871800f003a08ec2958949019a0b0435c81490cb6))) (q (q (ReplayFast.packedGroup 6 0x99c0a1830d0afe115c0598167082a245451b8060819301f40b6868b0d1a2c1c0a085311c7603b40c787ed04c23a8a04ccc070036204c18381b100fb1a2c322868d0d02191c344812900f9022e322808a81071914041808b8b960f3a041c3cf180e022c02e810b060e1204041408b980e042c045803b0c8a187c0f891e111f217bc3a58099169e0cac5b04099821619147238d131799022e6038d470216191469a403b8c8a170c01d40838d16191434686810c8e1a24418812902cd00ee01d85fd064e3d0a01dc6470c8a17f47a186370076097c73880830116198c3ec87b50f820ea404c8bb903f6101a04cc56104661a2c34485f10bba17646d38bc119a20f741c481fd086e09845a3408b9a5a17c469a40838c8a34ac12f8e710466191c2fe8f430c6e1a2c34486630fb21ed43e080991b4e3c643858389198a0f745c184368077191c2fe8f430c6e358c0418eb3007634e43228d2b0c8e18dc33187d90f6a3c6466280c901160382064c5cd0ba2198c3ec87b50af607c46d383890f82290c490408b8436295a01dceb30c8a00ec2f885cd1a6a2f0433187d90f6a1d9c061403b9ac619145dc8d2d0cc61f6415e821b019200ec66483ef011500ee068803b01c63762064c6451a5a358c5dc86630fb2086c52d815f011500ee06880eb1b4a3cdc01d87150886041a045c6451a5a34442818bb90c8a104c6a18c590113195406140838d1619143238089011603247048d631d663cbc2ff89011e86174c481891111b22ee445288e711fa193415c808280fb0ef40b340238c8a081c32383071b1a396400386ff00fa008c116810b158a249454440f59a2603d43d740f9808a36aa078c5c90095020e241808281df07ec54d40e98cda184c334874f09c20b1a072cb250056339a06ccfdb018502ae0558b0e81af011407086630fb21e540b78ec50c2233cc6fe844e814b246c35080d68107140c362407b840e01ea000c001010617a43fe80a90a4616441d380a481ab2c946dc89d881a719ac84640c78216011c3898a51042e269a060cbcd10fe283201ec517091e47545f3803d139a0a5a05fc0c10a2602a2057c66b0fe102ae2f08c5880d7147c006806a814f1a84165811912ed0286706887a806700cc3ae409f8066127204dc03305f1025e0198346811f332c58f82371855021e6dc8cd680ef335c6dc8a4080eb016c04f8859015101ce08c861880d3068440b40538f1e366201ed1d517ce053201bc111007900d65ca89f1011e2bf2019c0330cc6245a019c8a90fb225a42598047122d00c60948647216100ae86880e0803b3ad40704009801e01bc2468525001200ac26780310cae00743c98fc70999007601880090a4a01bc015818f0146134424690bd099e05b40078647003a00cc2f5856708ea05cc4778c5506a200d4084803706a608a489786b312d900de02d82650b1e3f1482d833d216a055c84b403380121494037802b036213440188657031e028c24690bd099e003c0539099026a050444e92c50b960de2018c00f060e00c429284d1001e191c01985eb0b9205cc81988ef044a3edc06140338a4a00ac268800900de063c05184cf08ea256c03b4031891a00ac85e80090a4a01bc0c780a306ce34541c484cf001e0c2407981731a7a32f403a899700a500ae25e84d10056003c32380310676478c94d8033021e17ac01b4031897a133c268800f006200cc2f685eb08ea00de4358307010d00ce01580090a4a06dc25e84cf00de1344246847f0242003c323803308ea00dc0348c55006a0b0c1af855d117501a60e68567110d00de26884cf0a4a12f400481b7006611d4037848d08fe048400788390b9200dc40e886b060e244a01bc00f107212f4268803710d613442678525097a06dc01984750b920b4201bc02b02421234037800908fe134400786470aba164c01b82c31ee2172201ac00f00de1234323865718aa0b0c0f088ae8067028c24d85ce806312f4268800f061203cc4e5912b1f72005c1e4912c8057003c24684cf097a00ac18480f313960dd2015c66f0c5a18940d7809710e20c540d88b51092d00260bd8008803b003c1834009891a42f4004839d0732008401984d1001e2c1c323801d0cae22740d591d3108d007600e84d1099e00241cc847500de123485e839d006a01a4007801702fa00ac018918b044213ac460402b81360a0200ec48d217a00241ce83f280131344034848d217a133c0078073003a02841d884750012163c183802a801305f400440a1801e01a4039801d091a42f4037801f0c36026e34192db0219007624690bd0a4a133c268800f0c8e026c1d887bf0b963804110801c81370c1c0b985eb11dd01ce034852509a2191c2f6815500e625944774073891a2f1c05181550bda01bc64987b280d3003c58384d100d2003c07985250612133c037833b13963b6403a80730bda028c2a0921911a101d626786a5102901ce007833b0a4a0c2424690bd099e05b4268806f04920ec40538e010a8240843d88ea10d3a01d47dc406981e60c24267848d217a0e641ce8f950ef2067c19f814b10d5014e29781128063172c1839144805f2eec140401185960382007c4d10c8e123432d802f013a003c00880310b8e167a018c3f312e50046007809d091a0044267805900aa03dc23a85cb0061004624686470022027432d87cd001d) (ReplayFast.packedGroup 6 0xcb43ec91c700362e9a00acd17002a055402d81f11a322e9c7238c40804b194c1958d490ea21a7c0fa82dc8047435c09b4015974e005468b86630fb2471c00dcb2f01863f6c620401580460054007801a8047011c68b401b80ee345a00ac0151a2e045c68340159a2e2e9c5f98a4101ea021a009c0c112ed001e16680f28007030c01280150026000c011802f000e367c6c08d8d1b0a0a1406f8645040e09242ce9125060e0d0c16683d1256e1cbc15240078d12006c3468645040e21f400f827d07e610ac2ce864700be2b5c1178e931d36001c73b85cb006605641858de90286383c1eb8355098e3a1c7458e831d2e10fc19c819d112500ce1e2859d00663a1c83f86c7242a0ce474540338c8a191c87f91271d163a3c0518151025a2e940198de8805f009400d8645002600540018ecb1d3e39ec75c8ed10b9600bc1eb8ec080671b447c9402f8b3a006c76183390eea47dc18382cd07a10096001801b0c8a009410381df13da0924595803900b200bc7658dc11d8229bc2088ed1078e3b0a017c0c3004a077c595805900721914103824913da004c001802f045e3a4c6dd8e871d3629bc20883c71d1500be001802513da077c59580590072191410382491b3e35a46c98a6f082236941e38d96804b004c0618023804600946be822f1c9d009611880248047006c6c48e55045a39ea00ac013003619142e18da51da23a6c11780c28027006c322868d0d12004c2e18ded1b4a3b4400a80231ce209e41188a768047006c322868d0d12077404840158c8a0924103801b1da239c41258eb28027191400a8207002635f400cc0e1018612941694013805e0054009800300460062017c0030c8a0f142e58bac80471914103859d004616d479b8f231ce208c43824023802e187c30e83d70b710066322801500320d0c10380130b3a000c01785b50b96008c1e280631e3900be5d683db002d008e017801b00062b5c2ce86450c3e18742dc85cb078a008c7928f171ce60ce42d38052804718ec14480c30462398c6a98e61067200cc3ba92690e621b843c682a50bf21bbc38485e700450056009859d0006191400a8da50b6a172c6d483d71b3e0a241e28d97087e037c6a5863b1b260ce4019877524d21b843c685f90bee1bbc38485df004710342968258802b004c001864500be005478e8f230b6a172c79283c5018608c476e8e63009a05743fb80991e0e373477b8e210822066404b401580261674001801b0d1a1a2400a85b51e6e2eb400b83db009a0a0473890ff007e014c0308f2e802b0924009859d0006191430f861d0b72172c1e2805d00c6005478b804106721dbc5d2928d0da229bc0298ddd02ba39ca00ac43f0036000c56b80130b3a1a2c322868d0d021a2407080c3046200ec72c8edb02ba008c5848dc5002a059a01dc249060e10fc32282e505d200ec7058e1f02ba008c5848db51bc2005608a8014807719140338e5d1de6057401d40678512017c0cc809b012e027c019806d1e2210041b78f211e15018e00d8ad71e723c3414480331dca0c1c17282e91dfa0664713405d80361a34344804d050209e487f805d1cd63ca401f89c500a5017602e8e731e6200fc02980618b4e054202ed08f0512030c1188e671cb201b403382e91cba066470540138b3a000c00d868d0d123b447658d890b6a03747618ed30796018c0348dc1002609e48478eb900ce0ba475e8e15052a0664019806d00c23b02009c01b000616746c48ed11d8616d47698ecb00d237040318e550c8a006437f805d080201e403e8ec121fe3b1c0a882410ede3a7c940801280fb037419c92690f1a181a03cc01b1b1200fc0018ecb1d860f2c00b80dd0b3a0f5c760837106721dbc5d286dd0da20e540fc807880d3006c7688ecb00c639541e580170d1619143468689011a0a0400c86ff00ba0f5c21c40638036191402681d902ba081c76080391b8209240b24061a1fe3b1a026c05903b1000e001801b009a0f141e983d9005e3c546d28ed11ce23c8c02986c7242a0f8c3f3859d089611340588f3c80a708c4461404d8c8e156426b402f80c2364c0268d7c800700bc04183c500fa006c345868d0d021a2404580951da23c54791804106e2014c03180031c5a026474d80690d9246da04cc01b0c8a1a3434481dd05d2423c048c87d040d01a600d8ed101b63c8c74d822f09ce3d0c0348eb3047a1af416680ed0809014e00d8ed101b619143238bcf00a604a474d8d99049205b48db80ed0d921af49468eb3012209946ec400380363b4406d81431f261b1c91d8003059a04e2001cf230132000c20e8e9a8007050c00d8ed101b63e4c36385bf1e7a08bc00180b18fba3d0a04cc61f0c3a47842dd409587b2020a045c08307b23692041c017221a02c2017c0590036191434686470d12081c1f98b2b076a109c017407d8c8a0b7c7764061808200fc730402380aa076200dcc070c3a188c00d8023241e46b201dc0951b91008e00d8c070c46018401186450b96006c1798c0705d200ec0118edd0b6a3bbc76b82cd068616741e2914d0ee6379c19a84c71dd101861b2835905f5008e60383651dd9006e00d81db2622301c01180e7073d006e04c843b019e00ec04583c50106301c155801b0b3a1a2c322861f0c3a1a3434086470d120c1c4db8edd1b1a01f41e0876f243e0d6476b80c91c32)) (q (ReplayFast.packedGroup 6 0x1b600385e90a2a1654319862720a20dfc2db4065800e17a4337810500c20c2c5f381f1000e19bc19687d9238e125432d8a950076208c066858500b20ad40324067800e00ac26880130cb6146c02480508057134404e8012800f001c036802b14a1001e03b8067000e01d203bc00700ce39447a940678a1a019c01584cf1a3901d633192f1005621d431e86fd0d61019e015806700ea01dc7a98d3480ef01b4015851114a101d60158ce680cf3944003c00700ed010619688110fb1001e036802b14a2001c6dc80e0800f01b401580670056001c19687d917fa038401591c709a20102036c06d00ea01dc0158047189e0cb43ec8969238e391c01b86c280db030c03b832d0fb2471c015806d17663f6c59b4077805634d203ac02b052101b60158c4e804f009c7d54051818a0842024c07500b61ff471580be80471a840f8802300b500ae0438049019601440158c2880a319b4024806d00ee192c028802b0e3a31a2028c6630fb20e4415e805080ef00ac02480770196333203bc02b0cc61f643da80490ae60edc33691c70c7a369c78c86b7094e4ba45cb406d805615cc1db86630fb2471c3da806d00ee07c4350811c80ef198c3ec821103762ee402285a880db198c3ec87b500560212024c02b194600ac4fc86630fb218f467986b7173a3f5454886630fb2012467984dd19be06ec636802b13f22e747ea871d15950126015821103e20efc33187d9005618f42f18af700ed00ae0b8802b001e01b402486630fb21ed403e80170d9a30d2036c0490cc61f64045802b008e1ed46d3838900fa005c3668e3d011219bc8e392e90222210c022803f18da1c045654049808e022c33a87b70cc61f6471e867312d2471c0158091010605c433187d9238e011c04a92e9022200ac3da8969011619d43db8091011219bc3eb9165009201b432c8a551a76143403c8d21007e31f204ac02b02e2198c3ec91c712d2011c04586750f6e02440078a28812300dc077408b80fa005c02386630fb225a48e3802b0116024401b800901de30cc1c7857c8123024404580470cc61f648e38a0f08ba1a82048c08b008e05c433187d9238e00ac0b6800f01d2086c677408b8cc60c843ec4089810e198c3ec91c7008e022435081fb0f2a01f400b80151ebe2b2c33187d912d2011c04491c701161a840fd802b006e345407e80828117011c33187d9238e022435081fb12d200ac01b80870f7502260158171001e198c3ec879500fa005c00a8f5f1a2a1f043da802b186630e42ee864b017234144a740878056003c0b84083958e086c4e3407d8056134403e80470cc61f644b491c7006e1f043da89770106192c05c8087201e046461940878cc61f643e0802b00fa011c4b491c7006e1ed4041864b017203ba041c0470cc61f644b491c7005601f401b897709a21f043da8c3902320a7c05c8c5a80fb134416a80470cc61f6407f900e805700ac33187d9238e129458786a1008d01e681b8f27029214a426d82ad002901b62478e2b10860e6407b83890c1601b42bc407793ca1ada039c123217901b62af889080d3046c2d94067801e339a01fc5ed0a3e00fa01bc6a125d207c401b40038006228a031c0031f79018600188ea80bf000c853405d8006208202cc003139d014e001870c809b000c4d6403f8006384a01dc00303c500e60018638805b00b400981f101c23e04689884517da04644b54033800638a410285c903c22092009c02d03e203847c0865d0fb2471c3508bd101c203d4009402d8026016c01680330152165c46685128067004c02d802d02aa1abc06b402f9dd61ada016c01300b6147401789dd0026016c01785e915320e2401686630fb21e540198045095e19a433187d912d203e40708db914c2175c38c403380b6198c3ec91c701e601ac06180e11cf20352017c0c317da004c02d802d0cd2193c32e87d912d2471c07980e119ee39e4592806b01f2175c61a402d9b622ee2012c5190029004e0b8800797fa001c01c802d0026042c0128bff135224946744025821600ec3ec91c70066199c325802512fa197c0dd8044804b192c01280150cc200ba012c10b00761f648e3803302da1f5c39f916512d21364026853f007e2fac15b8025186100fe08c803e806720c401988650d7e1daa026c10b00761f64022807301c9004e2678713021600e40168013002a00ec3f0870f0fb201346ac8d34809b471c6b989691a3e2cc462383130ea21cb412884db0b51004e085803900761f648e3801325d21ebc5e64013821600ec00987d880770cb44cd4013807200b408581110a2e471c4b480130636198c3eb803b1676314469890e7029204d40c7403b8216313c3a18712802700ec00987d70659004e00989670e8600ea020cce710ce294201fc7af0e2500b6063802d0012135a016c1bb0072042c016803b97fe294c15b864f0516315a016c003063200e401d803f0bda228c00a8041065a1ebc3ec811512d200b44bb4041800600e401d8319007e17b445180150a0e042c43a8e49129d00fe0858875042207c46898bfb13ee1aac05d403b821627f452782b7065a1f643eb9165074a000c4b4864b063218f42f688a3141a00543ac8d4906560c4c2e884e28073042c5d94033973221945f5402f8216339a00dcd790185005600a8d171a322e9c0448c40802b341c00a8d171a32) (q (ReplayFast.packedGroup 6 0x5e007800500aa1344005848d00120484025830702e600ca007c1110016003c59f84cf1aea001c0418dd501c1003e00284d1001612340048699060e05cc03f85c9097a0332002c4d10a3a133c268848d08ea01e40078ee7000a01fc00c4005802e001400581030585005e53984d10012002c0088013099e005c184847514e601e40888ee3013a00b200bc0090016094c26884cf150211d403c84bd001e005a00cc0751d21003e183800b8032003c2468089003e002c26783a7073a0e8c04b80790cca00742b3804d23f60d14102806b008e217c02481f72181007603c85c901363f82005c00b099e007c00c865b001e123400e802100521a3c2f484d1097e0494018813d0202159c04f805f01160242014c019091a003c32d801f001600742688a98804319ec0b1401d97ce0814092803b0cfa12fa005c4cf001e35d4009848d217a044400f865b001607c4102803b00a6038430685010081002e267800f1aea134400c8013091a42f408881210cb62a64098867b00b6002c2c08039056a0104285801c8017002c229401f803212341d6807309a200641d6801f00aa04c42678051001e01c4088804f002219a423a8079006a021c070401f801e007c12284cf00320eb40108089091a355425f84750d1e19f403080930116159c1b0859900b602b420582e30051022e2e4808a813f123417e8d50802f44dc7e0801722750276041809880331344044800f0032081c2e580c3032a3e62045c01100f211d488b915d07c2022a03dc30700f5026e0ca80c28133234c0174097874624e204ac1490029005e1e48016812713641fe401589f20052048c4fd0029023e1f88014811b14dc00a40618a2e005202bc4950029014e3378014806b190c01a8dd280a3014c267805080a700ac288805880a301042868058805b01845d7805100a600b402b850b0fd100060008d3280f7000403d408b8002023a01ac0010069022600089b6810f00040ba4085800202d2041c00108c9002e000800a8103000469e407d80021f2203cc00106a501de000825680eb0004193407180022432036c00111f501ae000887680cf000448c40658002320a030c0011729016e0008cce80b3000452f405780022dea029c00116cd01460008b548093000442a404780022182020c0011a4d00f60008d46805f000462e402d80022bf2015c00119e9009e0009066804704644694013800205a2008c0011a81001e0008c0880072d14000c0030056001c0008567015207c40098d75013a196433187d9238e18f428d811f002a140401680471ea61a8405540018056019c00a80070056000402481f10006004426880f08023198c3ec91c7023e4bc431e80a5015d0006009802b000e02740158001000e01440158e2b0cde004c0038be723aa0282000c011000628d401780011d4e104a000c02f005600040034011804e345433187d9238e00ac001800700a207c408f8041004627ec0084027802a198c3eb91650006030c01780270cc61f648e392f10c7a01b42f080af023e07dc5d7402f802600ac04e80068027004c015c02f0cc61f640158047238e30d416a92e8805f000c01580471b72298452580030056011c022876b1ba2024c495402b8006001c022802b01ad00b674a86b6805735d433187d9238e18f40aa805b03e2029435b402793ae276c4e98cbf13a9008e02d81f10149000e00380270bd2008c1d081c9011a00bc01580030186198c3ec872701c200b40dd80b6805b3a545a381f704b9008e0138007099e000c01183ab026207c433187d9238e3ebc0538bc08047009c003802f099e000c015851f018600b433187d9238e1e5401e81310df20e24011801502b62c9c5d08fdb1871008e7048161004500f633187e30e3e001c01784cf000600ac74a80c31c5247545f38205103a182c0ee8053002a06ec0408071063e2c9c76a8c6c805f133c001802b1d2a030c31e802f0cc61f648e386b70c2619a45a18e8d0e9d00be43486731d2a29845468cf68057009c003802b0006055453080e11b7233da013c003000e016c0f880e10cc61f648e386a118bd008e305881d00b1000e0018061065a1f648e38667000e030c31e80271ea602ac0708fdb0046223c017811b13b1009e0308003065a1f648e380070186009c01e801500ae14440238065213627ec592406583ee3f6c16589fb186900f633a832d0fb2471c31e850301a601d402340278cea199c003805b128a00f40324003800e009c035805b03e217ac18c800300c20cb43ec91c70cce0294032c05b03e2011c4b780ba804f018402380650cea01dc6d9832d0fb225a48e390710572296c0138a1c80ef001c023832d0fc61c7c3ec91c700ee133c61a4065800e011c030832d0fc61c7c3ec91c700ca01dc0158c3480ef008c7ef8c6c80eb28440118a3880cb192c333865f065a1f644b4863d151a296c50e8a11111e40dc43c88b509461744188406180c2134c00b800700b607c40238e47065a1f648e3864b0cce029461481c50cbe30d403381fe80c3134c003816d02aa011c02b8015099e018419687d90f2a471c00380c31c8e3f6c0f88b251e7604c2030c0ab00e230d2009c4d10025015e003866f065a1f648e380c30bd20194079806100ae276473c89fe80db275c5dc8fdb141d01962698515000e019437c8131075601b42c18e0900a5) (ReplayFast.packedGroup 4 0x280e1005e00ac00080590cda001c3494001805e19b40018045001a00ac32080070cee1c5c38d8001006e0382000c003001200040178045000e0384252886c8013001c0158641001a00bc001804502aa19b400580e08007000c0dd8051001200aa006c02b00b6143c004c00701c20024017400381c2000c03e8051000e0262001c0e100ca00ac003802f010a000c02d850f0013008c0444003805e051400d8002800f009c03680e10026016401580070dbe00ba003c07100de00340038013004a1f3c017805700b200ac04286a500d2023404a400780e200f4006803f0082038400980590056019c0088007005e15bc83883ed0e661cec012805722ca1c0c00480810ca214a400a8149017a0222004c0570ace002402e84ed011e0e1a003c00d007e001c41684d6800f020400380c3044e010a005c6b1236a0364001400980ae01fa002c00f001201440708005001601dc003803d056e199c0368eb4801f0014268800b0b9601ea002c00b060e003c2688005099e355403c84752289003e0058307000a003c044848d097e160c26884cf1aaa01e423a800b1dce08a403181090809003e0078061099e002c0038041007a0b3c017400f8a4a0162002c4d10016003c1d38005060e0332002c005002e1a64268800b091a0c1c0b9807f0b91)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33844 : (runProg 6 (evenMask 217) (s33844,get4 s33844 0) p33844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h64 h68 h76 h80 h84 h87 h90 h93 h99 h107 h108 h117 h120 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33844 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3903 u84 84),(R Z6899 u52 52),(R u1 Z4 1)⟩,⟨Z897,(R Z4965 u127 127),Z897,Z897⟩,⟨Z1924,(R Z5502 u127 127),Z1924,Z1924⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6152,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4338,(R Z7217 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R (R Z5075 u84 84) u90 90),Z1128,Z1128⟩,⟨Z2083,(R (R Z5649 u117 117) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z6412 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4684 u56 56) u120 120),(R Z7613 u99 99),(R u65 Z418 65)⟩,⟨Z1393,(R Z5218 u117 117),Z1393,Z1393⟩,⟨(R u62 Z2351 62),(R (R Z5820 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3445,Z6592,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z682 80),(R Z4832 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1695 65),(R Z5356 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2587,(R Z5978 u68 68),Z2587,Z2587⟩,⟨Z3666,(R (R Z6754 u28 28) u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4030 u76 76),(R Z6992 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4990 u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1960,(R Z5534 u93 93),Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R Z6206 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z292,(R Z4392 u93 93),Z7267,Z292⟩,⟨Z1203,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1203,Z1203⟩,⟨Z2141,(R Z5713 u117 117),Z2141,Z2141⟩,⟨(R Z3234 u64 64),Z6452,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z473,(R (R Z4735 u76 76) u90 90),(R Z7705 u99 99),Z473⟩,⟨Z1554,(R Z5267 u127 127),Z1554,Z1554⟩,⟨(R u126 Z2390 126),(R Z5843 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,(R Z6644 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4882 u76 76) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1750,(R (R Z5381 u90 90) u127 127),Z1750,Z1750⟩,⟨Z2626,(R Z6012 u68 68),Z2626,Z2626⟩,⟨Z3737,(R (R Z6811 u68 68) u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4131 u84 84),(R Z7093 u52 52),(R u1 Z39 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5033 u56 56) u120 120),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1986 7),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6264,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4500 u117 117),Z7507,(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5149 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z5740 u56 56) u120 120),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3337,Z6502,Z3337,Z3337⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z7754 u28 28),(R Z540 u76 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5308 u117 117) u124 124),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3575,Z6708,Z3575,Z3575⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4911 u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1790 u43 43),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6058,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3803,(R (R Z6843 u28 28) u68 68),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4248 u124 124),Z7146,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1105,Z1105⟩,⟨Z2031,(R (R (R Z5586 u93 93) u124 124) u127 127),Z2031,Z2031⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6370,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4586 u127 127),(R Z7578 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1369,(R (R Z5181 u84 84) u124 124),Z1369,Z1369⟩,⟨Z2304,(R Z5772 u124 124),Z2304,Z2304⟩,⟨Z3385,(R Z6548 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z632,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z632,Z632⟩,⟨(R u80 Z1644 80),(R (R Z5334 u90 90) u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2509 57),Z5942,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z6731 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),(R Z4939 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5457,Z1879,Z1879⟩,⟨(R u62 Z2781 62),Z6102,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3863,(R (R Z6876 u52 52) u68 68),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3947,Z6911,(R u1 Z11 1)⟩,⟨(R Z913 u84 84),(R Z4971 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6172,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4354 u117 117),(R Z7231 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),(R (R Z5669 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3204 126),Z6420,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4702 u124 124),(R Z7632 u52 52),(R u65 Z427 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5227 u93 93),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u62 Z2360 62),(R Z5826 u124 124),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,(R Z6604 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4837 u76 76) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1712,(R Z5363 u90 90),Z1712,Z1712⟩,⟨Z2596,(R Z5986 u68 68),Z2596,Z2596⟩,⟨Z3689,(R (R Z6762 u52 52) u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4058 u90 90),(R (R Z6999 u28 28) u52 52),(R u65 Z27 65)⟩,⟨(R Z969 u87 87),Z5006,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1966,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2956 121),Z6216,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,(R (R (R Z4411 u56 56) u93 93) u120 120),(R (R Z7276 u52 52) u99 99),Z296⟩,⟨(R Z1208 u56 56),(R Z5121 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2157 u44 44),Z5725,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3318,Z6464,Z3318,Z3318⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4745 u76 76),(R (R Z7716 u52 52) u99 99),(R (R Z489 u76 76) u90 90)⟩,⟨Z1563,Z5285,Z1563,Z1563⟩,⟨Z2401,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2401,Z2401⟩,⟨Z3534,Z6654,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4893 u76 76) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R (R Z5395 u90 90) u124 124),Z1756,Z1756⟩,⟨Z2632,(R Z6026 u68 68),Z2632,Z2632⟩,⟨Z3757,(R (R Z6819 u28 28) u68 68),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u84 84),(R Z7100 u99 99),(R u1 Z43 1)⟩,⟨Z1076,(R Z5038 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z5570 u93 93) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6284,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4516,Z7517,(R u71 Z326 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3352,Z6512,Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z4780 u76 76) u117 117),(R (R Z7766 u28 28) u52 52),Z599⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5313 u90 90) u93 93),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2484 80),(R Z5874 u68 68),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3593,(R Z6715 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1822,(R Z5421 u93 93),Z1822,Z1822⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z6066,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,⟨Z3824,(R (R Z6856 u68 68) u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4266 u90 90),(R Z7153 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R (R Z5059 u84 84) u93 93),Z1112,Z1112⟩,⟨Z2052,(R (R Z5605 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6380,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4638 u56 56) u120 120),(R Z7588 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1375,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1375,Z1375⟩,⟨Z2316,(R Z5778 u127 127),Z2316,Z2316⟩,⟨Z3413,(R Z6558 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4809 u76 76) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u80 Z1651 80),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2541 121),(R Z5954 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R (R Z6738 u28 28) u68 68),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R Z4945 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5466,Z1894,Z1894⟩,⟨(R u126 Z2815 126),Z6118,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3873,Z6885,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3986 u76 76) u90 90),Z6954,(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z4976 u56 56) u93 93) u120 120),Z917,Z917⟩,⟨Z1937,(R Z5513 u93 93),Z1937,Z1937⟩,⟨(R u57 Z2943 57),Z6184,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z268,(R (R Z4360 u56 56) u120 120),(R Z7248 u28 28),Z268⟩,⟨(R u7 Z1146 7),(R (R Z5104 u84 84) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3208 126),Z6428,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,(R (R Z4716 u117 117) u124 124),(R Z7660 u99 99),Z440⟩,⟨Z1464,(R (R Z5233 u93 93) u124 124),Z1464,Z1464⟩,⟨(R u62 Z2367 62),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3491,Z6618,Z3491,Z3491⟩⟩,⟨⟨Z705,(R Z4860 u76 76),Z705,Z705⟩,⟨Z1729,(R (R Z5369 u90 90) u117 117),Z1729,Z1729⟩,⟨Z2605,(R Z5996 u68 68),Z2605,Z2605⟩,⟨Z3703,(R Z6795 u68 68),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,(R Z7043 u28 28),(R u65 Z31 65)⟩,⟨Z982,Z5013,Z982,Z982⟩,⟨Z1972,(R Z5545 u93 93),Z1972,Z1972⟩,⟨(R u121 Z2960 121),Z6240,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4418 u93 93) u127 127),(R Z7333 u28 28),(R u7 Z306 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u108 Z2164 108),(R Z5730 u124 124),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3322,Z6484,Z3322,Z3322⟩⟩,⟨⟨Z496,(R (R Z4750 u76 76) u127 127),(R (R Z7739 u28 28) u52 52),Z496⟩,⟨Z1574,Z5292,Z1574,Z1574⟩,⟨Z2417,(R (R Z5859 u117 117) u127 127),Z2417,Z2417⟩,⟨Z3550,Z6670,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1761,(R (R Z5401 u90 90) u124 124),Z1761,Z1761⟩,⟨Z2643,Z6031,Z2643,Z2643⟩,⟨Z3763,(R Z6831 u68 68),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7123,(R u65 Z67 65)⟩,⟨Z1083,(R (R Z5044 u56 56) u120 120),Z1083,Z1083⟩,⟨(R u71 Z2007 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),Z6352,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4540 u117 117),(R Z7526 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1355,(R (R Z5168 u84 84) u117 117),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3359,(R Z6526 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z612,(R (R (R Z4785 u76 76) u90 90) u93 93),(R Z7798 u99 99),Z612⟩,⟨(R u80 Z1635 80),(R (R Z5323 u90 90) u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2490 80),Z5898,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3609,(R Z6720 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z821 1),Z4929,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z5428 u56 56) u93 93) u120 120),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2732,Z6080,Z2732,Z2732⟩,⟨Z3835,(R (R Z6861 u52 52) u68 68),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4302 u56 56) u90 90) u120 120),Z7164,Z160⟩,⟨Z1118,(R Z5066 u84 84),Z1118,Z1118⟩,⟨Z2058,(R Z5616 u127 127),Z2058,Z2058⟩,⟨(R u62 Z3181 62),(R Z6394 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4648 u127 127),(R Z7592 u28 28),(R u1 Z392 1)⟩,⟨Z1381,(R Z5195 u90 90),Z1381,Z1381⟩,⟨Z2332,(R (R Z5784 u117 117) u124 124),Z2332,Z2332⟩,⟨Z3427,(R Z6568 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z659,(R (R Z4816 u76 76) u93 93),Z659,Z659⟩,⟨(R u1 Z1663 1),(R Z5344 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),(R Z5958 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R Z6742 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z864,(R (R Z4950 u90 90) u124 124),Z864,Z864⟩,⟨Z1902,(R Z5484 u117 117),Z1902,Z1902⟩,⟨Z2836,(R Z6130 u28 28),Z2836,Z2836⟩,⟨Z3877,Z6890,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4006 u76 76),(R Z6972 u28 28),(R u65 Z19 65)⟩,⟨Z940,Z4981,Z940,Z940⟩,⟨Z1954,(R (R Z5520 u93 93) u127 127),Z1954,Z1954⟩,⟨(R u57 Z2947 57),(R Z6194 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,(R Z4380 u93 93),(R Z7258 u99 99),Z287⟩,⟨Z1183,(R (R Z5110 u84 84) u93 93),Z1183,Z1183⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3230,Z6440,Z3230,Z3230⟩⟩,⟨⟨Z456,(R (R (R Z4724 u56 56) u120 120) u124 124),(R Z7688 u28 28),Z456⟩,⟨(R u126 Z1541 126),Z5260,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,Z6628,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4866 u76 76) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z5376 u90 90),Z1743,Z1743⟩,⟨Z2611,(R (R Z6004 u68 68) u99 99),Z2611,Z2611⟩,⟨Z3713,(R (R Z6804 u52 52) u68 68),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4112 u56 56) u120 120),Z7082,Z35⟩,⟨Z1044,(R (R Z5018 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1976,(R (R Z5550 u93 93) u127 127),Z1976,Z1976⟩,⟨(R u121 Z2964 121),Z6252,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4470,(R Z7491 u28 28),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R Z5140 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2173 108),(R Z5734 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3326,(R Z6494 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4758 u76 76) u84 84),(R (R Z7746 u28 28) u52 52),(R Z517 u43 43)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5301 u124 124),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u107 Z2438 107),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3568,Z6686,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1771,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1771,Z1771⟩,⟨(R Z2660 u99 99),Z6048,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3780,(R (R Z6839 u28 28) u68 68),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4214,(R Z7132 u28 28),(R u65 Z71 65)⟩,⟨Z1095,(R Z5050 u127 127),Z1095,Z1095⟩,⟨(R u71 Z2019 71),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z6362 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4576 u117 117),(R Z7547 u99 99),(R u7 Z338 7)⟩,⟨Z1361,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1361,Z1361⟩,⟨Z2295,(R Z5766 u124 124),Z2295,Z2295⟩,⟨Z3378,(R Z6536 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z621,(R (R Z4789 u76 76) u90 90),(R (R Z7825 u52 52) u99 99),Z621⟩,⟨(R u80 Z1640 80),(R (R Z5327 u90 90) u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z5918,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3614,(R (R Z6724 u68 68) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4934 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 Z1861 108),Z5435,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2744,(R Z6094 u52 52),Z2744,Z2744⟩,⟨Z3859,(R (R (R Z6867 u52 52) u68 68) u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4310 u90 90) u127 127),(R Z7181 u99 99),Z164⟩,⟨Z1124,(R (R Z5071 u84 84) u124 124),Z1124,Z1124⟩,⟨(R Z2079 u120 120),(R (R Z5635 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3195 126),Z6404,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4666 u124 124),(R Z7598 u99 99),(R u1 Z402 1)⟩,⟨Z1389,(R (R Z5204 u90 90) u117 117),Z1389,Z1389⟩,⟨Z2344,(R (R Z5788 u124 124) u127 127),Z2344,Z2344⟩,⟨Z3437,(R Z6576 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4824 u76 76) u93 93) u124 124),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u1 Z1674 1),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2581 u52 52),(R Z5964 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3656,(R Z6747 u68 68),Z3656,Z3656⟩⟩,⟨⟨Z877,Z4955,Z877,Z877⟩,⟨(R Z1920 u117 117),(R (R Z5491 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2850 u56 56),(R Z6144 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3881,(R Z6894 u99 99),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3907,Z6900,(R u1 Z5 1)⟩,⟨Z909,(R Z4966 u93 93),Z909,Z909⟩,⟨Z1925,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1925,Z1925⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6162 u52 52),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4340,Z7218,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z5650 u56 56) u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3201 126),Z6414,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4696 u117 117),(R Z7615 u99 99),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5219 u56 56) u120 120),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R Z5821 u124 124),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,(R Z6596 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z683,(R (R Z4834 u76 76) u117 117),Z683,Z683⟩,⟨(R u65 Z1703 65),(R (R Z5359 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2589,(R Z5980 u68 68),Z2589,Z2589⟩,⟨Z3668,(R Z6756 u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z6993 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5002,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1961,(R Z5535 u93 93),Z1961,Z1961⟩,⟨(R u121 Z2953 121),(R Z6208 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z293,(R Z4402 u93 93),(R Z7272 u99 99),Z293⟩,⟨(R Z1205 u56 56),(R Z5115 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2143,(R (R Z5714 u56 56) u120 120),Z2143,Z2143⟩,⟨(R u126 Z3306 126),(R Z6454 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z484,(R (R Z4737 u76 76) u93 93),Z7707,Z484⟩,⟨Z1557,(R Z5273 u117 117),Z1557,Z1557⟩,⟨(R u126 Z2391 126),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,(R (R Z6646 u52 52) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1752,(R Z5390 u90 90),Z1752,Z1752⟩,⟨Z2629,(R Z6020 u68 68),Z2629,Z2629⟩,⟨Z3752,(R Z6813 u68 68),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u84 84),Z7096,(R u1 Z40 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5034 u124 124),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5564 u93 93) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6268 u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4502 u56 56) u120 120),(R Z7510 u52 52),(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5150 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5741 u124 124),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3339,(R Z6506 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z548,(R (R Z4768 u76 76) u90 90),(R (R Z7757 u28 28) u52 52),Z548⟩,⟨Z1606,(R (R Z5309 u117 117) u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3579,(R Z6710 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4913 u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R Z1791 u43 43),(R (R (R Z5417 u90 90) u124 124) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6060,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨Z3806,(R (R Z6845 u28 28) u68 68),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4254 u90 90),Z7147,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R (R Z5056 u124 124) u127 127),Z1106,Z1106⟩,⟨Z2035,Z5598,Z2035,Z2035⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6374 u99 99),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4624,(R Z7581 u99 99),(R u71 Z363 71)⟩,⟨Z1370,(R (R Z5183 u84 84) u117 117),Z1370,Z1370⟩,⟨Z2308,(R Z5773 u127 127),Z2308,Z2308⟩,⟨Z3386,(R Z6549 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4797 u76 76) u90 90) u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u80 Z1646 80),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2512 57),(R Z5947 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z6734 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R Z4941 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z5458,Z1885,Z1885⟩,⟨(R u62 Z2789 62),Z6104,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3864,(R Z6877 u68 68),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3963 u56 56) u120 120),Z6912,(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4972 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6178,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4355 u117 117),(R Z7238 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u43 43),(R (R Z5684 u56 56) u120 120),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3205 126),(R Z6422 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4707 u127 127),(R Z7641 u52 52),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5229 u93 93),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2362 62),(R Z5828 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3455,Z6606,Z3455,Z3455⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1723,(R Z5365 u90 90),Z1723,Z1723⟩,⟨Z2598,(R Z5988 u68 68),Z2598,Z2598⟩,⟨Z3690,(R (R Z6772 u68 68) u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4060 u90 90),(R Z7009 u99 99),(R u65 Z28 65)⟩,⟨Z971,(R Z5008 u117 117),Z971,Z971⟩,⟨Z1968,(R (R Z5540 u93 93) u124 124),Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z6224,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z297,(R (R (R Z4412 u56 56) u93 93) u120 120),Z7278,Z297⟩,⟨Z1222,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨(R Z2159 u44 44),Z5727,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3319,(R Z6468 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4747 u76 76) u117 117),(R Z7733 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1566,Z5287,Z1566,Z1566⟩,⟨Z2404,(R (R Z5854 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3545,Z6656,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R (R Z5396 u90 90) u127 127),Z1757,Z1757⟩,⟨Z2633,(R Z6028 u68 68),Z2633,Z2633⟩,⟨Z3759,(R Z6821 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4171 u84 84),Z7102,(R u1 Z44 1)⟩,⟨Z1077,(R (R Z5039 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z6288 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4524,(R Z7520 u52 52),(R u71 Z327 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5156 u84 84) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),(R (R Z5748 u117 117) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3353,Z6514,Z3353,Z3353⟩⟩,⟨⟨Z602,(R (R (R Z4781 u56 56) u76 76) u120 120),(R (R Z7768 u28 28) u52 52),Z602⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5314 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),(R Z5875 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3596,(R Z6717 u68 68),Z3596,Z3596⟩⟩,⟨⟨Z811,(R Z4921 u90 90),Z811,Z811⟩,⟨Z1825,(R Z5423 u93 93),Z1825,Z1825⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z6068,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,⟨Z3825,(R Z6857 u68 68),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z156,(R Z4274 u90 90),(R Z7155 u99 99),Z156⟩,⟨Z1114,(R Z5060 u84 84),Z1114,Z1114⟩,⟨(R Z2053 u56 56),Z5611,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6382,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4640 u56 56) u120 120),(R Z7589 u28 28),(R u71 Z370 71)⟩,⟨Z1376,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),Z1376,Z1376⟩,⟨Z2318,(R (R Z5780 u56 56) u120 120),Z2318,Z2318⟩,⟨Z3422,(R Z6560 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4810 u56 56) u76 76) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u80 Z1652 80),(R Z5340 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2542 121),(R Z5955 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R Z6739 u68 68),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R Z4946 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z5467,Z1895,Z1895⟩,⟨(R u126 Z2816 126),Z6120,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3874,Z6887,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3990 u76 76),(R Z6957 u52 52),(R u1 Z16 1)⟩,⟨Z926,(R (R Z4977 u93 93) u124 124),Z926,Z926⟩,⟨Z1945,(R (R Z5517 u93 93) u117 117),Z1945,Z1945⟩,⟨(R u57 Z2944 57),Z6188,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z269,(R Z4362 u124 124),(R (R Z7250 u28 28) u99 99),Z269⟩,⟨(R u7 Z1148 7),(R (R Z5105 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z5703 u117 117) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3209 126),Z6430,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z446,(R (R Z4718 u117 117) u127 127),Z7662,Z446⟩,⟨(R Z1469 u30 30),Z5241,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2368 62),(R (R Z5833 u117 117) u124 124),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3498,Z6620,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z4862 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1734,Z1734⟩,⟨Z2607,(R Z5998 u68 68),Z2607,Z2607⟩,⟨Z3707,(R (R Z6796 u28 28) u68 68),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,(R Z7046 u99 99),(R u65 Z32 65)⟩,⟨Z1023,Z5014,Z1023,Z1023⟩,⟨Z1973,(R (R Z5547 u93 93) u117 117),Z1973,Z1973⟩,⟨(R u121 Z2961 121),Z6244,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4420 u93 93) u127 127),(R Z7357 u28 28),(R u7 Z309 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5136 u84 84) u124 124),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u108 Z2166 108),(R Z5731 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3323,(R Z6486 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z499,(R (R Z4751 u76 76) u84 84),(R (R Z7741 u28 28) u99 99),Z499⟩,⟨Z1577,(R (R Z5295 u56 56) u120 120),Z1577,Z1577⟩,⟨(R Z2423 u43 43),(R (R (R Z5860 u56 56) u120 120) u124 124),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,Z6672,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1762,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1762,Z1762⟩,⟨Z2644,Z6032,Z2644,Z2644⟩,⟨Z3775,(R (R Z6832 u68 68) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4182 u84 84) u124 124),(R Z7126 u52 52),(R u65 Z68 65)⟩,⟨Z1086,(R Z5046 u127 127),Z1086,Z1086⟩,⟨(R u71 Z2012 71),(R (R Z5577 u93 93) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3031 57),Z6356,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z334,(R (R Z4542 u56 56) u120 120),(R (R Z7529 u28 28) u52 52),Z334⟩,⟨Z1358,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5761,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3372,Z6530,Z3372,Z3372⟩⟩,⟨⟨Z615,(R (R Z4786 u76 76) u90 90),(R (R Z7801 u52 52) u99 99),Z615⟩,⟨Z1637,(R (R (R Z5324 u56 56) u90 90) u120 120),Z1637,Z1637⟩,⟨(R u108 Z2491 108),Z5899,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3610,(R (R Z6721 u28 28) u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),Z4930,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1855 108),(R (R Z5429 u93 93) u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2735,Z6081,Z2735,Z2735⟩,⟨Z3839,(R Z6862 u68 68),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7165 u52 52),Z161⟩,⟨Z1119,(R Z5068 u84 84),Z1119,Z1119⟩,⟨Z2067,Z5625,Z2067,Z2067⟩,⟨(R u62 Z3182 62),Z6398,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4654,(R Z7594 u28 28),(R u1 Z396 1)⟩,⟨Z1384,(R Z5197 u90 90),Z1384,Z1384⟩,⟨Z2336,(R (R Z5785 u117 117) u127 127),Z2336,Z2336⟩,⟨Z3428,Z6570,Z3428,Z3428⟩⟩,⟨⟨Z661,(R (R Z4818 u76 76) u93 93),Z661,Z661⟩,⟨(R u1 Z1666 1),(R Z5345 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z5959 u68 68),Z2560,Z2560⟩,⟨Z3647,(R Z6743 u68 68),Z3647,Z3647⟩⟩,⟨⟨Z866,(R (R Z4951 u90 90) u127 127),Z866,Z866⟩,⟨Z1908,(R (R Z5485 u56 56) u120 120),Z1908,Z1908⟩,⟨Z2838,(R Z6132 u28 28),Z2838,Z2838⟩,⟨Z3878,(R Z6891 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4010 u76 76),Z6976,(R u65 Z20 65)⟩,⟨Z942,Z4983,Z942,Z942⟩,⟨Z1955,(R Z5524 u93 93),Z1955,Z1955⟩,⟨(R u57 Z2948 57),(R Z6196 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z289,(R Z4382 u93 93),Z7264,Z289⟩,⟨Z1193,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1193,Z1193⟩,⟨(R u121 Z2126 121),Z5709,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R Z6442 u52 52),Z3231,Z3231⟩⟩,⟨⟨Z459,(R (R (R Z4726 u56 56) u120 120) u127 127),(R (R Z7690 u28 28) u99 99),Z459⟩,⟨(R u126 Z1542 126),Z5261,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),(R (R Z5837 u124 124) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,(R Z6632 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4867 u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R (R Z5378 u90 90) u117 117),Z1744,Z1744⟩,⟨Z2612,(R Z6005 u68 68),Z2612,Z2612⟩,⟨Z3715,(R (R Z6808 u28 28) u68 68),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4121 u84 84),Z7084,(R u1 Z36 1)⟩,⟨Z1046,(R Z5019 u124 124),Z1046,Z1046⟩,⟨Z1977,(R Z5559 u93 93),Z1977,Z1977⟩,⟨Z2965,(R Z6254 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z316 7),Z4472,(R Z7494 u99 99),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),(R Z5141 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2175 108),(R (R Z5735 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3327,(R Z6496 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4760 u76 76) u84 84),(R (R Z7749 u28 28) u99 99),(R Z519 u43 43)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5302 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u107 Z2440 107),(R (R Z5865 u117 117) u127 127),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3569,Z6688,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1787 u43 43),(R (R (R Z5413 u90 90) u117 117) u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2663 u99 99),Z6050,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3782,(R (R Z6840 u28 28) u68 68),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4239 u117 117),(R (R Z7135 u28 28) u52 52),(R Z87 u68 68)⟩,⟨(R Z1101 u30 30),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6364 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4578 u56 56) u120 120),(R Z7559 u52 52),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R (R Z5176 u84 84) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2299,(R Z5767 u127 127),Z2299,Z2299⟩,⟨Z3380,(R Z6538 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z623,(R (R Z4792 u76 76) u90 90),(R (R Z7830 u52 52) u99 99),Z623⟩,⟨Z1641,(R (R Z5329 u90 90) u93 93),Z1641,Z1641⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z5926 u99 99),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3615,(R Z6725 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z830 1),(R Z4936 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z5439 u117 117),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨Z2772,(R Z6095 u52 52),Z2772,Z2772⟩,⟨Z3860,(R Z6869 u68 68),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z165,Z4322,(R Z7205 u28 28),Z165⟩,⟨Z1125,(R (R Z5072 u84 84) u127 127),Z1125,Z1125⟩,⟨(R Z2080 u120 120),(R (R Z5640 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3197 126),Z6406,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4670 u127 127),(R Z7605 u99 99),(R u1 Z404 1)⟩,⟨Z1390,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1390,Z1390⟩,⟨Z2345,Z5817,Z2345,Z2345⟩,⟨Z3439,Z6580,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1675 1),(R (R Z5350 u90 90) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2582 u52 52),(R Z5968 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3661,(R Z6750 u68 68),Z3661,Z3661⟩⟩,⟨⟨Z879,Z4959,Z879,Z879⟩,⟨(R Z1921 u117 117),(R Z5495 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6148,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3882,Z6895,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3915,Z6909,(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4968 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1926,(R (R Z5504 u117 117) u124 124),Z1926,Z1926⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6164 u52 52),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,(R Z7220 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3202 126),Z6416,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4699 u56 56) u120 120),(R (R Z7616 u52 52) u99 99),(R u65 Z422 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5221 u127 127),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u62 Z2356 62),(R Z5822 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3447,Z6600,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2590,(R Z5982 u68 68),Z2590,Z2590⟩,⟨Z3672,(R (R Z6757 u68 68) u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4042 u76 76) u124 124),(R Z6995 u28 28),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z5004,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1962,(R Z5537 u93 93),Z1962,Z1962⟩,⟨(R u121 Z2954 121),Z6212,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z294,(R (R Z4408 u93 93) u117 117),(R Z7273 u99 99),Z294⟩,⟨(R Z1206 u56 56),(R Z5116 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2145,(R Z5715 u124 124),Z2145,Z2145⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z6456 u28 28),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4738 u76 76),(R Z7713 u99 99),(R (R Z487 u76 76) u90 90)⟩,⟨Z1560,(R (R Z5274 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u126 Z2393 126),(R (R Z5848 u117 117) u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R Z6650 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4890 u76 76) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1754,(R (R Z5393 u90 90) u117 117),Z1754,Z1754⟩,⟨Z2630,(R (R Z6022 u52 52) u68 68),Z2630,Z2630⟩,⟨Z3754,(R (R Z6816 u52 52) u68 68),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4146 u84 84),(R Z7097 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5035 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6272,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4506 u124 124),(R Z7512 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5151 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z5744 u56 56) u120 120),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3341,(R Z6508 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4774 u76 76),(R (R Z7761 u28 28) u52 52),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5310 u56 56) u120 120) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z5871 u117 117) u124 124) u127 127),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3589,(R Z6713 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z808 80),(R Z4914 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1818,(R Z5418 u93 93),Z1818,Z1818⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6062 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3821,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4256 u90 90),(R Z7150 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5057 u84 84) u90 90),Z1108,Z1108⟩,⟨Z2041,Z5600,Z2041,Z2041⟩,⟨Z3124,(R Z6376 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z364 71),Z4630,Z7583,(R u71 Z364 71)⟩,⟨Z1372,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1372,Z1372⟩,⟨Z2310,(R Z5775 u117 117),Z2310,Z2310⟩,⟨Z3388,(R Z6550 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z647,(R (R (R Z4798 u76 76) u90 90) u127 127),Z647,Z647⟩,⟨(R u80 Z1649 80),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2518 57),Z5950,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z6735 u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),(R Z4942 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R (R Z5461 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u62 Z2790 62),Z6108,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3866,(R (R Z6883 u52 52) u68 68),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3974 u76 76),Z6920,(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R Z4973 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1935,(R (R Z5508 u124 124) u127 127),Z1935,Z1935⟩,⟨(R u57 Z2941 57),Z6180,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,(R Z4356 u117 117),(R Z7241 u99 99),Z247⟩,⟨(R u7 Z1143 7),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5695 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3206 126),(R Z6424 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4710 u56 56) u117 117) u120 120),(R Z7647 u28 28),(R u65 Z431 65)⟩,⟨Z1459,(R (R Z5231 u93 93) u117 117),Z1459,Z1459⟩,⟨(R u62 Z2364 62),(R (R Z5829 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,Z6610,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4847 u76 76) u124 124),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1724,(R Z5366 u90 90),Z1724,Z1724⟩,⟨Z2599,(R (R Z5990 u28 28) u68 68),Z2599,Z2599⟩,⟨Z3691,(R Z6776 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,Z7011,(R u65 Z29 65)⟩,⟨Z973,(R (R Z5009 u56 56) u120 120),Z973,Z973⟩,⟨Z1969,(R (R Z5541 u93 93) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2958 121),(R Z6226 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z298,(R (R Z4414 u93 93) u124 124),(R Z7285 u52 52),Z298⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5127 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2161,(R Z5728 u117 117),Z2161,Z2161⟩,⟨Z3320,Z6472,Z3320,Z3320⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4748 u56 56) u76 76) u120 120),(R (R Z7734 u28 28) u99 99),(R Z491 u90 90)⟩,⟨Z1568,(R Z5288 u117 117),Z1568,Z1568⟩,⟨Z2411,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2411,Z2411⟩,⟨Z3546,Z6664,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4896 u76 76) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R Z5397 u90 90),Z1758,Z1758⟩,⟨(R Z2635 u52 52),Z6029,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3760,(R Z6824 u68 68),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4176 u84 84) u117 117),(R Z7108 u28 28),(R u1 Z45 1)⟩,⟨Z1079,(R Z5041 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6292,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4528,(R Z7522 u28 28),(R u71 Z329 71)⟩,⟨Z1341,(R Z5165 u84 84),Z1341,Z1341⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z5749 u117 117) u127 127),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3355,Z6516,Z3355,Z3355⟩⟩,⟨⟨Z606,(R (R Z4783 u76 76) u127 127),(R Z7769 u99 99),Z606⟩,⟨Z1633,(R Z5317 u90 90),Z1633,Z1633⟩,⟨(R u108 (R u80 Z2487 80) 108),Z5878,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3606,(R Z6718 u68 68),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z814 1),Z4926,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R Z5425 u93 93),Z1831,Z1831⟩,⟨Z2723,(R Z6074 u99 99),Z2723,Z2723⟩,⟨Z3830,(R Z6858 u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z158,(R Z4284 u90 90),(R (R Z7156 u52 52) u99 99),Z158⟩,⟨Z1115,(R Z5063 u84 84),Z1115,Z1115⟩,⟨(R Z2054 u56 56),(R (R Z5614 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6384,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z387,(R Z4642 u124 124),(R (R Z7590 u28 28) u99 99),Z387⟩,⟨Z1378,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1378,Z1378⟩,⟨Z2321,(R Z5782 u127 127),Z2321,Z2321⟩,⟨Z3424,(R (R Z6562 u28 28) u52 52),Z3424,Z3424⟩⟩,⟨⟨Z652,(R (R Z4811 u76 76) u124 124),Z652,Z652⟩,⟨Z1654,(R Z5341 u90 90),Z1654,Z1654⟩,⟨(R u121 Z2547 121),(R Z5956 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z6740 u68 68),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4948 u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R (R Z5470 u56 56) u120 120),Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z6124,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3875,Z6888,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3992 u76 76),(R Z6961 u28 28),(R u1 Z17 1)⟩,⟨Z932,(R (R Z4978 u93 93) u127 127),Z932,Z932⟩,⟨Z1950,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1950,Z1950⟩,⟨(R u57 Z2945 57),Z6190,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R Z4366 u127 127),(R Z7252 u28 28),Z270⟩,⟨(R u7 Z1149 7),(R (R Z5107 u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5704 u117 117) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3210 126),Z6432,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z452,(R (R (R Z4722 u56 56) u120 120) u124 124),(R Z7668 u99 99),Z452⟩,⟨(R Z1470 u30 30),(R (R Z5244 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2377 126),(R (R Z5834 u117 117) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,(R Z6622 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4864 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R (R Z5371 u90 90) u124 124),Z1735,Z1735⟩,⟨Z2608,(R Z6000 u68 68),Z2608,Z2608⟩,⟨Z3708,(R Z6798 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4092,Z7048,(R u65 Z33 65)⟩,⟨Z1027,Z5015,Z1027,Z1027⟩,⟨Z1974,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1974,Z1974⟩,⟨(R u121 Z2962 121),Z6245,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4442,(R (R Z7360 u28 28) u52 52),(R u7 Z311 7)⟩,⟨Z1235,(R (R Z5137 u84 84) u127 127),Z1235,Z1235⟩,⟨Z2167,Z5732,Z2167,Z2167⟩,⟨Z3324,(R Z6488 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z514,(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7742 u28 28),Z514⟩,⟨Z1578,(R Z5297 u127 127),Z1578,Z1578⟩,⟨(R Z2427 u43 43),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3564,Z6680,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1763,(R (R Z5406 u90 90) u124 124),Z1763,Z1763⟩,⟨Z2646,Z6034,Z2646,Z2646⟩,⟨Z3776,(R Z6834 u68 68),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4184 u84 84) u124 124),(R Z7128 u28 28),(R u65 Z69 65)⟩,⟨Z1088,(R Z5047 u117 117),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z6358,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4560,(R Z7539 u99 99),(R u7 Z335 7)⟩,⟨Z1359,(R (R Z5171 u84 84) u127 127),Z1359,Z1359⟩,⟨(R u108 Z2279 108),Z5762,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3373,Z6532,Z3373,Z3373⟩⟩,⟨⟨Z618,(R (R Z4787 u76 76) u90 90),Z7809,Z618⟩,⟨(R u80 Z1638 80),(R (R Z5325 u90 90) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u108 (R u80 Z2493 80) 108),Z5902,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3611,(R Z6722 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z825 1),Z4932,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1856,Z5432,Z1856,Z1856⟩,⟨Z2738,Z6084,Z2738,Z2738⟩,⟨Z3854,(R (R Z6864 u68 68) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4306 u90 90) u124 124),(R Z7170 u52 52),Z162⟩,⟨Z1121,(R (R Z5069 u84 84) u117 117),Z1121,Z1121⟩,⟨(R Z2077 u120 120),(R Z5630 u124 124),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z3191 62),Z6400,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4662 u56 56) u120 120),(R (R Z7595 u28 28) u52 52),(R u1 Z398 1)⟩,⟨Z1386,(R Z5198 u90 90),Z1386,Z1386⟩,⟨Z2339,(R (R (R Z5786 u56 56) u120 120) u124 124),Z2339,Z2339⟩,⟨Z3430,Z6572,Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u1 Z1668 1),(R Z5346 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2570,(R Z5960 u68 68),Z2570,Z2570⟩,⟨Z3649,(R Z6745 u68 68),Z3649,Z3649⟩⟩,⟨⟨Z873,(R Z4952 u93 93),Z873,Z873⟩,⟨(R Z1918 u117 117),(R Z5487 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2842,Z6136,Z2842,Z2842⟩,⟨Z3879,Z6892,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u76 76),(R Z6980 u52 52),(R u65 Z21 65)⟩,⟨Z943,(R (R Z4988 u56 56) u120 120),Z943,Z943⟩,⟨Z1956,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1956,Z1956⟩,⟨(R u121 Z2949 121),Z6200,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,(R Z4383 u93 93),(R Z7265 u99 99),Z290⟩,⟨Z1194,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z1194,Z1194⟩,⟨(R u121 Z2128 121),Z5710,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),Z6448,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z461,(R (R Z4730 u124 124) u127 127),(R (R Z7695 u28 28) u52 52),Z461⟩,⟨(R u126 Z1546 126),(R (R Z5265 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),(R (R Z5840 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,(R Z6634 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1746,Z1746⟩,⟨Z2613,(R Z6008 u68 68),Z2613,Z2613⟩,⟨Z3733,(R Z6809 u68 68),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u84 84),(R Z7088 u99 99),(R u1 Z37 1)⟩,⟨Z1047,(R Z5020 u127 127),Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R Z5561 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6256 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4484,Z7496,(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z5144 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),(R Z5736 u124 124),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3328,Z6498,Z3328,Z3328⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4762 u76 76) u84 84),(R (R Z7751 u28 28) u99 99),(R u107 Z535 107)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5304 u56 56) u120 120),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R (R (R Z5866 u56 56) u120 120) u124 124),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3570,(R Z6702 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u80 Z804 80),(R Z4909 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1788,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1788,Z1788⟩,⟨(R Z2665 u99 99),Z6052,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3783,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z88,(R Z4240 u117 117),(R Z7138 u99 99),Z88⟩,⟨(R Z1102 u30 30),(R (R Z5053 u117 117) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2024 u99 99),(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6366,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4580 u56 56) u120 120),(R Z7566 u52 52),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R (R Z5179 u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2300,Z5768,Z2300,Z2300⟩,⟨Z3382,(R (R Z6542 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z625,(R (R Z4793 u76 76) u90 90),(R Z7835 u52 52),Z625⟩,⟨(R u80 Z1642 80),(R (R Z5330 u90 90) u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2500 80),Z5930,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3616,(R Z6726 u68 68),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z840 65),(R Z4937 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z5440 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u62 Z2777 62),Z6098,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3861,(R (R Z6872 u52 52) u68 68),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,(R Z7208 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R (R Z5073 u84 84) u90 90),Z1126,Z1126⟩,⟨(R Z2081 u120 120),(R Z5643 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3198 126),Z6408,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4680 u117 117),Z7607,(R u1 Z405 1)⟩,⟨Z1391,(R (R Z5206 u90 90) u124 124),Z1391,Z1391⟩,⟨Z2346,Z5818,Z2346,Z2346⟩,⟨Z3441,Z6582,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z680 80),(R Z4828 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1692 65),(R (R Z5351 u90 90) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u52 52),(R Z5974 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3663,(R Z6751 u68 68),Z3663,Z3663⟩⟩,⟨⟨Z882,Z4960,Z882,Z882⟩,⟨(R Z1922 u117 117),(R (R Z5496 u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6149,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3886,Z6896,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3931,(R Z6910 u99 99),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4969 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1927,(R (R Z5505 u117 117) u127 127),Z1927,Z1927⟩,⟨(R u57 Z2938 57),Z6168,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4344,Z7222,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),(R (R Z5652 u124 124) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3203 126),Z6418,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4700 u56 56) u120 120),(R Z7625 u52 52),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5224 u93 93),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2358 62),(R (R Z5825 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3452,(R Z6602 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4836 u76 76) u124 124),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z1706 u99 99),(R (R Z5362 u90 90) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2592,(R Z5984 u68 68),Z2592,Z2592⟩,⟨Z3675,(R Z6759 u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4046 u76 76) u127 127),(R Z6996 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z5005,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1963,(R (R Z5538 u93 93) u117 117),Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z6214,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z295,(R (R (R Z4410 u56 56) u93 93) u120 120),(R Z7275 u99 99),Z295⟩,⟨(R Z1207 u56 56),(R Z5117 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2154,(R Z5716 u127 127),Z2154,Z2154⟩,⟨Z3317,Z6460,Z3317,Z3317⟩⟩,⟨⟨(R Z488 u76 76),(R Z4743 u76 76),(R Z7715 u99 99),(R Z488 u76 76)⟩,⟨Z1562,(R Z5276 u127 127),Z1562,Z1562⟩,⟨(R u126 Z2394 126),(R (R (R Z5850 u56 56) u120 120) u124 124),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3528,(R Z6652 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1755,Z1755⟩,⟨Z2631,(R (R Z6024 u52 52) u68 68),Z2631,Z2631⟩,⟨Z3756,(R Z6818 u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4150 u84 84),Z7098,(R u1 Z42 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5036,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6276,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4514,(R Z7515 u99 99),(R u71 Z324 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5153 u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5746 u127 127),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3351,Z6510,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4778 u76 76),(R Z7762 u28 28),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R (R Z5872 u56 56) u120 120) u124 124) u127 127),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3591,(R Z6714 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4917 u84 84) u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1819,(R Z5420 u93 93),Z1819,Z1819⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6064 u28 28),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3823,(R (R Z6849 u68 68) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4258 u90 90) u93 93),(R Z7152 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R Z5058 u84 84),Z1109,Z1109⟩,⟨Z2048,Z5601,Z2048,Z2048⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6378,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4636 u117 117),(R Z7586 u52 52),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1373,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1373,Z1373⟩,⟨Z2313,(R (R Z5776 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3390,(R Z6552 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z649 u93 93),(R Z4807 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1650,(R (R (R Z5338 u90 90) u93 93) u124 124),Z1650,Z1650⟩,⟨(R u121 Z2535 121),(R Z5953 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z6737 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R Z4944 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5463 u127 127),Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z6116,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3868,Z6884,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3978 u76 76) u84 84),(R Z6922 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4975 u93 93) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1936,(R Z5511 u93 93),Z1936,Z1936⟩,⟨(R u57 Z2942 57),Z6182,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z267,(R (R Z4358 u56 56) u120 120),Z7243,Z267⟩,⟨(R u7 Z1145 7),(R Z5096 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R (R Z5699 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),Z6426,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z436,(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z7650 u28 28) u52 52),Z436⟩,⟨Z1461,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2365 62),(R Z5831 u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3489,Z6612,Z3489,Z3489⟩⟩,⟨⟨Z703,(R (R (R Z4856 u56 56) u76 76) u120 120),Z703,Z703⟩,⟨Z1726,(R Z5367 u90 90),Z1726,Z1726⟩,⟨Z2602,(R (R Z5992 u28 28) u68 68),Z2602,Z2602⟩,⟨Z3696,(R Z6794 u68 68),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4076,(R Z7017 u99 99),(R u65 Z30 65)⟩,⟨Z976,(R Z5011 u127 127),Z976,Z976⟩,⟨Z1971,(R Z5543 u93 93),Z1971,Z1971⟩,⟨(R u121 Z2959 121),Z6232,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4415 u93 93) u124 124),(R Z7322 u28 28),(R u7 Z304 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5128 u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2162 u44 44),(R (R Z5729 u56 56) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3321,Z6476,Z3321,Z3321⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4749 u76 76) u124 124),(R Z7736 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1569,(R (R Z5289 u56 56) u120 120),Z1569,Z1569⟩,⟨Z2415,(R (R Z5858 u117 117) u124 124),Z2415,Z2415⟩,⟨Z3547,(R Z6666 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4897 u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1760,Z1760⟩,⟨Z2640,Z6030,Z2640,Z2640⟩,⟨Z3762,(R (R Z6829 u28 28) u68 68),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7121 u99 99),(R u65 Z66 65)⟩,⟨Z1082,(R Z5043 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6350,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4530,(R (R Z7524 u28 28) u99 99),(R u71 Z331 71)⟩,⟨Z1352,(R Z5167 u84 84),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3357,Z6524,Z3357,Z3357⟩⟩,⟨⟨Z609,(R (R Z4784 u76 76) u90 90),(R (R Z7780 u52 52) u99 99),Z609⟩,⟨Z1634,(R Z5321 u90 90),Z1634,Z1634⟩,⟨(R u80 Z2489 80),Z5890,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3608,(R Z6719 u68 68),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z817 1),Z4927,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5427 u93 93) u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2729,(R Z6076 u99 99),Z2729,Z2729⟩,⟨Z3833,(R Z6860 u68 68),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z159,(R Z4294 u90 90),Z7158,Z159⟩,⟨Z1116,(R Z5065 u84 84),Z1116,Z1116⟩,⟨(R Z2055 u56 56),(R Z5615 u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6392,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4646 u127 127),(R Z7591 u28 28),(R u1 Z389 1)⟩,⟨Z1379,(R Z5193 u90 90),Z1379,Z1379⟩,⟨Z2325,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2325,Z2325⟩,⟨Z3425,(R Z6566 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z657,(R (R Z4813 u76 76) u93 93),Z657,Z657⟩,⟨Z1659,(R Z5342 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z5957 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R (R Z6741 u68 68) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z859,(R (R (R Z4949 u56 56) u90 90) u120 120),Z859,Z859⟩,⟨Z1899,(R Z5472 u127 127),Z1899,Z1899⟩,⟨Z2825,Z6128,Z2825,Z2825⟩,⟨Z3876,Z6889,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3994 u76 76) u93 93),(R Z6964 u99 99),(R u1 Z18 1)⟩,⟨Z938,Z4980,Z938,Z938⟩,⟨Z1951,(R (R Z5519 u93 93) u124 124),Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z6192,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z271,(R Z4376 u93 93),(R (R Z7255 u28 28) u52 52),Z271⟩,⟨Z1182,(R (R Z5109 u84 84) u93 93),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5705 u56 56) u120 120) u124 124),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3229,Z6438,Z3229,Z3229⟩⟩,⟨⟨Z453,(R (R (R Z4723 u56 56) u120 120) u124 124),(R Z7680 u52 52),Z453⟩,⟨(R Z1472 u30 30),Z5258,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2380 126),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,Z6626,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,(R (R Z5372 u90 90) u127 127),Z1741,Z1741⟩,⟨Z2610,(R (R Z6002 u68 68) u99 99),Z2610,Z2610⟩,⟨Z3710,(R Z6801 u68 68),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4108 u117 117),(R Z7061 u99 99),(R u65 Z34 65)⟩,⟨Z1032,(R Z5017 u117 117),Z1032,Z1032⟩,⟨Z1975,(R (R Z5549 u93 93) u124 124),Z1975,Z1975⟩,⟨(R u121 Z2963 121),Z6248,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4458 u56 56) u120 120),(R Z7370 u99 99),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),(R Z5138 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,Z5733,Z2171,Z2171⟩,⟨Z3325,Z6492,Z3325,Z3325⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z7743 u28 28),(R Z515 u43 43)⟩,⟨Z1579,(R (R Z5300 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u107 Z2428 107),(R (R Z5862 u124 124) u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3566,(R Z6682 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1768,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1768,Z1768⟩,⟨Z2648,Z6040,Z2648,Z2648⟩,⟨Z3778,(R (R Z6837 u52 52) u68 68),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4208,(R (R Z7130 u28 28) u99 99),(R u65 Z70 65)⟩,⟨Z1089,(R (R Z5048 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u71 Z2018 71),(R (R Z5580 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6360,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4566,Z7541,(R u7 Z337 7)⟩,⟨Z1360,(R Z5172 u84 84),Z1360,Z1360⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R Z5765 u56 56) u120 120),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3375,(R Z6534 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z620,(R (R Z4788 u76 76) u90 90),(R Z7810 u52 52),Z620⟩,⟨Z1639,(R (R Z5326 u90 90) u127 127),Z1639,Z1639⟩,⟨(R u80 Z2495 80),Z5906,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3613,(R Z6723 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z827 1),(R Z4933 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1858 108),Z5433,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2740,Z6092,Z2740,Z2740⟩,⟨Z3858,(R (R Z6866 u68 68) u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4308 u90 90) u124 124),(R Z7178 u28 28),Z163⟩,⟨Z1123,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1123,Z1123⟩,⟨Z2078,(R Z5631 u127 127),Z2078,Z2078⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6402,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4664 u56 56) u120 120),(R Z7596 u28 28),(R u1 Z401 1)⟩,⟨Z1388,(R Z5201 u90 90),Z1388,Z1388⟩,⟨Z2342,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2342,Z2342⟩,⟨Z3434,(R Z6574 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1672 1),(R (R Z5348 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2579,(R Z5962 u68 68),Z2579,Z2579⟩,⟨Z3651,(R (R Z6746 u52 52) u68 68),Z3651,Z3651⟩⟩,⟨⟨Z875,Z4953,Z875,Z875⟩,⟨Z1919,(R Z5490 u117 117),Z1919,Z1919⟩,⟨(R Z2848 u56 56),(R Z6142 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3880,Z6893,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4022 u76 76),(R Z6990 u52 52),(R u65 Z22 65)⟩,⟨Z958,(R Z4989 u124 124),Z958,Z958⟩,⟨Z1957,(R (R Z5530 u93 93) u124 124),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6202,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z291,(R Z4390 u93 93),Z7266,Z291⟩,⟨Z1199,(R (R (R Z5113 u84 84) u93 93) u124 124),Z1199,Z1199⟩,⟨Z2136,Z5711,Z2136,Z2136⟩,⟨(R Z3233 u64 64),Z6450,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z462,(R Z4734 u76 76),(R Z7698 u99 99),Z462⟩,⟨Z1553,(R Z5266 u124 124),Z1553,Z1553⟩,⟨(R u126 Z2388 126),(R Z5842 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z6636 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4881 u76 76) u124 124),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1749,(R (R Z5380 u90 90) u124 124),Z1749,Z1749⟩,⟨Z2625,(R Z6010 u68 68),Z2625,Z2625⟩,⟨Z3735,(R Z6810 u68 68),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4126 u84 84) u90 90),Z7090,(R u1 Z38 1)⟩,⟨Z1049,Z5029,Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6260,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4490,(R Z7499 u52 52),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,(R Z5737 u127 127),Z2187,Z2187⟩,⟨Z3333,Z6500,Z3333,Z3333⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R (R Z7752 u28 28) u52 52) u99 99),(R u107 Z538 107)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2454,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2454,Z2454⟩,⟨Z3572,(R Z6704 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4910 u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1789 u43 43),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2695,Z6056,Z2695,Z2695⟩,⟨Z3789,(R (R Z6842 u28 28) u68 68),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4244 u56 56) u120 120),(R Z7145 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R (R Z5054 u56 56) u120 120) u124 124),Z1103,Z1103⟩,⟨Z2030,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z2030,Z2030⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6368,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4582 u124 124),(R Z7568 u28 28),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2302,(R (R Z5771 u56 56) u120 120),Z2302,Z2302⟩,⟨Z3384,(R (R Z6544 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z629,(R (R (R Z4795 u76 76) u90 90) u117 117),Z629,Z629⟩,⟨Z1643,(R (R Z5332 u90 90) u93 93),Z1643,Z1643⟩,⟨Z2507,Z5934,Z2507,Z2507⟩,⟨Z3618,(R (R Z6729 u52 52) u68 68),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4938 u90 90) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,(R Z5441 u124 124),Z1876,Z1876⟩,⟨(R u62 Z2780 62),Z6100,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3862,(R Z6875 u68 68),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4332,Z7210,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1127,Z1127⟩,⟨(R Z2082 u120 120),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3199 126),(R Z6410 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4682 u56 56) u120 120),(R Z7612 u99 99),(R u65 Z415 65)⟩,⟨Z1392,Z5216,Z1392,Z1392⟩,⟨Z2348,(R Z5819 u117 117),Z2348,Z2348⟩,⟨Z3443,Z6584,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z681 80),(R Z4830 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1694 65),(R Z5352 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u52 52),(R Z5976 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3665,(R Z6753 u68 68),Z3665,Z3665⟩⟩,⟨⟨Z885,(R (R Z4963 u56 56) u120 120),Z885,Z885⟩,⟨(R Z1923 u117 117),(R Z5498 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6151,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨(R Z3895 u76 76),Z6898,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33844 ok33844)
