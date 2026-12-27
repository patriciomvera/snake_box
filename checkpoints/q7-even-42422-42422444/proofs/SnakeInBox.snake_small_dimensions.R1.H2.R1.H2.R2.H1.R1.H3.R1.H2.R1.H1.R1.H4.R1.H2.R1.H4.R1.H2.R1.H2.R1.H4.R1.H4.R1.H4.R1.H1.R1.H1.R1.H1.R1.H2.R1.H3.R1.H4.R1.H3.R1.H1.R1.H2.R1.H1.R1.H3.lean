import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s34485 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026920779659116598) (lf 108857557303318) (lf 90117)) (node (lf 819750800901554310) (lf 981896874993221672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695943) (lf 1116998269160849472) (lf 1695943) (lf 1695943)) (node (lf 3293443) (lf 138002265882672) (lf 3293443) (lf 3293443))) (node (node (lf 7379382255801213173892) (lf 1117004866834595916) (lf 891803991590617126) (lf 7379382255801213173892)) (node (lf 35737416572945) (lf 954875282731925548) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610379350171) (lf 1117012568583372890) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391797) (lf 7305577260705321746440) (lf 3391797) (lf 3391797))) (node (node (lf 14161191059) (lf 1116976278524985368) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 900819989488533558) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808365639) (lf 138001058430984) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539301) (lf 7010429357724455305228) (lf 3539301) (lf 3539301))) (node (node (lf 6375596059) (lf 9150566928849641881624) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 14227947578) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007267) (lf 138002265882646) (lf 2007267) (lf 2007267)) (node (lf 94567328481320) (lf 7231817312605183361044) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1204359) (lf 119856096297018) (lf 765696604954247194) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 119853881704488) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843345) (lf 8265123239698251857992) (lf 1843345) (lf 1843345)) (node (lf 3293453) (lf 1130512370872401982) (lf 3293453) (lf 3293453))) (node (node (lf 5167751181) (lf 1035947770123173978) (lf 108863999901766) (lf 5167751181)) (node (lf 20669939748) (lf 8412697176895033917484) (lf 20669939748) (lf 20669939748)) (node (lf 14832853197) (lf 136353669955704) (lf 14832853197) (lf 14832853197)) (node (lf 3277119) (lf 6272586614173472079880) (lf 3277119) (lf 3277119))) (node (node (lf 10256524826167014998022) (lf 8264961083723387158552) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028272) (lf 8412697182392592056374) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 1103466580496564236) (lf 1892581) (lf 1892581)) (node (lf 3391859) (lf 693631311650439180) (lf 3391859) (lf 3391859))) (node (node (lf 1335331) (lf 864785690750451752) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 125352782102586) (lf 13490512069) (lf 13490512069)) (node (lf 2007253) (lf 1130525562596212762) (lf 2007253) (lf 2007253)) (node (lf 123151745089547) (lf 747678907909849108) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 4630618117) (lf 9329164346) (lf 747687701318516772) (lf 4630618117)) (node (lf 26941055082509) (lf 7527091331768779194412) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364932) (lf 1035937873914544200) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3490077) (lf 134703462678598) (lf 3490077) (lf 3490077))) (node (node (lf 1187975) (lf 1035953267681312868) (lf 1187975) (lf 1187975)) (node (lf 101717107957927) (lf 1116987273641803820) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008928926708908190) (lf 1026943867457142880) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342663) (lf 738665113061720072) (lf 3342663) (lf 3342663))) (node (node (lf 101165338624136) (lf 7379562404179991855128) (lf 101165338624136) (lf 101165338624136)) (node (lf 14161584323) (lf 1116992771199942710) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 137998105427980) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473789) (lf 6272640659568023879692) (lf 3473789) (lf 3473789))) (node (node (lf 1351717) (lf 1008906378532012072) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 8043699256020504772672) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 206716307161176) (lf 134701314867238) (lf 206716307161176) (lf 206716307161176)) (node (lf 94567328596012) (lf 7453340371076686266388) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 73735) (lf 116561655423048) (lf 101166076330020) (lf 73735)) (node (lf 3288719399) (lf 1116987273641410604) (lf 3288719399) (lf 3288719399)) (node (lf 66526426767385) (lf 8412724216084984234060) (lf 66526426767385) (lf 66526426767385)) (node (lf 3457321) (lf 6272523563778688778248) (lf 3457321) (lf 3457321))) (node (node (lf 139277) (lf 8456585227) (lf 139277) (lf 139277)) (node (lf 1116998273120780440) (lf 954868686333149238) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15504007363) (lf 136347898544234) (lf 15504007363) (lf 15504007363)) (node (lf 3342681) (lf 891813890416492552) (lf 3342681) (lf 3342681))) (node (node (lf 221205) (lf 954875281389748248) (lf 221205) (lf 221205)) (node (lf 117111747322053) (lf 1026930672914726970) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826438291503) (lf 1130514567077117972) (lf 69826438291503) (lf 69826438291503)) (node (lf 83572212318232) (lf 909804097925365772) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 1026915284114751620) (lf 116561117970472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980293) (lf 8486484164185122619456) (lf 13758980293) (lf 13758980293)) (node (lf 2007229) (lf 134702523826218) (lf 2007229) (lf 2007229)) (node (lf 1116987274648551468) (lf 84668301131798) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 155659) (lf 1116992772206690358) (lf 828752501724708890) (lf 155659)) (node (lf 8486322024707295297670) (lf 1117004865827602472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 8412634141893413404744) (lf 14966972615) (lf 14966972615)) (node (lf 3449251) (lf 16442572848) (lf 3449251) (lf 3449251))) (node (node (lf 1138699) (lf 119860995645530) (lf 101166478983210) (lf 1138699)) (node (lf 11215908654132681342992) (lf 8486421102795223040044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956933029675162) (lf 123159530258528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522869) (lf 666607519023661064) (lf 3522869) (lf 3522869))) (node (node (lf 1220629) (lf 7379472332187444281368) (lf 1220629) (lf 1220629)) (node (lf 96114251527134608856825886) (lf 8412634131997808754742) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029808136231) (lf 1130512367248523272) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 666609716570521612) (lf 3457383) (lf 3457383))) (node (node (lf 12819095707) (lf 1008889886529028120) (lf 12819095707) (lf 12819095707)) (node (lf 15503794375) (lf 1026940568519524410) (lf 15503794375) (lf 15503794375)) (node (lf 2023651) (lf 16845226006) (lf 2023651) (lf 2023651)) (node (lf 105562176487464) (lf 693635713857699860) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 1335435) (lf 125353654517818) (lf 855785094605422618) (lf 1335435)) (node (lf 783720904639398026) (lf 1035951066443415592) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586579) (lf 9150566955237920948296) (lf 6107586579) (lf 6107586579)) (node (lf 3260687) (lf 1130525565012131902) (lf 3260687) (lf 3260687))) (node (node (lf 918813498284261508) (lf 1117012563684425818) (lf 882809986475393086) (lf 918813498284261508)) (node (lf 1499191) (lf 981879285223211052) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329612) (lf 9150593986731289870426) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3440961) (lf 7305604282303086018568) (lf 3440961) (lf 3440961))) (node (node (lf 1253401) (lf 9150404799263056248856) (lf 1253401) (lf 1253401)) (node (lf 12953567420) (lf 981884782781349942) (lf 12953567420) (lf 12953567420)) (node (lf 1892553) (lf 1130493675819008012) (lf 1892553) (lf 1892553)) (node (lf 3408249) (lf 7305604284502109274124) (lf 3408249) (lf 3408249))) (node (node (lf 3422904355) (lf 981879282806915112) (lf 3422904355) (lf 3422904355)) (node (lf 1646789) (lf 8456585274) (lf 1646789) (lf 1646789)) (node (lf 8121147447) (lf 1103475378200330276) (lf 8121147447) (lf 8121147447)) (node (lf 126452897726504) (lf 7453250299084138692628) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 9463472261) (lf 1008911876090232843) (lf 7453232293481722200100) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 8412535047308448284716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1098999269653250196) (lf 981901280690257996) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3277089) (lf 134703731114058) (lf 3277089) (lf 3277089))) (node (node (lf 1302667) (lf 1117018060974129252) (lf 1302667) (lf 1302667)) (node (lf 1107989974287311026) (lf 900819985864540214) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6510321753) (lf 9150621011627589025888) (lf 6510321753) (lf 6510321753)) (node (lf 3195211) (lf 7305658325498614562824) (lf 3195211) (lf 3195211))) (node (node (lf 12349284488) (lf 8265006119719660945432) (lf 12349284488) (lf 12349284488)) (node (lf 15235342531) (lf 918839882200645690) (lf 15235342531) (lf 15235342531)) (node (lf 109412288167125515646877738) (lf 1103472078591655956) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3383707) (lf 747674509863337996) (lf 3383707) (lf 3383707))) (node (node (lf 55528357437477) (lf 105557411708968) (lf 55528357437477) (lf 55528357437477)) (node (lf 8043708269824413548682) (lf 918839884214009920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056315) (lf 1130507971215212582) (lf 2056315) (lf 2056315)) (node (lf 918828887084204043) (lf 882786896731209748) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1122439) (lf 109958276907015) (lf 891803990382477350) (lf 1122439)) (node (lf 4228243499) (lf 954868685662060588) (lf 4228243499) (lf 4228243499)) (node (lf 12691900407449987383320) (lf 1008918475173527628) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3309867) (lf 7453115184498247565320) (lf 3309867) (lf 3309867))) (node (node (lf 401425) (lf 774702701744554008) (lf 401425) (lf 401425)) (node (lf 32439015923739) (lf 8486367065097252634678) (lf 32439015923739) (lf 32439015923739)) (node (lf 55531981545509) (lf 1130484879457419272) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473755) (lf 882780301137838088) (lf 3473755) (lf 3473755))) (node (node (lf 6241345549) (lf 918817893981454360) (lf 6241345549) (lf 6241345549)) (node (lf 117111747289221) (lf 109959619084346) (lf 117111747289221) (lf 117111747289221)) (node (lf 1007735) (lf 137998642298900) (lf 1007735) (lf 1007735)) (node (lf 116558434197528) (lf 765693303332192276) (lf 116558434197528) (lf 116558434197528))) (node (node (lf 30239724216359) (lf 105560230330408) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832738501) (lf 8412724209487914467392) (lf 14832738501) (lf 14832738501)) (node (lf 69826438225983) (lf 1130514568553513002) (lf 69826438225983) (lf 69826438225983)) (node (lf 100064886734902) (lf 101166075904022) (lf 100064886734902) (lf 100064886734902))))) (node (node (node (node (lf 548883) (lf 105562444922938) (lf 747682203760377882) (lf 548883)) (node (lf 26940786647049) (lf 125358553464872) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101173961) (lf 918844283602698312) (lf 15101173961) (lf 15101173961)) (node (lf 3211529) (lf 134703329247300) (lf 3211529) (lf 3211529))) (node (node (lf 614411) (lf 14227947531) (lf 104459510726704) (lf 614411)) (node (lf 483379) (lf 981901278542774316) (lf 483379) (lf 483379)) (node (lf 6510321755) (lf 125358553514084) (lf 6510321755) (lf 6510321755)) (node (lf 3522871) (lf 74770012094472) (lf 3522871) (lf 3522871))) (node (node (lf 117108257235091) (lf 8412490000317058220056) (lf 117108257235091) (lf 117108257235091)) (node (lf 864796144030826654) (lf 981901279213862966) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012120989734) (lf 137997836812296) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457387) (lf 738667307118805004) (lf 3457387) (lf 3457387))) (node (node (lf 794655) (lf 9150611964845915668504) (lf 794655) (lf 794655)) (node (lf 1646665) (lf 119855223881786) (lf 1646665) (lf 1646665)) (node (lf 2056403) (lf 137999044444186) (lf 2056403) (lf 2056403)) (node (lf 112159514787880) (lf 7453223277486374420500) (lf 112159514787880) (lf 112159514787880)))) (node (node (node (lf 1597603) (lf 9060565050) (lf 855768597501820954) (lf 1597603)) (node (lf 95668988559498) (lf 125351439925288) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 1008916274808094792) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 1103492972534120516) (lf 3211543) (lf 3211543))) (node (node (lf 139275) (lf 1035951066443415563) (lf 999906875724726340) (lf 139275)) (node (lf 34638307581975) (lf 9150593961442522431532) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451359) (lf 9150612001129799385178) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178821) (lf 6272631650169745866760) (lf 3178821) (lf 3178821))) (node (node (lf 1677910025) (lf 918817891968040984) (lf 1677910025) (lf 1677910025)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 16711983305) (lf 134699570036748) (lf 16711983305) (lf 16711983305)) (node (lf 3506553) (lf 6125057699778824273932) (lf 3506553) (lf 3506553))) (node (node (lf 12013838499) (lf 94565113888808) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 8043681241621995257920) (lf 1663051) (lf 1663051)) (node (lf 2040055) (lf 134702523777060) (lf 2040055) (lf 2040055)) (node (lf 7113867275) (lf 882786895388868628) (lf 7113867275) (lf 7113867275)))) (node (node (node (lf 10000375941) (lf 1035933476472012864) (lf 765702102512386084) (lf 10000375941)) (node (lf 103915460010125) (lf 864785690750566444) (lf 103915460010125) (lf 103915460010125)) (node (lf 14899888326) (lf 116561923620940) (lf 14899888326) (lf 14899888326)) (node (lf 3227941) (lf 16442572888) (lf 3227941) (lf 3227941))) (node (node (lf 1433735) (lf 126453166194790) (lf 1433735) (lf 1433735)) (node (lf 106115288719513) (lf 1008906378532044854) (lf 106115288719513) (lf 106115288719513)) (node (lf 1859683) (lf 1117015861346893920) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 765686709349597192) (lf 3457357) (lf 3457357))) (node (node (lf 6107389979) (lf 864774699795087384) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 1026926274868150330) (lf 1613893) (lf 1613893)) (node (lf 7315742765) (lf 134700106907668) (lf 7315742765) (lf 7315742765)) (node (lf 3539327) (lf 891789696731316236) (lf 3539327) (lf 3539327))) (node (node (lf 6778298373) (lf 119852807700520) (lf 6778298373) (lf 6778298373)) (node (lf 981897982089117834) (lf 1008922877649223744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007675) (lf 1130512369261789222) (lf 1007675) (lf 1007675)) (node (lf 1008900880973791243) (lf 909808494495481876) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 40134926016521) (lf 116561923375111) (lf 891813892429758502) (lf 40134926016521)) (node (lf 7449600047) (lf 864785694911365164) (lf 7449600047) (lf 7449600047)) (node (lf 51133398212635) (lf 9150621000632472748108) (lf 51133398212635) (lf 51133398212635)) (node (lf 3457325) (lf 5682263782215928414216) (lf 3457325) (lf 3457325))) (node (node (lf 1204243) (lf 900803493189976088) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 7527172402059630149686) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13134568224772871192612) (lf 1130488177992351752) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3318163) (lf 74774173384712) (lf 3318163) (lf 3318163))) (node (node (lf 1279072873453092876) (lf 1026937273474383896) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 7822338331541218279556) (lf 1026932871938015290) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1007715) (lf 138000118136854) (lf 1007715) (lf 1007715)) (node (lf 1026904286984699928) (lf 909808493555531796) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 88858040197222780681601030) (lf 981894675969933352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 1008911878103760960) (lf 1695823) (lf 1695823)) (node (lf 14093884496544365527102) (lf 138000118693930) (lf 14093884496544365527102) (lf 14093884496544365527102)) (node (lf 900819990360948790) (lf 91265370996758) (lf 900819990360948790) (lf 900819990360948790))))) (node (node (node (node (lf 1138821) (lf 14228185146) (lf 747682207921127450) (lf 1138821)) (node (lf 1400875) (lf 14228111400) (lf 1400875) (lf 1400875)) (node (lf 15101173905) (lf 1035944475950366792) (lf 15101173905) (lf 15101173905)) (node (lf 3326217) (lf 16845832280) (lf 3326217) (lf 3326217))) (node (node (lf 1663115) (lf 136353670062200) (lf 108859033698352) (lf 1663115)) (node (lf 3959840787) (lf 116559776137260) (lf 3959840787) (lf 3959840787)) (node (lf 794717) (lf 1117019165653139558) (lf 794717) (lf 794717)) (node (lf 3473723) (lf 74772696449032) (lf 3473723) (lf 3473723))) (node (node (lf 954846693886673028) (lf 7379517368183718068248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 864796144030826654) (lf 116560447225910) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15503777959) (lf 1103463281961631756) (lf 15503777959) (lf 15503777959)) (node (lf 3309935) (lf 76971719704588) (lf 3309935) (lf 3309935))) (node (node (lf 794689) (lf 83571340296216) (lf 794689) (lf 794689)) (node (lf 48933166948361) (lf 1117015860944044090) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 1130512368456482842) (lf 1728691) (lf 1728691)) (node (lf 119855827861544) (lf 828753600833699860) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 1409359877) (lf 136347495383051) (lf 909811793030365210) (lf 1409359877)) (node (lf 59926672416811) (lf 136347495776296) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728659) (lf 1026930673317609544) (lf 1728659) (lf 1728659)) (node (lf 3326231) (lf 134703328641092) (lf 3326231) (lf 3326231))) (node (node (lf 647199) (lf 1117015862219309152) (lf 647199) (lf 647199)) (node (lf 11437512784544503578646) (lf 9150611975841031946284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321423) (lf 1035947769519194202) (lf 15101321423) (lf 15101321423)) (node (lf 3211591) (lf 7231862342004387381256) (lf 3211591) (lf 3211591))) (node (node (lf 5972893717) (lf 1026904284635545624) (lf 5972893717) (lf 5972893717)) (node (lf 5570617411) (lf 1026920779055136822) (lf 5570617411) (lf 5570617411)) (node (lf 61030211084331) (lf 1130512367516958732) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375485) (lf 7305649320498383061004) (lf 3375485) (lf 3375485))) (node (node (lf 15235080355) (lf 900819985864507432) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 900825485704495168) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023607) (lf 134701180977188) (lf 2023607) (lf 2023607)) (node (lf 8456044555) (lf 81371242823700) (lf 8456044555) (lf 8456044555)))) (node (node (node (lf 13221666949) (lf 1116998270033264704) (lf 909817289648767012) (lf 13221666949)) (node (lf 846771849111306380) (lf 981879282807029804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135254830104774) (lf 8412697194487219961932) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260711) (lf 630578716099051528) (lf 3260711) (lf 3260711))) (node (node (lf 1695919) (lf 126452897923174) (lf 1695919) (lf 1695919)) (node (lf 105565532897432) (lf 1116992771199549494) (lf 105565532897432) (lf 105565532897432)) (node (lf 6913024067) (lf 125352782151780) (lf 6913024067) (lf 6913024067)) (node (lf 3178841) (lf 909801896485978120) (lf 3178841) (lf 3178841))) (node (node (lf 981871590588432522) (lf 8412616101106624823320) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 105561572507706) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826438324327) (lf 1130507970007253012) (lf 69826438324327) (lf 69826438324327)) (node (lf 83571943735320) (lf 101164465717260) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 94569074278532) (lf 136347495383080) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124504285601153092) (lf 1117009268706312256) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 208915397443676) (lf 137999850078246) (lf 208915397443676) (lf 208915397443676)) (node (lf 1035922481355735084) (lf 738675003700232214) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 79791760605864921497911300) (lf 1008918473160097803) (lf 101166210727974) (lf 79791760605864921497911300)) (node (lf 104465350082726) (lf 8412616112101741101100) (lf 104465350082726) (lf 104465350082726)) (node (lf 104576584825608357357961242) (lf 1117004866230616140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244337) (lf 666607514862911496) (lf 3244337) (lf 3244337))) (node (node (lf 1812127763) (lf 1008889885857480728) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 8412616117599299239990) (lf 35738356244535) (lf 35738356244535)) (node (lf 125909316706469) (lf 1130494775062216712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391845) (lf 6124985642184786214924) (lf 3391845) (lf 3391845))) (node (node (lf 516127) (lf 116558434123800) (lf 516127) (lf 516127)) (node (lf 1630279) (lf 119860995244090) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 138001460477974) (lf 679987) (lf 679987)) (node (lf 83571944439832) (lf 6272586620770541846548) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 100617059360931) (lf 109958276907048) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989319) (lf 9150620994035402981440) (lf 6375989319) (lf 6375989319)) (node (lf 3219847) (lf 134703328297008) (lf 3219847) (lf 3219847)) (node (lf 116560447496246) (lf 108863999754262) (lf 116560447496246) (lf 116560447496246)))))) (node (node (node (node (node (lf 155653) (lf 1035927978913873974) (lf 6125057707475405668378) (lf 155653)) (node (lf 1035923583015338118) (lf 1008918473160097832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1827023) (lf 954875284610973768) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 16442392624) (lf 3318163) (lf 3318163))) (node (node (lf 900799099506311300) (lf 1117004865827602443) (lf 909818390100131878) (lf 900799099506311300)) (node (lf 91880723694654925561987088) (lf 8043699245025388494892) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066907) (lf 119860995539034) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 7453151213295266594824) (lf 3424565) (lf 3424565))) (node (node (lf 12013756563) (lf 83571339755544) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705583) (lf 954875283403014198) (lf 69823216705583) (lf 69823216705583)) (node (lf 61029808365607) (lf 1130507969201946632) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359079) (lf 7231790286609372577804) (lf 3359079) (lf 3359079))) (node (node (lf 4228112407) (lf 981868290106933272) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106405347334) (lf 136353669906490) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007251) (lf 16442392598) (lf 2007251) (lf 2007251)) (node (lf 100059182333963) (lf 7305604288900155785236) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 1335431) (lf 123154362794042) (lf 891797393312710682) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1117012562409111592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008919579920498832) (lf 8412697192288196706376) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3162383) (lf 1130514569895690302) (lf 3162383) (lf 3162383))) (node (node (lf 81000834017446539126980612) (lf 1035947767908483083) (lf 111063023157322) (lf 81000834017446539126980612)) (node (lf 20669939732) (lf 8486484153190006341676) (lf 20669939732) (lf 20669939732)) (node (lf 15101305045) (lf 8412724223781565628506) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 693629112627183624) (lf 3350935) (lf 3350935))) (node (node (lf 10256632912558071889926) (lf 8412535036313332006936) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115691421881) (lf 8486484158687564480566) (lf 106115691421881) (lf 106115691421881)) (node (lf 16711999717) (lf 1130488178260787212) (lf 16711999717) (lf 16711999717)) (node (lf 3424627) (lf 828747003226963980) (lf 3424627) (lf 3424627))) (node (node (lf 2617548835) (lf 900814488306286632) (lf 2617548835) (lf 2617548835)) (node (lf 1646791) (lf 1117019159478976570) (lf 1646791) (lf 1646791)) (node (lf 2023543) (lf 137999044952090) (lf 2023543) (lf 2023543)) (node (lf 125353386082344) (lf 747678909386244116) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 2483200005) (lf 900825487650652224) (lf 828753601907441700) (lf 2483200005)) (node (lf 59926672416805) (lf 954863188103839788) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269653364884) (lf 1117002666804592712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3522845) (lf 1130525565549002822) (lf 3522845) (lf 3522845))) (node (node (lf 1302673) (lf 1035953265466703883) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 94566456573996) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 9150612004428334268512) (lf 1843297) (lf 1843297)) (node (lf 3408201) (lf 747672308155727880) (lf 3408201) (lf 3408201))) (node (node (lf 10268868744) (lf 7527136356769936703512) (lf 10268868744) (lf 10268868744)) (node (lf 15235326147) (lf 100064014712886) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 137998641578004) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506557) (lf 828753600296828940) (lf 3506557) (lf 3506557))) (node (node (lf 2751766563) (lf 1026920777309929512) (lf 2751766563) (lf 2751766563)) (node (lf 99740291233317385788735498) (lf 8265060184905422045248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 25233924184) (lf 137999849750566) (lf 25233924184) (lf 25233924184)) (node (lf 864785690750451723) (lf 855765298966937620) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 188423) (lf 1008916276754251848) (lf 90167336173604) (lf 188423)) (node (lf 4228259887) (lf 94566456180780) (lf 4228259887) (lf 4228259887)) (node (lf 1549291054346862616) (lf 8486511192379956658252) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3162411) (lf 630578717843881992) (lf 3162411) (lf 3162411))) (node (node (lf 3288473613) (lf 136348502573176) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261784) (lf 8043645207327418089526) (lf 136352328261784) (lf 136352328261784)) (node (lf 15504007331) (lf 134699302215688) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 101164197281800) (lf 3359067) (lf 3359067))) (node (node (lf 221197) (lf 8043699234030272217112) (lf 221197) (lf 221197)) (node (lf 125908377215173) (lf 1035937872303685690) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503516619794991923246) (lf 134700107235348) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 864774695634010123) (lf 76973196640268) (lf 864774695634010123) (lf 864774695634010123))) (node (node (lf 125355869642884) (lf 981890277923356712) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832738507) (lf 981890278997311552) (lf 14832738507) (lf 14832738507)) (node (lf 1810621) (lf 138001058709546) (lf 1810621) (lf 1810621)) (node (lf 1116987273641295883) (lf 84669777526806) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 286731) (lf 1116992772475125814) (lf 7305649328194964455450) (lf 286731)) (node (lf 26940786663461) (lf 112158642372648) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101190349) (lf 8486421118188385828936) (lf 15101190349) (lf 15101190349)) (node (lf 3547567) (lf 16845226032) (lf 3547567) (lf 3547567))) (node (node (lf 106507) (lf 123159530496096) (lf 108863999754288) (lf 106507)) (node (lf 11215908654132681310224) (lf 918828889097732140) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224362949183415074970) (lf 1117015867118256224) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3359031) (lf 693629111150755848) (lf 3359031) (lf 3359031))) (node (node (lf 172051) (lf 7527046284777389129752) (lf 172051) (lf 172051)) (node (lf 96114251527134608588390430) (lf 918834386655871030) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13208400242012121219142) (lf 1103492968507588616) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359083) (lf 8191020978444014092300) (lf 3359083) (lf 3359083))) (node (node (lf 14966579355) (lf 9150593950447406153752) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 1035947767908483130) (lf 15503777987) (lf 15503777987)) (node (lf 2023635) (lf 1130493676758532122) (lf 2023635) (lf 2023635)) (node (lf 105557411561483) (lf 6125057704176870785044) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 1597579) (lf 126452897726522) (lf 882806692369694746) (lf 1597579)) (node (lf 783720904639398026) (lf 123152416636968) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1522266157645053970) (lf 981894678385999944) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 3293455) (lf 138001460871230) (lf 3293455) (lf 3293455))) (node (node (lf 7527046280383705464964) (lf 119856096591962) (lf 891817185730150462) (lf 7527046280383705464964)) (node (lf 34638307680295) (lf 8412724198492798189612) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 1008926171754922074) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 693629115311538184) (lf 3522881) (lf 3522881))) (node (node (lf 1677910037) (lf 819738703521300504) (lf 1677910037) (lf 1677910037)) (node (lf 12953567416) (lf 8412724203990356328502) (lf 12953567416) (lf 12953567416)) (node (lf 16711999689) (lf 1103473177566429196) (lf 16711999689) (lf 16711999689)) (node (lf 3424633) (lf 7453178237092054122508) (lf 3424633) (lf 3424633))) (node (node (lf 6644129827) (lf 1008900880973791272) (lf 6644129827) (lf 6644129827)) (node (lf 13490495625) (lf 136347898544186) (lf 13490495625) (lf 13490495625)) (node (lf 8523800679) (lf 1130496975964553252) (lf 8523800679) (lf 8523800679)) (node (lf 126450682626059) (lf 765693306419363860) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 10000343173) (lf 1026926277217255488) (lf 747687704002871332) (lf 10000343173)) (node (lf 103915460059301) (lf 819749697295401004) (lf 103915460059301) (lf 103915460059301)) (node (lf 14967005383) (lf 1008922878454530124) (lf 14967005383) (lf 14967005383)) (node (lf 3293473) (lf 138002265997386) (lf 3293473) (lf 3293473))) (node (node (lf 1433739) (lf 1117018059967332363) (lf 1433739) (lf 1433739)) (node (lf 1107986675685277862) (lf 918834384642457654) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1585320401457348696) (lf 1035951068054077536) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293515) (lf 747672310840082440) (lf 3293515) (lf 3293515))) (node (node (lf 101165338624136) (lf 8412580072309605793816) (lf 101165338624136) (lf 101165338624136)) (node (lf 14161633475) (lf 116561117970490) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176132714901618730) (lf 1130493676355878932) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408255) (lf 828755799320117260) (lf 3408255) (lf 3408255))) (node (node (lf 2751766533) (lf 109955995090984) (lf 2751766533) (lf 2751766533)) (node (lf 927853687049044106) (lf 9150503900445091135552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1040507) (lf 1103489671985922086) (lf 1040507) (lf 1040507)) (node (lf 918828891312324652) (lf 882786898207604756) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 1368199) (lf 109960491778120) (lf 91265371078694) (lf 1368199)) (node (lf 7449468971) (lf 8043645201829859950636) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 1026932872340865100) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 630578720528236552) (lf 3326251) (lf 3326251))) (node (node (lf 9731940489) (lf 819738698689347608) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 864791191127326774) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1603340847750594628) (lf 134699301388296) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3490139) (lf 891787498916200456) (lf 3490139) (lf 3490139))) (node (node (lf 172045) (lf 9150503878454858579992) (lf 172045) (lf 172045)) (node (lf 125907840311429) (lf 116561923375162) (lf 125907840311429) (lf 125907840311429)) (node (lf 974947) (lf 137999044263958) (lf 974947) (lf 974947)) (node (lf 116558434230296) (lf 101165002047508) (lf 116558434230296) (lf 116558434230296))) (node (node (lf 56628540153895) (lf 1116998268757737512) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758931085) (lf 8486511185782886891584) (lf 13758931085) (lf 13758931085)) (node (lf 14093884496544902529118) (lf 134701583630378) (lf 14093884496544902529118) (lf 14093884496544902529118)) (node (lf 864791193073483830) (lf 90165859352598) (lf 864791193073483830) (lf 864791193073483830))))) (node (node (node (node (lf 548899) (lf 112159246352442) (lf 828753601236353050) (lf 548899)) (node (lf 1333091880732508196) (lf 126458065109032) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1679561) (lf 981901280421822536) (lf 1679561) (lf 1679561)) (node (lf 3227913) (lf 134703463465030) (lf 3227913) (lf 3227913))) (node (node (lf 1155211) (lf 14228217962) (lf 891820483057057840) (lf 1155211)) (node (lf 417827) (lf 1008922876307046444) (lf 417827) (lf 417827)) (node (lf 6241869901) (lf 1117018066141511780) (lf 6241869901) (lf 6241869901)) (node (lf 3359035) (lf 101164196741128) (lf 3359035) (lf 3359035))) (node (node (lf 117108257235077) (lf 9150359763266782461976) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565935550638) (lf 1008922876978135094) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007367) (lf 1130525561388253192) (lf 15504007367) (lf 15504007367)) (node (lf 3539307) (lf 765688905285681164) (lf 3539307) (lf 3539307))) (node (node (lf 532505) (lf 1026904286380720152) (lf 532505) (lf 532505)) (node (lf 48933166964805) (lf 1026943867054456890) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056371) (lf 138001058578458) (lf 2056371) (lf 2056371)) (node (lf 14227406855) (lf 738671708655091732) (lf 14227406855) (lf 14227406855)))) (node (node (node (lf 7158066364012550996100) (lf 7114014731) (lf 7305793443383040573466) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1117018059967332392) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 9150593976835685220424) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 1130514570298343492) (lf 3227927) (lf 3227927))) (node (node (lf 253963) (lf 123152416636939) (lf 107759522218052) (lf 253963)) (node (lf 65425170161687) (lf 1008900882987483180) (lf 65425170161687) (lf 65425170161687)) (node (lf 12913153249393756454942) (lf 1026940570264436826) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227973) (lf 738665108900970504) (lf 3227973) (lf 3227973))) (node (node (lf 5972893719) (lf 116558433566744) (lf 5972893719) (lf 5972893719)) (node (lf 5033730115) (lf 1008906380545622070) (lf 5033730115) (lf 5033730115)) (node (lf 2040009) (lf 137998104920076) (lf 2040009) (lf 2040009)) (node (lf 3539321) (lf 6272631652368769122316) (lf 3539321) (lf 3539321))) (node (node (lf 15235063971) (lf 1116987273641295912) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 8265042170506912530496) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130743) (lf 138001058660388) (lf 16712130743) (lf 16712130743)) (node (lf 9329000488) (lf 891794094777827348) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 11074117765) (lf 105560230330379) (lf 101166076002340) (lf 11074117765)) (node (lf 103365704237220) (lf 900814488306401324) (lf 103365704237220) (lf 103365704237220)) (node (lf 16510599378) (lf 1117009269511618636) (lf 16510599378) (lf 16510599378)) (node (lf 3162407) (lf 16845226072) (lf 3162407) (lf 3162407))) (node (node (lf 1695879) (lf 1117019160485757030) (lf 1695879) (lf 1695879)) (node (lf 136902151184567) (lf 1026920777309962294) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 9150621013826612281444) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 101164196954120) (lf 3490125) (lf 3490125))) (node (node (lf 50031738740763) (lf 7527172385566955733016) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 1035933474257109050) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693645) (lf 137998641790996) (lf 7315693645) (lf 7315693645)) (node (lf 83571943604235) (lf 76971719917580) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 88255274378863047984037892) (lf 123151745237032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 1026937276158738496) (lf 1679437) (lf 1679437)) (node (lf 2056411) (lf 1130514568285077542) (lf 2056411) (lf 2056411)) (node (lf 1026915282100977708) (lf 909808495971876884) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 40134926082057) (lf 116561923375115) (lf 909828290939273254) (lf 40134926082057)) (node (lf 11745452199) (lf 7527172396562072010796) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 1035940072937799756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 6051198663690790535176) (lf 3522861) (lf 3522861))) (node (node (lf 1543675923) (lf 918817891967893528) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 954873084379725878) (lf 12953559213) (lf 12953559213)) (node (lf 1603340847750348836) (lf 1103472077786349576) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3440993) (lf 666609712141336588) (lf 3440993) (lf 3440993))) (node (node (lf 1302559) (lf 1035944472729141272) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 112157300195386) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007667) (lf 16844718102) (lf 1007667) (lf 1007667)) (node (lf 1035911486239457304) (lf 81369766215700) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 88859811084653856798556166) (lf 1008916274136809512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1026926275271098432) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 16443179056) (lf 3162371) (lf 3162371)) (node (lf 918834388602028086) (lf 93461709930518) (lf 918834388602028086) (lf 918834388602028086))))) (node (node (node (node (lf 1204357) (lf 14227554315) (lf 765696602269892634) (lf 1204357)) (node (lf 58827831877675) (lf 1008926169741606952) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679505) (lf 116561655185480) (lf 1679505) (lf 1679505)) (node (lf 3178765) (lf 138003608961118) (lf 3178765) (lf 3178765))) (node (node (lf 1155085) (lf 14228111371) (lf 104465953390654) (lf 1155085)) (node (lf 12282388643) (lf 1117009267364134956) (lf 12282388643) (lf 12282388643)) (node (lf 761933) (lf 126458065305702) (lf 761933) (lf 761933)) (node (lf 3506491) (lf 74774172844040) (lf 3506491) (lf 3506491))) (node (node (lf 116558232961156) (lf 7527091320773662916632) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015575691422) (lf 1117009268035223606) (lf 105015575691422) (lf 105015575691422)) (node (lf 127008828350631) (lf 1130484879725854732) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342703) (lf 6051225687487578062860) (lf 3342703) (lf 3342703))) (node (node (lf 4362280977) (lf 1116976278928293912) (lf 4362280977) (lf 4362280977)) (node (lf 1477229061188665412) (lf 123153758814266) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 9224480056518695862450) (lf 1130514567479771162) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 119852807553035) (lf 7231871355800711905300) (lf 119852807553035) (lf 119852807553035)))) (node (node (node (lf 2483101701) (lf 136348770959418) (lf 909811794506760218) (lf 2483101701)) (node (lf 24741897609229) (lf 8456585256) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 9150611991234194735176) (lf 14698569923) (lf 14698569923)) (node (lf 3195163) (lf 138001863524420) (lf 3195163) (lf 3195163))) (node (node (lf 647215) (lf 123153758814215) (lf 647215) (lf 647215)) (node (lf 11437512780695877238806) (lf 1026915281496997932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321375) (lf 1117012562409242714) (lf 15101321375) (lf 15101321375)) (node (lf 3227975) (lf 7305649318299359805448) (lf 3227975) (lf 3227975))) (node (node (lf 48929945329673) (lf 83569997725720) (lf 48929945329673) (lf 48929945329673)) (node (lf 97322144410151951708749891) (lf 1035927976967716918) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 59930565173323) (lf 1130514566540247052) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391869) (lf 7453223273088327909388) (lf 3391869) (lf 3391869))) (node (node (lf 12013887651) (lf 918834384642424872) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 9150485886046581620800) (lf 58829979607107) (lf 58829979607107)) (node (lf 2039929) (lf 1130525563267301412) (lf 2039929) (lf 2039929)) (node (lf 819749693805658123) (lf 882806691967041556) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 13221798021) (lf 105562176995392) (lf 90165859450916) (lf 13221798021)) (node (lf 103365704188044) (lf 1008900880973905964) (lf 103365704188044) (lf 103365704188044)) (node (lf 66526963769417) (lf 8486484170782192386124) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 5682227753418909384712) (lf 3309863) (lf 3309863))) (node (node (lf 7600842271574581133446) (lf 126452293746699) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 100064014319670) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 1117018060370149476) (lf 15504023779) (lf 15504023779)) (node (lf 3211609) (lf 74772696662024) (lf 3211609) (lf 3211609))) (node (node (lf 119857371897994) (lf 900803495471939608) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747289283) (lf 116561654906938) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076833871) (lf 1103489670777962516) (lf 61030076833871) (lf 61030076833871)) (node (lf 83565568262155) (lf 7305766414088694906892) (lf 83565568262155) (lf 83565568262155))) (node (node (lf 125355869642914) (lf 8456192040) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285601153036) (lf 116561118478400) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056413) (lf 1130525563401519142) (lf 2056413) (lf 2056413)) (node (lf 94567060553772) (lf 101165404733462) (lf 94567060553772) (lf 94567060553772)))) (node (node (node (lf 79791760605869320014209030) (lf 1035940073541779532) (lf 855775194571587622) (lf 79791760605869320014209030)) (node (lf 35737416622121) (lf 900814490588217388) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825608357357895706) (lf 1008926177526284378) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260721) (lf 828743704423596040) (lf 3260721) (lf 3260721))) (node (node (lf 5570224147) (lf 1026904284635398168) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956091) (lf 8486403093894271664182) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369543845) (lf 1130496974085505032) (lf 15369543845) (lf 15369543845)) (node (lf 3424613) (lf 6272559594774731063308) (lf 3424613) (lf 3424613))) (node (node (lf 778271) (lf 8265123213309972791320) (lf 778271) (lf 778271)) (node (lf 56629748359235) (lf 123159530176570) (lf 56629748359235) (lf 56629748359235)) (node (lf 13651140118577370775602) (lf 134703328296982) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 94560953106439) (lf 693635709696950292) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 127005338427555) (lf 1117002666804314152) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731143) (lf 1035933475868033088) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 138001863180336) (lf 3227907) (lf 3227907)) (node (lf 981884783653765174) (lf 12348751894) (lf 981884783653765174) (lf 981884783653765174)))))) (node (node (node (node (node (lf 286725) (lf 100062672109579) (lf 6272631660065350516762) (lf 286725)) (node (lf 1035927981061849222) (lf 1026932871938015272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 8043699260418551283784) (lf 13893198023) (lf 13893198023)) (node (lf 3326211) (lf 16845045808) (lf 3326211) (lf 3326211))) (node (node (lf 900803497552822404) (lf 1117004867103031372) (lf 91266847801382) (lf 900803497552822404)) (node (lf 11215908654132681343016) (lf 8265060173910305767468) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122610245001371) (lf 1026943874570682464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 666607517547266056) (lf 3473717) (lf 3473717))) (node (node (lf 14161240211) (lf 774702702684110872) (lf 14161240211) (lf 14161240211)) (node (lf 69823216672799) (lf 8043699250522946633782) (lf 69823216672799) (lf 69823216672799)) (node (lf 65428391780423) (lf 1103489669972656136) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408231) (lf 7305577262904345001996) (lf 3408231) (lf 3408231))) (node (node (lf 6375596055) (lf 8412724187497681911832) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 14228111418) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007219) (lf 16845045782) (lf 2007219) (lf 2007219)) (node (lf 9060171816) (lf 7453178241490100633620) (lf 9060171816) (lf 9060171816)))) (node (node (node (lf 1597575) (lf 123154631229498) (lf 84668301312026) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 119855223881768) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 8486484168583169130568) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 134702925807678) (lf 3211535) (lf 3211535))) (node (node (lf 112711552835717) (lf 119856096428122) (lf 12348932184) (lf 112711552835717)) (node (lf 169328146415636) (lf 981879283881033772) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101305037) (lf 8486511200076538052698) (lf 15101305037) (lf 15101305037)) (node (lf 3375425) (lf 828747002958528520) (lf 3375425) (lf 3375425))) (node (node (lf 10256632915856673923078) (lf 8486322012608304431128) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115624304824) (lf 981884781439172662) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504023753) (lf 1103472078054785036) (lf 15504023753) (lf 15504023753)) (node (lf 3252619) (lf 7010456379322219577356) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 918828887084204072) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 126452293746746) (lf 13490512009) (lf 13490512009)) (node (lf 8523817079) (lf 1103473179177041956) (lf 8523817079) (lf 8523817079)) (node (lf 125351036780555) (lf 765693303735009300) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 4630683653) (lf 116561117970439) (lf 7010510435711887654948) (lf 4630683653)) (node (lf 11068262641749675245580) (lf 8043600165833586163756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1098995421161226388) (lf 109959619362888) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178785) (lf 134703462858822) (lf 3178785) (lf 3178785))) (node (node (lf 1433745) (lf 125351439925259) (lf 1433745) (lf 1433745)) (node (lf 135802505339063) (lf 1116987274044571692) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338141) (lf 1026943868799320160) (lf 6510338141) (lf 6510338141)) (node (lf 3457353) (lf 828753600028393480) (lf 3457353) (lf 3457353))) (node (node (lf 12349284500) (lf 954868684319883288) (lf 12349284500) (lf 12349284500)) (node (lf 13624729795) (lf 1116992771602710582) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261609034) (lf 1103466581033435156) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539325) (lf 7305658327697637818380) (lf 3539325) (lf 3539325))) (node (node (lf 6778298403) (lf 1035927976698888232) (lf 6778298403) (lf 6778298403)) (node (lf 120410416455883) (lf 8412634137495366893632) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130745) (lf 134702523793446) (lf 16712130745) (lf 16712130745)) (node (lf 900814488306286599) (lf 7305793440084505690132) (lf 900814488306286599) (lf 900814488306286599)))) (node (node (node (lf 319495) (lf 1026930675263766600) (lf 828755801064947750) (lf 319495)) (node (lf 7449485359) (lf 7379562415175108132908) (lf 7449485359) (lf 7449485359)) (node (lf 1549304248956297240) (lf 1008918473831350348) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3195179) (lf 7231754255613330292744) (lf 3195179) (lf 3195179))) (node (node (lf 139273) (lf 136347898544139) (lf 139273) (lf 139273)) (node (lf 34638576115739) (lf 8265006136212335362102) (lf 34638576115739) (lf 34638576115739)) (node (lf 1035953273856082082) (lf 1130480481410842632) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391835) (lf 7305793433487435923464) (lf 3391835) (lf 3391835))) (node (node (lf 761883) (lf 8265060162915189489688) (lf 761883) (lf 761883)) (node (lf 117111478853765) (lf 109958276907066) (lf 117111478853765) (lf 117111478853765)) (node (lf 13503584176538449985582) (lf 137998642118676) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 900803497418096664) (lf 693635708220522516) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 1368103) (lf 1008911876090232872) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 9150566950839874437184) (lf 13758980237) (lf 13758980237)) (node (lf 137455329837244) (lf 1130507971483648042) (lf 137455329837244) (lf 137455329837244)) (node (lf 1116987274916986924) (lf 765702099425329174) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 548875) (lf 105562176487482) (lf 738675007189975066) (lf 548875)) (node (lf 22542605918217) (lf 119860995244072) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695949) (lf 918844282260521032) (lf 1695949) (lf 1695949)) (node (lf 3383707) (lf 134702926594110) (lf 3383707) (lf 3383707))) (node (node (lf 221195) (lf 123159530528864) (lf 12348751920) (lf 221195)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 123159530422368) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408183) (lf 738665108095549448) (lf 3408183) (lf 3408183))) (node (node (lf 204821) (lf 954857689203441688) (lf 204821) (lf 204821)) (node (lf 106115691372719) (lf 9150503894947532996662) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219110) (lf 1130514566271811592) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391851) (lf 666609718046916620) (lf 3391851) (lf 3391851))) (node (node (lf 14966841503) (lf 1008889887871205400) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 119853881704506) (lf 15503843527) (lf 15503843527)) (node (lf 2023603) (lf 1130494776270176282) (lf 2023603) (lf 2023603)) (node (lf 109960223064104) (lf 6272631656766815633428) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 1335443) (lf 126450682773515) (lf 101165405241370) (lf 1335443)) (node (lf 95669055742090) (lf 1117015860944044072) (lf 95669055742090) (lf 95669055742090)) (node (lf 1745107) (lf 8412724213885960978504) (lf 1745107) (lf 1745107)) (node (lf 3326223) (lf 1103490773510832196) (lf 3326223) (lf 3326223))) (node (node (lf 918828891648401546) (lf 1026943869403299936) (lf 891820484265033796) (lf 918828891648401546)) (node (lf 34638307680279) (lf 8486511174787770613804) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825498701915) (lf 8486529214475047567450) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 693629116787933192) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 864774695634288664) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953551032) (lf 8486511180285328752694) (lf 12953551032) (lf 12953551032)) (node (lf 2040037) (lf 1130494775330652172) (lf 2040037) (lf 2040037)) (node (lf 3449251) (lf 693631314334793740) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 1026915279751708712) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 7527172407557188288576) (lf 13490495625) (lf 13490495625)) (node (lf 8523800631) (lf 134701180649508) (lf 8523800631) (lf 8523800631)) (node (lf 7113867271) (lf 101165002260500) (lf 7113867271) (lf 7113867271)))) (node (node (node (lf 11074084997) (lf 1026926274868150283) (lf 7010528450110397169700) (lf 11074084997)) (node (lf 95119232770189) (lf 9150404810258172526636) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577716423) (lf 1026937276964044876) (lf 16577716423) (lf 16577716423)) (node (lf 3178789) (lf 1130525565817438282) (lf 3178789) (lf 3178789))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 1107989974287311014) (lf 116560446832694) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101321437) (lf 1117015860944126048) (lf 15101321437) (lf 15101321437)) (node (lf 3342667) (lf 747672312316477448) (lf 3342667) (lf 3342667))) (node (node (lf 1269787) (lf 864774698452910104) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 981890277923356730) (lf 15235375299) (lf 15235375299)) (node (lf 7315742821) (lf 1103473178103300116) (lf 7315742821) (lf 7315742821)) (node (lf 3441023) (lf 7305676342096147333132) (lf 3441023) (lf 3441023))) (node (node (lf 6778331173) (lf 112155286781992) (lf 6778331173) (lf 6778331173)) (node (lf 981897982156300426) (lf 918839885556187200) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007723) (lf 1130511269750145062) (lf 1007723) (lf 1007723)) (node (lf 116559776407596) (lf 891794095985967124) (lf 116559776407596) (lf 116559776407596)))) (node (node (node (lf 1630343) (lf 1117002667811340360) (lf 855785095410728998) (lf 1630343)) (node (lf 4228243495) (lf 8412580083304722071596) (lf 4228243495) (lf 4228243495)) (node (lf 51133398278219) (lf 9150611993433217990732) (lf 51133398278219) (lf 51133398278219)) (node (lf 3391789) (lf 630578722004631560) (lf 3391789) (lf 3391789))) (node (node (lf 1187981) (lf 83566776352792) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909018) (lf 9150449851752004452406) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1603340847750594596) (lf 137997836271624) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3539291) (lf 909801897425715208) (lf 3539291) (lf 3539291))) (node (node (lf 761877) (lf 981901277200597016) (lf 761877) (lf 761877)) (node (lf 125908377182341) (lf 981896874993221690) (lf 125908377182341) (lf 125908377182341)) (node (lf 974931) (lf 137999715434518) (lf 974931) (lf 974931)) (node (lf 981868290979348504) (lf 855765297221779476) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 56628540137507) (lf 918844280247222312) (lf 56628540137507) (lf 56628540137507)) (node (lf 14832738445) (lf 1008911876761583680) (lf 14832738445) (lf 14832738445)) (node (lf 14093884496544902529086) (lf 138000118513706) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 864791188308672523) (lf 91262686642198) (lf 864791188308672523) (lf 864791188308672523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286781963) (lf 7305658335394219212826) (lf 77978150488493595035746308)) (node (lf 1333088032240467976) (lf 14227947560) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13758963857) (lf 1008922878186094664) (lf 13758963857) (lf 13758963857)) (node (lf 3260681) (lf 138002266783818) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 136353670029432) (lf 107758045659184) (lf 1269899)) (node (lf 417811) (lf 1026937274816561196) (lf 417811) (lf 417811)) (node (lf 761947) (lf 125358553677924) (lf 761947) (lf 761947)) (node (lf 3391803) (lf 882780298318888968) (lf 3391803) (lf 3391803))) (node (node (lf 83572884127876) (lf 774702707247513624) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565935550622) (lf 1026937275487649846) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007335) (lf 134699302109192) (lf 15504007335) (lf 15504007335)) (node (lf 3162479) (lf 76969035350028) (lf 3162479) (lf 3162479))) (node (node (lf 794649) (lf 9150620972045170425880) (lf 794649) (lf 794649)) (node (lf 40136939708425) (lf 1035951066443415610) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 1130507970409906202) (lf 1859795) (lf 1859795)) (node (lf 14228185128) (lf 6272640663966070390804) (lf 14228185128) (lf 14228185128)))) (node (node (node (lf 1089541) (lf 9329000506) (lf 7453376403172240179226) (lf 1089541)) (node (lf 26941055131685) (lf 125352782102568) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794259) (lf 1008916276150272072) (lf 1794259) (lf 1794259)) (node (lf 3277079) (lf 134703328460868) (lf 3277079) (lf 3277079))) (node (node (lf 385035) (lf 1117015861950873696) (lf 999907975236354118) (lf 385035)) (node (lf 11437260579116744491030) (lf 8486529189186280128556) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101321435) (lf 1035947768177016922) (lf 15101321435) (lf 15101321435)) (node (lf 3342661) (lf 828752500516749320) (lf 3342661) (lf 3342661))) (node (node (lf 48929945346057) (lf 981868287690752024) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570601027) (lf 1026920777712959542) (lf 5570601027) (lf 5570601027)) (node (lf 136354878750920) (lf 1130507969470382092) (lf 136354878750920) (lf 136354878750920)) (node (lf 3187075) (lf 828752500785184780) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 94566456066088) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 8412616123096857378880) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023655) (lf 1103489671851704356) (lf 2023655) (lf 2023655)) (node (lf 136348502523944) (lf 909808493555744788) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 13221601413) (lf 1116998269764829248) (lf 855774093315014692) (lf 13221601413)) (node (lf 95119165653132) (lf 918828887084318764) (lf 95119165653132) (lf 95119165653132)) (node (lf 16510501062) (lf 116561923784780) (lf 16510501062) (lf 16510501062)) (node (lf 3211559) (lf 138003608354910) (lf 3211559) (lf 3211559))) (node (node (lf 1433759) (lf 1117019159478976523) (lf 1433759) (lf 1433759)) (node (lf 136901614297241) (lf 1035927976698921014) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181475939) (lf 1035953267077333092) (lf 7181475939) (lf 7181475939)) (node (lf 3277139) (lf 882780298319101960) (lf 3277139) (lf 3277139))) (node (node (lf 85232590957989897410068490) (lf 954873082366459928) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530236715013) (lf 105560230330426) (lf 55530236715013) (lf 55530236715013)) (node (lf 7315693613) (lf 134702523645972) (lf 7315693613) (lf 7315693613)) (node (lf 9060024331) (lf 855785093665898508) (lf 9060024331) (lf 9060024331))) (node (node (lf 125905692565667) (lf 125351036928040) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1035944475413495872) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007725) (lf 134701315194918) (lf 1007725) (lf 1007725)) (node (lf 1026915279751708683) (lf 999880487445659668) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 79790579942186610048679940) (lf 116561923891276) (lf 101166210547750) (lf 79790579942186610048679940)) (node (lf 12819226795) (lf 954873083708637228) (lf 12819226795) (lf 12819226795)) (node (lf 50033349713947) (lf 1117004865827848268) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 6124985639985762959368) (lf 3178801) (lf 3178801))) (node (node (lf 1812111379) (lf 116558433419288) (lf 1812111379) (lf 1812111379)) (node (lf 12886450348) (lf 8043681236124437119030) (lf 12886450348) (lf 12886450348)) (node (lf 15369789637) (lf 1130493675550572552) (lf 15369789637) (lf 15369789637)) (node (lf 3490145) (lf 5682263784414951669772) (lf 3490145) (lf 3490145))) (node (node (lf 253979) (lf 116558433959960) (lf 253979) (lf 253979)) (node (lf 8412670170696942895236) (lf 1117004865827602490) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811091) (lf 16443179030) (lf 811091) (lf 811091)) (node (lf 83569997447179) (lf 81371242610708) (lf 83569997447179) (lf 83569997447179))) (node (node (lf 88859811120685952419553286) (lf 1026930672914726952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 9150611986836148224064) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 16845832240) (lf 3187075) (lf 3187075)) (node (lf 918834388870463542) (lf 108856349163542) (lf 918834388870463542) (lf 918834388870463542))))) (node (node (node (node (lf 1335429) (lf 14228217914) (lf 828755800259641370) (lf 1335429)) (node (lf 58827831894059) (lf 1026940568519524392) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843401) (lf 1117009269243183176) (lf 1843401) (lf 1843401)) (node (lf 3195149) (lf 16845832302) (lf 3195149) (lf 3195149))) (node (node (lf 5167521805) (lf 14228217982) (lf 891820490707484740) (lf 5167521805)) (node (lf 12282388627) (lf 116559776301100) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 136353669906538) (lf 15101305051) (lf 15101305051)) (node (lf 3522875) (lf 6051225685288554807304) (lf 3522875) (lf 3522875))) (node (node (lf 116558434312324) (lf 954863186761662488) (lf 116558434312324) (lf 116558434312324)) (node (lf 1581121) (lf 116560447389750) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 134699569823756) (lf 135805189808295) (lf 135805189808295)) (node (lf 3482023) (lf 6125012663782550487052) (lf 3482023) (lf 3482023))) (node (node (lf 6510092313) (lf 819749693805658152) (lf 6510092313) (lf 6510092313)) (node (lf 1477229061188648968) (lf 125351439925306) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2040053) (lf 134700509888538) (lf 2040053) (lf 2040053)) (node (lf 119856096297000) (lf 7305658332095684329492) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 4630585349) (lf 9060728890) (lf 84669778034714) (lf 4630585349)) (node (lf 59926403964965) (lf 136347898544168) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112149942421) (lf 1026930674659786824) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440925) (lf 1103492972668338246) (lf 3440925) (lf 3440925))) (node (node (lf 81605370723245044590002182) (lf 123154363039840) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503480342) (lf 9150620983040286703660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967070927) (lf 119855224012890) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 7453223270889304653832) (lf 3260743) (lf 3260743))) (node (node (lf 5972893705) (lf 1116976278525132824) (lf 5972893705) (lf 5972893705)) (node (lf 13356277955) (lf 9150620988537844842550) (lf 13356277955) (lf 13356277955)) (node (lf 59930565173291) (lf 134699570364428) (lf 59930565173291) (lf 59930565173291)) (node (lf 3416479) (lf 738667310608580620) (lf 3416479) (lf 3416479))) (node (node (lf 15235113123) (lf 116560446799912) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 900825487046672448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 206716307161176) (lf 137999716040740) (lf 206716307161176) (lf 206716307161176)) (node (lf 819749699509993516) (lf 101165002588180) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 7231862348606289805445) (lf 105561572507659) (lf 855785095276511268) (lf 7231862348606289805445)) (node (lf 1433647) (lf 1026915279751823404) (lf 1433647) (lf 1433647)) (node (lf 53332287234073) (lf 9150566957436944203852) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326247) (lf 6051162634893771505672) (lf 3326247) (lf 3326247))) (node (node (lf 1187857) (lf 136347495776267) (lf 1187857) (lf 1187857)) (node (lf 1116998273120780440) (lf 7379562420672666271798) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15369789635) (lf 1117019159479009382) (lf 15369789635) (lf 15369789635)) (node (lf 3227993) (lf 74774173057032) (lf 3227993) (lf 3227993))) (node (node (lf 119857170497674) (lf 9150485864056349065240) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840311491) (lf 981894675969933370) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324303) (lf 882786899080019988) (lf 69826438324303) (lf 69826438324303)) (node (lf 774702701744422923) (lf 855760900920426508) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 1026915284114751620) (lf 900825483422728232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 8265123235300205346880) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056381) (lf 137999850258470) (lf 2056381) (lf 2056381)) (node (lf 94565113888779) (lf 855768595756695574) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 110511187435657) (lf 1035940071326973963) (lf 7305793449980110340134) (lf 110511187435657)) (node (lf 35737416605737) (lf 9150485875051465343020) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584816600607743361050) (lf 1026940576035799130) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309873) (lf 7010429355525432049672) (lf 3309873) (lf 3309873))) (node (node (lf 10403094675) (lf 1035911484024356888) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 900819988146356278) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099004218327990436) (lf 134699301601288) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457381) (lf 666609713886167052) (lf 3457381) (lf 3457381))) (node (node (lf 2080595991) (lf 8412697165899917639704) (lf 2080595991) (lf 2080595991)) (node (lf 56630151028807) (lf 125358553464890) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023669) (lf 134703462531094) (lf 2023669) (lf 2023669)) (node (lf 94567060045864) (lf 828747003763834900) (lf 94567060045864) (lf 94567060045864))) (node (node (lf 127005875298467) (lf 109959619084328) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1116998268758081600) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 134703462531120) (lf 3252619) (lf 3252619)) (node (lf 1008906381149601846) (lf 891820483057057814) (lf 1008906381149601846) (lf 1008906381149601846)))))) (node (node (node (node (node (lf 548869) (lf 100064887128118) (lf 738675004505620506) (lf 548869)) (node (lf 1035927981531652230) (lf 112157300195368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 8265060189303468556360) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 138003608223792) (lf 3350935) (lf 3350935))) (node (node (lf 900803498022609030) (lf 119860995612762) (lf 93464394334250) (lf 900803498022609030)) (node (lf 11215841098488869093392) (lf 8412634126500250615852) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956933029675210) (lf 1035951073825439840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506485) (lf 8191020976244990836744) (lf 3506485) (lf 3506485))) (node (node (lf 945853788618653843) (lf 7084324427007554584600) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 96111964126363120197550110) (lf 8265060179407863906358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65428391780391) (lf 1130511267736879112) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424615) (lf 7453151215494289850380) (lf 3424615) (lf 3424615))) (node (node (lf 6375858207) (lf 8486511163792654336024) (lf 6375858207) (lf 6375858207)) (node (lf 13490512067) (lf 1008926169741606970) (lf 13490512067) (lf 13490512067)) (node (lf 2056439) (lf 138003608223766) (lf 2056439) (lf 2056439)) (node (lf 9328607272) (lf 693635712381304852) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 1204363) (lf 125351036928011) (lf 84669777707034) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 1026943867054456872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586627) (lf 981894677043822664) (lf 6107586627) (lf 6107586627)) (node (lf 3244303) (lf 138001460691006) (lf 3244303) (lf 3244303))) (node (node (lf 774698310208405636) (lf 1117012562409111563) (lf 7305793463174249873470) (lf 774698310208405636)) (node (lf 20669825044) (lf 9150566939844758159404) (lf 20669825044) (lf 20669825044)) (node (lf 14832804045) (lf 1008926170412744794) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 7010456377123196321800) (lf 3408193) (lf 3408193))) (node (node (lf 10256632915856606773254) (lf 819738702179123224) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115624304824) (lf 9150566945342316298294) (lf 106115624304824) (lf 106115624304824)) (node (lf 2040039) (lf 738667312957390860) (lf 2040039) (lf 2040039)) (node (lf 3375481) (lf 7231817308207136849932) (lf 3375481) (lf 3375481))) (node (node (lf 2886000675) (lf 116559775629352) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 136347495776314) (lf 13490512009) (lf 13490512009)) (node (lf 8121147495) (lf 1130494776941264932) (lf 8121147495) (lf 8121147495)) (node (lf 125353654517800) (lf 7231889370199221420052) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 4630814725) (lf 116561117970443) (lf 7305658340891777351716) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 8264961094718503436332) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002017000365523092) (lf 1117002667207360584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244321) (lf 138001997742150) (lf 3244321) (lf 3244321))) (node (node (lf 1695889) (lf 125353654567012) (lf 1695889) (lf 1695889)) (node (lf 855785096552530086) (lf 864791188308705334) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6510338137) (lf 1035951066711900256) (lf 6510338137) (lf 6510338137)) (node (lf 3490121) (lf 7231871349203642138632) (lf 3490121) (lf 3490121))) (node (node (lf 101165338624136) (lf 8043645190834743672856) (lf 101165338624136) (lf 101165338624136)) (node (lf 14161600707) (lf 900825483422728250) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133265261609002) (lf 1130488178797658132) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359103) (lf 7453232280287582666764) (lf 3359103) (lf 3359103))) (node (node (lf 3020234789) (lf 100062672109608) (lf 3020234789) (lf 3020234789)) (node (lf 120410282221763) (lf 8486421113790339317824) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905708437688) (lf 138001058676774) (lf 136905708437688) (lf 136905708437688)) (node (lf 900814492534374444) (lf 7453367392674450538516) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 581639) (lf 1035937874518523976) (lf 101166210220070) (lf 581639)) (node (lf 3154468903) (lf 7527136367765052981292) (lf 3154468903) (lf 3154468903)) (node (lf 1549304248486395928) (lf 9150593979034708475980) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3244331) (lf 7305541231908302716936) (lf 3244331) (lf 3244331))) (node (node (lf 3288473609) (lf 136348771008632) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 8412580088802280210486) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 1103463281693196296) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 882780299661443080) (lf 3440987) (lf 3440987))) (node (node (lf 1812111373) (lf 8412634115505134338072) (lf 1812111373) (lf 1812111373)) (node (lf 125908377247941) (lf 1117002666804314170) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503584176538181550126) (lf 1130525562193559572) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 918817895927611416) (lf 747678904554274836) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 30239321546787) (lf 1026926274868150312) (lf 30239321546787) (lf 30239321546787)) (node (lf 112713566560397) (lf 981890280339488832) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826975227967) (lf 1130512369530224682) (lf 69826975227967) (lf 69826975227967)) (node (lf 94567329153068) (lf 90163174998038) (lf 94567329153068) (lf 94567329153068))))) (node (node (node (node (lf 286739) (lf 105557411708939) (lf 6272640667264605274138) (lf 286739)) (node (lf 26940786663433) (lf 123159530176552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843407) (lf 9150503904843137646664) (lf 1843407) (lf 1843407)) (node (lf 3178761) (lf 138001461477438) (lf 3178761) (lf 3178761))) (node (node (lf 352267) (lf 126458065109003) (lf 891817184522125360) (lf 352267)) (node (lf 450611) (lf 918828890439909420) (lf 450611) (lf 450611)) (node (lf 1810525) (lf 1035953272848695396) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 747672307484508168) (lf 3424567) (lf 3424567))) (node (node (lf 172037) (lf 8043555118842196099096) (lf 172037) (lf 172037)) (node (lf 106115691372703) (lf 918834387998048310) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400238163494748198) (lf 134699301928968) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441003) (lf 693631310174011404) (lf 3441003) (lf 3441003))) (node (node (lf 532511) (lf 1026904285038542872) (lf 532511) (lf 532511)) (node (lf 8486430125394151096454) (lf 1117012562409111610) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056419) (lf 1130496975293464602) (lf 2056419) (lf 2056419)) (node (lf 112159246352424) (lf 738671705970737172) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 1597587) (lf 126453166161978) (lf 7305766421785276301338) (lf 1597587)) (node (lf 94569476931722) (lf 123153758814248) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698586323) (lf 8486511190180933402696) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 1130512371275055172) (lf 3162391) (lf 3162391))) (node (node (lf 918828891447050372) (lf 1035951068658057312) (lf 8191246189211708604484) (lf 918828891447050372)) (node (lf 30239992635415) (lf 1008900881645305900) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451407) (lf 1026940568922259546) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391811) (lf 6125057697579801018376) (lf 3391811) (lf 3391811))) (node (node (lf 48929945346069) (lf 900803493190123544) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 1008906379203444790) (lf 1597507) (lf 1597507)) (node (lf 1876169) (lf 1130496974353940492) (lf 1876169) (lf 1876169)) (node (lf 3473785) (lf 693631315811188748) (lf 3473785) (lf 3473785))) (node (node (lf 11476967587) (lf 1035922479140667432) (lf 11476967587) (lf 11476967587)) (node (lf 1646729) (lf 954873085050814528) (lf 1646729) (lf 1646729)) (node (lf 7986798647) (lf 137999715532836) (lf 7986798647) (lf 7986798647)) (node (lf 9060565032) (lf 855765297221992468) (lf 9060565032) (lf 9060565032)))) (node (node (node (lf 13221568645) (lf 1026926277485690944) (lf 7453250307880231714852) (lf 13221568645)) (node (lf 103915460059277) (lf 819749698637578284) (lf 103915460059277) (lf 103915460059277)) (node (lf 135254830104774) (lf 1035944476218802252) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195173) (lf 138002266177610) (lf 3195173) (lf 3195173))) (node (node (lf 1302663) (lf 125352782102539) (lf 1302663) (lf 1302663)) (node (lf 1107989974220161190) (lf 981884780365168694) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101313244) (lf 123153758896224) (lf 15101313244) (lf 15101313244)) (node (lf 3391821) (lf 765686706665242632) (lf 3391821) (lf 3391821))) (node (node (lf 3959644179) (lf 9150449835259330035736) (lf 3959644179) (lf 3959644179)) (node (lf 8338874188302428700867) (lf 1008911876090232890) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742797) (lf 1130494775867523092) (lf 7315742797) (lf 7315742797)) (node (lf 3506559) (lf 765688908372852748) (lf 3506559) (lf 3506559))) (node (node (lf 6778363941) (lf 14227554344) (lf 6778363941) (lf 6778363941)) (node (lf 981896882577490058) (lf 981901279884951616) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007707) (lf 1103490771497566246) (lf 1007707) (lf 1007707)) (node (lf 981879286095626284) (lf 8191246162823429537812) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1122313) (lf 109960223506504) (lf 882806693175001126) (lf 1122313)) (node (lf 7449468967) (lf 864785693569187884) (lf 7449468967) (lf 7449468967)) (node (lf 51133398278171) (lf 1026932873683042380) (lf 51133398278171) (lf 51133398278171)) (node (lf 3440941) (lf 666607513118081032) (lf 3440941) (lf 3440941))) (node (node (lf 1187977) (lf 864774695634141208) (lf 1187977) (lf 1187977)) (node (lf 11585104751532957843482) (lf 864791192469504054) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1603336999258325028) (lf 1103466580228128776) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277151) (lf 999873890375893000) (lf 3277151) (lf 3277151))) (node (node (lf 761869) (lf 1008922874964869144) (lf 761869) (lf 761869)) (node (lf 8412670172896167502018) (lf 1008918473160097850) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 974899) (lf 137999849668630) (lf 974899) (lf 974899)) (node (lf 1008889888475185176) (lf 891794094777614356) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 56628540203047) (lf 116561654906920) (lf 56628540203047) (lf 56628540203047)) (node (lf 990904631520952460) (lf 9150593972437638709312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 14093884496544902398014) (lf 1130525563669954602) (lf 14093884496544902398014) (lf 14093884496544902398014)) (node (lf 900819990092513334) (lf 101166210138134) (lf 900819990092513334) (lf 900819990092513334))))) (node (node (node (node (lf 1106053) (lf 112159514787898) (lf 747682206444732442) (lf 1106053)) (node (lf 1333091880732491784) (lf 136353669906472) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1843405) (lf 1026937276695609416) (lf 1843405) (lf 1843405)) (node (lf 3293449) (lf 16443179096) (lf 3293449) (lf 3293449))) (node (node (lf 1400971) (lf 136353669906443) (lf 108857557303344) (lf 1400971)) (node (lf 3959873587) (lf 1035944474071318572) (lf 3959873587) (lf 3959873587)) (node (lf 6510321741) (lf 126458065141862) (lf 6510321741) (lf 6510321741)) (node (lf 3440955) (lf 891787497707847688) (lf 3440955) (lf 3440955))) (node (node (lf 116558434312338) (lf 819738698957897752) (lf 116558434312338) (lf 116558434312338)) (node (lf 105565935485086) (lf 1035944474742407222) (lf 105565935485086) (lf 105565935485086)) (node (lf 16577781959) (lf 137997836992520) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 891789696731103244) (lf 3285391) (lf 3285391))) (node (node (lf 794641) (lf 1116976278525526040) (lf 794641) (lf 794641)) (node (lf 48933166964745) (lf 123152416636986) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859763) (lf 1130511268944838682) (lf 1859763) (lf 1859763)) (node (lf 14227406859) (lf 747678905225494548) (lf 14227406859) (lf 14227406859)))) (node (node (node (lf 872488965) (lf 136348502523962) (lf 891797394520850458) (lf 872488965)) (node (lf 26941055131661) (lf 1117019159478976552) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728707) (lf 8486529204579442917448) (lf 1728707) (lf 1728707)) (node (lf 3293463) (lf 1130525565414785092) (lf 3293463) (lf 3293463))) (node (node (lf 647179) (lf 1117015860944044043) (lf 647179) (lf 647179)) (node (lf 11437512784544503578662) (lf 1026915280154820652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195727) (lf 9150621008329054142554) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162439) (lf 7010501413119470108680) (lf 3162439) (lf 3162439))) (node (node (lf 1677893641) (lf 1008889885857628184) (lf 1677893641) (lf 1677893641)) (node (lf 5033746499) (lf 9150611981338590085174) (lf 5033746499) (lf 5033746499)) (node (lf 61030211084363) (lf 1103490769752735756) (lf 61030211084363) (lf 61030211084363)) (node (lf 3219847) (lf 7010501415318493364236) (lf 3219847) (lf 3219847))) (node (node (lf 12013854883) (lf 100059450884136) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 8486403099391829803072) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781943) (lf 1130514568150859812) (lf 16577781943) (lf 16577781943)) (node (lf 136348770959400) (lf 81369766428692) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 11074183301) (lf 1116998268757737483) (lf 891802890870849572) (lf 11074183301)) (node (lf 103365704237196) (lf 116559775744044) (lf 103365704237196) (lf 103365704237196)) (node (lf 16510599366) (lf 8265123241897275113548) (lf 16510599366) (lf 16510599366)) (node (lf 3227943) (lf 5460866824533992112136) (lf 3227943) (lf 3227943))) (node (node (lf 1695903) (lf 1117019160754192486) (lf 1695903) (lf 1695903)) (node (lf 136902151184537) (lf 100062672142390) (lf 136902151184537) (lf 136902151184537)) (node (lf 7181492323) (lf 1117018059967381604) (lf 7181492323) (lf 7181492323)) (node (lf 3342675) (lf 891787497708060680) (lf 3342675) (lf 3342675))) (node (node (lf 86871821664394) (lf 8265042148516679974936) (lf 86871821664394) (lf 86871821664394)) (node (lf 11953832472922519257092) (lf 1116998268757737530) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315497005) (lf 138001058529300) (lf 7315497005) (lf 7315497005)) (node (lf 136348502523915) (lf 882806691430170636) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 125905692565637) (lf 7114014760) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551710733) (lf 116561118314560) (lf 59928551710733) (lf 59928551710733)) (node (lf 893021) (lf 91267720216614) (lf 893021) (lf 893021)) (node (lf 1026915282369413164) (lf 81371243151380) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 79791760533807327459983364) (lf 981896878281670732) (lf 999900283486847014) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 8265042159511796252716) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357961290) (lf 112158642618444) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211569) (lf 6272559592575707807752) (lf 3211569) (lf 3211569))) (node (node (lf 5570207763) (lf 981868287690604568) (lf 5570207763) (lf 5570207763)) (node (lf 1564735) (lf 8265042165009354391606) (lf 1564735) (lf 1564735)) (node (lf 15369789605) (lf 1103473177297993736) (lf 15369789605) (lf 15369789605)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795))) (node (node (lf 253975) (lf 1117009266021957656) (lf 253975) (lf 253975)) (node (lf 8412670172896167501956) (lf 112158642372666) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 811059) (lf 16845832214) (lf 811059) (lf 811059)) (node (lf 1116976279532273688) (lf 6125012668180596998164) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 88859811120685952352403462) (lf 1035937872303685672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1026926276613275712) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 138001460478000) (lf 3195139) (lf 3195139)) (node (lf 116560446799883) (lf 5905973270) (lf 116560446799883) (lf 116560446799883))))) (node (node (node (node (lf 1597573) (lf 119852807700491) (lf 7305676349792728727578) (lf 1597573)) (node (lf 58827831861283) (lf 1035947767908483112) (lf 58827831861283) (lf 58827831861283)) (node (lf 1646737) (lf 116561655349320) (lf 1646737) (lf 1646737)) (node (lf 3244301) (lf 1130511271360757822) (lf 3244301) (lf 3244301))) (node (node (lf 5167489029) (lf 1008926172627337306) (lf 107764488273988) (lf 5167489029)) (node (lf 100067571941522) (lf 8265123224305089069100) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832853205) (lf 14228111466) (lf 14832853205) (lf 14832853205)) (node (lf 3244351) (lf 6125012661583527231496) (lf 3244351) (lf 3244351))) (node (node (lf 84022336846697872777953286) (lf 8043600154838469885976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592305) (lf 8265123229802647207990) (lf 4362592305) (lf 4362592305)) (node (lf 1108012517094375590) (lf 137998104707084) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359091) (lf 6272586616372495335436) (lf 3359091) (lf 3359091))) (node (node (lf 10625756967207314849808) (lf 94561892663336) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 13490512069) (lf 1117018059967332410) (lf 13490512069) (lf 13490512069)) (node (lf 2007269) (lf 137999044771866) (lf 2007269) (lf 2007269)) (node (lf 123154362794024) (lf 7453232284685629177876) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 2483134469) (lf 8456192011) (lf 6272640672762163413028) (lf 2483134469)) (node (lf 59926403964941) (lf 7379517379178834346028) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330671253) (lf 1035937872572366920) (lf 121510330671253) (lf 121510330671253)) (node (lf 3473693) (lf 1130514570432561222) (lf 3473693) (lf 3473693))) (node (node (lf 1187979) (lf 123153758814219) (lf 1187979) (lf 1187979)) (node (lf 105015777091763) (lf 1035922480751755308) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070879) (lf 1117012562812010586) (lf 14967070879) (lf 14967070879)) (node (lf 3293511) (lf 738665111585325064) (lf 3293511) (lf 3293511))) (node (node (lf 101715094446217) (lf 83571339903000) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 1035927978309894198) (lf 13624713411) (lf 13624713411)) (node (lf 59930564976683) (lf 1130525561656688652) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441021) (lf 738667312084975628) (lf 3441021) (lf 3441021))) (node (node (lf 8338730055520019054755) (lf 981884780365135912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 954875284074102848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 25233924214) (lf 1130496976098770982) (lf 25233924214) (lf 25233924214)) (node (lf 94561892663307) (lf 7305766418486741418004) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 1105927) (lf 918844284206678088) (lf 882806693040783396) (lf 1105927)) (node (lf 3288719403) (lf 94565114003500) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769369) (lf 981896877409255500) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408169) (lf 6124949611188743929864) (lf 3408169) (lf 3408169))) (node (node (lf 1140957193) (lf 136348770959466) (lf 1140957193) (lf 1140957193)) (node (lf 136351858475160) (lf 7527136373262611120182) (lf 136351858475160) (lf 136351858475160)) (node (lf 15369789603) (lf 1117019159881777254) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 882806691161735176) (lf 3277145) (lf 3277145))) (node (node (lf 981871590588432522) (lf 900803496814116888) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 1008916274136809530) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291535) (lf 1130511268542185492) (lf 69826438291535) (lf 69826438291535)) (node (lf 819738704393715736) (lf 909804096448970764) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 125355399856260) (lf 918839882200645672) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285601103884) (lf 8412697187890150195264) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2007261) (lf 138000118186026) (lf 2007261) (lf 2007261)) (node (lf 94567328989228) (lf 891797393312530454) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 684626317392527492) (lf 112159515033676) (lf 882796792335859750) (lf 684626317392527492)) (node (lf 26941055115281) (lf 900814491930394668) (lf 26941055115281) (lf 26941055115281)) (node (lf 104576584825607806998102042) (lf 119860995375194) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3375413) (lf 7231790284410349322248) (lf 3375413) (lf 3375413))) (node (node (lf 12013707411) (lf 83569997578264) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956063) (lf 9150485880549023481910) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 137997836484616) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 828743704692031500) (lf 3506533) (lf 3506533))) (node (node (lf 4228112411) (lf 981868288764755992) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 126458065109050) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2056437) (lf 138001997414422) (lf 2056437) (lf 2056437)) (node (lf 94560953106443) (lf 7010456383720266088468) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 127005875364007) (lf 116561923375144) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695947) (lf 105561572851776) (lf 1695947) (lf 1695947)) (node (lf 3260675) (lf 138001997414448) (lf 3260675) (lf 3260675)) (node (lf 1008906378532012043) (lf 107758045659158) (lf 1008906378532012043) (lf 1008906378532012043)))))))
set_option maxRecDepth 524288 in
private def p34485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6c18b82c30659053e8da807d1c16387468b80e7049a37c46ee81a700ca45bc8c58da300a646bc04980a904be023c119919f06260c7414186750bea0fac1f285f30cc638ec7278221007a0ccc0a780148c1318243294e1da36a462c6d18053235e38728b7d18b1b4646d47058053235e45546ee820f1a2e387670e806900fe04fc8b7515580d609dc0d69155040146fe0be811ea37b17d43178120a33f46d403e8e0b041e09346f881a704be0aa48cf8d88a3770a0c88781f0a3731cd432951b780d201fa8dac07d236717748d8c25704b6025c13a91aaa35f01f42ee80bf018a03b412b91ad84b646ae0d782308d6f1cd435b51a58e6e189203ec07d1c39466e07c8063234945962ee916480fb382c0f18df100fa08d46de82371a82014c049825f0ba6461c8d18d17014e030c8b6815b05520b0c6d18d891bba03e40d3919aa35303e48d3c0bd234b189c2fe86330241468e029809301d6029a8d0c18922b1467e03281f10ca617d430780e7230e466c098800300e9467609f807ea3370194098820f023e07c48ccc6350e2e19628c8c11f00ea45f631786098e6a183a03ece1d1c1645f403e860903b636f41058ddd23320b0c18d517da32245f28ccc07d0c1209dc6ee8e0b0416076c6de517d8ba61f3c061818922f9078e04b81e2a32f0f941e651958c06196a8c8c5d30b22161c8c8407d8ba616442c389a900fa46460c681891caa368c2398e4f22f7445422c407d9362267c3c081e31be2087410f860900fa153426a877b0efe174c4d489b5230e0bdc8bd8313062e0aa413b8ddd1c1607c432b85fd0c4e46448c9c0e9017946462e49177077217c42a2918f8e961c3639e870ca2f70c744d8899f0f02078c6f8821d0ef61dfc2e989a9230e382c074918307e245dc1dc917b1caa393c26084190799463632d80bd0c0618aa0f1c2750459076e0ed801d03c5462e2e99189812a056a8c3c1771b1146160d381f0a3070a0c8c0c0bd0cea45fe39a8622a2f7174c8bd815b1b4545f66d1917b82c2058c6b48d4122f3014405351778ba60fe41fa91759c8e44547275173863606348b8c59121d945be0b08d68a2db030c062831aa2d701ac8b4c27722cf06b4100408580d202128b2c0c50fcf0cb418b47d78b4a1f5c2f646098fce14b43048ac0a2c7007c01881d88c131f9c2978e5314fa2b142908abd0b56135c8b1874d0c121c1c28583970726345c71d90e3809e438a8b1cac50b920bdc2f6516181d6020a8afc5ed22bb1d1c306915b8e7217628acc5d322af02540af47e785ee17242c8858721862b0c3f38a7f0a4a2afc26b85a70b7e1c9c30687030a1624561bc84548fcf174c5548a630fce394c2ed85910afe118448a8a9d088604440ae81511b45430e2d290c2a2a716442c3838f0812114a03ec5c905ee2aec03e8ab90b4a17b43a3860d0e4e454a8aac2c31c39454e55d8ab58b4a16fa18ac5910b0e115203ec07d0b0e15fc2e38e5305aa24440998d8880fb01f48a98315157101f62e98aa115762aac2568e55031a01f406c84c0862b176c18a831b031a133a18ac3131492031413b8ddd1c162ad46ee87d30a5626b41078e1d1a2e0b5c0434313862a0354189515394922aec17b85c90b5a430a348c5a106c2129c220407d831a01f418d460b8c161a428a8c2ed228f1a4c30687270b7d44be8978692a28716842e3513d836e06e42cd47d7a28e1d1a03ec18d05ee2aac255913d1572450c1868abb0b4a453c3a3860d0e4e17043e987d708b6117c53c8a95122216e421682d108aa102406d807d0291450e8a18aaaa29f169489a5123a2461a4a8a6c72922971cf434051498e5618243548320a28f183439385c0a28b04241515143833229b289ecaab228229b42d9859d033a44f448851418b66167416985c6a27f16942e0513d85aa171a89dd0f7006544e630686a4a26f16b42f7468b8e921a2a89ac5cb0bdd44ce2d485bea2631d1c897c7490cfd43e615186838bb243e4341512d821244ae14782a2956b2ad40f589aca2530a3c0f582b68e471c8c2bd512780ae0772892c6eb0dee1a6a371c7490dc5448e3a48726a2431cb4341511f805a00bc272422984ea08a288ec27304551bce265872b0e5a1bca88dc5ad05fa0ada88cc01b005e0dc288bc2f314a943be1a290eea22b0264202834507a1444e08a802d03bd4446143910f8ca61cd433a510d8186031c260510b85e61792884c06d0b6a0e3a883c6bd220b1c5c31a510380da1014880c38f0a2f144c28b859aa1ff03340698032a1fb13cc87dc5d90df643e6396873ea1ef06c40d9859a88a316d4228806d080a0e3a87ac5890b2a114a879c06921e30ebc04150e180d24382877c099080a0f22876c58708a5115e22b858b08a143ae26685e4a1d334342398d12a1b7026419f90daa1cf1004872c06d073e0cf41c750e380d203bc870c3ab0105437e0348401074a0e3a86ec06901de0eac04050db87c20ffc1e450d98bb20c8439d873d0d4d435e24985cf076e153c23b90d58bb21b8c869c7490e7143462df84ed219f1ca437cc73d0df143362ec86710e3a1d02865c5910b06432625285e4a18f173c24983b708f943162488478a18716fc2f690c18e4e42fe3a4874682b304140ac50bd88b6170a85dc5a90b8110ce2188433006542e62b782a0a16f174414b82f905d508260da82730411) (ReplayFast.packedGroup 6 0x46cc011802d00624684907922b011a1d6c0988d6aa41f174c1f883f707fa0f4472680ed031a036a2fac20f01d20194917922d07e20fdc1fd9231241e17d430792331b0204c4481855d11fd48ce2e991151a7235fc01b813100e948c62e98de9222a379a917c08f0eb604c46b8522d841e03a40328265017a188c31385f50bfa183c32b92291ae204c403a890311fe00142ac81f2a453019413280bd0c4e17f432b86230bea19d4914522b812e09d41168231046606842f95229a30a0aa4189831d0515489e032918503ea14246f352258e4a195a911c0f923b526be29389aea443082c1078cf4a43f191c90ec7250c25483e03282650c46194c05e83f707f6481c10791e10ab6157c51d52078ba6343488a8d089bc7019410792068113053c04480e91ade05dc9074089811202340478d8d1b7e06246f1520f829e35bc031807d2432099405e86270bfa18cc90781331bb1483e907921b80c6048290cc5d307ee0fec90bcdd3222a37428edc06323b5483e07880f9241d4856150912f05d9484e3a48692a423039c07190ff19c9483e8d08d8ca41b035c18d4d398ba6026488a83cd07ca34e2905c2a1241345342df5207807201d2902c681054138fe6e985091c7d464e8c980a28c3b1cdc30e5181a3020a1a869c57b0bb2434c38f515da2ba17ba901d15d229d1836306874722694806119809100ca189431385f90bfa1b2432b81f503e60aa4009916d06360ef406583d3014202b469751ff8e6e19928f2d1e50cad47f603291e0a3f7374c68691e101ce44428fcc6230e6a186a8e9c09323a543fe1ff90fea3ef0fdc1fd8e3e8c0f1b0405e86070c59470e329865b0bea180c30786bf238547d631380bca3e702f431186270bea17f430786bb2387470c03c51f18e4a1aea8f7c65b0de21afa8f6c67d050d47ae03280671ba147a60d08230a3c3069c0f951978a12386a87fc0930ba6465a70dc3370709378e8ac8275005a08c26abc5d307ee0fec3f3ce01222a37fa0a7c7e72366078c03e814f1aae378a6bbc0f101f246846c74d5780fa1f9c0a7827700d6177404790ff065a0c4c18b82a9018605cc0c681891aee386c8f08129025601fc0258d56a3b301d4001811ea38b0134879519b936226d43bd855d2305464e30e87370ced43fe03e87e7029e37d270ac09907fe036a0a7d1b303c609dc03585d305860c4c8b6831b04020c7406480d702e606340c4801d006206840d683d121fe053c6c88d6182c634ca0a7c0632382466c0a79193046a08dc694414f84ca018c6db8d9b1c9a053c07483fd1c2a46a40958d60a33734bc8b7c1631b1d43fe06481e3233635c23f3c27700d643fc0d691c521fe09dc03e85dd0fce47640b9818d03120cb418982a922dd479e8f380bca3bf477c05e51e38e4a18ca8b7c09322de47046fa91e300a601ac03f81291c3709946bb8d9300c603e4074811f1c36479e31991e58e4a189a8f1d1c11aee4786680806304ca039c6c98e1b026203e48efc62923bb441408f51d984ee1f9c87f81ad012601ac06d82030a3247628edc0bd0c4e17f43198126a3b316442c3840308b1475e05e862b23930a2433ec6030cf9470e0038380a38302340478d8ea35f06b402981d8a1ff09dc049916f00d601f42ee85930b22094c8e091c3062e0c6c18e82c30fce036c8c591af23a2041c8e48de31aee37d46c9826b02fa02341f880930b22163c031918301ce340402483ff080202ac87f83eb069d47566c7817d1ae147266fa91c91b6547460499178a39308d46f151b58e6a18ba8d7c27706360b0c8da8049235d470e8e085dd04ee024c8b7825300d601f40618173031a06248e1808f04d647448e482010586467c8e9c049014d47460358daf1ada362c6dd80e907fa46a4094812b0262352c67a805100fd473e0498161014e01446a551c980fa09dc049916f2382470c135808f031206340b980c30bba094c2e991c91b2235cc70383fd239a33fc02480ab07ca38042a18473144146a603191a8a39b018c01d80e50262472e03a917f817a45fc30751c980fa09dc049916f2382470c0c6817300d608d48e280e904d6023c8e486750bea188c70dcd771c36018c1fe80bca39309ac14351c784ee01ac8e2c2c30401470e13b806b04020b0c6f151c18bba09dc049916f04a600748da80c3014d38561088235232638548ce8d0ca32709ac04783f70a86088c33285f90c4a464a8dac5dd04ee024c8b7825306360b0c3f380a6a35f36cc8cfcdf5042234028cdc02d234200c42e980d7031a0f446b98d6d1ad636046c382350a8611cc55247e78bba030c3f349af936226d42ac89ae829f09ac0478e011b6e393411a80e907fa460a03ec5dd00fa46d4049814f1c3a461e13b825322df06d41185155873e0dca70ec14f1b7a46d48d785910b0e377470e820d1a2e01a40248083074e115270ed1871c39443e88782829c3b382c0a78dbd1bba068c8da809300fa08cc2ee825304ea08c401691a11b46023470e80e90be5387613a91b5012608c401191af07e245dc06d818d1ca917ce1308065017a460c313831d0bfa0c4c32b82a903e1053e8da91af00fa08cc12680531be2382c047825f029e033c0b9818d031239546c48da322ee018c07480bd0c4e17f432b91551bba17cc8c19185063a0aa418945f3841e345c03f81292335053e2ee814f04ee)) (q (ReplayFast.packedGroup 6 0x1ab43998ab48157057c0558d950ba620d40adc15b053316440c590ec8157057c11c8835106202ac2ed857f0b22110c5c040ab8bba466c6c98d910532362c0e3820b0156461c6c64299a33636448b6916900ae3634107919d19e1057e2e4815f0382352a0afc69302be0a643318189063609d411c85dd0b92094c5258291038e4852331d16d100e2d0c11c8d9122e609d413b8d8f0112069c10586631b151a4e7078d7902be0a645758b430b920a4417686930e9219fc39382a3156a2d0416b812b124d198e03e8d911b1e03a41078cf10c0601343318233046e029c69140898112370a2e0c73d0dc90a6614c85ad052e1724176869d0d5a1d442e085ee85330a5c2e482ed0d261d2433f85db0afe164415181090886327a0afc2390b92057c14b82ed0d261a743a486ad0cfe1c9c3a8913305321a9415081cd0a5a3362352c5c9052e0bb434b872d0d1e1a4c3a4867f047248f488d820b05410a662e48ce10b8244da0afc31d0626365404a8d790ba60a6449385c11c52062c0af80fd025635622e0c5870b221eb214ccb43100a08e418e83131af2161c2e48591025217045a086a505da0bbc0d482990ef61aac3568751229e1eb625584528ef7018c190827d04f605dc111811f0e57478c33346a5968616948a345c18472172414882ed0d261d2433f82a1039a14b459a44af8e5a1caa23fc62b017908e64eb8a3b0bba08e417b82fb060227a44e3832705a60b4451c88ff0b4a0a4423f82a30d121ab439985c108be1184515841d13f111fe08688fe847311fc11c87b30ba635ac0c4815a88ff08e423f88ff026604ac6cf919b1ac911fe11c847f063a0c4c15489d7147605dc2e98a210f62164c2c385c90f5a0c5c12e827705960b543bd8a390d261a742d282910e921ab433f86a50ea20a8c19085ef01e603a425747ad8ba6288451d85db031206348a88da088ff08e44f4847f0f5a1d2c39e86950ef51eb62e98a211476176c3d68a39229e12ac8a8c4ad099e28aa3d6c57f0b0e171a23fc9d70ef61a4c23f8749147219fc2fe88ff02561ce614882a288ff28ec4eb85c90d261d24393847f138e16b48a8447f85a60b4451c88ff0b4a04cc2e042399b2a174c51085c91bee11fc11991591bca08e43bd86930e921ce42ec8491092628ac20b8a0688ff37dc0748d951af205dc2e98a2114761ec42e487ad1bca097c9198d5901e61dec34e847f0d5a1d4491f477b93ae17243bd523f8bda17c42d684af895e476a3d6c9d70b9208641778e2b08ff1a7435687510dda174c5108a3b0b921eb41fe83f70bde15b423f47ad84ca1ec43d69180a4770c7491f923b1751490e52f8ac305f629ba920cb55247f48fc17c830117fd48fe5a182fb15d548f64d78321227344e4349523b85fa2b5a91cc291054148de71183f71c55456604a9158a46b062418d5159845e08b401680d522b148ce04a922f8ba647ea916c0950ba600e46ac91fb81fa05724d7c29706020bb23bdc29105d91d1e3a48747229d054e17b85d30b9201f413291fb136a267c4d489b10efe1dec4d7855d136616940a99151852245420a9c1532459485e6c785431b3547ee0a780ab1b8e082c1078db31a0247148b2c0c322c943a68748cf08963054c2588da0a3bb097c1308dbe9aef018c6f78d77030a049a055c0ab0111468e1fc83f5242d468607591d2a33703f48d05179818603248bc4dab9b56346c0b08d229b5705ac0b18d468bfb0b5c16a8312815702ac301817322b200bc04a85d31b5601f40f185fd0a86466c1ff83d0a33705dc6c04dab8156174c55289b114be082c0a98a5f05ee17246a5c2912429180e0bb81751ad517f60bb8d708be7147c88a91fa815748bc107807d03c603a40558cfb0be617f2055d22f041603a48cd80ab0c0604a403e826100ca078c09f91a31b5635b46a5808f034e03cc8ee9232a347078c91a808f0116468c697523581d2466c055812900fa098403281e3246a35c46bb811f0c6a1c5c31480bd07ee0fec9185235809a02ac09f80e92336180c094807d04c201942e981a723460764014802d02ba48cc38b8635246a350c0b58d1ea46b047c07c80f31a8d48ce03286290cb202f42af81f6a45f02ac301807d04c201944d8877f0aba48b60749180a33702ac301807d04c20aa4189831d245a1dfc074919aa45b0aa4189831d22da078c105820f03ce03a43318cfb238a36aa907c22322c302f48d286648cc7023c130806523ae0a242ae867504461cd4331460380fa0bdc4da8a630416180c5278313052e0b5c56285a92415180e5618a630b920b54562829105421a2433f86ad0e921c0439986930b7e0bac2b585a70a722afc2768521157502ae05585f980d203bc1d780868beb0fec1fb83f100d234e48fb8d3b074a01248b040ab80fa02242fa80ab0be70fdc1fd9206815701f404485f501d2019413285f319f6023c05e92290c4a18ac2fc86030cca1b2438c920f0bfa08dc6728093015517f6032807d04ca023c05e86270bfa195c31285f90cca069c1118543240e14240fb82a923ae0c7418940aba442023c132805321fe34342a1856309fe1424684806d01da10041d180ab071e0f4c19783bea41f069c0478265046646cc111854321fe34322f9c09704ea08b411882332366093401681a1244246842f9808d19e117d6074820f0bea025c13a822d0462) (q (ReplayFast.packedGroup 6 0x353e6ac857f234604c4072817300c236346e48d67237a18cc69681610e4a353c34f9179247e36fc134924785ce0c1a6acc57f234604c40728d591b1a37248de8d2d02c2353c8bc923f0afe36346e48dbf04d208cc046817300c2370c6ee921923ad48fe1198061049a370c6d38263042200ec141807523bb487433c51bd8afe058c6c651a3863a468c154831323ba35661588d590afe365407c813101ca05cc030923f00ee46f4307523f8186032401a8037007a34d48f28e1e9ab3356470f92338732389a6acc57f1b2a030c064816102c6356469a805123cb0fac05451dd863a468c15483131b920be417e857f1b1a030c064816102c606646a78d2d173601440548dd907d610446e6839916d1468e09880e50afe05cc03087ed1b1a02346b3862f0c6a1cd438b860f0c52468c05e91dd1b4e00ec03a82111b85477607280c3019201848f28075006a00dc69680a71b8609348ee51e584f6370a8d1d1a31bb606346e4831f1b85476609880e5041e09848c849e982c634ba3f6c13101ca05cc03087ed011a359c31786350e6a1c5c307862913d2083c106817301aa36bc133917b817a350e6ab8e0a93d304c4072817301aa01848c8807504c2099c01d8dae8fdb04c4072857f02e61fb48c882611b211fb62bf820f1b2115fe06a80c90ba6062c3f6857f1a86376a2bfc18b22e615fc8bd917713d145ee2e985870b22023c048917b1bd127a68b9818902e601844f48de501ca47948ec80bca3cb45cc90251d9a3ca04c48ec49e9a3ca04c407289e923ca06240b980c900c2174c0ae80f1023e18d438b8629017a48b6134825f1bed47664f491e502e6018431387250c6604922bfd17313d247940c5818902e601847148def01ca023c13491d9017a189c39286330afd47660c580d70192174c91691d91c9948b61fb8e5493d327a40c582a90fda376c8b98def029a08e406b80d5019e03242e9820100620f4472a85431c9927a63f680d50192174c4f48d43a45a350c6df522d8fda468c0c48dc901ca053411c817300c2023c13480bd0c4e1c9435d922d245f374c2a18ddca45b1fb48d180d7019201842e9911507a23744197833f06fe0e546e651a38ba6468a902c2711be147a618f828a93d30aa40c580d5019e161c2c889e9040d459e06a80cf22cd47963f68d6f22e635c40a6823901ae03242e98d890a8636048ecc3d1005e05728c3c0d5019246140f891e91ae11fb60c491871af209b4072922f0b26161c0f282cf00c217741948d73041e0c7c3f69232a30f0394917814d0472062c0b980d500c2461c107820d240a36ba8c3d22f02e6461c1368131232301848ec86f10cb607c400780052321476603086170c6e47628bbc3fd22ed07d68f281f4a30f48bc0c4817300c248b40728131230e01d2902d2050e2e48fa922c5d316520bec567523f8c6a05cc0308131024915fe0b980c900c2174c098857f023d48be0c4923f056248bc1078df6a47f062403085dd1af203941368329242a083c18f9233101e0c0442e5233831235e418f818b1b0e48cc0b9923d817a188c39a8675051548ce2e983f507f2360488a8d7ea45f062403082b1245a039409880750c1e1cd4317922e9a87350c118522f831204c40b98061245e35640798120a45f032491752159bee0ac46b9520584ce069c04786290cb202f40fb855b22ee39528d5d23b16a9469600a80bd234a17da334c6f10cd136be6d78ddf012e46aa8fdc3d11c011ace39286b2a3f306bc12b46c18d461b028e3d1f90179467631280bca337377c1738df6a2e7025c876477b835a471a372c77b0dc945660a8897ca2a3058c6965147a43a187a6b3c0f9023d350e016815c9333023c11047758e7a4812181c2fb064108e603f806f047248cc0a1423980fe02542e98239026e04c48fd8d42847301fc8a3818b031205cc06b8239063a26641818d791b0e17a46c4430380fe02542e983030aff03c40ae430381ca174c4bf877512762664030807f012a02ac15485db0afe164408f862f0c6a1cd438b86450c52067c256815d1c5200bc07e830307a2359c05e8e4d02d636141d98d3f088e0fac4b45147a31601fa6cbc74b0d2b1cf434a45efa3c6191a11cc07f0472365c8a8894d0bde0c8410891588bdf174c4bf893b1332176c2e486a70d561cf435686950ea20bb42b785ef095612b426789889b2f04dc09892331a8501fe05582390bba36446cb807f19e2083c6c98d8d058636541948d6b0262454203fcd97228e351c034804b01de01fa340c7290e7a1a0439c4d97847202ac8a38d47025236441548d6b0c06018c092862f0e6a183c8cd8cf10422083c6c58d8d00ae06b46cf81df22e613ec01e8d96a33704fc6c951878c1e1cd431781248c431bc4310517381ce01dc1cb83991b32365c28c90e6a28f36442ed81090156451c6c982d1047215fc2c88dab08862f5c18f8d95058636340a1820b01d645a68e28d8aa2b317244cc893b129a0bec6a55151933224ec17d894ca28f04242ed857f0b22110c6c250ed836a09cc1184e0f8e522ad26c2c10d12e9056e2e9809502b535962df8d238bb21ca439e873a9a231a14330c71d0cc127a628c84589063161c402c591089d1eb604a91fa8ef704cc09e8cec8dcb36140988d108d4b0a440af82a28d27482415140ab8bba02ac91d92410cc70bdc194415f8d12) (ReplayFast.packedGroup 6 0x2341848d888c570ac48c8450784c609b46e144b19b7e35c4184c0f90562476a112c5d30612089488a8e43096236ec3158e2902ea3954283826b07f6023403081a70a12196c183462b9b7602340bf862a9b77037c8fb462b9caa09ac2e991151c860fec04c8061017a188c39a861b1c0e43fc1ff8db71a7d12c61848e550ba6089488a8e4307f602640468def21da376c137850909620aac714817f0c5512c618484b08c5702648768ddb0c56174c88a8e430566196e1078e068c57174c88a8e43072a436c71b422586120894258c0e71c0d08961848e551c9a0fdc1128e29055637bc2a184b10a0f053c6ed44b1861239541558def011a0534703820f147648a425889d6855702340d58061012e43b413a8ddb04620c6c13781a1035e0aa46dd820d03e2196c378862b02ea02f2112c3091caa0fdc046806102fe09c405e86250e6e18ec33286c9055645cc1128dee85570c2472a83f7011a05fc0308271017a189439b86651bb60aac6f7854305ce069c11342ab8612376c72a83f7011a05fc030847108ea381c10782aa8a0714241c242ab812e09c405e86270e4a195c2e49181046608bc0d081af060e07c46dd85070a060aac12190d29b6f08dc8c687ec9b1700ec03c4d7780fa38aa402c63303560c6c1548d771ae10c262c385d306124454402483d80c237747238e0b1c76083c01e839500f11fb601b80a2861311cc8bb8181011a393c3f6883d1bd20c24711827701ca36da184c473107a37a43f6825d1c9e45dc0c0808d00c20b9c2f48e0101ce02f431487170d420c7c184483da2ee02340c087ed04ba01842398e0101ce02f431187350c1e032c8768dd3041e393c13a8e230bd220c427f8e3f21ce38cc01e80790732392a418c0bd0c561bc438c85668fdb11cc7279177030202340d580610fda37a41358831107a388c18d82a901ca02f431387250c66362a41ecde905ce17a4420883d247e036a418c40110611fb62398e4f22ee0604046924524861fb2922c0e71c0136de6e98e01041e48a23f6c061012e43b41188dd3004600c40d081af04de36dc05e820d0076188c183873509fe1fb471f5243819a11cc7279177030202340d5806121da08c46e981a1035e09bc6db80bd041a189c392865703e20aa418d8d870562388a6c5cd8b1b0d47ee8fd80bca40b025c1188023240948fe7008de905ee177407683291a7734ec12b923d846e2942902c5dd012e08b411880db035e4812911c01106fd485e11a8152a40b03b412d51fb8c4e487403c51f7a1fe34fa8f9d0ff1a8134be6f78d2f08e643fc6f441ab81ca06aa8d1cd891c5603e417381549a53468c69451e59af236048e7c3bb14e118b631680bc844b125417385c90a8611d41dd81a99752089411383bf0bce06a26c3cd8708e636028e0cd8907ee36028d7d23107ee37c28bac5d322e946361e983cca2f301848b3c131024108e611c8d53a42e368a538c543078515fe134920483cf058c69f41ab83ce29c40d5814f1bed06ae5388d430afd06a60d581a90aae434a1ddc26905ce004400981550776089a2bfc57f03ce45cc8e08a711bbe09a40b98061017a189c39286330afe29c46c881e722e605cc03085dd1ae604c407c811f055205840b18d531a66459c1299178856701848f942ad85660ab4869516fa44635c2538c57f03ce45cc8e0817301aa033c03085dd029e0ca48c38a710466094c12b81ad21fe080c1008519055234a405e91d70c4e0c7c3928d951af218cc6c5c1311acd34a68fb8e4707e6393a538c57f03ce45cc8e0817300c234a4098813d1af237b45388d8b046a46ba6c5c23714e134a62bf81e722e647040b980611b1634a48b7823714e2058c6ca4a71863e294492191d714e215746d1516f8afe079c8b9916e9b17018401d821100ea184c3928679050e47a411a8de49a5315fc061918d1b16473c694518d83ce0354067918ca37b188c05e51af83ce04c468f91af1ad9294618f82e714a1468e0b18d38a31b06b4101852103b5461e91682631bc945ee8e08d8f034e0c1a8b8d17104de09c46e451719bba09b47154d4f84660a1a3f6c60f0fd9194e0b18d3a8ab7150c5c641e783ce45c2183d18d03e5079e0f38d6f060e083c6b9430783ce06346bc8307063e35ca183c1e71ade194c0c68d7904da164c2c382cf00c20c1c0f98d730afe35ac0468d7902e6177419492411b12156c6a7465381aa03240d081a7046235c2183c06103ce06346bc857f1ad635bc072830704da194c39a867505164852183c26d02e6035406491870ca6195c39a87250cea1a7c18382e71ae208b411982831ae537ee119822c9b43150c6f24d4f84de0184073923c8fdb0e3c1c880788e431cf4390857a8c43188432d46358ba6491417c82fd172107a62e98ae317ce0c045a641e79a9e468c044818d026203942bf817301ae032403085d30fda18d432386490e4a1c5c2fd86130c6618a46d08075041e07a40f38d911c0e023407c80bd002a0fd419791fa9b4304c40b980611b3f000c09046358fda04c407280611b3e18bc31a87350e2e183c33a86291b4201d401a8037007a37ec130828a9bf7030c0648d3323ca37ea6d0c0e50afe05cc030820f03d23644046917a9b3f05cc0728131033e06342bf8061237a36842638d9ea37b05cc07c81209ab30184106803b00e9353e6a78d590fd9)))) (q (q (ReplayFast.packedGroup 6 0x439c70f803d246601e2258c09709fe1f9a003c175011a01848b880bd0c4e1c943198d6d070605d4046806122e202f431187350cea057c09085d3041e12c404b883d09fe001c5128b8b8ba615645c682fb0515001e0af820f011a018405e86230e6a183c8ba8e47000e439c03c8e3b0732394a258c4b11be120f604b80bd0c461cd433a81f5060e0aa40d08635045e08cc141438382ea02340309171017a189c39286570c4a1cdc332863b0c461cd4307815f06f20e0c41e82e71b9235dc107850923c120f62c3858f0a3e048404685d3171a2e4441081551716003c07a8559044235a441e8233046e01646a08aa381da029a1c1d17102ea057c0468061070637246f28d77041e025c28487e7860e0ece0d0822f046646021c1c175011a01848b880bd0c4e1c9435d815f076637746df83830bfb03646d343b38242161c2c783790a3e05d4046806122e202f431387250cae188c39a867502be083c1d9809723020a2c1198635045e0aa40d081f087670de42e98df1244e14245c583011971057e09081ab0ba60ecc705814f1b862a8c6ff87e7080232d46ef8543171a32f451082e9041a37d41d18c2700e625fc2fe8cbb02be0a8265ac27524092a8e0a78dc31c1617742e9858f0b0e0de4284851f196a2e2c50f820d1af208642a1821b1c022a8c87f82569af3377c13a8dae8767048404680611bee05fc7058271017a189431387370e4a18ec33286c90c660ecc3f38d7922e6473c6ef4d799bee05fc7158dc2876737dc0bf808d00c2382c13880bd0c4e1c9435d81211af245cc6ef83b3072e38126bcce0b1af2100c1c147e78ba61f9a01ac20f0111001e0468061017a189439b86c9024200d40038005006e0ef46bf8d4107a608cc0574d7f811a018405e86270e4a195c090820f230607c415486349af30de42c3858f0a3e174c6fb8dc31c16381c2f4850919710ece0468061245a02f431387250d76189439b863b043204848cd83b2835345c40d48e1c9aaf03640668231045a068411991ba8ab7100c6ab8d791b1635fc2ad4d8b880238826bfc5d305ce17a45c84d798802391a6abc4011bcd156e2e98e431bde395488a82e70ab639326a7c5ef033d34a619b8a7085570aac6f741f583ea02f2372c26723091ae62e980971b422292317c3f11a510f3635c87370d910eee04c83cc8767488c0aa422580c202f431187350c1e01e4002830682430394112814f044a45cc1dd81210ba638846fb9115230e48dc6a742258ba608940d583b30982130c0a6806f1afe35e40d48315222a180c37280891b16355c8e080f923b245e4154862f06261cd418e8645033d362e0468061017a188c31387350e4a183c32286331b1609d46dd820f245201d46cf8d709b7735cc07c91789b1706ac18b831d033d35e61dd81210ba638846bc9115246d35fe0908d769af345c46a7c121011a01846bc8e2701f205f409a91a68a0702f431186270e6a1c9430786bb00ee001c1bf43bb86f20c521c1c3fb06f20184281832f066e196c71f83bb0705196e2e983d181320f42281c3fb00c20dfc1c283970a1237621d9c403044906a6132826f1b85048607281210ba6089420381ab098202642e98407082e0f32090c17f044a06ac03085d303520fc426084c30766360472580f9026a048431787350c8a067c18f8e008767089428181a90ba606ac1f884c105ce0ecc1dc841716e5179e18f8b548353140c134817f011a018405e86250c4e1cdc392863b0cca1b2431985e70352360407c8121026a392a2f3c50304d202340bf8061017a189c392863300c2362407c8121026a394a184c17f011a0c221ddc3971c9506a6173826902fe02342e4847508e20eec2a181a88aff179c869450382fe089404685d30a060ec404c9115080e0f341e883d300620cfc2bf865b21da08bc1198d4f22ea37446ff8e2f041e00f469c91931c51353e2e9911507f638ec8f9883d007a451c051465ba1fe27a22bfc5d3080e02641e8833f065e445417b80610afe43b48b880bd0c46189c39a87250c1e1aec41e865b1afe374232dc06106fe0e141ca85091b9915fe2e9840701320f4419783b100c248c46a786bb0e4a189c2bf80bc8a0705fc32d850307f60fdc8d7809721da470490c82b123b23802281c65b04e205fc0468061017a189c39286330a0645cc6b880f9024204d46f64d4f80c20dfc1cb8dec8a07196c2588503044a05fc138808d00c202f431387250c66353c6b6c0611ade03e48b34d4f812e09c403080bd0c4e1c9431986230e6a19d417b8dbb01a235fc715820f1ada353c1174d6d8c4e1c9432b86230e6a183c0308031034206bc0f981f109fe0ac48a98d6d0722362a715c061242a38146b98135024935fe04b86270e4a195c31187350cea09c40308dff041e38a4119822f034207c41588d7e9c5309c41434dbb812e06ac11682331b7610249024dbb8c461cd433a82711bfe083c143450384e202340bf8061017a189c39286570d760de42818dd31c7e380410781f300260e12281c08d00c202f431387250d760cdc2818dbb06fd369e04b86230e6a183c0308231035e369c01d821100f236ee1cb8dd88a070cdc03080bd0c4e1c9435d8502896309c4046817f0961196e17b85930b0e37c4727809721da377432d83b9059e3624158815115ad196e6f8809721da377417b917102fe) (ReplayFast.packedGroup 6 0x1fc06180d50192177419480bb045a08c42ad824d0466164c2c382cf02be11c423a850702fe02342e481a9063e03a492083b903ce150429b81e91ade0ab407a41e980ca475a0f3cddd1b7a019410591828353164c2c382cf1b86382c90a80f5247606a456d85590c6a0e0a0d4c15102bd03d60af847108ea172411c92408177164c2c382cf0bba0ca428380f502be05fc046831f01d249041dc80bb00c602f431487170d4206a42a183091b7d06a60bf8ddd1be20ac492340f58442466c8d5407f8bba0ca4283817f011a001c2e9807f1a1a374c7008e4f00ca0c7c07480f5012e06a472686530136100c26081e90c921c5c31485f5017906a672785d30bd22f9c0a88b5881eb380418f80071a1a01a42ee832904f237a42fe82e7012603ac258860280ff01fc2bf80f50352079a11cc5410a6e2b1c11c8aee8353025c283817f011a001c2e9831f01d206a46ee8cf92432100c26081e90c921c5c31480bd00c635ba0d4c0e9063e025c0bf808d0ba601940d483f7017a188c39a86450556100c0f484c0855703a41fb80070be506a603280e9063e025c0bf80070ba6345c20184c103d2191c39286331b1203e40d441e9898603ac0248069033e04a405484110101079e28380e922a2058c6a083f7078103d62ee832903ce18ec07a81e91bb503d607580490bba0ca407a817f011a03a4032850707ee02f431387250d76177419481e900d20aac1fb8065232e390a07ac5930b0e395423980f48c77001c2e98d1721d2344c18f85e917cd079e2ee832903d2079a2bfc507000e33fc6e18d4300d215fc02480eb05560c522bfcd3301c20c246b9455b812e17748d6822c83d3164c2c3855a80ff177419482790afe01fc2f3806903d2024c07584b18806036a0f4c5dd065215fc12b89e909621774194850703d1179e0038d1719f6150c17385e68aff164c2c38221233615fa31ac023003a001c3178cfe896348f4696407f80fe376c23984b08c5f14a404146038ba62d345ac85db1c9a12b42678b4e8bfb37a470085dd1a7517ce1848cec8aff2d54167923a83d3177412b89e91ac20b9c0f4831f01d229445aa823707720f061848d1e876718a405e407f80ca1774194850702fe02341d983c105ce15fc258831f01d22d541dc80bd0c521c5c350807f248d12c62ee83290b26161c258457f8b26161c703855b88e612c6167815e8783026c2ee83290b26161c6ef8d2f01eb0b3c07a43b38bba095c4f482e71ac207a4239923d1a7d07a62e981e88707174c56a815116450b96011801d05570e9c041423985ca15fa0d5d1c7014505560418121809601246d5407f88e6361c1588dda80fb354c03f4007800e055430140078356462c0d5823901ca0aac0aa81210ba6445411c800700c2163c2c38d8d1b323644107826100fa147c1fd850922f61eac91541218356462c11c812103560aae13b831b0586001c6c9412181ca055411c82f7000e36446cd8d8d02420fdc6bb4121841e001c6cd8091047248ac0904239800e08e40aa8d948473174c11c9115062908e611c917102aa001c6d181211b22366c6c6809107ee0aac0c18d6a8557083c0738097000e018405e86270e4a195c6b582b1076607c211cd17302aa048205dc0bb1b1108867008ddf0a86382a0d4c2b1024d05560d5918a8243001c11c40bb8a8635c201ac6b70c1d001e07281210356001c1f880bb006a01f40a78d4307f6486465a91af041e055201ac007024217742e980351a8606a4173832903d30c7c5a641a9800e174c91b8d77222a0fec317415f8c6a07a201ac007024217742e985930b0e350c01a83fb07ee46bc04b90ed0c5e0ca488a82cf1c4603d618f81e8806b17742e98d771be2025c8768ddd0652083c18f89e2800f04840af800700fa053c0d480f5006a0556030806f0ba6163c2c389d1144a28842ac821b0a8617cc50f40f5800e053c0d4807d02be0484046814d035601842e9858f0b0e03d465a8dbf041e28945108559143e147c1bc923123aa02f4900918081eb001c0a781a900fa0234030840301ea02f40c082aa81eb06ac00380d906360aa418b831d02be1004201814f0352189c392880501ea17f46e840f580c2083c6ab400782be048404680610ba605d40039173230e02f431287370c76199436483830fce03d46bb8e21222a388c35c854314e20f0400983d3044608cc11b8d3501da02b207ac55b230e05d404685d305ce20840aa800f01ea03e41108233046e08d469c91e509611f9e1c18175011a01840af800722e6461c05e86250e6e1b2431187350c3604842e987e71aee34a4711809921fe0ffc6db8d348fcf0e0c0ba808d00c2057c0039173230e02f431387250d76189439b86650c7604842e982e7171a2e4441081550022003c07a8221046608dc11a84b10ab20e12258cd691a8236f402b8aa28707001c8b98de502ea057c8c381210bba0e0c31a832903d10e0e8b9808d055245ba003c17502be048404680610ba645c405e86230c4a189c39a87370e4a19d431d86650d92195c1c18007096238846e48d77222a083c71191e114e213fc19990e71c3d12c609082190ab645c40ba808d0ba60b9c5c68155001e088411b8d39245e05d4046812105ce174c5c88061041e47845c591a2800f0e0c0ba808d00c245c405e86230e6a183c0af80071c4237246f2820f0962)) (q (ReplayFast.packedGroup 6 0x9d491a4d778da218fa6b9c0650d7e47c48ca91f5001607ca6b8c01b03b135be250848a9adb01540544d6b80ae077a01ac381006a01e238fc0630e3e441c0934d698b3e077a6b3c03d072a0e046b0c03500ed355e6a990970732424a6a9c395072e4252699c0e51a65352e02480a89a8700848ab4d41897a10d424344838906056269fc1830562047a35cc435093a12d4243446782ee03cc90d84670d7218e269dd1ed0c6d34e6272859a868f0d241a3859a82bf023c13482e702bd34d6200838e9a6703847344d2f885a1102696c6d30d0d18260d18d590c1207c265ac04b196934a613591f49a3f03642114651834a088c32881d29a2f10b43484d1386620dfa686c29105d5342607790f29a0f129c2214d038542452c35383209a0343dc0ef4cffa43633ee88285fe99f310042114cf581da0fb40544cf1a426456a676c1e119d300c41b945ef8bde486a672c04901d643ca65ac13f236d309e25385e4971743dc0f04aef867a0e3a551c57b0cfd29c60be80f92435294619e83a106e927a6882921a935f43ec278483d89f60dd2402c31d05b51fb61d087348fcf0fb42f247d7863a0c423d5c33d06e90d0e028873c86830d0c1a0859a8c7701d48be863a8e9346d490d4745856e1d0e345867e8ca3194433347418cb24414093473f826218ea39ec0ed014d0b362dc82ce858f0b1c2c682cc8e7747bc1c04181830246a20d5c08b03550c1e032830683eb01940fa47378b96457239ac06d22011cb603391c28e4b05dc8e6445188a2114a391c34522051c7e1fa8e1a8e3b172c901471b80da454a38cc5cb21851c5e02b911282ab05dc0aa462f80d218ba38ac17722f11c460bb91d88e17022c3f647098ba2352a383c5d1135d1c0e00390e88dfb015c0ec4089829e022237dc5cb0fad1bde2e5913680f3018403c407580c201d203bc06100ed01ee030807a8a9717342a545498b9a15222a3c5cd0a8d15162e6854488f7173c23d44778b9e11da0f8c06503e1028e04580a28447023c111438180ce0e021dfc091077d0dfe033837e870b019c1c241f780ca07da0f9c06503e5049e03181268247018c091412580c6049208fc063023d0ef604883bc878702441e145eb8b9617aa175c5d105d511f62e7847c88f3173c23c46f58b9e4312178c5d105e10bbe2e882ee85db174417645ed8b9617b22f8c5cb0be11bc639687228ddf1cb4383468f8e5a1a3a375c72d0df519c639e867086771cf419d46cf8e7a1b3a336c73d0cd917ee39285fa8dbb1c9436e46518e4a1942372c73523791ab639a87148d571ab4355469d8d5a1a72344c6ad0d1119ce35686728c871ab432146e18dee1bd236fc6f70dd51b4e37b86d28d8f1bdc36346418dee190236bc71d0e211b5638e87088da31c7436846c58e3a1b12366c71d0df915ee3a4857a8d931d2438546a38e921c0a215c6a308551aee351871a8d731a8c37046b58d461ad2357c6f10e31181638b86048d431c5c36f46498e2e19222fbc7370bed193e39b864e8bb31d142ec46758e861762338c73b0bb119963a085d88caf1cfc2ec457b8e3e15ea215c6d70855181636a842a86771abc19d40158c0a0052300c601002917fe2ff80148bf717ec00a45f78bee0052329c2750461191603286e48c7703e403191be8c6b03ac02491b68c6716c48a14629812e4472114c0970451189e02d90e0879302641e440af812602ba100c06b04010f2e04c83ca879f02641e7420580d60812101c06b0405081e03582068463025c118422b812e08aa117c097045d110e2d084428913174c244448b8ba6122a243c5d3090d0e3e036838e810301a4040408780d2021a054c0930151029e04980a6815b024c05644fd8b3e13f2224c5a1089111162d084448883168422044478b42111a041c0690105171e2ce85c682b302540ac4157812a055a0aec09502b912362e9848c8c4b001c903462381de4712104c06b0411184e0038d168c07001c68945fd800e34322fac0071a1117ce0038d068bcf001c67f45c9800e33ea2bfc00719f115060038cf48a0f001c67644b3800e33a223ac00719c911ce0038cf088e3001c68143c18c261c9433c828a8707091c184c685055b1c7433842ab863e098c145429981ce378a11cc2f304a508b613180e9063e0a0a113c17f00ca0ac46b3422184c60a220f4c5e30649079e35186cc80fb01f414c918b00f90556079812b023d04860038d0080ff14cc16d407d80fe45cc03e807f00d6001c0908d0301de055400383af1a0504862ee832900fe45cc0358007024234347008de90bfa0c7c173804901d62d645aa8e4f0ab218bc5a9412180fe177419481e7024203bc03590f083cf45cc00385e719fd06a61c48454817b02f431487170dde12ca0afd161044d01fe03f8d8d00ca366c0488d950a0e36440bc80e91b460fdc05e86230e6a19d48f4800719e203bc105916881eb013c86e407f80fe388c0468175246e37dc0748dc900ca098405e86250e6e19946bb80071a0601a407783af01ea020c6f2801902bd03d613080071a06069c2a18223046608dc07a415f81de01a42ee83af238a020c00e804904b608ba05dc069017503d68e98d3481770134041407f8a0e05fc04685dd0b26161c194807f0192035405d8dd31c02393c032831f01d20b3c6c0924105622b1c57782e70aba37a46fd91d68177) (q (ReplayFast.packedGroup 6 0xc8c0ec8f0f021232d48a982a3232619fc3e7921302a20bb47ec91ad2022084474f511d8f9a16842f250558b523592807c5a90ba2123c3e684a70f961f7c6b250078e5216fa802c2a31e6f1a2439985bc8fbf153c3ef4f21a2420a8a43bc49b092a21da787cd6922de0b9c7874f1f89da3a8636686849a8b1e443e088d185e62296049809704ad2076147810d05451e468d19003208a032c01487910fd20804452881d104a126489987290ce2173441a41a98b6a06a2452c5511069207640e87870466024c00c80290b42128c2f2832303b2071c6a28f37082e205c0508f1105623cc243fc0a1076e3cea3d3c4a31bb51e76357847e8edb028443f476b8ed6464c086876c8f23024c04b8095114a23443d38ea11ad2454c8c984a70f3a1e440a880a11e3d3a860148233003207646a280cb0052080404980971d423c8480281631e8140160498097041a058c7304f21817e32d46b44ea1817e006404b8095201e0834750852f01051e9e4688233005200640ee87a71a8b025c04a8d4520093c7618087189e1f024c04a8f0f22dd234610d88a5019600a4100823300324154790900703ba1bf440387b31e3a07ac29088d0a0ab086c8bc849f11253ade3419238914b411475b88a4a09b16f480dd0c30e513ade0498097012a415475b901b1e43024c04a823b046a3c8275bc32302a23adc8268d68a0ab0c8c11980190052076480381511a8a3adc826c2e722dd3cde79b823720a93ade11980190052076419180cb040202fc8a98cb523261fec75b879c8f4f071c0e787a69b5313542764d69a316058c8c58093012e058477d4d458126025c0b18f32914b026400c8097005202542f28583223a35a42458d45114a1e740e3821b1b513516049809502a234840b58d44a08b032c0648099063601f281fc55110fd3ade04b81c7200e40fc17390451d6e083c82a503fa09a3f94158903ea34700a4013829f05ae468c0138019022a033401587ed8b3a10b46ed85b11bca11542ed87eca327026404a849f2325468e16b91a30ed704343b551a3804e0b5c00c811505ae1dac05f8019236e024c04a91a3026604c474251a39eca058c77950039076400c0a888a92346127c44c51a39076400c0a891a28a930edc2a4501b9e3e090480d50078126025c04a8f1b200a08dc8035193885e122a801d19320061edc0e38708a327400c40580cb005202548c982010f6e071c7ec51938466006401481d8a007202c3f2919323553f6680182b11fb146b61588e8b041a3f62787cf1d05623d940b58f0ea3570bcc04980970e12070412c51a7806e01d28d1d1131151466e25586f69e3b024c04a8f7702d63c72678c5d119e20bc28cbc21b11bd464e18088e6a31b199436684eaa317024c04b80951e3e05ac7bc51878dae151a455c8ab06021fea8c2c4db0b35460e00c802903bd369e6d38546a2f745742df517982a222928bbc5d10ce139a62e88e689eab3d5481450c3a29648e2792d0c31e4945862d49160a2df024c861916ea2eb1a54346516f81260254792508985ee42228b4d15d0571459e791816b1ef9458615c85bd22bb182c3995153804e006408d51518aa2201a8a1c49521f144de14890f8a23b009c00c85a10235444e04c8095220710d4245510182c63d2a878c03700ee451c3855089812e0254816908905ce426a876c2f3065943a62f1832ca1c3058c7ac50dd892a1762862c5b10b8d3c967bf816b1e49430e0b081631e013d560b18f54a12b09cc0da8202a12728444ff835313dd4216216844108a6115420490e49cd3154410d8e55a2b6484c17541bd837606f42cd4e53835a080a1e1c3f3066e0e141e683c29c9f0fdc19b85090709393609a81249c9706240ab4e478b5617b2174c5d105d21c82721c7470e4d38fe86785be9c7710dc22683490b3538de26a84f09a47348c85d4d619ac20dfa719cf09026a3bca15ec06d08ad0ad615a856f057938be13082651f4538ae02b81189c53150c1df4e27a0d6421407383f71c3915962a185649c47025c13a80da9c4309dc1004e1f81e603e477a4e1d80c6469a70dc05b1c1713ec0ef4e0780b600ca702c4e10b6e166a700c25f034a08d41114dff81b2031c101801d010520b6202882c9bf705dc8f381249bb3062413a83109aef126c05083df1aee05c2354d1210d51365618090bb218244d246dc1eb20d9235626984ec9187128c2f2411d8946110208bc11d0036045a458c42f0d21228e2178440905b0d141c743db87b604246ca86971b9220b2447c6eb0e1d0dde2e5866486df0dbc00f837690fb0a3c34482a087b7223c6ec88d511b60234048808b1bee228c6ed848f094e128c43e88b11b761ba436883db0aa614b44614df7893e10bc2214d8b8a9a362a6fac57709d537c621784469bdf0bec1774ded86ce111a6f4c5b908b1379e1b18de5885a11126f1c3630891377e14782fd0571377633286d70a91376e21684429bb3236c2d285bf0e521a546ca4dd386ce13f26e8c0fd02ad373634b8dc9a2421ce26e1c5b9059136fe2bc82a29b7b16e42294dbb895a11ea6dbc275062d36be26f84dd006536ae21a84889b2b02340478d949b4f1b5c3324da18bb215a42de4d9f8ba2456c148921305e136564168d9185220bc26c5c091011e35fa6c4cd230b79361e34b84af0b793606201842101b535fe26a85489af3) (ReplayFast.packedGroup 6 0x834108906a8a0b412c280c20f20b503ee1fd8ffb0eae0e5c1ca839101a6030403585090a02141483f842307c241ac841826501f640843bb40fb80d641ac0738ff11bae017c09481771bf6389c14780fb15460a8a3edcffb0fb6116c44a901111c616e4404912b0cfe42fc37b8301106d1f6e7fd806d00d6420484b820f0fb53dc622d88951edf16d48084f699e96234a699d14b054d1e661c88ffb01a6030469984230f32116c44a87e1894e376a3ccc06d1f663da40e08f4b0f32178c1f68f0504b609043f0479980da3ecc0358f9d041e1ed42e1872f0e621b14370839b09960d4424887951be21e627b4c06b00da3e747d9820f1ede1ed42e1872922961c4415782a09a670e441ca83970c411f6e7a587b48c43034c06084230fb601ac7cd8fcb0a1209bc1fd83d301a2008c3108fc7066e0efc2a182311f4d18860358f9b1f62083c0738fcb04de0f4c068802307ca3c0c0458f6904563e9c11b91fd0c421c2a3edc3d307c20fac3ed8fd101220fcc6998f69819e008411981571ed23bf40b18f7a9ed3017c073820f04c2460414386770c3a1c2c717c1771de51f6e035805f1f2e3d9c7cf8ef901ce38bc1f980370fb608cc0bb81aa8fb701ac7d18f9f01a2008c1158f95046e150c3ed4d3380be34cc7ba8fb91fa63c34073820f04c204c40bb809107e600dc8e54d3380d2017c1fd8f691a663dc47da8f07026205dc107808b006e473a7b4c50904de0fec068805f0046024419b83bf0a8608ac7b48efb1f4a00dc06f820f026205dc8e7c075243a1b2a7a5c5c31e961cc241ec025002e20f265ac06d00d632d483851cd8042005c08d4f2982d6058479451c78b3e17928e2c1311ee5470e2168ded894e37b28e0c5a50bd546fe158826d1bf546f62da85348c0f181c1c251bb85f6453a8d7c021002e04521dec337077946a60be91a89a87033c6a151ad86460b6a8d5c3230631468e06980cf00d2174c2608602a32f1dd4394518b839a48e2340c6810b8545f68bc8e719cae058c738517982d6058472d51538026001401a515189221cda88ec60f0d6e0dfa681c28f1a05440629388669acf0cc46b3484b839a212a823c06d00d601a47649047042241a2845c20b041a3b6a844cea10541417603680691de214247754ff981a6033c0368ff90981414e107813b1f1d4116748812f1cf140fe2d89010a04301ac0348ecb02623fc280ec06b00d24074747813b1ecd40760358069026a04bc73a501180da3a6e21684549d2f01b40348e971d1a3a6c748900f8a12400e10587a89ff70af406980cf00da13042d88ff9886a11527f4cfd9027a3f647edc1311ff53f660348e939dc604cc7494f7d82563a4a7b5c131026e3daa3a0c74103ed3d2e370849909953c3e17e86f706421aac3a84e9f821a1da26a2c06d00d23fe40988ee09a83083c106905299e31e343f781eb10cd32d603680691dc2083c84548c7a1be22e62dc8346915745f4092489f84c20c1a396c72d03e52266198839306fd224e0d1888d84de07ca444c04901d6020243ac5191ca51b2e13280e323e90efe1df85630d5e1b2a23fc063030a11fa435c01d022920be24290ee9053060c09343c589420f146a0479d81d6020a13fc0670a1202442a181a704fe07cc3ce865c84ff09fc111866b0f3b1aec2b1427f84fe1e742b146e98dae1ba2364c6c90cfd202e0868970900f009400b841d082e0dca3fdc06902851fe639486f909d51fd621687f18b72166a3c0c5530f011fa602580848f8313542754787886a121c41684588f030d4c27546ff87b21b4c37f46d18aae028433286d107bd1db624884ad08ed1d7e02a80ae847f116c0f4c4991b1107763c081e90f821fa40658019005208043c3823f03d620bc290882903ba07247f487e901960324158831b20b908fe3e08093012e41947a1823720cd07a63c090c5047e07a43c087e5082e221405091970126025c7a5423f8ebe0a5c0f4823f0eda22e446f9193115212443f285510436464c454815119e11ef61808e688edb07a411f88988ed7033405f84228ebf07a4405823f8f0243120f4c7810f7a07a43fc91930ff6054404b80950ebe40720f4c7810f7a07a43b69193047e227c3b58557082e40fa3b5d1930ed6105c43b476b8ba217643448739021205143b5423f8196024c04b8029012a12540a882970ba240747918fdb047e176434e82ed05620804809476d8f7a07a4449888d0eda126c20b88748edb0a5c734830111391a462ab903e83d31ef42e88781012e025424c81e922a21fe42ec91930c861fec0a8842d0d2240843afc21b100d1a4624c845f08b61d7c3f886910fea02840b88109028907a63de87810932174443585550bb21a7414b85a903d2464c444917905da422422d876c9113155414b821b1cd233c40a888aa83d317442aa915b01320254449821b09aa39a4678857b05ee0544212888903d2122a435c5a9093217440498097012a231c33887290b7a116c3b6821b220240723b6c093012a224c4359193085a45e4348876d1e45231e04c80930aae154481f88c71126129c1b383ee8f9b19c439485c28f7b1ef43e647cf9efa058c77f47bd8f02032c01491930f9e08043de80cb019202540a88fdb20260ac418d90288f2317bc0cf4781a08a468c80187911a8a23443de8297019602fc00c8029012a08043c0900f223a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b408487d90ffa399c060801701521f84443815110311ff6034806d1a86059c75447d980da37dc22b84b51ff62a8c44547998b2a111a3c7c5511b111df625384488ef30ac438844598b6a1162327c241014518ee0d181f08c57086c85b46218d120a9a304c6091dc20e6484e4609872e0e4c76f4007800e0abe25582bc81f7039c10782610dca3874307800300e9001e1c886210ffa1de41578395072e001c3ec84cd2161001e3bc82af000e0e5c1ca80d1019e01ac07d909f1ffe41fc6a980e5026205dc388820f04c218ac15491ab21510c460d3830681f718843bc82af072e001c035802301f63fdc7f88dd7041e09847f5839700d63fc40d180e5019e017c01080171ba204547f08129011a05d46ac860f23721e6437240fb8c421de4157839701f60e44067806b004a005c011831120d6375c072813102ee416c01d820d0346356430886150c9e19240cf831d05ea08cc0e98dd109ce40941b9816307d63d4a188c6210ef20abc1cb80fb00d6008c07386092042375c0bb904b0076084403a86150c92067c18e831f20f60344067806b1ba20c4480b82a90c7518263bc82af041e09847d386088eab15540e782a70d873a842794609872e0e44012801706e6148427d87a90eaa0df4284872520c5001e1c88395072e001c7cf8e34800f001c2f2439b84ce47f2157c77900da1824800813101ca01ac84080fb055e42b401e839b00ea083c6ab439b80da40040bb813101ca01ac84080d1019e1854324819f063a425c388831f05520c6485542af80da1824800877900d642041a8839b0d86452c15790968c1301a430481491a8a32d43ac46098ef20e643fe8621114213341c88025002e105c304877d0f1e201c1b885210a5a0b6c3d7c5b921091e3e06880cf00da01ac7fe907d0e220ac41548311214d1df6003806d00d61df47fe907d1c5a1c4415885e50646429a3bec417000e034403680231f3e375c7e2910b1cbe08ac3c2877d0f1e02843d7821b1e991826003806d00d6008c6fe8d5720d23fd484c85e51bae201c09a80e502ee09bc82b852d041a182431582a9235a423a72fc20f208d22861c8806d216a0e648578f9d099d20167218ab48fb3009400b843f094a0dc23bcc06d00d601a43ec8ee11d8a05247ec90c50ef21ddc2d28ab50e4e1da485f8f6f0bd614243b947d98ffa188415e8fa71de20e4403680690fb220147e28e6707263992402c06d00d601a4012801700460dcc7e28e671cbe375c2908e631cda403c72e47d99de20e44036806b00d2017c01280170046022c3ec8ec91d1e0e4c099817701c23b1c7618ecd06e6375c13283fb0a5a3abc6fd8241055220148eb47d99de20e440368069004a005c0118ed506e6139c3ec80e11bae3aec76b81a3007e082c120826103a60a1c32786768fb30c541c88f9f002e00941b9837106a213340118dd70a4214b474b8ec110f612d480888d9114216e42e5849305b61b4488587d89d83022c034805f06fa142476e8ec102ee0384130820b0482460276ac06d00d23b547e38ee50a123ba276ac06d00d23f2c76a83931dad3f2e045806d00d2017c13080e91f8e3b9474a8ee9026605dc1fd8e1d1ee200441c24fc78726033c03680690042005c0b1811b1d52120c08e4ef180da01ac034805f1dd63a6476581771f8a39ac04580e11f8e3b9c1988edb20ba3bc413083fb0c0d3f1e034839100d63b2c012801700460dcc6eb85211d7e3b6c82e90029f8b030400b80a89f7348940f9489f8416227a7d9c42d02390c5603683149f6304cc0bb819e9f4f105c3fe4fa3a41244aa7cfc025002e16842cf83749f3b009400b83e9087e0dc27cdd2170b913cde79b87388ffb18843fe91cc9f2b129c69748bd8ade0a8a3fec0fb1ff622d480888bd0b722ad43fe8f698e523a1e8a5912a8ff708cc18e82f48c4301a403686211d023f3c1c887fb1f9a0e647e2806d004a005c3d384b506e2350c1f58e7f9f06058c78247fb81f61884034806d1d0201ac7ce8e871f6518863fd8397072a0e4473f86209d0f083c3cf4e7f87221fec1ca83971faa1e9c25a8025002e3f241b883eb1a8639c678481631f0d1fee0348e870ff63fec74283931ce239fa3fdc0fb00d23a1c3fd8f689eeb147c2ca84549ed301a47b483931cfe39c43b78461116939c60348391004a005c25a87a706e20fac6a18e709ed301a474246c78b7a15ec39340fb80d2130c07d8f690d8e3a127b8c6bd23e244148fa800924351b1e26186c69ed3130c7fd80d3019e01b422d889508ae13046fb86c781f63fec3638f6908b63dc444a88d3202216e440487b5054e07ac342866104293da636380fb00d23afc0358ecb1ff6005c01181df20ba14847b44f4b89aa153427647958b2a162422a46c781f63fec36387951547116c44a479580d601a47658edb04161e52363c39101a603042118ffb094e2a8c69783511dde116c2e1839d0d8e1cc2777c19910a92a8e1c880d30182108c25391a30b4217940678025002e0bcc6e880a7154611041f78e27885e0f42551c39101a603042118ffb019e01a41f08367087a35bc29a8f7109823bba3edc48522ad1e661be81f281f71f6c1cb8f4b01f50abe38882af05451d5e136862a81f71f6c1cb83950f323fec03580231546234c07d90b30eae375e27d8d6a954701ac01185211ad61d5e3da85058a0a) (ReplayFast.packedGroup 6 0x1ca40868d32a3fb07344da51f78d461c9a8f9c4d30b4e43428f7c6850d9a23528f6c28f0b5e15ea8f4c499190d479e394914b054215dc86851e5839a269a8f0c10d12dd476675082a6a3ab10d46f451858b7246128e9c0f30edd40d681a90baa39f0a3c8e6d1cd0d0a0a828e6c4d50d9a13b28d6c1cf23570a3c15046218c4217628d1c6650dae454a89bc54d226d0d36018801f0699454e26b85590a892ade05083dc90fb21f42ec4a8b956e15542a98a8a956f2adc2ab8c6aa26f15442a78a86a19b433412346ad814219d436983dc869b0d3419f86ac86e313f42978370a247001c3f751078932126c62550d380a602a285ac49b18a542ce24d8bbea163126c6285085851e4212857c54d1ccd42b60e689eaa15715345e250a98ade16fa853c5591f8942762a7854d18c142662a7854d18d9425e2d385bea11f169c7d1508583820a82841c1cd11a941ee2a98298a0d30d1420283caa0c71534338505d839a41662e6905789aa1534823d0fb09d940d61479196a067136c80fc5b50b35389e25383e107fe11042188e26a02b031c1e8500f8e720a8c1478ad2a00f06640c98984a007345c29a5001851e2b5a7ffc40d07a13ff606b83189feb15b489a4f519ea21a5a7f8c2f31db93f66003886e9fab001c4364843800e210a7e9c1511b213f3e07780829f9b042439c4fcb805e007c08c4fc7886e00ca6bfc54d1afd3f162d682fd0bd93e9e2e684d70b4e1c848034f9fa25e34327cec5d1226d37266e4870e9ed30bec55a91231a193a5e74b874c9eb744c42f64f51895e44fa7a6d1970b853d1e2e58e66917b19c432b8729224222f42df4f458cfe0a8278bcd330e513bc621c859a9dd7016c0ef4ee9895a2012772c19919113b862a68be89dbf007c0ef4edd8b3a179276cc05704b53b5e6c8912f2471390e72185bc8a97135c2ac854a9dab0bec5cf4ecd81a200ca761c68905453b067b490ba9d7b0dac757c1d709f93a5e2578ab49d2b195c736d1212255399e3388e0e9bf7018c6fd4ddd8b9a3772732c2fb0e11397e2d290d09c6f06544a54dcf8b9a153426a8ddc9b77172c6cac5a51b110efe1fb83be84ff097c13f46d189361b42233c5ad1b2905fe09c846682bf05fc0af4d77886a36f2365c08b0d951c7e2ab8d768c9f061438f403f807e193a3fac5a10fe9368e2488dba9a8b06dc6a247db83161f6a3a9c7a70ea5366e2a68e369b330bf437b4d8f81da02a2385c0df0e15363604685d30122366c88a8d99011e363c8b98d8d1b46163c2c38dce8fbf155c3ef479d80921e7272cc2d72189120e0c5848299eb014467a4e4587760f2c217833f088d1cb6284872c9c7b02340478d909baf375c75e820f20b1375e105820d1db1373e284851f07b535f60e782469ac304241534d59835a08026abc1c90aaa23526a9c02d0036077a281c503000200346b04d4b86ea1f841b94d45858208126a1c1ad040934fe2cc82ca9a6f03b4056422d846a08b2396d1530e5932d60c684c09547015c08d48a18946110a44fc49512d922362dc82ca911746640924887834609b40f840eb81d6352a41ec42f09111fe60c58dd08eb3138c0194629836a18a21d6c01f0229020602783ad01010a662d384d30ff216fa0aac28f21a500e6284888c800f01ac14c8039000e05541cb8ff100d23fdc1078109028604dc3ac415580d23a641c98e9502aa05ac72c4807894e111a3fec1a3113d1e4608487a68edf05dc40346ad83b213f22fac1770f21159e1548dd88a0b441c1c2437d811602447a342998532001c1be812d021201a40a187a70ed10fa60b581611e590a6614c837d000e04b408480691ff6050c3bb4299800e0df40968039072a0e5c079806b07d2354c83f90b3053209841fd85090c1e46d435685f51a7e20142b343e980720df41cb839101a603042118007025a04241f48ddb00d601a441e850502861d623a9c06d08ae034c0678df709810df6003837d025e042403680690286115c3b784b50ea605546a187fc8edf1dbc7fd845b0eed1ff603491788ea704246f2876886fb001c01c810900d21ff40a1875306fa1dcc7b787688ea71ff403480070212050c3a9817700d601a476580f31db60984403c0e91c391ff609580068fb305dc079921a8beb061490d42ab88461e9c1b841558182005c1f580a880bf0bec4024039819e01b4010803902ee05d40ab8fde80731f64003839101a6033c060806d0042201c211803902aa017c2fa82ab0942455c79445f580da05ac69b405f81a603041c88423026e01b402f83e507da0aac6be8e3d012237f472283f701f50aae03680690bea17920aac0d301820e44211806d00d217d4003806b1b9e05ac3f38f4480731f64003806d00d61ff4443806d0072083c0b58f50807304dc072803901a2033c036805f00ea183c30b91b50cfa05ac78b8f5102aa0aac130828b05521f5c7ad488782d63d123fec0d301820e4440384230fb2001c1f583e50ff9201e3ec8007019e01b4010880702ae3ca2403c161019e0304010801701520fac1f2880710331ae48ab480780da40cc1cc90368ffb030400b80a702c204dc0728039019e01b4035805f0042093c1288157206a402c80f9033202a3f7c1998d5901e61ff430847d98fb2001a3fec08f034e17da3ecc06d00d23bac034806d0212033c01087d90ffa455c75447fd80d2)) (q (ReplayFast.packedGroup 6 0x4db62498656a6d70a449b4c10d20094d9e25a93659836116c6445363895a1bda9b0c04f01094d7e755900d2062405c7f0820d0ead0266049809907dd025604a809909154d7622a935ba626114a778d2f31de14d662cc8dc2820f162c2c68106a6af2edc2ac8bb89d9b032c76653558b7211529a9c5970b120b229a8c3ff08454c469888c00a69f0eec03e51c589be471294dc5b925354d360ec81ad11194d2e10d8d9e9eb70bec7ad9238a69312ac2675347896a36aa7b5cf6b1efb3df473d46c984364c14364854682a7179c0a98474a68b0a4499a53438f221ce29a0c4b5099d4cfe2e885cd17514cf62e785d117214cee2ab855116e54ce62b79134a66f155c2a88bc8a667086468650878ba64cca828d051210e3d4c11d905aa0a3414411a82411e9d414679e823720a14cd617d82ec9f37179c03e8f9b0a814cce97987f1886a1fc21a6c34d07954cc610d82eaa65f0b8484d529f81864a7a0a9c1e302a608dc2e4532d835e08ba68fc0c51a3d35c60168d70a60f4c1c5bd532b89562012994c3cf09ba0cfc27e51c5803a00c41b84137826e47147424137825604dc74c53279f7a0584816532584a64c8e32983289f37078c7cd53218a86088a98fc65b00f90d2e1a583c8a63b155c501508d9dc642341079074a6373fe415e5319911a370c98bc27704054c5618f9024a62710241c75301a6022b126efc5ad1bbd4c465d582f916894c3e949848aa61b03e43b74743a3561d0c6ef530b87fe0eea8e9c09107ee474a8b4c5a522d244fa97bc5b725e6166a975d2eb25ed4c2617d8ac89da7071c76b4d419da63ad46a09042a60f116c5ad5305838e48e2981c0c501860c5a980cce104362eaa778c5b91de14bce14d9300a5b301ac06892d89da74bcc7695301853a00ca97fc40308454bf6003878ca5f7255422f8c1481f7019407d52f985c6048297bcb5706022bb2830d07520c2083477152a192ee4a8464542ef85f644d46cb82eea5eb2e9c2ac8ba2a5e708441058ec4a5e316e421c829d0b354a2e9458ca0a50b4a145ec52e99f8a4ba42f64ed3a0ce350476952ef853e0d02281c0670a054bb65a5830115c14bae17e92e985f62b62973c68f0e994b9607f81010b354b8e21b834e9f3f48e417d8f9ea5c30a441478ad0a5bf406c55a52b3a5663f1296ec1eb22354b6e51681eb19914b660678317058d4b5e74b91c0a4cf073c93352d5800e1f1a969c0c501860c62968c4d50a894b3e2558d98a59b172c2e68c9ea5970d4414c51e5839e479294cd29922b54b269578248883332042498c528817106420580da8c1b12ac30652c789ae151a962c28f2586110a374c5450dd211ea93ec5cd092649f2961c10921f1499693284ec8eb316d42cd84e189c21d62960c35b088d33b602d8ceca57f15e423c52bd82124af2278c55509e1390e2d28e4289e3073c32b86eb22420a9c15081090aee13c422352bd86a211226d4c54d1b514aee02d8b8aa57315542a68ac0a56312b44c046c78b521b1a867c5550a9a2a626d4c5bd219e36a28fed2990cfd463e0e791fc8be34ac48c785f0a56f15b437a44f186a213c295acd99256744c48d552b189aa151a8e7c1cd239d171e16a85c6a42b173490a52af8ce61c02956c5cf0b9a2a92955c1cf23994aa62e785cd195d461e33284d5230d4a9e0f5850ca26f071c4fa4a8ba26e2a2a952c2d921894a8e229845508121302950c45d18394a7e06b8422a53b101c1dd529b886e166a94cc6e308f14a5e0e38a24a52b172c2e68ce0a527101c1e552918de616f2628cc510aae153c54c4c5198a2154454051858b3e4612938c5cd24e136866d08689054215cc2b78d88a51f4a3c2a7855115094a3e6328557155d4a362d485a7162d4a2e646845b183d4a2614785a9056d4a169428bd0a50f09f4190528588b62eba3b2c0070ec94a0e2d285a90b4e2cfa940c5cf0b9a32ea93fc5cf0b9a2f8a6d0c7331b413ffe7ff83eea4fb456c37190c6a4f70cfc1e552798b4a401293bd2770a9e154454752779586155c63b5275a4ea153c2a88a8ca4eb2b042ab8c74a28b10942bc9144a4e7071c1505145a28a111a938c5cb0b9e32f2937c1c7235549b608682a6a4d70cfc1e752698b4a16a45a14f219e4215a42b99004a4cf479c55a52658ade4222931c1091bb549860848df6a4bf35846fb487d8aaa21f292ec1cf039a26aa43ec1cf10f9496e2db84e30b3549660e781cd1365495e24c84951951494e2ca858b24a549562a88aa0a4a707f428f52518b9a42ba920d1210dd60a9492084f0a49f04240b8524d893e10bc2208df724970cfc924c05906e53c866c486570ade3c82639c5a50b4e31ca923cb2b248b16a47d15243838e289a8ecd1d91b353d36868856f1e99480e2a69202a4830d4408484468993126c24c8c66898b132417e90bb0e4e131485f86f6a47b126491e523f8932126c5e1523d8936318291dc499093631a291bc49f085e48d602d8057088d436617e90d8a46732145498d57141d48c6641849318a948be2a7854d189948b624a849918f545268a485bea433153c90c522b8de644fa914c2fd1a05489e24c8e669c7f153471f87c0a447153c7a35219a2a6463c90252178aaa19c24d0c1cf039a268290ad0fb0f8142e634490b8a40f016c1ba52058ab216ac2f546c7851e1b1a1eec16707b9480e2a88a6ca403) (q (ReplayFast.packedGroup 6 0x4e8622d8c84a73f167c2d087aaa73b321c22f8972a737039c28153998b6e0b3a374c54f076e124c37453978522086c1785395839a4b7a953c5af254d4e4e07e87daa6e34dc485b538f9ade4dfe3fc8486a6fb073c8f34ce9803a33a29afc1510e113ec67d88ddaa56f07348f35267930a15344c451f1894e0d9c2204ef19de200ca8aec3010b521fcc8ae8ab48fe707ac3f9429385260a8a8eec5dd04a63e6a745c67b04223a2a888c5a50aaa499a81dc42d26a940de2d085d3093e1792811c5e304ad066e52e81cd133d057e17383f70a86057c5aa819b1275402e98f833f00f93fde2168dbc9fbf169471f4fdb8f4e128c7d8c05908813e06180829705d53c8e12080e322212fee0b58f2295d32fec5a9830115d11cb61fd872c915b16bc0f588ac8bd712b485f86e3256e17aa690c16102d63482793c16102d63c9a7a0c1631f013c8e0b08f229d530a24145823504163d02752c1cd038e292233dc03b1d491926324867a9d273a4c09e8fda9d233a4409e81311fed3a467d88e90912b3aa409e88949f6304cc76d4ea99d7e04cc7464005841e0012751c02d022917be0158372862b43dc6b541e18f4e1684251831521c60784267843d063a130c75183230ff2100c02c81631032026c0a4811501fe17bc9bf4e8ba3ba0a0a2f7c02f0c960e442f787351d1517be07880e102ee17bc7d84ea389461684871816310321792325d38f1d5604c47f041e18656128c0f084ce8beb14542cd41e18f4e1fe40f0422189b6439a0f0c4c3063a03848718163062a100c19482f3082e078411084fb0c964e3c2fa464b9d5640dc8188e8702f23f84098935e8beb058c07090e3063a130c2fa8647033e3ec40bc8fdc8beb13ec90e8ea90a42439a110c05901c20de427d8fdf022a04a474585f502ee000c0cf86470c96487433e900b072e3a8c74e8ea704820882805ceab204a3a948064fdf81e217d20f0c059000e0e44070831d06e600c4015802f065e0cfc19e81e1022a04a416b8e8b02ee067c32391f1243a3aa429a84ff20760e122face8b0bea04c40998eaa8beb03842fa8e8a9d533aa48059023006e3a9610880749d173a2c7f083971fbd20660ad84728dbb1f6c0c58818862b128c3d384cf21c60c7426187f90dba058c9c783148dbb128c07090e302c61e9c26785a10ff211cc2f2831d09861b749c886150c921a840cf817902ee3a94231937c9d4b0c8c7ee46dd8946038487181630f4e133c2d087f908e6179418e84c31d563a940bc819f0c8e1b742314ea59d4e0c8c7525391806e01da9c7c13d02663a2a18ac0e11d563f8401b817702620c540cf527b87fe49ea9c6c0a112254e2e0ab92ef80364bba9c4c29705d94e1e0c5815683c3016c019835f03c14bbe01783729a9f00c401792ee823f05dc6a7811ea0770fcc1fd903a836b06d41398200a70b0e940414013801a004c183498d885a114a4a8c98d17e206544a8498d8332064c4c65383867e4a4a9c0c3fd09954dde0318065057533ee15d937700c633ea25bc4b707fe121a9bfcf5926fb05ac0b18fbd0ff240b2932c1090d49479e8f3856b24c9479e8f385bea6f748e452a41e180b607829bcc10911414dde15b82bb0306486a1e4c40707914dd62cc858d08a54dce5c9830116554dbe187832aa4f310e422a521f892a19c28fdc49b1e8d44c61798328a24b484c1765099a24a11e23a1c5ad0e85423e84c8cd70aa631d27f5c333008e17fa777c06123f53a1e28c90e491c7025c13980da91930fcc19b837e824f061409348b581da0ffc1f280a9003e0f2241ec49f107922560988fea90f7039c03c479f9b9a0bb23a9ce870e950abe1489278818316c4060879f055e21ec22f8021002e16e444a81150ea61da244ac06905b6052243dc0c110b73bbc3cf4809a2621ce2157c0c1055e216c7fd80d1019e16e440488e306320bf442fc2db2135216e2d888548fd70be440142af855e03042dc885f0fd6216c72183011019217e0cc879e8ee341ec3b8480385220bb2400c45f26d11fce14b82b6862b487c03b40d3829a1c1a060c895018216c42dc8809051e1e7c47185cb01a6033c7ea8d17057a1d4c44084c10212125c2e383631192154c87c40c1912a16d42dc858b0f3e034c06780070182236440188670b96345c15e887b0982125c2e3849f06c623042a992c48183162c44a831501821f1e2538440818322543f980d30182108a18ac0070fe621bc2e585b90fde1e7c2be858b062a217c24b87c7258a10fc3a947c790be009400b83730182155c3e382f3015213ec12d431586a2001c18a8367094e219414c855522161f1a3f9c5b901a6033c68b82bd0ea6130408485c706a20d8c84787f320f6200244ac8950ed222be0348021002e046c0a148958f3e22540348021002e04a422f8119026d22562d8889490c71744148857a9047452c2e882910af619c424791448f3f1e7c41188b5000e14cc43148ad852e0be415b4823800e218c29788ad26de22bc2d385bf0e52452c8c58822a6e30864129536f800e14a443153478f3213f299fd21d00ed1f6609587d8a5a3153496847c18a9a1f0201fc0e3007d477e24e93469147172c99f45c7893e228a2d9c5b30b8d46fe03291bea0a7018c8ef4181811a06027b8c0631ee11cee10690528073142439d8038800b196430a8075000a07ca8d4c08d2351) (ReplayFast.packedGroup 6 0xe2113c26d03ed01ee8728f02801301ec77c8efd04c203a42828e57075e030c00481738252021a004c07b1df2089c785875702e602340048ef503123bcc780874105620eca113cef303163bd40c68f0100f63be4158822707674664780807b1df2141472b86231dee4fc4443417380f63be4032817307664414779807b1df21d0470f8189237e3c023a0c173243514162828f0103123bcc70f87411acf441438a47418a0a3c040c68f0b031203943ab8ef5011a01ec77c806502e61d041d9475787fa3c323a0c07b1df2098477e45059de638cc03d8ef90a0a15761078efc8a0b01ec77c81730eae039c77e42e5837a08c20dbc0e70cf501ee3a08ef31e1a06dc2ae807a836f3bcc44981b6837349ec78041b7836e3c3477981b90a0a3c120dcc0d505ca1464101407b9de61d040b980d51cae38cc0728f091c9a441430a807b00ea0e5c01d8f0510ea3bda0dbc74101aa346c68c8207040206d40dc81b71df6359c0c6818b1e023bd41738eb3139d359e06a820105ca115a3a0cef321e6359c72b8e330e8143ce06180d5040200748798129236e38cc72b50f381aa080400e80c321e61d026b3cd670a323c347828505112704cc784450587f60aa41d785051e02224c86fc0e91df9359e06180d504060074879472587f63c322aec2a9036a3bec135808f01aa08040d68ef7003a081c06190f31cae1c941fd855c8e83395c3a089e99dee084477e489382e609c41fd87d79ee237ec047800d801a3bec1c284ff21291d0672b80e501aa06b443a8e531e0a13fc78683fb1ace386c78146bf836a023c77d4659855208022aec5191e09141613b80ef02ee438c0418f03003a0cc410184ff0a0a04920fbc18300c60ac42ae91f523b6489400781f68abb0024005874087573c341fd83fd07ee3c147858f071e120e2483491150fc212d4293928b0aba4d9c64e432f84be08d414342ab84be08d43eb8e8a807309bc077803905563c1420083ab065e13fc32ad3e121bd0eae03486550cb247fc882812524360ac407c8e1f1e0202ec0c48e231dee3bec9ee8efc865f224c05d8ef6855700e4077826f0a120fec1d58e4f27be0e147838f03065e0ffc1f0804f05550eae35e86bf220a465490d81f3801e07ca01cc391074a0eac7828f0306620fec9ef80390d7a003c4f453f3875e03bc05d8ef727e3082c77e53ef874e14646ff838ea7db05e413186e4a7d7055c77a53e9811e09a48fa4e078682381a8cec2651e190b9617280c7074e00c428c838e8acb060c77942ff8a86097c0478e01046a19ac8ff86bb0cee46742b282ff05114f9e6ac8ef6a4f70b0c77f4311811e0c426eccdd91de90c1e105820f1dee188c72b422987c249ea0d0c26100ca0c1c8c081a1034e08cc1148efaa7cb084477b53e3872e3c229f0c01f1a114f7e284833107f60e129eec1a5046a26646e6cdcd10054f6e94386a924e54a8695092fba5f6118422d896ea7b324449ebc55712cd3b562aa8553151d2fee2a9890a8f9f2fec3e74d319daa2fd259fcd3117a52ba65748ba505f22cfa9eacb3917ee0be45d05311a6222b9c1808b50a6230bf417d8ad295ab2ba417e82fb15a93c5697593109e234bb417d82fd159908ee21a8452846f08dc11d82351e2908de78882371fcd4f4e9798dc2a7a304344864d559aaa385a9e7c04b02354f3600f838ea79736e436e8d48a1e3037c87853c980b2046a6aac6dd1aa94f1e1718dc2a78b01549cf456584d61592008ce1d1ee200441bf4481831612048c453c181da0fb497f49e593ca4f029e1c2fb05fa2b424f2c195032627929e0c8f9033223ba9dfc10302ad45e609d9178a6130bf498453bd963a2e1417c8bdaa4fb26844f3501f8e722d7a794c04f01053b3e2a7927c9d6710b480f4e7187d239c2758c4a706ce02626f1c4a31bc539fe1b18d2e9cc708ec11b8f8e9cc302841ef4d119a2248e272ecf291cfd0a9673082a51cba08d473142a5846e08ec759416782ce0a92730ce611d620904767448d886a123278bc1cd1e2e2ad29ddc031005e0a7a3ccc4a706ce1e646e953878b9a153c24d8670a39f15348e74ec38f8238fc380856f1d8535be24c8b7a887700bc21d8d6f270e121a9dcc49917a14ede2eb92b6a76712545bc53af892a12645c3537d893232aa92ec499092a2f72757c36d1d5d490e26f81d51ba50a5614a810b0545451e24c86709bfb167c2d08df914a237f2754d1470e151dd63ba857709dd38262a991e69a630bec5be4d2b8b5248248d54d25a4ba490c5554d218aee0a8268ec1cd0e111b769be810902861b74692857d0b0611541d3879d0b3e167429a857d0b0611542298519071a34840b58d1c9a431e749d780690bc216742d087d90c6e19f46908197033205ac0c592851a560ca40778e091a62388c7544d25a7660ebc69253b38b3e01340ef81af03b64ecc9da53b18b3e01340ef81af03b617849d846d98d6e1b629dac57d0b0611529d9c5e1074e4ec63ce82569a4b1e740b58d248dbb177c07784cf075e1e74041801b0dba34829d7c59f0b4232140e68a0ea6fb04349be859d0b4225da9bed37d0b4223d44bc939512654df62cf85a1101510ae2aa937c802b0cd421580149c1309bc1308e08a75b09840f953ab87d635b29d4c4d323194e9e25d84cea42b153490a53a5a60e2e0a9d1c59d0b42167c54d81cf1925)))) (q (q (ReplayFast.packedGroup 6 0xc741e0800f0022037401c8e5700ea38bc0008078806b003c0058ef3006a05dc03ccefd1de600e407d8e56806b3bcc00880dd0072395c047808d01663bec77a85672321003e01c855d1cad002e77e80350072395c0058211041e01ec77b81ad1df1002e00880dd0072395c0308ef31e02060c00591f5244a478c03c8ef905620414007882880f300d401c8e5700f200ec77b8107835a0044062820080f33bcc78081830072395c030801101ba002c71991ca80ef00e472b803d00f1002e01a8f011de60044062808f0002002c77d80771dee06bc03d80790c1e46e40828d591df1041615881f080f7004406280391cae083c1008ef880f3004406e80391cae38cc03a4077806a3bcc78080391cae084403b8ef905621e0a03bc6bf006b3c0401a808d1dea00340048156806b0aa477981830022037401c8e5700c247d48f18ef30072395c00680090e7e4faa008ce2f00ee3c1c04880351e0a100403c806d1dfa004477c82610072395c10780e9001201ec1888105236d01ee77e80111df2098407480771e0e024401c8e5700f200d47828401041e01ec27f81071e11041603c8efd00223be413080391cae083c07481b903e901de01a8f0500ee13fc0088efd020a3c0403c8ef904c203a40fb8ef2820b00d4782840100da00e472b8efd00223be410780091c463bec1d1882d09fe08a41cd8f03237200f43078105070101e601a8f0507563c341fb8f0700ef0e8c41640358072395c9f18efd00223be413080391cae083c074872d1e1900460d082731df63c3477e80e90072395c01a839100f23bdc77f83a307523c147848f0300ee004203cc03b042201e430b867d065d00d60d082731df63c3477e8d1b1a3200d478285191a6a20b41a48f070a8607ec6a1929b1a8a3bfa0fdcefb0072395c77b825504220a2a01ac03503f608a478341fb834209cc77d8f0d006a0fec13b8f011dfa03a401c8e5700c207ec17f8ef683f706b470d40358072395c7818395007a00d40d08f0d07f609cc77d808f04ee3c0412e8efd03f6084477b80111dfd07ee07480391cae1594777403583423c341fd82731dfa03a401c8e5709fe07ec1598f0704523c0c01e8331072a089401a42b39e1a3bec01c8e570a8608944fc83951e06386c77b8255051708d44d842258072395c1088ef71c363c0c03b8f08834301ac77e80e90072395c03080091c2a3c1c04882251e0a06841f9833704223bdc77f8f0d1ca61dec13284ff1e023bcc0c18606844b01ac004840101b600ac28c90f2834301ac00482251e16100c47180db03423bea112c0391cae4f8c1f980911dfa03a401c8e571e1a099470f82b31dde13fc01d8e531ded06e61588ef283433c342a187b282e701b406d802b071d049e89e82028247020c6ff93cc80733bf40918f0d075e03bc0b98083003e4fbc01c4123a33a03a478683af1de603bc0b987411e160ff40bb8f051a1200740278f711e064f7c1988ef9070a13fc11287d6820b0e64784401187f63c2413280e9072e041477d808f00223be4183872c80233c241cb877b1e023bcc71981830021041613280e9020a42541838ef8820f0e5c1cc8f0521ce3c0a01cc0391df104161cb872d0ead004e7258ef4801b00bc0918f05020e3bd400683f107f20fcc7858f07090a0f42006c1050516003478580131de606e40788177112504160828ef902463c1477981b9024e437c786850903ee3c0413a8efd1df60c1c1cd865d0d82393c9ef8f0721b63c0a093cf0d21be041c77a800d1e161214783846b020a3be40918f051de606e428481f707863c042a182751df5041609381071dea041408185f4824f049c77e80e91de609dc780818304e63bec0478eb2824f041c77a8105005e006c0108027005a346c68c82010406145497b40138042009c00480dd0961003601680131df2003413b865900263be400682771de606140dc80f1024e476c04791731df5049e01681a109fe080a006cf0102463c140788ef30766049c31c86c123c6004c77c818500c606e486f91db27d200321d9c0131df20aa409184ab020e3bd4082802d08b20812009c0131df90a2e016808f0a39004e78680e91de606140918f05037214241838d7300260e12083c14d020e048c93c41a182463c1477980f10042009c00480dd01b6100c1ff8f0b0c9e3c1a091cef302ee141477c8efd037203a48df919909fe0ecc72b820f06223bec779812305623c0415481a10516023418e8dd8851703a40d0828b00163ee433c45058a3246621d9d19907121414017801b0766020c06391090872114a8dfc3ab233146de7808e231df5466601790f388020e8c1c748939c3a14164498ef28247100400d83a302463f3c72b41239dfa03a401783a3071e13fc0dc8e3302464414002850482473bcc0788e3302453ace0dc80f1005a476c112c2a9040901ee1128eef09fe00f403d451d84623bea28dc51b0a3a166a2facd191a3616d42fa41b99d66097401682011d663c3413881b89d673be41338efb04ba00b4118487b8536494c92d4381841e21ea03bc03d06620fec1c984ff07021b0430c8efd01ce38cc03b4e4d81ca04f403b4e1f830a3bca443c26b26411d5e84a8ef88e833c2477e90e307663c147818331072646740748ef302ee1c947b8837e87674f8498983b30a0b146477c43b39e1a00e6779817727e6) (ReplayFast.packedGroup 6 0x2c1a286c233161e143469dc4ab1b321d343ecc68f0fb12c3e21a85e30bc2177433f90bf1b3212ac243937508ae0e8c39148ab83322caa3ecc28f2356377c787911b05461f64074820b04c234ea1f3c4350bc62c3c68b83e71bb63bdc114852710590f9e58787e11d7a38bc2ee85e10bc62c3c68b83c707ce2f342dc84351df222ac07f8efb8a360b2a77ccef507cd3af65878d171d7a14d2717c5dd0bc2178c5878d17078e0f9c5e682f305c52f3621a8ddb1dde40ec11489e910590f9e17982db161e178c1798ebd179a0c4c1e38d17086a376c220934108a204241f387f91eaa38bc2a68ef91df63bf4934845b200a3cdc8004efda5d6338277dcccf14563c5c6664ef997724c246224bcd886a4e3c3f04b0f9d7a0f0417985e3086a11046fb9341021208a492683a11dea3bdc7798b0f17993bde2d884549deb10d49aa4bcd979a1a945a44b0f961e06645b74b0f85221a9434985a9161d3bce5e5819918cd3af621a85e31cfe171c1af83671bb63af41144eef886a02546ed93410876030606090108b1b35b412a43c1878237dc21a85e3045216341e083d31cfe11041af8ebda526114621a84509d6739fc21a85b11a5e376c1af82290a46114498984548783163429683c09caf0afc18943c18b1a0f047598e570a5e12d49d24eb3878216342a78c9d05e6395c25584b50a5e4a1402f928a9caf10d42f1848708ae114c1a284050a5e4422404c8092375194612f8650878316342a78e570a420bcc2e187290e4e1cc48a586950d161b841e08b809caf153c64e43c18e720f042758a19193622b458e8d77096a393e0cc8c8c89d70a4427543c193c22f545ed915d15c235dc25584b507822f42719c2fb1c8538be98893d49c5303047fc458d8b1a12d417985530a9e33040cc8bf28b1b0f4c286c4350bc6122e243906908ad0b962c685850b261664172432f865e122a081c10302b910ee0888113006509b62d5850c820b09b408243c7878e10ea25bc49d096d0ef61f983bc9c3f130c05c4dff899a4f026ecc4a72581054e8d981529afb037c9c848e380d6238a6b9c2d126dd359e2168fda9ab303b49d54d3f8a9a47322f8c54d0be134862a892aa9a3715546be427f87f609fa3f8c5d30fe13466179825a93d30a6c92d41af83b6077c0d7902292e70e7c67c48c380ae44ea455c115022e01642e34831827e1fa22f4c58b1a7d061e0c385e91061224e13b820690eb0cf48aa486b832a06644a6482986a2042422247f38b5e1fca403c3c304b51f5e0898365088906fe0fe81be8f6712540a892988ef3136c6e94757885a113a3a0c2f90e7f05849c4472d89a6154c87d87808e4b128c26746ff8b42230a192c2f3064906ce0d984f71ad51b6687181428d7f073c46a46ad82a232fa33dc20b1e4519e62da84548cbb15342aa8a6e8a1b135c2ac850c8cb3155c8a34237811e483a04dc09b046e3c4a327c42f096a1ae419f84508c7335c455142c9a7760d1a093c2c9059609dc0934607885a376c220805906e60cf422a45f589a61f8425381091a5e0d440834147a2c6051c979934c8ae3197c10a4567839a159633285d90d9a1a2428e455d8aaa073c37c914b0a3b348427645058e96452c34a873909d7058499a44cba03644fa258cbd90b6625121f8c559258d0f0e0ed91f903bd0f0624b84ca876704c40998e6a875b01e4272911f10d50eae2cf8ebd210d0e6e2d3920a870b453c3a586950b824afc17643819f863edc7b98e850ef23e82197c15702ba062c243400587ee001204dc09b046e3f941208ff2862304344b9430987f2131c1bf86d908c50c1e17c830117790bfe1d18cf88567195c2b884ea855704047e3428b8972100422b42878aa6153c66c422d85e640da114d37f220508960288d8e83f7014405441f78a9e0d4c26a86ff0f01041e0e68107054d07d6026808483e74b2427641f18ba236220dcc1cd0522482a0d6c54d230d06861b4880682cf15c486840b98b4a15bc2b58cab02ce32cc51281cd05421a1436680b909dd041e75084ee8173041c05c417d8bc64e9a0a3c057009a051a0b3c5a50b4e148465c4107885a320a05cc35100f704746414079805e0eb203bc2910a9a073c9cb821b02ce35f203ac28f26d100e621691f0806b155c35640138aae028424d90cc8023091418482a0801f0d843be400d82123cda005c49919150026060931a800b0ccc714400387ca02b2000c001233a3bf2000c0011dfa00e472b820f00163be2000c001007200440028f070e4a3c147798e5700123be4001860f236a46e420f882d09fe07cc38a400587ee3c32001c0091df23bcc01c8e570262004477e80010e4a3c1406e807500ee000c78190e709fe359c0024009801a004406293e71de600e472b81311dfa003400880dd018a002433d86170cfa003c77d822d05563c02007c6170cfa3bf400880dd050e08cc314400b9dfa000401c8e5700164f92006c0010552003477c8ef30072395c3888efc801b0aa405c8ef30022037401c8e5700163bdc77e8131115619ea005c011018a21d43928f048003002c0008ef9001a49ec01c8e5722d627a2006cef30072395c098800f1de605f477a800b001a392a007c00b00023be40078ef30022037401c8e5700c2472c001803b20a63bdc1548106801f00340468012800300e472b8e33001e004406e8efd006a)) (q (ReplayFast.packedGroup 6 0xa4414c898302a20eac7d9811704763e1a1d5c983092a49c486d80f51ab240e475583e91ce23cb402c811501e23f8438a86310c3a1c2c1eb90f88533064c0868be702a23e1c08b842d023a03d4325416585e62d640c9893e81a7144c87240958bc6133a02fc10d12ed00362f1934105e60f041d5800d0b72025428285a300be12647a3405f8b460bcc1d583c1001a16e404a85050b6a178c2f085dd02ca2d3c572805f01a6126c3a38ebd178505962f192e12786172c21a8165172a2b44962849b16de11048f8835105322e4a0b2c05f02da1ce433f81652249168e17983ab078200342dc80950a0a168c5e68b9b25c2017c0b68692979b00342dc82f30bc60eac1e085a3012a141424c805f15b61e7e1478ddb0e3b042434945059df6178c975871d17322fbc59892e10a0a12ac6d58ddb029a04243cf471d8b96178c0cc8b5709320a4493190f8812b00342dc85a305e60eac04a871d0b96178c24c915b242606647888737095636ac0a68803169502565bd800d0b720bcc1e085b50e3a322c6438b1322ba283a006c2f3001a025438ece4f17b508ee0868978812b0034179895105e60eac2f1823b220600346ed81090e3a02545f88b5909323e7204ac19917364b8459985d10e720be487c867f242605949c4405f852217449618df6801b178c21a823b0912440c1e082f30756003402f8095033212ac5cc850516621c740c9898a8e3b10d42f18441067e17842ee8bcd1a2e3c1204acbef16ae172c24c865722423f346fb405f87820bcc5ec83c10332322a006c2f30756017c00693b91b7610d41e082f300be003494283a308a90036006805f0b96178c21a823b091212ac88182f3075602542f085dd1d66203424c871d258a0bdc5638d3b08be37dc220892d067e016497983c71ddd3ace930800d052212642e583ab21f1003602f85a50bc60bcc1d58b4f1d663bd40068dda9deb4ee46dd4eb385e6017c2f1823b0bc217745e88747969e10d424484ab220637dc2208109067e1d1c77a83a117662f3423089488e8f0a4457282a306021d1c33f43c7a27a0b3202fceb30932178c21a823b091212ac02f85e3086a08ec24484ab078e4f0c40243c78bc63acc24d8b6f1ade345c1e385e10bba2f340c989369d670eac7a3423b8756053411d84ab0ff23acc7818f4705e612647868df717a13c366cb8df71add365e8dd8d9726893c0e11d87f905e63c0c6fb8bda9e0708ec3fc8df71c9d3ace1e082f31d663bee668819918013ace11d87f9095605341e082f307563aca770c2fb0b96456c39b92130ade4cd2759cdf70b96002c338915b0e96484c7708bd905f64ce499a4ead89322dba719c499173138be6db8254814703840514e298bc2177477d4d3b893236ea5ffc49919190f061e084eb8b6210d425a845287830bcc1d583c109d6178c5ff82f30a1a2d2a275c5e30ba22ffc14891071d6e456c87c92130a5a13aa5ffc5b1086a34bc6ed8eb31dee08a4303840507124392275c4eb13c207345e944eb89d6393a435c19312dd12f62bc90f887cf165c09343c18a4e0f021e2c291039a34fa1e0c5e30a660f141e385b1086a0e3c22a43ab875614cc1d58d3b096a12ac1f383c1086a0bcc25e8ef3035231cc5b58bbf0b7e1c9c85f91bb18a9088e29c8222897f40648138fe30e223ab225ec413075511460cc8bfc875734ec25e84b5095611442dc83e7086a178c04a8e2910d616cc22a84bf22060d14786859707960eac5ff8f0319252ffe1798bff250a4a2c02f930697ff0bcc71785d717fe48ac42f4e2f8bae0bcc7178e3324562dea786c4350bc2177439144bf897e12f42dc84350bc217749df83470e6921ae69d84bf08a216e421a85e10bba21ac9df84550fe20d1c28993129e0b16e4834845490d721ac1f38d3b096a0bcc782852d05c521ae1798d3b096a3c34435854d032a06644a54f0d90be064c9334f0b8a9a306a784cc850a9a3222783c9710a9a25d20d5c0e303553c1608b90c525424c9a781c54d193938be5ff8c950a9a38bc1488ba89e03153463b4eff97aa15645eb4ee1973206645ab4e6d999233349028cd09c5f170c394914b0d2a0a8c1508b8109d6073451d4d779ea24d1228dc5e10bba146c1674b3f967e325269dcd7708a12c3e5ed913f17b122ae4ea854d13ad034e2d683010bc6390c2de84ab0e5236ac34a80d290bf3b845f64487821a24ca228c3e707820bcc2f18487169611440cc934116dd11462f184510a1b06645bd44879156143417985e306260f9c1e0848717b60c045df84510a5a14bc16d92852135121e455850d05e6178c18983e705f2121c25584b50a0a14bc296928b10bd141614b85051b31121e21a8dab090e0534384845321ea115c0e08345080a44241d084fc91570bcc1f38ae107820f9c0cc85e31c5e178c5898451878e1ae425a841108a114362868eff161e105c455854d165e066477f4b0f9dfe39b42868233161e153478085e307ce36ac75e8b7c961f0f9c21a85e304662c3c5c08ebd1a761222780c4ab0fb336643a5874d22961f6277fc3e705e63bf65e98ef98a9a2f5a5aacb510a9a2d5275ec14d0bc60f1c21a83010e0e1a743a886f70956121c209845097ff2fdc2a68bfe9cdb0f9c736854d192939b61f38c9e8c7b39b431e450d87820f9c62a82f307820f9c5df83c10bc614340cc8e2fa682) (q (ReplayFast.packedGroup 6 0xbbe2d582ee8bd300342dc85a309764624200841721ce10741108fb31a6a0b0400f85051b1e459a0b9c421083a05ca2d1c453083a10dc69a458da1c6052229ec151190112f600c80270196046c18b916e88cb0bcc71743e9897208843ca858d09fa188c0a143aba7921b62139c19312f1092e0a883aa83f3092c6414127801a17742f081270b6649c40fc8273276614cc296852716fa2dfc5ad872d082e2daa139c5b30b7210b46b387a71f6640442298ef700f20e8425c92f30e6908862f085dd08960e8c71d873483f3034c0c98760824f0034093883b1042125411081f9106908867a3884083f3153c20b8816824f003404a84ab24e2049c5c7849503f204245d3841716ea153c25e90d683f3049c3d38b82824f049c00685e10bba08843d381430db207e413985970f2a136c4634273801a07e413984fc83f34ecc0fc83e924a22e02139c0ef083a02ea110c12705e605f404a811f097204242dc800d0bc21774139846504421074282858d071e136c978853c8b1b11543ca84390a7b2a8c27e4505805e007c08d42218b724f2421c92f104421152232cd671f6604446d7826284e707e413983e997122e7424a8f470a9e105c5b842739e2e274445584951e8d07e64ed8ba91742153495b412785e60b8c093419f83f209cc01981d70b1a13f2093c19f0b720bcc2f085dd25b20fa42168d670f4e3ecc03c826325e61e54714812687d3067c069819312650f5e0b1800081e716e4079419f85e617842ee817d033e0b7616e829d076705149e7814885bb370c4468277062d067e2dc842d1ace1e9c7d990110222098c27083e681a71774179819f01a60f042f1800d049e1e9c0848fb31ace130c16e82a30cfe1a24909873307ae0fa45f2885907650fa615186890e6619fc3718ab517ce054426784ab08f215b434943d796b22ad45ab43c1851a0a3c14887f5158d0ece600885502a2200c97582638fea098c9794385976a0e062a68bb885bb0b7424a8b4c85bb0a4424a82dc81a7034c0cf42dd97ca02e43494293a6261e52069c5891f6610b422987950972034a131c33d2075093e7d9842d0b623bdc1d0833d08a6149c989419f812a012400682f3097646240cf8bcf022e2d2c4a2824b82a204340998f64839705440e5419f85e62f6c179800d179e12540db819f0b66003493884ab05e6092c2bc8bd902a2093c23d82630ce2367c3a591c10a862f5a131c2f3033e16cc5ec81b709560944178869d0ea2470429b8bd684a314fc5eb424f85e6067c2d98bd9036e003493884ab0dda1b7c34e874f0cea36448e0853917ad092e0db819f0b66003493884ab05e62f642d2829102a21ecc23c86e70dda1bc434e8d910a7a2f5a0dbc2f31695067e094800d095601241798bdb036e092c5a584c3033e2b820e5d1fd0e71067e2dd8301179e211c42289e108ca12540a886db033e1c2421484270396070c2fb424b85e60b6a0dbcbdb09760c4c8c48b4b179e05449769028833f42649c4416f8b760b6a0b2c151092a0e12092d0ef0696115208fc5b900d601b40688455062e166416640f388aa4d6413b85e88147016c27d8a5080930034051817d231205940248fe10552409409484c305e608cc816819f02de03cc75580e71d16047c0c18125239218da08fd02d20620b0c80b820f0e122722079c129027e3e1c07480f3023d067e131826120620b0c80b416f801a028c0be918902ca05bc755813f1f0e05ac79688b5070105be006817d231205940248fe1055240940b7903105861c4480b416f801a05f48c4816526290126051800d02fa46240b2902509860bcc1899031205a4c541318129046605bc0cf8eab1a1204fc0248e70833f0bcc16d823301ce3a2c107900d202e149c6a1416f84c604a40bc819e82cb058c0b28f59014605940b78148833f03a41418649033d059626180a302c60594094817501ca093c78c8a710c6e478c88291950c8e18540cf8f5305e606dc18f8f3d1eba092c3bd83131e9e3d24154820f0c89093e051816500de050c20b822482cb028c0b1816102c905be07584110f390596094800d02ca29c4882816f052604fc735824f04a23b440d28ebe8527000412782511f5606947c9416f82ca03e4031808d052604fc0b742939cd622d41288d591dda3afc7f58ee682df02340a68e71116a09446ac8fd11f263fac7e441659ee604fc74c415fa2324f2206fc0df234d028e261800d046605942e5815f1ace1e9c7d98115021203c407e82dd1fc2018c39290db01ea356425590391d563cb4048813101ca00dc38a816f02ee18c48f1861d0c8e028c0cf83d71dc2176449a8689076a0a4c2fb42dd82be1e9c8d7800d05e61e9c6b3811501e2009c7d985e30bc2177426784bb21b603d46ac82dd089a439c97284db10ea102c12e808d02c605d478c8f5f1ec639ac1d983f701ca387216ecfb31ab210b477b8e9b0b720b7487043ab821a25b20afc00d012a12ec8c4811705e6057c18983170552097473888b507563e1c7b98fb71fae3f44046817501f203a41fb91da82bf025425d84b902bd0a66086894482bf00348c4811705e639c404988b5049e0944076829901b609741d58f871f863dcc7eb8f931fa23eac03181a502bd0eae0b083819fc240e4812903d0256474a14cc11700d201ac74f838082cb178c267800d05e608cc25d918902ca) (ReplayFast.packedGroup 6 0x4fa20ffc2f302e602540068bcf02a201245e8925d03fe1ca42dd82f3161d07fe2e0847902fb12b45ed40d381a605f20fcc10d128105f6179817317a63be495b89e082e700340248109012a178c6ed922d02e606642e88c85141e3c242b341738a5e06642f181091bb60254024800d02e6054463d4173812a01242f181091bb605cc6bb8c8c82e7178c0848ddb012a0124006819918f605440b9870910061a5c2578a0f039a16fc64285a70a42321a0b9c5e30212376c02480950b760bec94540958bc604246ed8094824f0434497407b8bc604246ed807b012b012417985e30a1a04246ed8b4a80f7012400682f3012a49742e885a9021216ec2f1807b1bb64a142df872917ae19c42a6852f17a503ce256816480f70bcc04a85e300f5034e2f1926280f7042403d83011bb62f6a03dc5a900f616f204ac2f902e607fa03dc1730e51012600680d3024e03cc04a82f9009201ec0fc807b05f205f40ffc729226507e60fc81738d2a1cfa03dc1090f4e178c65082f9099e12ac6cc874b0d2a14f49c4404981e6034c04a82f9052e012403d8127001a05cc151867f229642fc34592130d4e42dc9c48e3d0d5a16b49748d991bbe0c0c1fe826b02664c320fcc5e30e964d248dd41f7852e0a8c3448733226502562f180d3024e03cc04a81f7175644ac33f84cf217e4b3a0fbc09502e74914079411f8ea6366204ac0d3024e03cc08487a7170a2e0c17e932b012903ce093807b01a6003408f80f302121e9c56640f38bc6133c069807b001a049c08f8ad9159e2b6c93884ab1d2e47040b98729229636fc0794173956a2b6a079c4ab092a17040798670823f178c0fb82fb012a12ac0b98809164e12540a8811f268905ce08487a7163605846cb412780f600342f1812702e62b6c0fbc1f903ee133a0fcc1090f4e2c720fbc4ab05222ca40a884950ba21ce433f86e3242611ec6c890f90a7e2d0a0b9c12701a600340b9829703ee28940a887eb0d2e448415181090f4e28620fbc2f90a4e14b40fb868d115a32e466a81511a3907de17c817d852e452c34a82a3271204240a887a7190505ce09380490a5a14cc5d08b6913b607348d586850cc21b540b98527174905ce2d781eb09a6143c1cb8214824f178c9a4807b0b62178c2f085dd024e10b43d38fb3099e11541d08d4f0972439439a852301fe0a7c18a81bd1ab20952093c0d304661f6403d80d3024e0bec566412780f6034c0068127159a1ce433f90bf242644d49a285ab02a2149c5914127959a0a44588816d02a24cd408fc69b0d3a1b7c3a88ff508f103ce23b853715ad01ee179807b019e047a03dc0f30a4e05cc09380d300f60bec20e8421082e103c2e885b9001a05f4110824b03f236f422a84ab028603ac05d852103ed07e629382f30bc607e426780db095607fc290808705c60dbc402805f1f763eb47cc8e7b041e424a125c4bb1b7908860b9812701a601ec17d80f30842103c2dc85e303f24e9c2ca84cf01b6112c0ff851e83f30bcc06484bc82fb05cc0798421082e103c2dc822502fa07e42cc843902362a8c00c846501b607fc16741f981e6003420b81730a4205f403d82250a4e049c06982fb0ba216e42f085dd13d236f422a84ab1ad607de232851b04aa0a3440282190832423c72a417381e6105c0b9419f8a4221d203dc0f3082e01ec0b9cd671f66148443a903a80f7178c26780f3113a103c2dc80d3001a0bcc25d8273023e0b746c0807b03fe0afc1108f7480f7107420b8d8103fe4e642cc829d0a420eac60f923100f6315464a8c9f076e07da079c5b902e612e40798fb302ff439474d41738b46115a079c5b905e6178c267828b097610840798173062e11542cc82cf11c617a2079c00d00920a2c2dc85e3082e049421084cf097610740cf811702fe049c17980f303f211542cc82cf1b6e092c12e813d010e3a0c73b81751d0239e473a827f1d1109760a8896c83f3105c20e8d35003e363c08b824b07ad04e609e8139026639ba079c25d001a0124210841d033e05fc09380d305e609dc04381f9218a4d4c0798e930a6a439c27e8151038209cc96f898083f3178c20e8421010e133c14585b9082e0494255814d05820b8c110852d08aa10940fc811705f60b0c1888d85101616ac26b8559240a17c4174874a85873db47e08e7d1f7e3ebc099817507e60e5c9cd419f8b721074161819f08a90b0e69a86550a0a050a0cfc5e3083a133c2d985b90b3210e40cf417f8b720bbc74d845708aa166421c841d02fe16cc0cfc3ab07d214d20bfc5b905de11542cc82f308ae12ec0cf817f059e36dc00684b9082e04942418e9b022e0b0c7bd8f891eca3ddc7c18f791f0a05dc13f42c380920bbc22b84bb05e616e422a819f02fe003420e842109063a6c09382a90622361404384bf0ab207e608b81f8833f16e422a935901e60c5a0bfc04905de115c25d84b90b72115421088e300d6107420b8483086e10e43ca8e9b024e034c00682c30bd2032c0cf85350b7616cc04381170bee05fc17d81f882ff3a9c7ee902f072e05fa2fbcf7f063e3dea2f4c06b1b02394c049825483f307e44bc42ef8bd2003402485b90b4612ec8c484ab0802049c06982f30bc2177420b841d02e634d400f8e3b1b1e0a348738fb3083a34d428286550286459c72b827904320bc434b91210e720c44177917912f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7640e3827d0561009600384bf0fde05bc4368007004a1e32158c06b1fce340c1589040804b033c2e28477000e01b40128017207e00343ca82bd08aa12ac7fd90cb10de4ad40e081cd06e22192282c5cf26d913be1a885c6897f01fc067416f82de033a25ec06d26a9033e18c80cf1fd212043bb8769097a128c68b8fb31ede39fc3b383510ee21dca25ecfe9090203043b4448180d2052218cc06902923a4c3b240cfa5b211dc06880cf0a660c642408527097a0bf47ec44bd800e01ac43388db0f191206299912288ef210c294885108ee2154297878910960e6c148880c88f3084476544778a66210a232c5a70b52271220cc04b01050fa62f0832c87b3028400043d78116024479543cd87a600121e3c4a308910f0694d8ef0877b10ec222404d809a077a13bc52704ed0ece55193c909f90e9e02981de82470e9c9f785190062048c0628202820b060c158888b02090eae26981cd09dd0e162d08c26863f42ec8608fc485270a4c87a430b8b961cb2177ce6300010ba6047825f23e90b761de83cd11910b0e24187f90902110a160c2c118da155c55c42c18aaa154c54642bfa572098e55c855119ad07fe0e691ef231507de0e0923882bb134c3c0407ba3e216546e94049876e0f62006c04900f6003415f815d03fe0b045cc85e31916098c08481f684c732a40a882630f5e2cc215fc2bf058306640ae42bf801a01242ee85e10bc607fc15f815d18f617742f085e3057e2dec0a88c87058204344b785b316261fac34b8a0f0d1e22b2160c263162616cc435415d83fe01ec02482f30bc617842ee815d17de0afc5e8415d801a0bcc0ff807b0bc617842ee815d17ca0afc5e7415d80f60b041798bd90bc60b0c73f82dd06ce0d7c1b681ff16ae05445fc885510b200344f58195129e06dc6ed8aed05b610ec08881eb03aa057480982091b1e095216ec07b05820bcc5ec85e31a5d0b0e03d82c105e62fd40ff8bd90586154c8018bca85870bcc03d82c117b2173c0ff82f300f62fe4269842d16ae0a44024800d24ba178c32b90ad24810b062ee85e10bc60bcc0ff82bf0b9e0124006925d13c214b45e98ef90acd0afe16185b30b6210b46978ef7057e353c16042c3885a376c6978ef7057e01e4160c3a1262509de299852d04ed0afe2d8898c851714b4405427f8fd645d445642778b6210b46978ef70c0e0d6c9ad42738d2a170417685790de909a60c5918883ff0bcc03d852703fe2d5c0068be502a201245f79257180209a41798b570ba2367c33a915b0dbe17ac6d1854317f909a65fe854d0a422fd2131d12b225e1faa0ffc1ff009201ec006852704c606645cc42638e7219fc909826302a206646544263a68a066466841ff809201ec29385e3021206640fbcddb191506de21684412076092c7fb407b821606dc14885d100f6012400687390cfe1b8c90981730d4a1a4c2b680b9092a054487c8d9108fa14fc66741738e721a2439990bc8217042c0cc81fe821707fc0db82910ba201ec024800d05e6497408590f9070a3bf403d81b70e7219fc9098049001a0bcc92e82910ba243e42f185e10bba34bc6ed8d17018207dc131826917be213c0ca815112960bb417b817284d3154c2a68bc884c72b9c2a98ade84a305141d9802d087203fc0d493188217012400682f324ba07fc0db82910ba201ec2f190f9021610b473f91f1175a153c5dc410b8e7219fc90986e30522174487c8bcf02a2042a0ffc04905e607fc1288bb305e601240db807b0a4a2fac2d3825d85221a4a128c1ff009206dc03d800d0e721a24399825102a2308429290971949094603d81b70e7219fc909934503fe01242f18c351cfe32320ffc1b700f6012400682f303fe2fa465181510e7219fc9099345198907fe02482f303fe217c0ff85530bae06dc148807b0092003411987390d0a19fc34386890cc2484c3208733212e094465281511452064c1768171039a0c7c878821684a301ec0db87390cfe484c0ff854d0092003412881510a523082128d345199d07fe0db829100f600347ce8693092a02e20dbc07b009200349d781b7170e173c45e81b7009207fc5c9854d172d07fe0ff842d009206dc8f88b6f0a9e2e5a0ffc04916f606de0cc81ff036d092e19e931283ff003402493af00f60bcc2f185e10bba06645a685cf03fe092c7608ac68497003402493af00f617742f085e305e606645a685cf03fe3c84408880d04962d4c2d39005078206544968ddb0222044c6d78b54849717742f085e305e60664408880d085a27a41108195125908862168ddb207610ec19e844083ff2044406842d08be116c6ed8441125a2d1c1a88d171cfe0d645a48b510876154c83d92c516a627a45634189a6122da20becb710a9e2e720b9c113085a16e481d8263067a165c1e3843a820710941bc8de881a7040c8c481891b85025600c85ee80f704242f18ddb01a6012400682f302e6497404a82910ba216ec5e88bcf02a201ec942852517aa169c2df87290d2a170490f810b85e209440be847a80f70bcc0b98bd7012a05cc024800d05e649745e88bcf021e042c0ff8221084e15b403d82331b0e0544085810f108a211c14885d110060bc4134821f02fa17ec23d86670d3e1b7c86a82230e9e47040c8830a8443109c2b682f302a22114423829117ae0ee46c3880305e2087c2fd8191032e) (ReplayFast.packedGroup 6 0x50a1d3c253074e095a385c2ed0a9e302237aca8b0ce11b9e2d28491095a4a4236fcd6706e63eca354c5d1242d191625a91d4839712540e5463d86b210ea31bd2390d520c0a318c497189917ae2e585cd19b117a61c4903a88cf126c57843818936300a15cd14b02cb44b43d340f3802e03cc6238c3b15fe2d9c0b282b9186612641c08273185208b43748a7d0aaa456a139c30126c612b40a882730e950e060798c1c85732d9c6238c1d09460ae49a08c28857312540a887070d36078632081198f4e3ecc084811882cb03cc5dd8165033230ca0b2c0f316ce30ec6238c1d0c6205920c0c417181d05962518aff060216b400b86df01f21bd461440f9a6921cda079c0f908ce05940c081e1057217a41c086e70602005c0a880f30dbe154c2a68555180e02ac53b82f3070917a61808c2d01e6308c1c0c6e91bee19fc89642b9802e2d845af85eb10fa294c1168b5d0c963ba20f0c46702ca06040f083010e15088e251934083c3128c5b081e1268217a20f0ce0f002e19c42a68b648313192c9b1418182ca2d6c0f08c17030206220f0c711182d06267078f0b22ed060624c8c1482cb119c2d480f9002e30f460f8165186a126431b8d6482cb2da425187a703023ecc9a081091856125431e811983c205c207cc18901f2046415c87150c8a05945da8bb309320e047a341658b52066411184ab02ca44d4610874b1bee452c084901e84470664111814d02a220f4610471583121c2e251932b099d0ae661e8bbd05721c2a31bc54d18890ae62d48017082e30442a9806a823306245808af915ba04642d284a3082e133c57884ab0aa6126c39b40f981f22bcc15c8637250a066460a463796b618dc388c41718061bee2a991fa8db712bc89946378c6e088e11187068c6f05348ef863685732bcc07c8b69177a4a2c0c087eb04471a5c25786da830305340a891df185503e60c48af30b5203e42de87290e4e1a5434582b902521c4437d8645052e1c1c7c09169056e069c1338c17030216a42de8729002e4ee40f8921704461cac5384711977a1c2e0cc8c3485730624189932e81f32bcc0c480f90252307c89f87290d2a2d6c38381810e2903e62d481890e1644fc72186fb0e521c9c39983fd0d2a1a2c3558711052e1c1c7c082b9056e023407c82670e2a0c0c0c9876e8e2b05340a891df17611c465a38193125d1c2e5de819312bd1b9e9ca89f088cf2c0457c86e71591060614b90bb08ce0c7c8b087290e660ff434a86ab1f024cd4181825f03011bd657f86e90cfe0a5c0b682a28dd30c0485f92130dee12ac37493888de312b48a846e9829a20f20c0c0e903011b7e0a884950dbd1b9e9ca89b88dbf456c90987068db716fc55a85a916010c1e24a8c128313062456e8189060e2d1a0c4c18905f24c2458046458c8a2d1a356c19913e51a7e0e491f28ccf123c82a46559006192e17b913087370a3c1cd464989323592323c35102123792322c19916bd18de0a88c228c63153462145fb821a22f22fbc42d0a6117c624a849b180917be24c8af68bd712645af45e9892a2d722e2c49b0932301a2d1d1450d8d15ee0e789a28a7f43dc77543c19d420eaa003c00707810ef600383bc8443001c110453d800e230a21dc0070875051e00381468557001c15544e1800e1382298c0070eb1146e0038e148a1b001c70344bf800e4f4a25ec00725ed12060038dae8817001c2054477800e4bca219c0071c450dc60038d8081b7001c06d4033800e00ca18cc00708650bb62a9854d18190ac60e684d3051e47b47a2411983322bda036c8d513ed01a62aa854d14f5008e0a886e880430bdc17640178ba217345b2400986b61f1a003c06d000e005c0049100802f005c03690c509fe14cc18c40178562005c011806d1cb2008481f81191d3e01a2158c06d004639641584319800e008c03682d319e1077e147871c8373070481a406d801201b47ea40c18b5201d2036c06d018204a400482df063101b6004806c818300243b288af0182002401181b90902077c16885a92245077e01184810f4e0b4408480071f461fba0dcc0090ec905be1058cf680131074004410b821a1a4a068cf971cf208347c7406b89363592034c06b203a3e82012c49f1be1008e011802501a201a40858ebf0a1a3b6a085c10b01a2083c1b8410b804a408408540cf9d1e082c7464023804605bc00b81b903bd00960b7810b004a033c0348023097a11dc09c44bd8216034403580691d2204f4099889504163a3a23bcd6b0a620b8a1b8c10b01a201ac1b8813520b60834835437180d63f9c1068fec8217042c01282b18a661d920dcc5310217009417180ce81a303443da853325f9034606785bb05c6009625f82b1019e009416a80d10f6a1e8c3d490970b4e134c39387850ba20a442bd8425097903460b7841d004a033c16a885b06e2008c00b8025097e077c003847701a201ac84b87330d5606e42dc84bd0b320b3c17b92870fa6042c118825283730dc42d381b886e312fc15880cf004a0b5446088d306e21ca48a5918b1055143603580690422082c76541b9804a05bc06782d509a6073428684ed0aa6104c44081b91025143638086cd0d121cbc8c59097106d12fe297816e86e32ad446c42bd8a9e3592158c52902df0094036c00700da40ec4304025800e11dc00b8023097e1fbc3c6802525aa)) (q (ReplayFast.packedGroup 6 0x7e449184670b4a24aa3c0c3512429119e2a685cd1c7e35941a88495123d07e603581f903262b820fcc04708be118403581f900721e042518e7f1602119c9118af08f0300e42e68af710b62c1c2a7878083f3011c22f846100d607e47d9835110ca2be47ef8b0090cb3ecc1a88d170b6a4a0c2df8e3f0e524e1c58441f98b9a2cac57b81f90a9a123c3c0cd650b4e16d459646679e8e485459c45f19bee171c262c10906a23b0a0fccb2b15ee15342da8d2f25962cb2035c5a903f201ac08584c50b7e1ca448686950c5624ca262c10b128a01ae0fc85a90b9a17c43c0806b0b7e1ca4216803910ca415424786671cfe1104327923b098a4e1c4b248658aa2153c485406b8f0217c40fc85a90b9a241c2a8803900d6250a3c0c5f103f216a42df872922961e0489687e08f0316a42e68a8b20aa16fc39488651c7e0d442e38667a70e12544b145f183f216a42e6804708c2117c3c0866709463ecc01c8e7f102e193c2f88d648ccf16a42df87290b9a00e49478667270e301a333c6671cfd1e062d485bf0e52452c0b28781008d07e608581f90fd625142d485bf0e521a5469581c1001a4dc449940158b5216fc394914b225634ac02187270d160a3c9bb870d0b9a153426a8d8b1c7e071482a8721052a125400a41f98216011c0fc92fb0b9a25bc24c90550a5e3c1a0fcc5a90b7e1ca42e681f90d8e123c25390550a9e06644b241f9a2962524895938708b604240fc800f12851fae2d485bf05721ca2085c5a902151e0622f85cd0d8e123c253909d20a9042e147810a8d8f16a43cf4047808e1b1c493819315d51b1e02380c1129a23fc2d485bd0e4e1a2c394914b12760be40f44669940e1414510460599220c7c50a446da2960c7e0e691aa808f011c23685c30e52452c9c3891b063e248c48e84a706ce14848a289251f4e0a4448b431f863e23aa236c193008e04343408ac6863f13542a681cd1e9907a62d491ab2292082c94441b9a70e277a023c04703d206e42d485bd0e52452c8958109063e49bc3d393d0863f452c8d581c12256042440e938711ea1e6447941e9837216ec17081e90b5216f4394914b2256148415c8311063e20744bc41e98b5216f4394914b03d2003423641e9853244aa0dcc1b90b5216f439786d50b760b8429081e9022e3ef418889e503d609b44a841e98a4207a43c0831f12a107a62d485bd0e52452c2e6912b02121e6440e81e90a9e250a2ffc54f134911b670c86fe85cb03141728252808f16a42de87292296011c236880b225511b62d485bd0e52452c89581090f4e2712023c04708d913a62d485bd0e521be43e0854d22961734274446f89321f32023c5a90b7a1ca437c8f4b0f821c342a687270d161a548a585cd1b1246b4023446d8b5216f4394914b0df211bc2368f4a88df20744a5446d839a44ac08688ee84d73ecc1a887c110ce22ac68b864e847f17342d485c524760c7c11f41e983d22522023c0471b1613542e685a9051e44ac0e286c726ee0cd407b86010bfe19a4302846d08de4b446bf87eb04d62662524c5510a9e29024f8c49720a9247e2e3891e93a315448a344e9a0aa123c27445a3a676297a274d03506a213a42d149c5a00e38dc5f4477189b61dc20b3c56902cd18f68c9863c87af02341eb49a38862376233dc2610cf525b62e68da692cf01848e546078b62181a0f9c55503e500d624d803491c70bcc99241ad8b9a06b20b3c5d502cd236e07493ec91b3174475b48d5953629d422d8a9291a7126c4b4475384520f2c06b8dd10ea51d1e06b8746918f11844bc45318ba6444c29848c389323222460c495172122be24a937c91571254590489d8932291a44ac49909363192445c3631f65220624d8c6e863f156418f44b78b8e22c421784b710420d641e5480d8936203243ec109004921d624a8c4890df126c24a8a0090db1264595486b89362812433c49b16111e362e5878c90cb126c4b3477b85e61dec11c486195aa2ba2245c435091516d62da83891d35217e21b845490b7126424d8b0690ab1264589485189361264501418787fa061a427c84f14921534525484f8aa2155459a465d8cba480c5f9484b8aa23362421d0cf152a1544648484189362c0a41bc551140d20d624c8c849057126450742f182a20bc2410c2291bed205e40b8a730a9e29ea40bc5510aae30322fbc5a10bed204e0768d590f8e02a2408c49b092a2c12406c49518b120267c08b9c90070bf44fe47f9822e00023f7c67f0d16446a298c4350a611f662a8934a8fa7127419747b582a6402a3d9c77b04a51ebe2e885cd14bd1ea621c87848e570d7c39546458d7241a432247a3893627fa27cc4f9000d1e362e68a3a86470c8c2f2472b89b60db43954789892a126c62d42c785a20c3c16347858b724d723c0c1930332261a11fc23f0936318a11fc5d7047d1dee86982568eef11dc3fa47738b7210b439a477189ba0a4a3b4c41b081a036a3b3c54f076e468a31ecdf70c7a171a3b2c49d0bc91d8624d8c4c8eb34c1450e4753907a101c114474f828a05240258fce8e8f00949c5883c845310bc24f82288e7f2aec0508c6e8e6f0bcc40347358b42166c2ed84428e5b16842e9842f0b351cae2d0831909791c76138826521211c56253870b088611041ad843a8e17129c218831908760da422442ed8e160bb461c47119e52) (q (ReplayFast.packedGroup 6 0x2c7a085c10b002a2c4c00a810b03322b8211fc54d1629042e02480390092005411f810b165648541a88f948217116c085854d1a2e2be211fc0490b9a170c394914b0f9a15343f08109201d012600a885b047e173400a80491606153c00a8d650b4e148458b4049802a08fc15c833b00922c1c22d8de715e101266fb85cd0a9e19d46b288bd0da615b46f38de506a2012458f83b707ba3b3a024c5cd0a9e19d4369845b00922bd219dc5cd021222f42a78b0708b614bc57842f98212379a15cc0150b9a1f342a78adf03322c1a11fc01510b6005402385cd047e2c54159c567137908fe00a804702171734333806f885a20a445e40478a9a153c5844015802a34ac02381c7142a0a3c2d4869302121e9c0374047802a0a3c2d480470d260424085806f802a16a42df8729229646ac0e0828f0d260424037823f112a1e64461423f802a011c03785a90b7e12bc147869302121ca4367914b2356070411f82b308861e6477242b3802a011c2d485bf051e1a4c084872922964154159926f142a16a400a85bf0e52452c023828f0d26042482a82b324de173c510828f0b52498434942b3a55a37dc54c423f94de2fb424c8bd70f322f2499b850501422f8c012835107bd01be2d48047002a0a3c349810900de08fc3d38c90847f0a3c2d48693021210ac085c7a7153101be00a8047051e16a4349810900de042c3f08c90821710ac3f08a9880df0054023806f1516042a037c01500de2fca0f4c5bf0e5212bc37c82b280df0054023842b14dd011e0378233002a011c11f84e70e160ae45c085a90b7e1ccc35587270d161ca434a914b1a560a3c349804305f242dc19081e90ca10ae6023801500de08fc3858bd6847f005403785a90b7e1ca48a5823f0c0907e608487e080df16a403785bf0e4e1a2c00a828f03f20ae42908a15192e4b7464f42b98b5216fc394914b0c0907e63f5806f002a3b9400a81f9073a31920fcc1f9008e005469581c10b5216fc394914b2256042415c8de506a2247c021828f0e4e1a2c0948295073a22cc6188ca70a4228ac66381c303d633ec26c837b084e0ed419d439d833201ba15cc36309fa165422241f9802a01bc08581f9002a16a42df8729229631ac18f8a0683f316a42df87290d2a003469581c126e2154c5ce410b8b5216fc394914b2256042477285a90b7e1ca48a586f9095e10b46fb8de503f20d4482a82b3255101be03780150b520a3c34981090f4e2f5a037c01517da16ec08585a9008e16fc14786930e5e2f5c08486c51bce37945dc835108b60e7416d806f0295042e00a8bc917e600542a9849b0b520a3c3498d65021249fc6fb8bd6802b0ae40858015007217b420b862b0b5216fc393868b0a42066452d8aad115a26aa315c5a90b7e1ca434a85cd0aa218ac6b790548bdb042c15c8015007200340cc84170b5216fc39486950bda2dea12cc0970126096200ac10b082e00522f6c6f526e1005608582b9047e00542f646f5838234aa2f6c5cd20aa06647844015802a20d229dcf1d0a723e02245cd170c9e3eca15cc2b9021616a401c85bf0e4e42fc5ed848b25da17b2245cbdb0a423bfa15cc10b082e0ae49dc85cd0b5235942a68bd28573042c11fc4a70d8d042e245810b0b5208fc2df87290e4e42fc15c87eb0a421d0215cc5a90b7e1ca42e686f5057214ea3a0d38718aa429c627463189ae1564953448b847e042c24585370b5216fc393868b0e52452c9c38c5511a627fa29bc5371f6514ee00a87608a6f49ac0dc448b893a12d4245423f847e42cc2e685a91aca153c5df44e9a0d2116211fc7eb021506e600686ff062601f2085c5cd0b52011c09485bf0e521cbc393914b0daa042c88384e920aa153c11f410b8b5216fc393868b0e52452c2e68047025210b40fc90550a9a153c0858c6110f20a3c695912b052a247c0218c57140614840e18c6309ae47b40f5842719f5042e0cc923f037217342d4810b0a6e0af45e145378b9a116c6b2854f178a14bc5d6410ba47e17342d4810a89d313a400a8c8489d317349179055002a18c2221c199251d07e6247912d088506e62d481f90b9a011c09481b9220e36242a790bb0e4e1cbc36a8729229616a411fcd2b2256010c290828f0d16173443989ff189e219414a81c309ae47b4287833919f506e62dd81f905b606e429785a90b9a247c290823f1b1234ac0e09329214614dc85241f9837216a40fc85cd220e48bc6c441f9a1761ca434a914b0b9a13a491e912b1a461d0448d41b9a47e07e42e685a90b7616f4394872f0daa36242a7903505b606e45df81c1123e4ca429090a3178e14dc29d92a6923f37dc2e3835f0ea507e62d481f8923715342a78b70922f153c52a490d8bc64d1a485c4951945241e2df88efa70e1ca2469c2fd03d122ae54e926f1431219662781eb13fd20f63ce825a8e173ac4921870b23e113be24d905488cf17344e841f98b7a1ca491f85cd0ce24e1c85541658b9a418a085c54d1ac901ae217930f1079011e023806b0216249c230845f15fa2c645978d1709463ecc2da8b0b1cfe0d4459d907b1669042e035810b12ea16a4035810b0b7e1ca48a5804702ca16a42df87290df212bc4c4845b12b6345c0fc852f131d07e64b4855312d2234c28282b309de25fa035c1f900d6247403581f908ce00e448d854f09363d1c495446780d6) (ReplayFast.packedGroup 6 0x69412f80e3051219dc8ff868113310776168832c8183043449840438086148494680c110822c0c58c85cd0579030600a80c10086074e8e288e28387192c94440c18a42010c94680c10f46140427440c1808614848e2820518a23d1c69b8a1918aa2a740608c9a832f07ac64d419195e2153c57e4183956a47dc13640c183d6071c0508f30808714bc060801503ba16ec02185211a3208e43ce81b51a820b7c0c18191032e116c5788afb15fa23bc84b4197960e065c4838b2e832316a40ef81428307010c00a80c11a3208e43ce81b508f1010e0e1852108ca16fc394819108b6010c0c1419193da4e1c4fc4043802a03040e1852108ca16fc394914b052a20748d5912b00860a3c393868b0466139c0c8913105ee4a248b081a303a61d2432641c383ba270450185a90b7e1ca49c38a2a830726ec9c389c68183077412e85210182060c26c81c30ad2169c2d4885b169d070e2df8729229649bc939885b0ae635920c1c0150182060c2e18729038607c424c917708de445c2e79037150507c606081830386125c06081830f5e1f320e1c52103ba2a140cb849b03e1060e060825d03ba060a0cbc5a70b522cb20c1c5c3229a1202060c0c1102e077422d928e821f116c40b40c184ba205c2e187292296156c39886e10e4e1a2c2eb852103ba4a3c2ff87c9151229042d381eb051e3e8c8d580c1052a043c94482bb03860bdc0c1837b0e3a4e040cb8e1c86f707ac393868b0e5e1b54288837b19f517fe2a78a4b0b523e8c0848df7154a1b9c93b455b8aae49bc9828aca8a03482493744d989b2116c00b85c520aa28fa26cca47150a126c2d48fa320aa04242e78df7153d12060e3926f10b6368212ec1dd0a421194428825d1aca173c2b985cd0d2604246fb8a2084bb148423285bf0e52077412e84810bfe26c2240c5d50cb220da12ed31d1355077629784a3002a167c0ee82f3238e1d942c7932909fa01f4129916d04ea35b42ad41dd8a420054280872508060d3441088a303ba1e9c08481130222120427e83512506234c12e85a309b23d1c56d8a6316ee3984696926e91a724343528a0b144a234c4da490d8b462042469c1510e3d21fe0e3887e8a033ecc2dd82df002a24341b68e930a023504102802d022a1e9a280c50111fa234c47f48118b7e1ca48a588111ac924369b087e9121a0cb25a8c0790ea52d3e82a8b2d08b62bea06fcea901bd2d1e0e38d2a902344ac4084ab789362ada59dc25303f6031411848c7918e307a588d0951a812c3e2a9855514812c262a9855513492bd655a87270b4a172c25e8a8b1ac912f640684bd0ec21ba44334aeb96e2155c52e49178b4a172c55a8d650e5226b490b85531349168e2d1933b122d26b64d6855714092ba624d8eac955f47141174aab955e15345554ae796ea0edc5c74ae58936411a56fc981076e25aa0acc15908a52b765e58bfd076e2f92490c1eb12412b6687b8d3895ab4a346b24acd8936125462e4ac78392411a556c10923852a06661819917e929ce24a8a0c94df054413f415781ae055a485c499121507c60f88a5a94cf126466647d3893631c23a3c74725de1f4a52ac949183929260508b74940f34c466d42ab8556114a1a1c3431ffd14de85885370e5127961778f8c92ff3b544bf49df8ad6411a4e8c5530aaa2a124c4d24d104125fe6378557157525e62a9855514cd25be24c898a92d3026c09682a48e8f49ac9c187471c89259606c8ffc92c7327464c85591941194697a8baa8b3316643284951a0aa2c524a6cc172742324a3efc7df0aa61554540437f87f60dfa4a4c94919251f7e54a855718991f2e78893bc8d231a443ef87ca92930d4c62949438fca086c41d492b8aaa4f5a493c19503262fba492c98b0332253a3b2c5d30ec9248e24a849918ad247e94185be868f0d1c22a491b86a6312a432c0c30635141e0bb8506860f0c1c43248eb867a4422469c559120522b61cc917c912b39748be839510f33c9c7a0800090eb194c8ee48739ce6082c73a48659e8e231a42ac02f06e920a6414890108b623e2414c46108ba28b23f5d2210afd1dde26f84fc8e83129c1f746098946442a302c6090c091bd676483931d8d140648088ed11d63c74481447988f2422c2808ebe88f341ac23c904a8d9f01641ba43e387c64d42362cecb20fe0e54840466781de021a328c597069d1816302909e8c9f086c4b6462b81b24832302cee3072a42822f8d317059502ae0a880aa842f197c10b4307913e118418345ed89021dda29bd38710e913a624d8a8089c3122c32244d9893612545b644c5893612545e044bd89362dc2221c49518f90f7e70284e1097901261088966802b00540248aeb16862ad4394914b0d2a2b5c15cd34502c21ce2135cdf50d2508fe25a86b9086a13a2024c049047e00541358417108100d61a8803484d70054024823f07be153c20b8b02847f005411f80490946173401c87a71f6639fc084864f102222f429b8a48847f08fc024801505722ce455a87290df209ac58a42b98092105c00a8049047e21043d384c51f6508fe00a82b9047e0f7e7a38b1c857300540248417008e1734085c7911179012615c810b0092005442a83670932171c1eec495163d0ed675887991ba604440898480873b48e456742b98216175c00a82b9162a0cee95b89bc8573126443684950be2)))) (q (q (ReplayFast.packedGroup 6 0x2ad439485cb2222297c52d854d228d156e2a68a5e8a6f105c26243dd89320f72277c49509322a7a274d22d0ce113662e585cf14491316193815f0382479c2a68d2b1615059e2a9815f0382059a193c15f038238220afc327057a057c637806f057a057c1938bc5057a2ad45b884658e52452c34a82b8864f13642628465057a057c91e8f47064d1196037801502be0af43d384e102121192262c4c509b2057c15e854f09d2066466044e98f4e336408484e889b3057c15e876109b2057c15e854f192113a63528b9c89b33d1c64a44c580de0af40af8bf30a9e47ec5fb433f9676096a0afc4c5067e057c95b885109d1057e2a684c509de01bc0af44c5898a0cfc27784d91e02128c280849509c2317a280c1e9257a1122262c33f09de01bc55a872922961a542808f47156a1ca434a914b092a131415c81bf16d914062a68bc905722dca262c4c51692120693086a4867f120419f41c98392091a277c49b0aa64adc0f4844906a204246f285531e8e2862274c1e90c8e112226cc06f002907a60f4856b0ad2463225ec10902a205c225bc409196911be2c68fb283e307c43a74465901a112645e85690ae61a4a035c49f00d510c601787a8801310c400443bd8b9a1d9a0c3c271030d042e1ca8e3481830a3c14889b680df042c06082bd077a48ec51a8a0b0f1a28ec50c828700de48521dec2bd077a0c9c95b82871e010c9e91d8c6f0bd63314143846f20aa359422d8b390b4e0c9c61e43bd98aa0a1c95b8c9484d738fc394872706a2208a085c44901821194451826b1416154c085426b84d60ef4232410b8936042a232c44901820cfe50c833f18a9112606082bd18de0a1c2f5888102163252193c5e919a903062248ab50e521a5413582bd047208641938465090208b42748553096e4e540608f168903120426c446588ca08b455a87290d2a452c25e87391b2204348ac44bd927206545c9432788920c9c25e84e99e8e4adc42844bd864e09ac11c8219156a1ca434a854d0aa6136411684b7272a2dca25bc9cd1fa62802193c26b1a3203ac11c821908922ad43948695057a48f47a39173096e08b41938b711fa63162193c54f064e28c41688d40896f48bc64841e3894610bc25b8b510e8e078a224c26b05e634640758449097a136437f822d077a20644e68151140113665b5939513fd12f6224826b156a12bc3948553090208b41de93870cd112062a992b70f463d1a224c26b1a32112407582f3057a119437f822d077a20644ea81511439119640586a516f9112668c80eb044a050a1dec2f30472346437f917301d61fac2f343b3818a219419443278a9e202459a426b857a09ac193897f08564adc4da416782ce277c6b2432784d60af4193433f8aa64ada193d1110df6269454592b684d70af4135832711021cfc55d8a35038e25fc69b8d271e6a0b442fd8992864f0af419f83b3156a1ca48a585a50b960c9c6b2886b101a071c92f4327864e4c1457543b3857a16942e587610fbe35921cdc38708ed0cfe5438a8b23f509ae13582bd07360cfc19383b32222172c4d589a513e226721cdc3bd07360eca1decaf5089109ae19f82bd08ca0ecc19385a5156a0ef4394872706a21be448b87a7097a0424135446594321e8c48b433f867e119415e842b039a059c4bf8a4f09de2a3a232c33f057a112659c8b4715750f9e1a98c1e877b128c2d285cb0b8e11240848810876726d42158a348737289c5028497122d0e06871813f08910cfe1c08ab50e52452c19f92b687030af457a437b839a0e6a19fc31f161d0cae48d8c84864f2c244d64307a7b224ac5fd42c58b3e174c8c9842f0b8e27a439542bd8a42010a0afcbc903323192021c04302be14bc0dd41df8a5e077a15dc42d077909465c0854f16d5057e15d91c502be16ec12882e3008600342cf825b012603ac090830709fa0af416243078b720a52162c59f09fa015400342bd85ca35b20afc52f057600343b884fd107a057c0a142bb857a0aec2dd82c50a5e4a82162d10718a20b1215ec59f04a20c1c62882bc860f0bd43b242c5a59a1f3215dc52f05750af693882bd0b4a169c64d42bd8b7e14dc6b242bb8ee213f40af86d8852b16542c783e684bf156426b864e84a314bc07141f185a209420efc42d06be1e120e9c36d06be17b20dfc8211bee171c19f875283773fdc81d93130ee20d7c27e41a5861e0c9a071c1f101c6010c0df81a50b7210b429081df028220842f18329061e4a8a0d2c1bf0086038c3d38d671f66069408a8027037506fe0df8042821f043c94740e383a616ec02180e304be441c9b292a111aa4c1c16882911cd20bdc195425f8086038c62881bf0c8a231c7a38307070106fe168874e81c7148407141bba6c20db41af85b709b611dc396926b1f361cac0dd81be83c72d4401241bf853606fa0ddc1e30c5208bc0dd939883e30bcc12d88e31ab21dda071c04301c607c412f832d0bc6050212fc0431ae6038c12f8289836e127c12e425f894606da12ec42d0b724a8a0f8c04305a2038c0f885e30086050621681411bb507c6194804303e2038c18782c5206e10b495141f180860b440d280e283bf0ffc1a641a58f4e10b40a0c0790f09038e0e98043034a038c8e293190b2e0a7427e83b321c605020d2c04305a2038e8e2822f063a34dc08b905127a200047c98fab1f6e) (ReplayFast.packedGroup 6 0x3b47a1808b01ba07cc06e80ef01da3d0c05e906f031e031c05f8dc51b8e0fec1fb907120e60d14417841502d620b48848f990896144c972853c831f185c33e86110c3a487483382651d8a01846a0904302d600fc1208f9907aa058c14190732026063c07e86cb0fb60ff483b40bda0ce09940778ec500c203b47a180370116037405e907107f641d41cb8e4d0c1e07ce372815982ee3fba09ec16b1f3102f61cf80c7067a4424873906704ca03bc76280ed1e8600dc0458dc51b8e41d409e80bd1fde05641fb907307c20f2480981610a4249247cc415982ee0cf406e80bf12ce1dbc6a080f1089a0daa05ec0ef1d8a41d4833826500c203b47a1808b01ba030c83b84c707fa05ec05e816308d60564809400ba45a11d441a85d3091e07cc76e8249001511d691685d3091e07cc8e34249a76e20aa0f9c4750bd217248f4882b04fa071c124883509a6355c0f987010d121892124c5c923d209243948612849320ac2f481c704fa175c336914b049218960b582a68c27425c30945e98b924ee41798d6f10560a442f491e924e61a1434486cd0e66355c84b88350c2714b400545c98b924ee41798bff1ade17a430988350a46002c96f81c71055184e6b782910bd2348446145c98ff611d600685e887df04344aa4297821a23d2096c12d01bd093606484be8357054c03e414f8bb6174c1e98233029e45cc14b81d509f6093432983ef22e20ec488a86230c4a47ac2f988190bce11d430983fb008205d40d542978bba163c27e83eb04b5053e2ee82530bba095c11990ff0c4601f440c85c90bce17f40ba80e90c26053c2a183f70dc215fa010c297199200840cc8bf8852f337c5d1841718e21f4c0108bf90ba21d842ec854f19b907869a785e480432e8c0f082f3004232dc81b8c988043008459e81e1052e337c180859f02a209cc3848cc91932070444586091a321e7440c42979932334c0f0822d196e054432a8021167a1a5c890831f146d07860108b3d17460a5c0f08cc909322af466e87bd19bd07861c18cb71746054424a8021167a337c383869b03c232621c1c49d26810c362ab865680432e8c1868c7100422af42ab87d30ba21a0c0108abd17460a443e4402180420b44876402197460a4418687d318e2265408687390cfe1a1c9098641004205340a88cb723be0654664402180421f7a187c49511b10c361868cdd061e2af419284170fd63322187cba30aa2086c18781c7146d0c3e46c8ed7247205a41c1430d861a0c3c46b87688fd70b440ca89948fbf05c4050913115791f269398a368c07172c86c4485900626e21e4c4850791147e4b482ef85de2792238c01d1d450f360478d28862749640d34201a562266a0d3ca33038e2ae20c3c84b1575035600f80311f9e03542bf818700fa17f4189916d0ca617248ee81a7098a458c11985c90c26221c27d866b0be6079c1e6877a830f15fc2ee85d30b1e161c1d891150c4a22d40a986130a3e11c4284832910c103562e99173040a388410085c909fe11c403e85e707fe035404783b1261648443098625082e019c26081870c051ea60c684328f3f176485c8d648f1b070496f46f78b5a0adc97386f68d931544364474f8e9e0c923c2c3010fe51d9e2a791528ec31a2434e82b88ea748e45b4474fa2620b6a3a4c1d703aa00ca3a3c901209a23b239fc62321c613f231dc261041618ea33dc1a30cf6082c9d6473b934249f40e38a6c8e63016c2bdc05504b5124e0e6857a877b124c1de43c18782462a396c913043624f2226c44d089643da395cce91c3504ee3f08d6c827304ec39d81351ecd04de09c813684ab06d412a471d8036215237dc63504b5010e3cc804287f341c41fc90768dc3019411b42679286237a11bc1a704ce08da36cd095040603143d944df89be075427e43198b2a3abc18c46818ba612847f842cb8b720b2a33bc4950936324c65888b118d90f66489896b022e017c05683d884bf154412f446f876a0af21b5c05b00650d761ae836b08ed07c623781f0804b00946454669893228b2110c42d13d20882177c00105de09047d2464f839e073447442cb853a0b2a326c079134519165588195122518a66838373088917fe0de82528bf71cf43a045b78936248a2c8c49511ed16360a48419028914de68b84a7036d14061a98bbe89d3131429e410b82163902262c0311dbd0cee0ed806e84d7155456340ab8156005208ec361023902ae05584c50a6e153419d84a704d613a42d48b3309321402274c26b067602ac29b854d1c7e0d4426284a70a02171c457426b8676168429b80ab09d20bcc3b284c5094e153428088c104d6125470f426b89aa153413585be867714dc19d91cf0156286219dc54d067514de05584c50a6e129c5a192690f3d14de0558b431a56073450a44e9815613a48c78d2a89d310ac527411d85e6432c08e40ab956a1ca437c80ab1e9607042a6853705e6131438682391a32105c10c80a51afe0ec41f684e9070a164440944e9956a1ca42e584e905e6174c2f28583065e00b447140ab898a14dc55a87290d2a452c0558d2b063e070411c82191f02275a055c2f3163208b41c28ad701562c9229bc5370b6e139c2c6911109de3d1c2a6884f15562a941808ee88b6f14dc55a87290e4e172c2c691110b6e19c444e86e90bd3126454945b789ce213c37490ce8b1b)) (q (ReplayFast.packedGroup 6 0x32ec5d38ac10142054479740e3a4ea135c2a3870f0e264484377869d01c6054e5738a6114923d82071c30924721ce4686826d0382042417b81e51bb62abc13c40bf9e2a3c9204bc421097212ec20b859f099a0782014c417253a167c00c8093017e14bc0418029001a06ac8754029882e4a74296852f012e21dc00c9271005214840ec82bd11ae239c44288df046e216204bc0bf012e1dec04980190052076407188a9110a237c3db887f0fc903360a980cd019202fc00c8029082e167c2968521099a0c8c0f081d905790c8e46b88e70ab2237a0a9c417253a108420784cd05ba054c19880458976167c2978421081e105c94e84cd02a6148409e82eb057a13ec3118323265a02b413483711f6609e431c8d43008a04dc44f83371e8e225440b4337918e39c2191c4cd09560bdc1918fb30c72052c74988050c0a257a0a9c59f0b1e01f439f818d02a6078469b43318a5a0b7429084cd082e04f456692750662070446c86508663148416e84cd027a108420b852d015a09a401086510612156463a8cbb14722b040a880a1038e3c6a184ca3d197e2b1498081511da50bae12491631a690b76266840f0842105c2cf82dd0976078600681e108661eca16ec52f099a103c21084170b3e0b743b8873e85bb02b417a85e502a60782141cb17142649bc54b4271881e0d32124cd3521ce0d2427e42378ab216ac2a783bd22be0bec5c741f389360c320f8d38d12d5079e0e0815e833f0d9c1b08534832f167c81941599d4a26740e789c2828f017c3fc413d8b3e442a07ec2d103e103967ff80a7202a17ea070c1eb000903762528edc80c303740308c8481bb283c0e6800b20b2322205ec1f50df50186296806081033d6c7cf8e650c6e15642af8175050208da031c1510e0d0186645804b162616a42df872f0daa002c6468f47191201846438631141d012e5bd804b17a23224645800b191a3d1c7b4853905f61c62025cb7b191632340258ab480c31484784404b8e521a548a5804b15260a4491c8739038208e410c82eb05ee0c9416891e080972dec119804b141e0a4493986850d9a149c2969233190d012e645842b190a148464385a70b7e1ca48a59305141d0116168814680830084188939d1f7900fe50c8197163900de24382a6800b020407e9073049241bc00283f502f6024483a80371d8a010407e907301220924837800507ea05ec04080371d8a0ccc06e8391074a0c24838400581fa41cc00283f720f1001683c813d000a3564837400580c603f4839809120ea0014836817904e200dc762803f1f3201140cf83910f39011607e9073012241d4002906d02f209c401b8ec5008a0384025404581fa41cc048817904e200dc7628333007e3e6402291f50d6602f41ab403780c20e64072917f03e5001683a9077006e0634201843320ca092483780051d8a01841cc80e503e6487483c81590799001683c824920ee063401b8403086603f483990650a8641bc01f8f9920ce188c8218e0102d619ac7a181e7000a0f4c0754249807e3e646ac819e808301043ce8f42833f05ac7a1413d80823d0a07ec0411e8600dc1ff83e50152007c1e5404b99ca3d0a020c13d007f067c8379075006e00fc1c88399008100fe83a80fd20e2067c837803f0986037401b804b1d8a07cc30a86a108c5012e025938483e700f472640fd807e03f40cf8fb281fb03f420b803e81fb3fbc07e907307e600dc0fd8f43033e41bc1ea90750726037468982dd0d7a11ac8828a710f5a404a07ec03703f63d0c1bc8fef01fa0fe40b19393202503f683a819f20de0e4c01f84c301ba344c35e91050d4229c4234901302be03f4551419f833e41c483a90e31d8a0e5c8718ec51ab23d0c06e8d7d0c2a1a8483a803f09860374231419f807e105c8738059033d020683c826520cd00fe0f98037007e0f940fd403f81023b141d7803e81033d0c040906f007e0e8c8388331072203746be860f0d6e0dfc83c41f3a0e60204837803f07220e8c1d7907520e23b1401e88c90d82186472640bd87a60f540758f4281030ea401f4067851e1fbc895403fa0ea00fc86292a1006e1632020c4191d8900fe01b803f00ce41bc04090730666010467c92ff20ee41c406e907507260c22020c067010241cc1c8906f066603746978cf51e8601041ea83570d621ad435b8619119235f483883a51d89020683a803f006e0ffc21180670b8e0d2c877844119ea3d0c838839120de03741d78ec520f235f41fd860f0d6e2262033c3a9007e00dc4b9907120ea016406e929f1a3e146c8398d8f1e8607cc0418ec4807f00dc6e28dc707a6002401f907108023e541f5836100b210f41b38f4322120e140068b8b0106410c06e8ec520ce350412080de807f3e541f0907307e60fac1be8f4300ce41d41e980371fde092401f839701023b1201fcfef01ba00dc08881490c4e410c833803f0c3e186c8f188db14e202f48364249866e037418488c905ba41dc35e846b08061304882818b14e2404a0f9c397066e0fcc88e8d7c8203045c08a81010881063e8c184e881bb41d40998fee80c7018c7f740bd9c96404a01bd07920ea02f4837906704ca03bc762806101da3d0c01b808b01ba0e64726860f031e41dc1fe817b0dc9063e07780ed1e8602f48378ec5006e0e64726818f02c6404a0c7c60f20ce09940778ec500c2) (q (ReplayFast.packedGroup 6 0xc2203dc07b05790c264ae816712be2ad42d287290612250419189570046027c2a684d5039a397a191d38712a6005c324846712aa1534484809f06330bcc0a7838486132ad4232892e853f154c24b856684e31be40e6877483ef117403041e99d2635040b3c271120207dc47d88ff1206169471f835111ea059c2e3859082cf09c448081f711f607a40b388f283d323b4138890103ee23ec2e88291053e07a487c835102121df447a429f83ee0a7c47d42dd8aaa1592138c27111e90b56299806c85a7073c2aa88d8853f153447f41f7804614b447c88f503ee20a401c806d11e6379c24b8109120223fc2a7844883ef240447a85c30e52452c0fb890111da1d1c79b82958382042413cc799057907de2d388fd09b607dc0a9427184e2040447942718a5a23ec29388fd0a6601b41e9855302ba181c375849f0a0a23da0fbc1f711d909566a1825483fb16240fe42698aae2ada10fc5a10c11000e076800280930d14202865b0e4500ee01d8048843b10dc1a341fd8b020a52036c06d13ba1ab44f7806d13ba06c40fe88f10b6612144dc89fd09461e44895867f099e42fc8cd41fd843a01b60d88e5903fa27cc0d89141137223c440e867f24261a1436680230a4e027c4fb84d3043e01b424984ec80db27f4036823904323e044e5421f8046027c2a689f883fb0654478406d83fa06c403689b905aa0b4c478821d83262772036c1b10a5a06c40e091ab0d0a1b344f7809f04ee129c036855313d907f686281b080db06c4293806c838714b404f41b1802e27ec0d889ed13f2153c0af849b03821e7a0dac023013d06c64fe89fb0b4a2ad43948727229606c404f89ef094e0d9c4e59145032106c64fd85a5002e105c4f989f90a9a19220c8d23910c60704268815282f3027c0bc891900462bdc296852115fe4a0c22f936b159105e6580809f004614b457f85ef156a1ca4579914b08de070415381092386005c0c88e66813f2d840bc809f176a064c4ac85b315f230f404f8bb50ec21d440bc8d99095627d40cc8c2d099e149c24e8c3714de308a04fc179013e48e433f868b228205e461e8af913ea1e142938c36813f027c61e81b115f20c040e08d19047227d43ce8219036a34346a0869705ae448440e89588363070416989f50a4e071c53c8d1904721e745884179987a30ec96f86a5038204240af87e1182d027e89b8a78811315647ad4075a5b62cc2012c0750a5a14845988a2d004216bc14781eb22620bdc15b868d0d2a009427d82390432343400740258a4201d42968b31004228b40f59131011214842968021166216bc51681eb051e0bdc15b868d0e1a452c179912b2356009403081c119520e1411c84fd18ce0864268809f199901d603a88d10a5e06c40bc806f08460bfc0ea84fb09ee0ffc0308319069e0aea0d8c0750b76106c3a7806f038234ac17b8061045a11bc0078b1f03824d7a0bcc2f3029e0e1403040758b760bcc16f83250a4214bc4498179017a06c45968c2f130e16a403a41b18362248447c41b18b4e14bc0d889c113e601d62308074836307ac57b8461211905e619288930009027e2a78548813b0edc2a781511b9a1ce40bc86850cfe1a1c36b86e324261904863847b1b2205c42ba84270852087410f809f013a15141fe91a4804b0424012400f80c206c42998b99001e070c5c982dd0362425c2948b94838714bc0d8400f8362003c2978b92801f06c42998b99021206c4007832716dd06c603081fd03862e644e981b10382071c15e815314b6163c00683848363070c5cc81b104d22e542d385bd0e52452c153810903fa070c5cc81b104d22e542d385bd0e522e5c8e1938716dd09a629081fc836306c45cc81c38a5a07f20d8c1fd16be20942308937007210b45b782bd15d206c46ed844102220d7c3a48a5b0aae3d1c5cd41b184d207f401c82bd085a20942ed81c3032e06c414f802f09f60aea0e1c2690b762e540e189d284d307f401c82bd038210b42cf88250b7240ec3b882490bb61fd487b92f1051a074c15082bb0d120e2c39990971729092621684fb088107f64128b9304d209c45cc80ab04f224dc12493070e2a1684253801d005a0a6c0db903b1fee14c40fe84b7273109261388b990b861ca4184824917250c2613481090fc2018216ec72904930924699427984e22e645af84611726274c0e68b9b0b4a36a45cb42718a4e2e4c13489d3172a17d40304217839a09f42ae821684d32d7c5c989d316de154c1a98b9b039a13cc36685cb15d21992128c3530aa60734361831e8387070c00a8b9883872e6456881c3168e296a0e1cb9915a207ac2d4917b038509260e689d2846f0b8c2f841e1839a24020a9cdd305790406253827681c7128c30340db86c6128c6f18057020103360da916b04a5008e20b859f00461d9435c800d04e102b632987b2808b48e41284023819a14bc29080ad0a5a011401184170b3e10841248d3509ee00bc00f80a901b62a8c0a140db899e20b40d58fcb26ea4a6c16f8d4321d23dac0028015125200840f58900819b008c22b40ad80461c9204bcadf132d01162978045084202ea022c0230e7e1624290852f04921654227402989f616643a4402380520b7402284cd082e12ac066852d0052025c134929d0a42008421080ad097612e406d81e109ae038c0a9821b151a008c55341e198ea) (ReplayFast.packedGroup 6 0xd6c00682e5015103d600680e30536382c12d40e3801a1cc2052c00d085a029476c81a081bb222412d409b86b23792042d2df16d901264f58199145900b614e802d0b7208dc9e3401b81fe006a017c9271249006e02484310b72009c00d802d055649e4204939f005e35c40068d59236100be21c829d005e16e498f819706290126024802f0036009c01685b9010a026c36792ef24f20aac20480dd0bba4c7c32d8653074e3e6a06ec5b9053a168493c8439094e145c0a0409b8b3e012400d8085005e16e408b843f24f205043b8809a809300bc00d8027005a16e421d80e301fe446438e80dd01ea04fc02482aa81eb10e414e802d1b6603d206ec01b004e00b406e814f1ae103fe2dc83a124f1038e0168027005e10ec00d85b90382038c09f927905560e84024c5b924f2102421c829d005e006c016871d08624e7c024918481eb065c98c40e38596006c01680270b7249e415584091d0d03762cf835d09f1036626e92e281a315444b640bd8332003a053c5d921f21a2414882a713b2071c530407989a609aa018c0310a5a431416b80a7228201e43f0829701a2149c50989bd142244ac342867f0d9a02f44d385550d7d02f63f090c5228226f45088a1309a61e5c3c985b105ae059c18e8233001a1a0450685cf23da0d8419a842903da07bc299806d017a0d54259860101ba19f40fb82851f6d034686282d7014e01e40b387e1052e03446af8fc90fc228443aa89a7001a03740fb82d481a3431416b80f502ce029c09b80798b62167403c811708e20dc42168d170f8e0da401c834b1ad60344289809a814f431416b8167014e036422e82d481b3149c29690c50b620b5c06c853301a103662d8853301b20a5c1b790931f9103660e580d1874a0dc2053c52d014d033e10c82f0814f450406783371406431416b8167021a44ac34286cd014d033e29990c505ae45040718117052e1e8c4de89ff14220dbc84985531aba3a52053c5270a5a14cc5148a2702ba01b2018c5270061026e238838d085a045407f92e50093012443a931e80a715ec1ba40318a66431416b914101a20424018809b03ea014c0538de506220fbc06781eb073e0cba053c4fb00b61cdc0ed40538136042402980a709f613146a540a7a18a026c16b81f5006204248a08de50622033c0f5857f01da014c86980a707da3fc2067c10d1239026e86282d70b6204240e583112282026c31a8031019e24742d7828f03d60364006832905ee0adc346846d0515036686282d7013618d40188109228204bc9e880cf01b104be6f287e10ebd026e68c8031021216c486282d72282026c0e5812f019e021c04280c5003a08aa097d3d101b30364342926f1239026e08485b1218a0b5c0e593d120a2026c0978279260a1a1406cc6cd01b1072e2168de508aa092c22940d98622355c14540318212431416b9141041235141028d43040e007401880c501b2021416482550fda08ec18893d10a3e361413c84d70ab21b22068c5b1218a0b5c8a080d1041208146a18207003a00c423880c501b202141c7845508ae109421a84ab05920954177813704f2072c48742c9814e003412940d1a18a0b5c164866706920344029836b05e61cf21b5d0c505ae16c41b884b31dba37fc22b40d1a18a0b5c2d883710cce03421a4d0c505ae16c41b8866701a2115c86285b105ae0dc442f834909f61154241836a8693431416b81db1aa60d2489892071c960dae09b837f06110b262d890c505ae0e941b582c8874b01e408b931313190e7e69a852d09890b268a084b30b621674164437f90f222b473842c9859234d21bec47100b20aaa1b8ce9b022d0dae0438085018e4f32067c0cf08f10d862d786a323da143c212891486af354c715434f8bc61102171c2e325dd0cbe36286f507320e5c83e40e587960cba004c4a70012470c1b381130b8e03921a6c739001d04e63268342819f034409c834d025e033a068c0d110e608441078f8a869b04e482243498fc21cac6f24345851e4ad417e8f0f04161bda19bcb070a5a2cac19b8af7068a0d221a5c0f50fd237921a4c3530aa60f4c42d84f30e021a2415085770ae626ba1a3d239001d0d160e689c0866f02ac2998b30864f14646a142e3805a009c38a871c853f0a3c3a2912a84f300dc0b38279001e24fc2e5852d12720a7c4988101126509e60118939064a00da0f2c4a504ed00de0f28939127e24f449d80370046003a0f2c93d015624cc17181e5127a24fc2d285cb04f21924270800e85c70c9c4984279926a125422481090fc2121a0f2c54d1275060e257912121520a82020c4d3063e073478f4037868a153c01b815f0f1a24c201bc3450a9a383c23386952296060c01b893924721a940cc81c11016252c11c822d04323f4c4be4037868a1534707914b08ce060c26181e5006e0cdc0cc892c806f383c8a58467068a15340c185bb098607941718167006e0704290852f254217e402041e582ce053c2dd82f3070a07940e08037a5be00da0f2c2f3029e0e1429782390df64a848b984788307244448292390d4a0704084827927a101062dd81170986418402081e503050d162e69226866f49948e143318ef2010a192c24f06490b3e32982ce864b059c0e68933052234fc4ba43098612256a191c8d90bb2070434e933304a50c264978309013e0f140b343098a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x44840cc8011054e1ffc3fb81091bee058a001c0ff0a5a000c0e781c70f4903d689c8302800703fc09d8527017a076c07f80910116023c1ed80031e663cec84a8f311e7e142479c85331059000e05e81db01ea024404791a10006413c84a81932092375c3ad4003817a000a07ac5b301fd0046147808b011e09f40e38010817b02f444d80ff02e202f445f8143094603d20b8c0bd0332036442e413b8a5a03fa05ec0d9011a023c05e883310a637bc34b9121033222cc01188c523161ec205ec13b01fe02440478e3d017a209c6e7849b0932206c40a81e5001d02f609d8e3d01b2203c01180bc827703fc048808f027503fe06c885701fe066445b416389460f1c4508d5921b6133c24183d682bb14b4426414b8dae0dda0a1c15b1b19036601880d901ff050c46e8d8b01fe1c4a0a4c08b011e07220a1c0231195036601888e501b2050c01888a7011a02446d186ed01ff1a7407f4143806222da06cc03101b104ee34c86d70a96149c1ed40d9916e126447285cb011a022c09d87e30286176433a86430ce61b4c44b817101b221f20a1c7e30aa2237209dc22d112d03fe71e883881b30d44048808b011e346c465826906ce220a06bc15f038215ac639855315c902fe39c827880ab008c20b8033809e0b6c02a80990066492c05f804f037102fe04c8055009e10b405f80d7002a132477d8a811de60c2c01040d7812619e2019c055006602640278fb301fe04442e380bf01ae2a04779929f22ae0d4c7ab81632055035e0278014817f027c0558c3303322eea049c33d2491015602782db1bca0264216803300aa024c04c8de525de37dc8ab87ce8127035c22b88eb08a501566fb8de50f4e00cc04c804f221a01540c587cf0e220b8202ac0990f4e37dc6f292ef0066013c8ab84c112ca005405f4033806607ec0618099085a01547d985c7237a4a8a02ac04f03f64b4c0638099001a4924805833d0dfe115c04c8989221900ce0498099009e10b43d3813b05c237dc6f280d905c633a402a910d00660cf422c853482771e9c075804f029603fe01780ab138903d600683850132471c30340d98276379204cc09901b201fc02782df21d9026e8fc825a8133003404c86ff00fe026c1b189c501b2038c03f802e81c7013c05540d9813610b42d883a108a902966608195131d026e2978de5013601fc38b409b801a345c027807f0b6a094c12d820901d607a404d803105be07a204dd2a505c101fe68b804f001a10b43eb83a91a5e37942e3930b114a029415d84df01b2026c03f81af01d6052206cc00d01b206bc1d990d281b3003412d83b303f50296006838701b2131404dccf504b502660278d170ba6176c697926b00fa18ac2c3842d035205fa027c42d0b720264090804f012a026c2c787170e69026e02785a10132048404a805b013616e4216853e813734bc6f285db0fea16d41d6405b8242065c027809b00b6015c6f2409b885a168404d81210b723404027409ba076176c216838b071a110400688a5263e174c04d8cb5085a163c04a80990b720df439a409b885a013c2ed9235012a04bc3d34095809e048404c842d20763fdc204809501360e2c05285d30bb64c7c65a844123660fac36f40a5a0760e2c2dc842d0b4243dc8c18d530a1a0aea04dcff7207610242d081b7071e176c45c40959fee40ec204804f024202642dc842d0b42345c0d4838715b2163c98f80f50e69013e81d80950742013a04ac09b013216e4006842d0b42379422085db04b2094c10e81bd0875013e052809b2076048467492ef012a0cf421d8033009e050a052c42d1a2e3e546838369031d026e052809b085a038c2208fb1025d038e052809b1a2e16e4006842d0b42176c0ae409b824202642dc800d085a16846ed809b1bca1dcc2ed836501fe09642fb80e2814b029400681a104b60aa40d9888925f106ce119831d04a6096c8b988890afe15042f3863b04c24884074910e8343003412981a101321fd428a842d0b4227a42dc82ce834304840cbc0a50a6905060068141034202640cb87f5024210b42d0903b0366145c27241b38132065c3fa81a109c60a4a0d0c099032e16e42d0821c832f063c21685db0881063e0068259024202642dc842d08aa36f419e840926260dcc0c785d3263e094c13a8cb5031a102a0c7c42d0b42006c1ef417380b204ba0aec5ff067d0506028825a824314bc04c81210ee21fd2090c5db0b1e053c2e98099085a1dcc220926b00fa03d611291b2810704848b28082814b10b405280f506be0d8c0a085230e364d520a0c0f5014a0264216819703bd03d62d980f51bb610b47d880a5025f006c08a40f5814a02642dc800d085a16842ed843f0fea0d04071852b0e6218a2071c4e515b217fa052c099001a10b469787c71bca176c2d987f508e206cc19f40998b2e0a7407180a51d5e02646f285b30229026605280e30b2e3abc04c829d01e90266097859701c6029427e81c101323ecc14d828d001a3fdc6f285c70956042429086d905120b1c0a086930b4a169c6208ba502e6332a0a0c02102822f2c5fe8c0115ba48620a0c2a10cfe42fc0cc8e6c825f14bc05240f5822a379204cc0e3053a0a6c04c40a581c60a7414d85930b72003421685a11f2a37940c7833e8133129c04c80a50e2a04543be40e381c60a6c14e80f5012600cc2c981d3098a) (ReplayFast.packedGroup 6 0x1820c1d04d0b461f3209ec4a5029e04f20bfc0d70e5219c47a3933c82e3116c03040d782e2105c0bf8183156a035c0b8823f031648c462a8c9f07ce48520c5c023009e3ecc676815e830705c40118ab5192a1e9c7d9903b082e024a0bfc52901af16fc2d38ab502e2008c66a8569082e035a0b8c5c30b7e15a455a8171009e05fc01c807b0382062c22d8ab318d248ec0c1830c831705fc2df85a7156a062c0b8817f00f6070401c804f0b7e15a455a8525058a30444578183061a29fa0c5c52f188105fe0b8804f0b8616fc2d38ab502fe116c0c58529157e10ac66a418b813e10ac53f417f998a10ac55941718b8616fc2d38ab50b764a2c2948c9a82d3168487b92bb224e11120b1d2370bd902763cf85690ae6482a001c003013905760018cfe8077000c01d415380061ff20a4c0030edd03ee00180fa828f000c23f4143800637ea0a0c0031c3904ee001862c825f000c8c0411f8006475a08ecc75151a086c5ba4117839a01b207fc7a701d7359c09740e59d9a080a06eccdb198609cc5cf40d981b206540c98bdc81b3251c0cc897a81a318cc01882d8819f19fc2ea8360817b1b348418a22816f07344f140b383b6057a058d1ab0739025e2df87292296025c1538aad011d025e2df8729229648e45bc408f8b7e1ca48a59239171a4e1c5b6408d82d2091a03bc08b197e01dc2998c2a8117022c554808d085632ca046c0771856320c17c808d00ee30ac15386890e6616fc2d385251971023604592971551022e6418077013230aa03bc08b144a01dc65f85c30e52452c0478cb3039a0232047c077197e022c2e187292296023c842808f00ee32fc04585c30e52452c15e881d19060ed44c1408f80ee32fc1c88b290a42023c15e8c8302a6010c0cf84a709ba05041a1408f80ee32fc04585c30e52452c0e0808da4722e4203bc527144a01dc039808f130501de04680770a5a32cc65c8a25012307ac23681cd0ae102362968cb3144a07344c1852d196649b434286cd1e9632f2045c08b197e116c6418cab0f4e3ecc0848351011a02ac3aa804f1551022e045808f944a16cc594852d1966320c128810118bd022e512898300e6118422e8c83197e32ac018808b011b008c659408ba18a2f9c51282d9009e085c55440778b662ca2026c09b009900de25085e4806b458c6b880e4802700d44b580111316265c009899109aa266c03b8981012e080424b854f0b9a456c6ee90d70dc615b46d186f105ce00da03bc0111316265c0098991006a25ac24b89770b9a022c4a7849f085e08b42788912802725dc045894f002608b44c08997006a25ac4cd83bd0161004e4cb89130e5a00d44b589970b9a0234009403592ee00444cb808b129e266c01a89910a4225bc01084d70ab20c64489872d01a100d64cb854d12ee022c4a78279052200442e6896f0cca176415686890d3a01dc48982f311b208b40e08981019e094a008c0910022023c04b80b3122607c401a805f022e0f640a380c5018e02bc1dd801d1f6a3e4411582351f5100d605989130022023c04b896b132e173401a8fb28167004404789810122022c4a78977043e056c13c815108e603ac68c408f804600440f18976802300dc0478091132e02cc489872d12ee266c05b80bd0d0a19fc15686d7242600449cb802102d21de468d8990817b023c39c40b7932e15447ce40b3811e1294048808b129e0bcc0598117016e174c3b2813d017902de045894f012226040a880b7027a442c05ec99103c2352205bc15b1a8d02ce045894f05e6024408e8385206e056c4c0815101ba11ca048c1c101661c0434480908167008c4c889970382366c1a88fb312ed02c62908020812348e413c408f82121e9c02f408b8116266a046c1c71201022e01b890105f60a449ed8913063a25dc02a802e802315441f84003811a022c0018011063a0054215808f0fb9022e048808d0006079c0454091811a000c0488d8b0e1e12bc3758ab50f820d447ca889a8123000c048872901b1024634a80b0811f013c448408d802202344628023033222ca046c003011a1c3c2578ab50b7e233c2d380b6811b000c04883db0a42233c7078011011a023c34a8def104d02460088091011e152c4678023033222fa008c0b3000602f4008808b01b32ad447040bd817a02ce0018011156a02cc46740bd839a000c0088ab50f7102ce00880b3000502de29083da816b070423740b38a42425c1ed4011802202cc3948695016a1c3434a8d8b016102d671e882681671ca42e0808d012202d4011800f01660bcc41f8da3103e40dc40d40b58e521a5471e40b38f7e008c0078467106502c671e883281173d2c4478d8a8023023404780110116212401180b08117070404580b1909a07343c5408b8006211c237808a80233b5c4074003800603640b8884901fe000c06c878b017a1f0c01180110a4e21341ed8149255e355a045c1950ec5004600180d9017a1f0c07f855502b9000e00180bd002206643e84011800602f407f80b1016e02cc05a80230faa064c3ae85b30f76149c3bf83db063e07340f585af09a61a1436686610daa0eac10a850f072a140a001c08b011e000c00881990f42047c31f82ad0046346c3d2411f8f061e5c046808b0946133c255811f0f36058c24a924e823f37dc084811f0f7100460e3827d0006022c04782450cde)) (q (ReplayFast.packedGroup 6 0x30fa03cc03d02823102036c6710bb21d2c0a9403d81e602b42d58127007a01a4036852d013e073482e8bb91eb62d9201ec0690a5a027c03680ad00f208cc27f85590abe4d5c4348b65039a16ac1e086371cca02047cf828102ea041c0c982e9007a4cfa056c0690386311409380170a9a1994366908300d9009e0f59229256602b41a2874300ce09ec140855f01ee009a03cc0690a5a049c04f8157002e01b403c8a7f0f8a04ac51f814b03260c22095c1cd015a07ac0958743245205e4033412b85fa0a3c2d584d31c8e4acc3a5874d03a207148a587210d1e1bbc285912b01ee377c19c812b02ee05720aac5d90d1219c43a5868d0b56134c0aa8fc52256377c301817981ee15842af812b0291055e0798127002e29940a7809f00f201b20a7c52d00d1052e2d98068824f175c03481270a5a027c020806c824f175c034852d013e052c564806d210607343808689054e16cc093414b80d214b404f829100da175c84181cd21110506293806881e700c4034c0f300d205040da801709ce02ac06b87290ce2105c176414181e6055c011806981e601a404f814f001606440a0804f0bdd0506034809f029e002c079817901ae1ca48a585c50296470c0848141054d05e6034809f029e03cc0bc85a90b7e1ca48a58180832334ac14a92448303002c2e2912d2385053e079814f00d2027c00b819f01ae1ca4393914b0ce2205c0c085a50342154453a8367094e45140c88a528343027c53d806d1836071c6b091c2833f03cc04f801702f216a46b285bf102e1ca48a5819f24de06c20cfd1ab225629d40e0810906610606622855114fd053e0348007013d01a607980170156035c257814f0cae01a42a6804f1835053e0a780f282af027c0a7d3b70361052e24c8a768283071c0d840f3828203cc53e414196ce0504614814b004630cc24881510fb2310a0a5c1411852027c2aa81cf061d05060a08023186612640798a7d00da071c5b388d90aa2310a0a0c0f314fa027c00b8c1d085e127c27884990936060461940f3800e03cc0278c1c8273066403840e58ce2032e2ea809c818f02ac0058950817724442a8898e808b057c0e080d70e52452c02240ad8562175402040a9934e154450a408f8ef20ed4253804306ce04e2044c5cf243d01d637985c280d734941a34053a40e014a024c41702bd00d624f842f22c635c401a815700d500ae00588a301ae0af439481c122960114338402985f600341914027830a0502003c52d031e02a429080230092008c0c7852d000e02a427d84f703aa075c0e0852f0a42009c01483b10056008426488a300ea1a1434486d70bb2023c0568089199a1d9c63340ad98f2153c670408988a21d9c0448bca811f2e9c5d5876716e901d691c8ba717562dd43b3854f029500ae41683b10382167c03a8729229617041a382a1054e48e42bc828d0ade042457487f1011e0eec3b6847d018e1d4c0a690d301762252013c0270056032406580e5062e02b40d0828d059902b6010883b11ce237c04488588053008c0c7852d000e02a40e085210466013c056828d053a00a41bc81a11942008400588a305421a1434486d50bb2067c4b1814e8343465c03a414f8b56142c28884d700ca2ff40408ba6815b148400380a903aa003436c818f059a4c0c056407581ae247a003c1a10152070403a814f09ee07540eb859f001a06bc14688a5000d06be8cb80d6834314b403a81a1009e2e0a0d0c5210a5a008403a818f0152070491c86850cfe1b5485f81a117fa135c60085ab0ab2481443181038a1612ac08141a18a5a02a40e085210042008c0cc8ccd19a202262d5808880eb14b40c780a90a42008c024cd4305b6001400a8075009102a629780a90ee213f20cfca090a9e28e2054c00d1ab2096a03ac02100ea07ac0cc8aec81370074054809a831f14bc1798023031e137c0d08d1f033e031c11887b28343063c26f82f30b3e053c3f3932304ad067e29782f30046108c898819781da46c20c7c4fb1ab234620c5c79d1a3105ee179859f02be34640a787e682a73f146cc83fd05fa0a3c35586890c160c848d5911b01d205ec0a941079a220852048c1cf05b901c60488bd917b601c40e092df169501c6038806117b6041c2568bcf095602445ec8197031600545e985b9057a14bc25087868317065c5ed8bd701222f642e5807100162f5484b90630e51041e0488bd917b6065c77f92d6812327842968bd3039a065c5ea809115c246ac33f868b13c216bc3e5912881230244038818b0961024606b8729229648e45a5407193c2008c5e981cd00e22f640488ae101ae1ca437c802317a63d2c5eb409180e22f640118bd3032e0dec5ea4071831e008c5e989e1032e067c08385b317aa2b840f581cd0b5e08cc2698845012211b45ed80710cbe1a34382821322524a9c13283050abe047a083c5330bf225144f08baf00e6008c5e9819717aa134c0e681af034206cc1c98299020d06ce0118ebb06ae0a6474041a1804634d4262833d034106be0118ebf06ae0a6474241a1882e06820cfc02317a629a40e7819f17b2065c5ea89e11aae1c04344926f054e2b842d982988343140475c419f97a629a42aa819717aa1a7c4f041978a422f4c0cf8b4b0a4e2f6406b87292296065c91c419f8a422f4c055852717b1065e0e689e0831f14cc5d7418b832a) (q (ReplayFast.packedGroup 6 0x22e01d80850156035c394914b2685021601d802300ae035c399804b17be2e243b0808a810300ec0948081002e02340428d1702be070406d80572402035a04bc52d17bd023e2968b20811b020400b85330096023a040c03b0096020404680550102025c04f8cb100962f945538a2300e6085a04fc0230075025e230803b098602e4086804b1e6e064c5a6408d8102012c046808f83262f92046c03b098602e4230936b16f1020601d8085094604a4046808101a1023601d87a7010b012c0c98070810303ac697403b8096036404280810a5a00ec0cc8ca2807702042d9808100ee172c0468689007617642478277001500ee046914b0d4e19fc34590bf00ee172c042854d0aaa023c14782fd0b5a36647e28ddf22360c849bb83fd030a09bc074803b025e04ac2b1408f810a066458f408d811a023c05881cd137d023e2a98081063e28340808a00811b021404683dd09320c7c50d408d80ee172c0cc8b1f010f055403640858096021c0428946810f012c040852d17be01dc2e5925d17c6153408680b70c41021602580810a5a2f7c03b85cb24ba2f8c2a685d90d1216cc4f1831f15c50206025808117ba2f940258071002a2f8c06b872908ce013c535408180960664654801501ae01dc232800e80f302046584057809600140558b208097021c0428057006201e406b804b153e1ca48a58a1b260a003a042c04b006201e402b80770046023406b8729229644443ac8b88809700c403c80770096027c0af81c11c120212025c0970096023c255872518f9027e20b804a812f00c403c804b027a057c0e080770b4a025a025c08700ae00c4027804a811f00c403c80770c962012046caa114b24e544d44087898600c403c807700ae021c0bf800b009e13bc04691111215021e018807900ee015c06b87290bae021c027808d011e2e3455286a9195d023e2eb85cb215e4952046c03100f201dc2d280970382023c0af40878bae00c403c80770b9631fc857855118fa063c5484079944601e40c78cb1039a015c5c782f303ba004c08687390d0a1b347a58cba8103153465d407980f200845538b8f010232c4011807724ae097c65d408180f200845538555039e48e405e868480f32a9c5c78079004632c42aa81cf24721a1433f82ad242632ec10d9397011a236203ccb8f24ae14841698cb080eb432c450405780ae01d40558b21010e328c03b8d2b156a02040e0872904721a5410c8078810f01d402b80ab164234ac0e0804881032a8403b85a5255234ac55a86490e5208f434a80799f022e2203ac05700622c9c6588a23239e32ea02bc03100ae2c9c147818f00462a9c92b8077171e1ef465d405780ee16942e5818f004614bc00b80751a56064455a8a91038e015c394407587ba2c7c5228b2508b61e3a034c45b0a5e005a02cc52d12f9015e4d48a210046119c50d403d850e31bc7a58c7680771aec357813b028e019415a400585520052000c001075e00140008831007a4f2c2f080010f3a00f412d803b0b3e1674189804900f1001600b803b00020014709839321c63842002c00101de015c20086231be636c40008123000a082c0d181290afa16142f0859d0b42160c4468d7508a604141f48e0d031a10cc1298de1002a08d454d405780021fa46aa403b800203bc1d78001010e1e7470b803b02d634f201dc03b000100f69d88000807704fc6b14001a76a0e8c01d8001007a105c07b403b80ae005c01e83990b3e1684000841706de35ec0568177010238e4132813501ce10242be84b5024a38c41fb80fb028600ec6e582a9064e36d2000c57d00ae16842ce8583002e00f422a86dd0b3e25341cc800106de0bfc6ad80ed0eaa235403a809e8003015c00b803d0afa16842c180ad08aa100c36e839900b2356c6a883eb15de028c74384ff00024f2a02cc057002e00f41cb83990afa16842ce858308aa1b742cf894d002e07dc3aa88d500ea37f40348d7b1c72099404f83e501be38c201ecceb19fa015c68a8265015a100c2be803d00b212d420b812501d204cc68583f7029246a4078915719dd00f602b86dd19ce33f400b803d1a0a34541328ce30b3e16742d0800b03ee25340b889490122235403a809f07ca342c06fc11b07ee03c40a4409f8b3e178440340758bc2014476c403d80ae167c2be85a10b061b7422a803d19cd015e68780ad0b3e16849da840900ae380c71a836f278a0cf457783d31a7a1b3c9038d831ac6027c0798db880af380c9da859f0bc201d41e98107105a0f9427f85191a7a3754107867b1b72076c1e1823300ae04dc06f4107a76a01d46c18e5104ca106c1e980e70b3e167472483330a6a0fdc056840909fe14641df8dd50a86089c6f587a91c4901d600b80e7015a4ed420484ab0afa39446c18265026201d402c84b5024a39241fb91a902923674078915680eb167c2ce85a11292002c03a832a81ef005c2cf85a106de042c1cc83971c59027e28c809e81e7090409640ad8afa160c229409f813e02b4679820f1b4902b6108816e813f33f46d6820d1b81020667e83991bf100066a6867b000101e600b85a102e24e8a034c59f0b42294202cc5df274d00f602c87aa802f01a40188141007a2edc60c803d002e125424d8c25181637dc21785c7021247c41a8809f187e045c8ec401780f200f400b814f013e2d8c3b085d90a9a) (ReplayFast.packedGroup 6 0x2ac06b87292296023491c81cd143202ac06b8729011a452c0479239039a49c48578a14811f02ac06b87292296023491c81cd010e29ca046c0350156013c9388b81170a15349d98e668113013c01a408781c600d203cc417001500d621584e7006a02ac19d80d70e52452c03c819b0e7207e48f24079806a139c055833b01ae1ca48a592391a66267c138835102121df452b40358156035c394914b00f248e401a8199134101e605580d7006a10ac39487af0ab6451a01ac0ab01ae1ccc01a80790a9a1554273865d15861d8452f4079810e0bd405580d70e5202242e980788113022401340878156035c394914b0df2057c0e080870aa61472043c0ab02be070406b872922961be428e855526f500d627380ab006a035a03fd30516f901d601b807f1a2e02ca008cc93010e2fd403a8027045a004455c4075811e2e7c009810d011a0a4466d85cb2285004611981db034e28cc0478b9f0026043439c912100ea023466d85cb0cae07cc33b8c6d002e004403986671ce5023e5cf8097004e05440478ab900ea1c94161841d082e108400b8c6d1a6e0284796809f06a20e641e38e5b022618bc29a409f8f221c7a04bc08f1572336c2e585c710420d441f086d118d9023e03a808717ea2e7c1488cdb05e60cb41688b370f4e0c040848dcd0546054433f86e9004d02360438bf500ea2e7c04b8c9304c60bcc0458081013d022e25182f3043e0cb41c0881880eb01d4047801280eb01d459b80dd004e10d45cf8cdb060216b4649849f1bee0424046407580ea14d404588cd1926174c24f80008117021c5fa82d10b722e7c01380d302a2364c649842d012a05a40d3900880eb022c03a838903521e5421a80a280eb021c5fa808b05a207f403a80a3804e021c5fa82d1173e23340a880d31926364c216903b0fae0e6c3fa4075810e2fd416881fd00ea0a6c31e8c9281172e7c66d8b370b5a0c0406e80270116008451981eb053e04246fb8c92811710d40d44087863a2a045cf80a3004e0c7466d85cb01161d8424a81511572176404382431cc9028e18e8a07173e10d40cc8cc323be05346e69379192500460088d17002e28cc3f480730146069c0ed80a90916009a054c46b173e1eb40a88e9c8147345c3f48055043e0bcc0408b9f1032027e0a88026812f26446498097173e009c08685d70e72054434381930c8204645fa4097992626440868cdb173e1ce433f86e909c22cda047c195198502366e68739029a19fc306848881170154649408781ea4d12042c4eb004d00060008220810300043b240798002432203bc00110f501d600087f080db00048854063800243da02cc0010bc9015e000859a808f188474a8158806b1ca48a5806a80131c2c0044003806e148400b80370046000c0b88061000e228c94185bd0046002c56a80a90e52452c14180351632119c52140358e5e1b54394914b03d622ac937826d1531000e01b804700ae000c1b391c323a2389c3a04003806e011c0118017057a13ec01a80270b6e016422d810f1bca04240078f4718d222ec0018cce80b300dc0118047057a00d42db927103821484941818280af00dc023852100460314061841b05d60af427d8035221a1d5c00a858b06360d3c1944047800e00de00a8057070602ac031805700b2011c25080371bb604247608b39109e21b42f58d9480c7015c02c80ab008e005c22d8df70212122c9234059806e011c42180ab0bd6105c06340578156015c58a80170156015c02c817108864aa401b88431a45016620b804680af011c20b8047094e005c6ed8109004e02ac02b845b001e33149b981511b99015e08480ab1d822ce41578ad2808f0cec01bc0ab002e011c01b815f0382015c22d8d2b1655015e0af81c10156015c81a8b3880af057c0e080ab227e1ca48a591ab16562c5411686e7004d00de0558047002e00dc25380570d8e2ce202bc01700ae011c01b8059045a009a02cc45b0dcd015e00b8047006e129c05586c7165500de030800102e202ac64a82f3162a015c01b802680af44fc39390bf031100de2e98036808f0bcc055804716720a3c2d48d2b0d2607040848c9500ea057a023c00105e602ac02390cb0eca009c02b8ab5248a1ca434a8063021222845be405780020bcc0238765004e129488580ab15a6054440c92df0382062a023c0ab0bd6057c0e08d2b166a219c023879e80970d7c1b684768077172c043402780ee00ec011805700da32c402c85b3011e149c65685af143a07ac025802718fa0bf403384a302da03e2036c04b004e016402b806d144616cc4df852700ee136450f815514e60404437406d80da015c013803b2502159c20b8acc80db012c0138059007616cc29380770b9601e4591806d082e1e2203cc0590b66009c02081ff159d012e013805900ae00ec0258be50b662b8c011852717be2f8402089e2804f015c025802717ca025c025854d17c5009e02b8027013e01e2013c52d0076009c2938cad0aa6105c62d402780ee009c50e854d1441009e02c85b30102021456780271711021601d80590b66105c042808f0aa62c12013c1cd004d021613f81eb02c2019a02cc057010200ec00880590102015c01d83250021015e04280570116035c03b846516f1022e042804b00e1015e01d802300ad021604580850156012c06b87290aba00ec2dd805514b1)))) (q (q (ReplayFast.packedGroup 6 0xc04e80a1078a0022022c4990089016690a800880ab0d4c00b40538a9a002200ac1c701c200aa006c7810011001600284172262001417984210f66026c3294005a26200340c78535002a0044179836f000a025c2f980590952014c3d992ff19f20f8c02a80770ca501566bc848c80a70bcc0cb401585e600540068005031e014c68c84c500aa128401385cf03820044005800320ae002202ac0590ba63ffa029c40d05e60f941f680590ba6056c03e8027196a1c0a00ac011001a0bcc0c78053003e356439b400585e6063c002818a8023003402d822d05e6004437f8009001a44c406a802705e60c7411991b30c5603343ce83d10bce15fc2fe826100ca0ee40748507023d004600682f3045a44c4013862b22da32d4211838502b646cc87f879d0e050036004841305e6107c3d98219083a01fc294818f000606b40108559011e0f140364009801a002400a805500de00340cc80748007000c00840b180060472056c003142d004e0018012814f000c053402f800600ba055c0031635008600180208153000c18940a58006099a051c0030c8902860018668813f000c566409d800638ca04bc00314a9025600182be811f000c328408d800642d2045c0030581017e001805e8113000c94a4087800649d2040c00324ad01fe00184c880f7000c586407980062a3203ac00317f901be0018ccc80db000c51e406b80062a6a034c003156101360018ac48093000c63c404580063342021c003168900f60018ca0806f000c530403580062e0a015c003149900960018a08801f000c4d9400d80060034013800f199a00245d38ce104e632740278b40801f000c0048ba7001a009c0a8800f193a04340458012801f05443258dcc801b000c64e822d0013000c5608ba70012004415f81cf001a003c0138223002b000c64e400f80062b040048011039e2e9c91c8689057e4a5486e400d8006299c46c40098006327400680090072000c5608ba7252a31d493a80a10bb21b443218351037e379425e80268013000c24d800918e9003600180130006008c0ca8ccc800b1e740264003800a14840128003000a0484001800f004a035c394914b001a001400a804308de042405f81950699005600191930ba600940028d7122c6058a007c027004a1254001800f000a00e400a40038006009603680048007003c00280d70e52452c006800b000600ac98281c70196063c06b872900160092015c005001e063c06b8729001a002c54c85cd004a0a4429080d70e4e42fc39786d5153a2a5c2d284d7240a15640818fa6804b00d43384015831e035c394914b057a070491c88a30b4619c2007c005001a003c0128003000e005406b8729229614bc0158035260a01c42328a9c806b295c2a88b808057005406b87292296470c2908109054e07040dd4025802a035c394914b000e168c034802a801f005406b8729001a001400782bd0382430c57480d701ca1ca2007c01501ae1ca400788a30ce1003e002800d002a035c394914b0016470c0848499069900360118005801a02cc002803d001e003468b8025006d001601e800f001a3d1c54584a7000a00d4931800d15162ad4394914b054e105c6924035804e2a2c68b8037094e00d42618ee9032a0bdc05d81992076376c29b825d0cba0e2c08982d104990016006803d1e8e003c01a8481000900f600780350932126c24a8027007a0114111923c808b2ad4394914b001e0034245806a807b31bc2458cc4804b035c25780350bd6061c32b400f8006003401a8c95156a00d4394914b00fe2a52006c00d006a32540278099006d003601a800d001e32445ce8035198206645f9822d004e09cc05280951669003e006800f083a005a007c035072200dc0278c90801b003400780810092070420b8ab50e521be401a880d004a0272007c035007a2ad439486952296000c007938718c201140378061068e0d3425382b9038204345f48d19130a0bcc02c879d05a2467a037c035270e318468b8060808b104c01b403d956a1ca434a80350932011401b8099162a00f45be404580de009c24c85d3001a3d1c027804509420162037cee905ee00d40279131167d00f629d9176804b00d401e92df02f900165ce855114b9000e01a8003142200d400189d50522001451a85a5100223ec01280d700e9009601a800313aa28d439484652296279c91c8739038204243f0806e800714bc012800301ae1ca48a5806913b614bc012800301ae1ca48a5807903820a9c084800500d2172c8e189cd0cb206644cf818f139101e603d802480d348e40e0807a804b00944e78a1909960704002913f0e661ca43b08071142a119c0bd89a6804b01a4002c025000a035c394914b00f2021c1a6800f021a48e405a8166810f008c0124079804a008c0304025800a00d451389d501ae1ca48a580350e721e445084005800a009403c89ab1382003c51780c106021b6c34b9331145501e60118078804b00140128023006e10440434025800a00d40128a26810f01bc0e080351a56270a03cc03708220cea002c00500db14bc0014005806a00144e140358156022405580d70e5201e40e0914b006a38240364079806a057a036d23916d500d60558035009e01e404680870942174c05580d70e6600d4027806d193d023605580d702ca1ca2036cb810ec201b40384087810e) (q (ReplayFast.packedGroup 5 0x4009936105be376c01385cf004a005c7be40159bca003e007801f0491003e00c800f000e006a007c0190a4200840228109003a00041b383b50eee004c16f8007001202243338205001e005c00a8eb480370424044801a803f00642538007004e173c2478109010e029a00ec52f0a52006401080011a2e026404580030152011402185cb21fa191c02340198a6600642d885270395006612785330b6210b422984550812006469787c7004e4a7c03f40198a6614b40808092800301dc296801d1fee40ec204801905a203f40008d2f0bc6009c0d2807e8003007400c807701fa3fdc81d840905860b4401c836306da0d7c0a29293087e0004064805a803b01dc027801d06c60d9c1af9361003e1d7c3b5802d00de01d40d5402d80ee16e4216804b09ea015a00fc0ff003b10b402785b900ee007400f84fd09b6379400e8077022a14bc218401f9ae2076408a80630bb6111a00ec0770a5e359c03b836d003e0074009804f085a022402e802d23420144017844680bb013c00e8089003e004c216923503ea1bf4017c4a7004e0114004822f00ea04340078017001239dc0368e82805b01141b6801d00260024117866700ba04240078017054a028a007c00f0aa2029a00dc087008a029a00cc07700360db400c801d003e0aec6b3802e803701e400d87a7005d006e03b804f00e6006c01684db1ae213f2016c073005a01e603c811100e501e603c80770ee2013c6f28773009602946b44073885a01e403b903b1fee10240278039015e02042ed806f00e6110403e87b526063ca2040c07900ee1dc421685b900ae0a340448109008a00e4027808103a613f40e080870c41020634890f880f314bc03bc04f00ee123c2518027094e173c03c80310b6602040468083033a34944e88564810725e439d8082811b193c18385648107173c2b2408180f201dc2d980310946271203cc04f015201dc253804f0116000c01385cf091e188432390fc80ef376c03b8d2f0b6605ca000cd2f20760cf425f8083000101de6ed8089008a013c001842d09e201140848037012a3e72036c3b70161010e021804100d9017e20e879100be00c40118005000602a403581db0aaa105c1b7809709e6417c38082d10d1246ac055405f8f2200c402f4073880e01da019c0450c4100460088032804b0094368800e809301e402485cb0121005e039801680ff11ac260407788d60eea03ac46b079d009e24f802680df174c01340658b5e44a202dd1030981000600081b6808b0194022805b0446027a032c08d00b7105c022c05b010201fc0058009085e37b408480450bae148404e822900420ec46e4915280b7) (ReplayFast.packedGroup 3 0x154c00240038002000a002c0552751000e00380ad000a01ac00181c70011000e003805f004600140548089000600ca004c00b0006236401a400780e2001c0cc806100d6011401e85cb00460032003c089008a000c01a80290079000e00380530005001e003806b0aa20022006c091000500060078019008a0004001800d1f29003e00c8001003a004400180450092015400c800100b2000a000c001001e1e9c8e185211bb6004c01385e3000e006400a835105b6006c026802b002e01a200dc5cf00361b4403d401b8b9e0094010926f0cfe1a2c3318064802f09cc01b4013801e051400a8351000e007400c800f2386))) (q (ReplayFast.packedGroup 2 0x1c420b80050ace154c0c98960800b000c4ff85330a4e0014509400f8022003a009c085000500460068061000e000c03885cb0022154c20b8b0310e227fc293812b189d004600380710b9600ec159400f800616c42938b1d1432326c01f831f09a6033c020400d800e04e2004c52d0005001e0188002800b) (q (ReplayFast.packedGroup 1 0xbf42938c8f03d60194033868d02c21a549a28b7c801f000c00380710b66064c4b8400d800a000c2968a10800b0034030800f000616cc00380130b9e) (ReplayFast.packedGroup 0 0x8003001612540094003800a0034004800f000e000c64a8071162a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34485 : (runProg 6 (evenMask 217) (s34485,get4 s34485 0) p34485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h42 h64 h75 h78 h80 h84 h90 h93 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34485 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4346,(R (R Z7274 u75 75) u108 108),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5140 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5652 u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3325,(R Z6512 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z189,Z4546,(R Z7614 u108 108),Z189⟩,⟨Z1199,(R Z5258 u42 42),Z1199,Z1199⟩,⟨Z2325,(R Z5766 u42 42),Z2325,Z2325⟩,⟨Z3564,Z6741,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z422 65),(R Z4766 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R Z5453 u127 127),Z1566,Z1566⟩,⟨Z2625,(R Z5992 u28 28),Z2625,Z2625⟩,⟨Z3783,Z6892,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z720 7),Z4881,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R (R (R Z5547 u42 42) u93 93) u117 117),Z1788,Z1788⟩,⟨(R u121 Z2951 121),(R Z6212 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4124 u84 84),Z7060,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4392 u93 93),(R Z7339 u108 108),(R u65 Z25 65)⟩,⟨Z1044,(R (R Z5168 u84 84) u117 117),Z1044,Z1044⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5680,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3378,Z6576,Z3378,Z3378⟩⟩,⟨⟨(R u14 Z267 14),Z4630,(R (R Z7750 u28 28) u108 108),(R u14 Z267 14)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5286,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2382 126),(R (R Z5788 u42 42) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3610,Z6767,Z3610,Z3610⟩⟩,⟨⟨(R Z515 u43 43),Z4806,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6038,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3835,(R Z6921 u88 88),Z3835,Z3835⟩⟩,⟨⟨Z811,(R Z5060 u84 84),Z811,Z811⟩,⟨(R u116 Z1847 116),(R (R Z5576 u93 93) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6284,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4163 u84 84),(R Z7103 u108 108),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4420 u93 93) u127 127),(R Z7490 u88 88),(R u1 Z42 1)⟩,⟨Z1088,Z5211,Z1088,Z1088⟩,⟨(R Z2183 u108 108),(R Z5701 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3456,(R Z6638 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z319 71),Z4674,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1369,(R Z5308 u117 117),Z1369,Z1369⟩,⟨(R Z2451 u127 127),(R Z5839 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3651,(R Z6805 u119 119),Z3651,Z3651⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z4826,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u65 Z1694 65),(R Z5504 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,(R Z6100 u119 119),Z2731,Z2731⟩,⟨Z3877,Z6959,Z3877,Z3877⟩⟩,⟨⟨Z864,(R Z5095 u84 84),Z864,Z864⟩,⟨Z1895,Z5600,Z1895,Z1895⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6406 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4200 u93 93),Z7139,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4474 u42 42),(R (R Z7527 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5233 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2262,Z5732,Z2262,Z2262⟩,⟨Z3512,Z6719,Z3512,Z3512⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4719 u117 117) u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1445 u84 84),(R Z5433 u42 42),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 Z2547 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3732,(R Z6841 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4849 u42 42),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1749,(R Z5526 u93 93),Z1749,Z1749⟩,⟨Z2843,Z6148,Z2843,Z2843⟩,⟨(R Z3996 u93 93),(R Z7026 u119 119),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5117 u42 42) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1951 104),Z5627,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3206 126),(R Z6454 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4246,(R (R Z7184 u75 75) u108 108),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4362,(R Z7310 u28 28),(R u1 Z12 1)⟩,⟨Z969,(R Z5146 u84 84),Z969,Z969⟩,⟨(R u71 Z2021 71),Z5657,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3333,(R (R Z6530 u88 88) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z194,(R Z4560 u42 42),(R (R Z7648 u28 28) u108 108),Z194⟩,⟨(R Z1206 u56 56),Z5263,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2344,(R (R Z5770 u42 42) u117 117),Z2344,Z2344⟩,⟨Z3570,(R Z6747 u119 119),Z3570,Z3570⟩⟩,⟨⟨Z440,Z4772,Z440,Z440⟩,⟨Z1577,Z5458,Z1577,Z1577⟩,⟨Z2632,Z6004,Z2632,Z2632⟩,⟨Z3789,(R Z6897 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z745 71),(R Z4885 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1799 107),(R Z5560 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2955 121),(R (R Z6232 u75 75) u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4138 u84 84),(R Z7067 u119 119),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4400 u93 93),(R Z7353 u28 28),(R u65 Z29 65)⟩,⟨(R Z1070 u93 93),(R Z5173 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2102 57),Z5685,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3386,Z6592,Z3386,Z3386⟩⟩,⟨⟨(R Z295 u78 78),Z4644,(R Z7772 u108 108),(R Z295 u78 78)⟩,⟨Z1341,(R Z5291 u127 127),Z1341,Z1341⟩,⟨(R Z2396 u78 78),Z5821,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3616,Z6772,Z3616,Z3616⟩⟩,⟨⟨Z546,Z4811,Z546,Z546⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5487 u127 127),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6048,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3859,Z6925,Z3859,Z3859⟩⟩,⟨⟨(R u1 Z828 1),(R Z5065 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u57 Z3022 57),Z6354,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4170 u84 84),Z7112,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4443,Z7495,(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),Z5216,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2188 u108 108),(R Z5709 u42 42),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3472,(R Z6658 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z324 71),Z4686,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1390 u75 75),(R Z5419 u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u16 Z2467 16),Z5845,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3663,Z6811,Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z4831,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1701 65),(R Z5510 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2744,Z6114,Z2744,Z2744⟩,⟨Z3881,(R Z6967 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z877,(R (R Z5102 u84 84) u93 93),Z877,Z877⟩,⟨Z1919,(R Z5604 u117 117),Z1919,Z1919⟩,⟨Z3124,Z6416,Z3124,Z3124⟩,⟨Z4211,(R Z7148 u108 108),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4497 u117 117),(R Z7581 u88 88),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5237 u42 42),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2267 u43 43),(R Z5737 u127 127),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3524,Z6725,Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4751 u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1464,Z5438,Z1464,Z1464⟩,⟨Z2570,Z5960,Z2570,Z2570⟩,⟨Z3738,(R Z6862 u119 119),Z3738,Z3738⟩⟩,⟨⟨(R u14 Z661 14),(R Z4855 u117 117),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1756,(R (R Z5531 u93 93) u127 127),Z1756,Z1756⟩,⟨(R u57 Z2938 57),(R Z6168 u119 119),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4010 u42 42),(R Z7041 u75 75),(R Z4010 u42 42),(R Z4010 u42 42)⟩⟩,⟨⟨Z922,(R (R Z5123 u84 84) u117 117),Z922,Z922⟩,⟨(R u104 Z1961 104),Z5632,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3231,Z6472,Z3231,Z3231⟩,⟨(R Z4316 u93 93),(R (R Z7205 u28 28) u75 75),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4372 u93 93),(R Z7321 u88 88),(R u1 Z16 1)⟩,⟨Z982,(R (R Z5151 u42 42) u84 84),Z982,Z982⟩,⟨(R u104 Z2067 104),(R Z5662 u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3352,(R Z6538 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4575 u42 42) u117 117),(R (R Z7701 u88 88) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5269 u42 42),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u62 Z2351 62),(R (R Z5775 u42 42) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3579,(R (R Z6753 u75 75) u88 88),Z3579,Z3579⟩⟩,⟨⟨Z470,Z4778,Z470,Z470⟩,⟨(R Z1600 u93 93),(R Z5465 u42 42),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2638 u52 52),(R Z6016 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3806,(R Z6903 u75 75),Z3806,Z3806⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4892,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1818,(R (R Z5565 u93 93) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2959 121),(R Z6252 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4148 u84 84),Z7089,(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4406 u93 93) u117 117),(R Z7366 u108 108),(R u65 Z33 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5179 u84 84) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5689 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,Z6606,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z302 7),Z4655,(R Z7812 u108 108),(R u7 Z302 7)⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨Z2417,Z5826,Z2417,Z2417⟩,⟨Z3632,Z6794,Z3632,Z3632⟩⟩,⟨⟨(R u16 Z551 16),(R Z4815 u93 93),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2706 116),(R Z6058 u88 88),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3863,Z6946,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5069 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5590,Z1871,Z1871⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6362 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R (R Z4175 u84 84) u117 117),(R Z7120 u88 88),(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4450,(R Z7508 u108 108),(R u65 Z66 65)⟩,⟨Z1119,(R Z5222 u93 93),Z1119,Z1119⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R Z5713 u42 42) u117 117),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3491,(R (R Z6698 u108 108) u119 119),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z328 71),(R Z4696 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1426,(R Z5424 u93 93),Z1426,Z1426⟩,⟨Z2507,(R Z5852 u127 127),Z2507,Z2507⟩,⟨Z3675,(R Z6825 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u14 Z609 14),(R Z4837 u127 127),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1712,(R Z5515 u93 93),Z1712,Z1712⟩,⟨(R u62 Z2781 62),(R Z6126 u88 88),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3886,(R Z6985 u88 88),Z3886,Z3886⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5107 u84 84) u93 93),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1923 u117 117),(R Z5610 u42 42),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6424,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4227,(R Z7159 u108 108),Z4227,Z4227⟩⟩⟩,⟨⟨⟨Z160,(R Z4513 u42 42),(R Z7590 u28 28),Z160⟩,⟨(R u7 Z1149 7),(R Z5246 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2304,Z5745,Z2304,Z2304⟩,⟨Z3531,Z6732,Z3531,Z3531⟩⟩,⟨⟨Z387,(R Z4756 u84 84),Z387,Z387⟩,⟨(R Z1472 u30 30),Z5443,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2585 u58 58),Z5968,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3756,(R (R Z6880 u108 108) u119 119),Z3756,Z3756⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4862 u42 42),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1760,(R Z5536 u93 93),Z1760,Z1760⟩,⟨(R u57 Z2942 57),(R Z6188 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4026,(R Z7047 u75 75),Z4026,Z4026⟩⟩,⟨⟨Z938,(R Z5130 u84 84),Z938,Z938⟩,⟨Z1977,(R Z5637 u127 127),Z1977,Z1977⟩,⟨(R Z3235 u64 64),(R Z6492 u119 119),(R Z3235 u64 64),(R Z3235 u64 64)⟩,⟨Z4324,(R (R Z7223 u75 75) u108 108),Z4324,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4382 u42 42) u93 93),(R Z7331 u119 119),(R u65 Z20 65)⟩,⟨Z1023,(R (R (R Z5156 u42 42) u84 84) u127 127),Z1023,Z1023⟩,⟨(R u104 Z2071 104),(R Z5667 u42 42),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3359,(R (R Z6556 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4584 u42 42),(R (R Z7717 u88 88) u119 119),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1254 57),(R (R Z5273 u42 42) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5781 u42 42),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3594,(R (R Z6760 u75 75) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R Z490 u90 90),Z4801,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1604 u127 127),(R (R Z5469 u42 42) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2649 116),Z6030,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3824,(R (R Z6913 u75 75) u108 108),Z3824,Z3824⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z4900 u117 117) u127 127),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1833,(R Z5570 u93 93),Z1833,Z1833⟩,⟨(R u121 Z2963 121),Z6268,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4158 u84 84),(R Z7097 u28 28),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4415 u93 93),(R Z7384 u108 108),(R u1 Z37 1)⟩,⟨Z1080,(R (R Z5188 u84 84) u117 117),Z1080,Z1080⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5694 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3430,(R Z6626 u119 119),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z315 7),Z4668,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),Z5301,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2432 107),(R Z5831 u127 127),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3644,Z6798,Z3644,Z3644⟩⟩,⟨⟨(R u16 Z559 16),(R Z4820 u93 93),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u1 Z1674 1),(R Z5498 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2723,Z6076,Z2723,Z2723⟩,⟨Z3873,Z6952,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z853 65),(R Z5090 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,(R Z5594 u117 117),Z1885,Z1885⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6386 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R (R Z4187 u84 84) u127 127),(R (R Z7127 u88 88) u119 119),(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4464,(R Z7516 u88 88),(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),(R Z5227 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5726,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3503,(R Z6714 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z332 71),(R Z4706 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5429 u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u57 Z2521 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3725,(R Z6833 u88 88),Z3725,Z3725⟩⟩,⟨⟨(R Z647 u78 78),Z4843,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1740,(R (R Z5520 u93 93) u127 127),Z1740,Z1740⟩,⟨Z2836,Z6136,Z2836,Z2836⟩,⟨(R Z3978 u84 84),(R (R Z6997 u28 28) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5113 u84 84) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),(R Z5615 u42 42),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6436 u108 108),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨Z4234,(R Z7174 u75 75),Z4234,Z4234⟩⟩⟩,⟨⟨⟨Z164,Z4527,(R (R Z7596 u28 28) u119 119),Z164⟩,⟨(R (R Z1177 u88 88) u119 119),Z5252,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2318,(R Z5752 u127 127),Z2318,Z2318⟩,⟨Z3547,(R Z6737 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z398 1),(R Z4761 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,Z5448,Z1554,Z1554⟩,⟨Z2596,Z5980,Z2596,Z2596⟩,⟨Z3776,Z6888,Z3776,Z3776⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4867 u42 42) u127 127),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1765,(R (R Z5543 u42 42) u93 93),Z1765,Z1765⟩,⟨(R u57 Z2947 57),(R Z6200 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4046 u127 127),Z7056,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨Z954,(R (R Z5134 u84 84) u117 117),Z954,Z954⟩,⟨(R u7 Z1995 7),Z5645,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3320,(R Z6502 u88 88),Z3320,Z3320⟩,⟨(R Z4332 u42 42),(R (R Z7250 u28 28) u75 75),(R Z4332 u42 42),(R Z4332 u42 42)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4350,Z7307,(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5141 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5653 u42 42),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3326,(R (R Z6518 u88 88) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z190 u84 84),Z4547,(R Z7619 u108 108),(R Z190 u84 84)⟩,⟨Z1203,Z5260,Z1203,Z1203⟩,⟨Z2334,(R (R Z5767 u42 42) u127 127),Z2334,Z2334⟩,⟨Z3566,Z6742,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4767 u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1568,(R Z5454 u42 42),Z1568,Z1568⟩,⟨Z2626,Z5996,Z2626,Z2626⟩,⟨Z3784,Z6893,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z722 7),(R Z4882 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u43 43),(R (R Z5549 u42 42) u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2952 121),(R (R Z6218 u75 75) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4131 u84 84),Z7061,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4394 u93 93),(R Z7346 u88 88),(R u65 Z26 65)⟩,⟨Z1046,(R Z5170 u84 84),Z1046,Z1046⟩,⟨(R u104 Z2078 104),Z5681,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3382,Z6580,Z3382,Z3382⟩⟩,⟨⟨Z270,Z4631,(R (R Z7755 u28 28) u108 108),Z270⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5287,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z5817,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,(R Z6768 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R Z517 u43 43),Z4807,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1633,Z5483,Z1633,Z1633⟩,⟨(R u116 Z2694 116),Z6040,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3837,(R Z6922 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u1 Z814 1),(R Z5061 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5579 u93 93),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z3018,(R Z6292 u119 119),Z3018,Z3018⟩,⟨(R Z4166 u84 84),(R Z7106 u119 119),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4422,(R Z7491 u28 28),(R u1 Z43 1)⟩,⟨Z1089,(R Z5212 u42 42),Z1089,Z1089⟩,⟨(R Z2185 u108 108),(R Z5703 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3458,Z6644,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z320 71),Z4675,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,(R (R Z5309 u117 117) u127 127),Z1372,Z1372⟩,⟨Z2454,Z5841,Z2454,Z2454⟩,⟨Z3653,(R Z6807 u88 88),Z3653,Z3653⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z4827,(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1695 65),(R (R Z5505 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z6104 u75 75),Z2735,Z2735⟩,⟨Z3878,(R Z6961 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u26 Z866 26),(R Z5096 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1897,Z5601,Z1897,Z1897⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6408 u88 88),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4203,(R Z7141 u108 108),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4486,(R (R Z7563 u108 108) u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5234 u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2264 u42 42) u43 43),Z5733,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3517,(R Z6720 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z337 7),(R Z4730 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5435,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z5875,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,(R (R Z6844 u28 28) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4851,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1752,(R Z5527 u93 93),Z1752,Z1752⟩,⟨(R Z2848 u56 56),(R Z6154 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3999,(R (R Z7033 u108 108) u119 119),Z3999,Z3999⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5119 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1952 104),(R Z5628 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z3209 126),(R Z6456 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4247,(R (R Z7187 u75 75) u119 119),Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4364,Z7313,(R u1 Z13 1)⟩,⟨Z971,(R (R Z5147 u84 84) u127 127),Z971,Z971⟩,⟨(R u104 Z2058 104),Z5658,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3339,(R (R Z6532 u88 88) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4562 u42 42),(R (R Z7690 u28 28) u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u56 56),(R Z5264 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2346,(R Z5772 u42 42),Z2346,Z2346⟩,⟨Z3572,(R Z6748 u75 75),Z3572,Z3572⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4773,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1578,(R Z5460 u117 117),Z1578,Z1578⟩,⟨(R Z2634 u52 52),Z6006,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3801,Z6898,Z3801,Z3801⟩⟩,⟨⟨(R u71 Z746 71),Z4887,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1805 107),(R Z5561 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2956 121),Z6240,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4139 u84 84),Z7082,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4402 u93 93),(R Z7354 u28 28),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R (R Z5174 u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z5686 u127 127),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨Z3388,(R Z6600 u119 119),Z3388,Z3388⟩⟩,⟨⟨Z296,(R Z4648 u127 127),(R Z7778 u108 108),Z296⟩,⟨Z1352,Z5292,Z1352,Z1352⟩,⟨Z2401,(R Z5822 u127 127),Z2401,Z2401⟩,⟨Z3619,(R Z6775 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u16 Z547 16),(R Z4812 u127 127),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5488,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2700 116),Z6050,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3860,Z6926,Z3860,Z3860⟩⟩,⟨⟨(R u1 Z830 1),(R Z5066 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1857 104),(R (R Z5586 u93 93) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3029 57),Z6356,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4171 u84 84),(R Z7114 u108 108),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4446,(R Z7497 u108 108),(R u65 Z63 65)⟩,⟨Z1107,(R Z5218 u117 117),Z1107,Z1107⟩,⟨(R u107 Z2226 107),(R Z5710 u42 42),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3473,(R Z6660 u108 108),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z325 71),Z4687,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1391 u75 75),(R Z5420 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5846 u127 127),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3668,(R Z6814 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4832,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1703 65),(R (R Z5511 u42 42) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2745,Z6116,Z2745,Z2745⟩,⟨Z3882,(R Z6972 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z5103 u84 84) u93 93),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1920 u117 117),Z5606,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6418,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨Z4212,(R Z7151 u119 119),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4500 u117 117),(R (R Z7584 u88 88) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),Z5239,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,(R Z5739 u117 117),Z2295,Z2295⟩,⟨Z3525,(R Z6727 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z361 71),(R Z4753 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),(R Z5439 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z5962 u75 75),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3739,(R Z6865 u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4857,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1757,(R (R Z5532 u42 42) u93 93),Z1757,Z1757⟩,⟨(R u57 Z2939 57),(R Z6172 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4012 u42 42),(R (R Z7043 u28 28) u75 75),(R Z4012 u42 42),(R Z4012 u42 42)⟩⟩,⟨⟨Z926,(R Z5125 u84 84),Z926,Z926⟩,⟨(R u104 Z1963 104),Z5633,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z3232 u64 64),(R Z6478 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩,⟨Z4318,(R (R Z7211 u75 75) u108 108),Z4318,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4378 u93 93),(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5152 u42 42) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5664 u42 42),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3353,(R Z6542 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4576 u42 42) u117 117),(R Z7705 u88 88),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5270 u42 42),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u62 Z2356 62),(R Z5777 u42 42),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3589,(R (R Z6754 u28 28) u75 75),Z3589,Z3589⟩⟩,⟨⟨Z481,Z4782,Z481,Z481⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5466 u42 42),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2642 116),Z6020,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3809,(R Z6905 u75 75),Z3809,Z3809⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4893 u127 127),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1820,(R Z5566 u93 93),Z1820,Z1820⟩,⟨(R u121 Z2960 121),(R Z6256 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4149 u42 42) u84 84),(R Z7091 u108 108),(R (R Z4149 u42 42) u84 84),(R (R Z4149 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4407 u93 93) u117 117),Z7370,(R u65 Z34 65)⟩,⟨Z1076,(R Z5181 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z5691,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,Z6608,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z308 7),(R Z4659 u117 117),(R (R Z7814 u108 108) u119 119),(R u7 Z308 7)⟩,⟨Z1360,(R Z5297 u127 127),Z1360,Z1360⟩,⟨(R Z2423 u43 43),(R Z5827 u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3635,(R Z6795 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u16 Z553 16),(R (R Z4816 u42 42) u93 93),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u1 Z1666 1),(R Z5493 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6060 u88 88),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3864,Z6947,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z847 65),(R Z5071 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,Z5591,Z1873,Z1873⟩,⟨(R u121 Z3048 121),(R Z6364 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7121 u88 88),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4455 u117 117),(R (R Z7512 u28 28) u88 88),(R u65 Z67 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5223 u93 93),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z5715 u42 42),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3498,(R (R Z6700 u108 108) u119 119),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z329 71),Z4702,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1427,(R Z5425 u93 93),Z1427,Z1427⟩,⟨(R u57 Z2509 57),Z5855,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,(R (R Z6829 u28 28) u88 88),Z3677,Z3677⟩⟩,⟨⟨Z615,Z4838,Z615,Z615⟩,⟨Z1724,(R Z5516 u93 93),Z1724,Z1724⟩,⟨(R u62 Z2789 62),(R Z6128 u88 88),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3895,(R (R Z6988 u88 88) u108 108),Z3895,Z3895⟩⟩,⟨⟨Z887,(R (R Z5108 u84 84) u93 93),Z887,Z887⟩,⟨Z1924,(R Z5611 u42 42),Z1924,Z1924⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6428,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4230,(R Z7162 u119 119),Z4230,Z4230⟩⟩⟩,⟨⟨⟨Z161,(R Z4515 u42 42),(R Z7591 u28 28),Z161⟩,⟨(R u71 Z1167 71),Z5247,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,(R Z5746 u127 127),Z2310,Z2310⟩,⟨Z3534,Z6734,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z389 1),(R Z4757 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R Z5444 u42 42),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2586 u52 52) u58 58),Z5974,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3760,(R Z6884 u75 75),Z3760,Z3760⟩⟩,⟨⟨Z705,(R Z4863 u42 42),Z705,Z705⟩,⟨Z1761,(R (R Z5538 u93 93) u117 117),Z1761,Z1761⟩,⟨(R u57 Z2944 57),(R (R Z6192 u75 75) u88 88),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4030,(R (R Z7049 u75 75) u108 108),Z4030,Z4030⟩⟩,⟨⟨Z940,(R Z5131 u84 84),Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z5639 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,(R (R Z6494 u28 28) u88 88),Z3317,Z3317⟩,⟨Z4326,(R (R Z7227 u75 75) u88 88),Z4326,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4383 u42 42) u93 93),(R Z7332 u88 88),(R u65 Z21 65)⟩,⟨Z1032,(R Z5165 u84 84),Z1032,Z1032⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5668 u42 42) u117 117),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3372,(R Z6560 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z247,(R (R Z4587 u42 42) u127 127),(R (R Z7737 u28 28) u108 108),Z247⟩,⟨(R u121 Z1276 121),(R Z5275 u42 42),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z5782 u42 42) u127 127),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3595,(R (R Z6763 u75 75) u119 119),Z3595,Z3595⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4802,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5471 u42 42),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2655,Z6032,Z2655,Z2655⟩,⟨Z3825,Z6918,Z3825,Z3825⟩⟩,⟨⟨(R u16 Z775 16),(R Z4903 u127 127),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5571 u93 93) u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2964 121),Z6272,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4159 u84 84),Z7099,(R Z4159 u84 84),(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4416 u93 93),(R Z7387 u119 119),(R u1 Z38 1)⟩,⟨Z1082,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z5696,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3443,(R Z6628 u119 119),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z316 7),(R Z4669 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1365 u28 28),(R Z5302 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2434 107),(R Z5833 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3645,Z6799,Z3645,Z3645⟩⟩,⟨⟨Z561,(R (R Z4822 u93 93) u117 117),Z561,Z561⟩,⟨Z1680,(R Z5499 u117 117),Z1680,Z1680⟩,⟨Z2725,Z6080,Z2725,Z2725⟩,⟨Z3874,Z6953,Z3874,Z3874⟩⟩,⟨⟨(R u65 Z854 65),(R Z5091 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z5596,Z1888,Z1888⟩,⟨Z3071,Z6392,Z3071,Z3071⟩,⟨Z4195,(R Z7129 u28 28),Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4466 u127 127),(R (R Z7518 u88 88) u108 108),(R u65 Z71 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5228 u93 93),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2259,Z5727,Z2259,Z2259⟩,⟨Z3505,Z6715,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z333 71),(R Z4707 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5430 u93 93) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R Z5862 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3726,(R (R Z6835 u88 88) u108 108),Z3726,Z3726⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4845 u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1743,(R (R Z5522 u42 42) u93 93),Z1743,Z1743⟩,⟨Z2837,Z6138,Z2837,Z2837⟩,⟨(R Z3979 u84 84),Z7002,(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1948 u40 40),(R (R Z5616 u42 42) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z3198 126),Z6440,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4238 u117 117),(R (R Z7178 u28 28) u75 75),(R Z4238 u117 117),(R Z4238 u117 117)⟩⟩⟩,⟨⟨⟨Z166,Z4534,(R Z7601 u108 108),Z166⟩,⟨Z1187,(R Z5254 u117 117),Z1187,Z1187⟩,⟨Z2319,(R Z5761 u42 42),Z2319,Z2319⟩,⟨Z3548,(R Z6738 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z402 1),(R Z4762 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1557,Z5449,Z1557,Z1557⟩,⟨(R u116 Z2602 116),Z5984,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3778,Z6889,Z3778,Z3778⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4876,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1768,(R (R Z5544 u42 42) u93 93),Z1768,Z1768⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6202 u75 75),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R Z4121 u84 84),(R Z7057 u88 88),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨Z956,(R Z5136 u84 84),Z956,Z956⟩,⟨(R u7 Z1996 7),(R Z5646 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,(R Z6504 u88 88),Z3321,Z3321⟩,⟨Z4340,(R (R (R Z7253 u28 28) u75 75) u108 108),Z4340,Z4340⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4355 u117 117),Z7308,(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z5142 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),Z5655,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3327,(R (R Z6520 u88 88) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R Z191 u84 84),Z4548,(R (R Z7629 u108 108) u119 119),(R Z191 u84 84)⟩,⟨(R Z1204 u56 56),Z5261,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2336,(R Z5768 u42 42),Z2336,Z2336⟩,⟨Z3568,(R Z6744 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z431 65),(R Z4770 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1572,Z5456,Z1572,Z1572⟩,⟨Z2630,Z5998,Z2630,Z2630⟩,⟨Z3786,Z6894,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z723 7),Z4883,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u43 43),(R (R (R Z5550 u42 42) u93 93) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2953 121),(R (R Z6220 u75 75) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4134 u84 84) u93 93),Z7062,(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4396 u93 93),(R (R Z7349 u88 88) u108 108),(R u65 Z27 65)⟩,⟨Z1047,(R (R Z5171 u84 84) u127 127),Z1047,Z1047⟩,⟨Z2083,Z5682,Z2083,Z2083⟩,⟨Z3384,(R Z6586 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z292,(R Z4636 u117 117),(R (R (R Z7765 u28 28) u108 108) u119 119),Z292⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5288 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2388 126),Z5818,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3614,(R Z6769 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z518 u43 43),Z4808,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5484 u117 117),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2695 116),Z6046,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3854,Z6923,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z817 1),(R Z5062 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1851 104),(R (R Z5580 u93 93) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z3019 57),Z6350,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4167 u84 84),(R Z7107 u88 88),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4429 u42 42),Z7492,(R u1 Z44 1)⟩,⟨(R Z1097 u30 30),Z5214,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2186 u108 108),(R (R Z5704 u117 117) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3469,(R Z6650 u119 119),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z321 71),(R Z4679 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1374,(R Z5312 u127 127),Z1374,Z1374⟩,⟨(R u16 Z2458 16),(R Z5842 u127 127),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3656,(R Z6808 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z4828 u42 42),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1698 65),(R Z5508 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2740,Z6106,Z2740,Z2740⟩,⟨Z3879,Z6964,Z3879,Z3879⟩⟩,⟨⟨(R u26 Z873 26),(R Z5097 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1899,Z5602,Z1899,Z1899⟩,⟨(R u116 Z3106 116),(R Z6410 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨Z4205,Z7145,Z4205,Z4205⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4490,(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z5235,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2265 u42 42) u43 43),(R Z5734 u117 117),(R (R Z2265 u42 42) u43 43),(R (R Z2265 u42 42) u43 43)⟩,⟨Z3519,Z6723,Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4731 u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1459,Z5436,Z1459,Z1459⟩,⟨(R Z2556 u117 117),Z5956,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3735,Z6856,Z3735,Z3735⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4852,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1753,(R (R Z5528 u93 93) u117 117),Z1753,Z1753⟩,⟨(R Z2849 u56 56),(R Z6156 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z4002,(R Z7037 u75 75),Z4002,Z4002⟩⟩,⟨⟨Z917,(R Z5120 u84 84),Z917,Z917⟩,⟨(R u104 Z1954 104),Z5630,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6460,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,⟨Z4248,(R Z7203 u75 75),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4370 u93 93),(R Z7316 u108 108),(R u1 Z14 1)⟩,⟨Z973,(R (R Z5149 u42 42) u84 84),Z973,Z973⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5659 u117 117),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3341,(R Z6534 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4564 u42 42),(R (R (R Z7693 u28 28) u88 88) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨Z2347,(R (R Z5773 u42 42) u127 127),Z2347,Z2347⟩,⟨Z3574,(R Z6750 u75 75),Z3574,Z3574⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4774 u42 42),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1584,Z5462,Z1584,Z1584⟩,⟨(R Z2635 u52 52),Z6008,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3803,(R Z6900 u119 119),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z751 71),(R Z4888 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1808 107),(R (R Z5562 u93 93) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2957 121),Z6244,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4142 u84 84),Z7083,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4403 u93 93),(R (R Z7358 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5176 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5687,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3390,Z6602,Z3390,Z3390⟩⟩,⟨⟨(R Z297 u78 78),Z4650,(R Z7799 u108 108),(R Z297 u78 78)⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨Z2404,Z5823,Z2404,Z2404⟩,⟨Z3620,(R Z6778 u119 119),Z3620,Z3620⟩⟩,⟨⟨Z548,(R Z4813 u93 93),Z548,Z548⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5489,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6052,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3861,(R Z6928 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z840 65),(R Z5067 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1860 116),Z5587,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3031 57),(R Z6358 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4173 u84 84) u117 117),(R (R Z7118 u28 28) u88 88),(R (R Z4173 u84 84) u117 117),(R (R Z4173 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4447,Z7503,(R u65 Z64 65)⟩,⟨Z1108,Z5220,Z1108,Z1108⟩,⟨(R u107 Z2232 107),(R Z5711 u42 42),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3488,Z6664,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1392 u75 75),(R (R Z5421 u42 42) u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u104 Z2482 104),(R Z5848 u117 117),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3670,(R Z6817 u119 119),Z3670,Z3670⟩⟩,⟨⟨Z599,(R Z4834 u117 117),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5513 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2777 62),Z6118,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3883,Z6975,Z3883,Z3883⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5104 u84 84) u93 93),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1921 u117 117),(R Z5607 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6420,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4216 u42 42),(R Z7154 u108 108),(R Z4216 u42 42),(R Z4216 u42 42)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4506,(R Z7588 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z5241,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2300,Z5741,Z2300,Z2300⟩,⟨Z3528,(R Z6730 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4754 u84 84) u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1470 u30 30),Z5441,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z5964 u75 75),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3741,(R Z6870 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4860 u42 42),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1758,(R Z5534 u93 93),Z1758,Z1758⟩,⟨(R u57 Z2940 57),(R Z6180 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4020,(R Z7044 u75 75),Z4020,Z4020⟩⟩,⟨⟨Z932,(R Z5127 u84 84),Z932,Z932⟩,⟨(R u104 Z1965 104),(R Z5634 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z3233 u64 64),(R Z6480 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨Z4319,(R (R Z7216 u75 75) u88 88),Z4319,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4379 u93 93),Z7325,(R u1 Z18 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5153 u42 42) u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z2069 104),(R Z5665 u42 42),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3355,(R Z6548 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4582 u42 42),(R (R Z7708 u88 88) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5271 u42 42),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z5778 u42 42) u127 127),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3591,(R Z6756 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4783 u127 127),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5467 u42 42),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2643 116),(R Z6026 u119 119),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3818,(R (R Z6906 u75 75) u88 88),Z3818,Z3818⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4896,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1822,(R Z5567 u93 93),Z1822,Z1822⟩,⟨(R u121 Z2961 121),Z6260,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4150 u42 42) u84 84),Z7095,(R (R Z4150 u42 42) u84 84),(R (R Z4150 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4408 u93 93) u117 117),Z7377,Z35⟩,⟨Z1077,(R (R Z5182 u84 84) u127 127),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5692 u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3427,(R Z6614 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z309 7),Z4666,(R Z7827 u108 108),(R u7 Z309 7)⟩,⟨(R Z1362 u28 28),Z5298,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2428 107),(R Z5828 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3641,(R Z6796 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z555,(R Z4818 u93 93),Z555,Z555⟩,⟨(R u1 Z1668 1),(R Z5495 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6068,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3866,(R Z6949 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5072 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z5592,Z1876,Z1876⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6370,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R Z4182 u84 84),(R Z7122 u88 88),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4462,(R Z7513 u88 88),(R u65 Z68 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5224 u93 93),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R Z5716 u42 42) u127 127),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3500,(R Z6708 u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z330 71),Z4703,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1430,(R Z5426 u93 93),Z1430,Z1430⟩,⟨(R u57 Z2512 57),(R Z5856 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3703,(R Z6831 u88 88),Z3703,Z3703⟩⟩,⟨⟨Z625,(R Z4839 u42 42),Z625,Z625⟩,⟨Z1728,(R (R Z5517 u93 93) u117 117),Z1728,Z1728⟩,⟨(R u62 Z2790 62),(R Z6130 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z3903 u84 84),(R Z6992 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z897,(R (R Z5109 u84 84) u93 93),Z897,Z897⟩,⟨Z1931,(R Z5612 u42 42),Z1931,Z1931⟩,⟨(R u62 Z3181 62),(R Z6434 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨Z4231,(R Z7167 u108 108),Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z162,(R Z4516 u42 42),(R (R Z7593 u28 28) u108 108),Z162⟩,⟨(R u71 Z1169 71),(R Z5248 u42 42),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2313,(R Z5748 u117 117),Z2313,Z2313⟩,⟨Z3545,Z6735,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4758 u42 42) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5446,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u116 Z2589 116),Z5976,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3762,Z6885,Z3762,Z3762⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4864 u42 42) u117 117),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1762,(R Z5540 u93 93),Z1762,Z1762⟩,⟨(R u57 Z2945 57),(R (R Z6194 u28 28) u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4035 u117 117),(R (R Z7052 u75 75) u119 119),(R Z4035 u117 117),(R Z4035 u117 117)⟩⟩,⟨⟨Z942,(R Z5132 u84 84),Z942,Z942⟩,⟨(R u7 Z1992 7),Z5641,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R (R Z6496 u28 28) u88 88),Z3318,Z3318⟩,⟨Z4328,(R (R Z7241 u75 75) u88 88),Z4328,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4384 u42 42) u93 93),(R Z7333 u28 28),(R u65 Z22 65)⟩,⟨Z1038,(R Z5166 u84 84),Z1038,Z1038⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5670 u42 42),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3373,(R (R Z6568 u28 28) u119 119),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4588 u42 42) u127 127),(R Z7741 u28 28),(R u14 Z262 14)⟩,⟨(R u121 Z1277 121),(R (R Z5276 u42 42) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),(R (R Z5784 u42 42) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3596,Z6765,Z3596,Z3596⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4803 u42 42),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1606,(R (R Z5472 u42 42) u127 127),Z1606,Z1606⟩,⟨Z2659,(R Z6034 u75 75),Z2659,Z2659⟩,⟨Z3830,Z6919,Z3830,Z3830⟩⟩,⟨⟨(R u16 Z777 16),(R Z5058 u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5573 u93 93) u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6278 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4160 u84 84),Z7100,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4418 u93 93) u127 127),(R (R Z7394 u108 108) u119 119),(R u1 Z39 1)⟩,⟨Z1083,(R (R Z5192 u84 84) u127 127),Z1083,Z1083⟩,⟨Z2171,(R Z5697 u127 127),Z2171,Z2171⟩,⟨Z3454,Z6630,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z317 7),(R Z4670 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1366 u28 28),Z5305,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2438 107),(R (R Z5834 u117 117) u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3647,Z6800,Z3647,Z3647⟩⟩,⟨⟨(R u16 Z564 16),(R Z4824 u93 93),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1689 65),Z5501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2726,(R Z6086 u108 108),Z2726,Z2726⟩,⟨Z3875,(R Z6955 u108 108),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5092 u42 42) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5597 u127 127),Z1893,Z1893⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6400 u119 119),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨Z4196,(R (R Z7133 u28 28) u108 108),Z4196,Z4196⟩⟩⟩,⟨⟨⟨Z87,(R Z4467 u127 127),(R Z7522 u28 28),Z87⟩,⟨Z1129,(R Z5229 u93 93),Z1129,Z1129⟩,⟨Z2260,Z5730,Z2260,Z2260⟩,⟨Z3506,Z6717,Z3506,Z3506⟩⟩,⟨⟨Z334,(R Z4715 u117 117),Z334,Z334⟩,⟨(R Z1443 u90 90),Z5431,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u121 Z2541 121),(R Z5864 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3727,(R (R Z6838 u88 88) u119 119),Z3727,Z3727⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4847,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1744,(R Z5524 u93 93),Z1744,Z1744⟩,⟨Z2839,Z6139,Z2839,Z2839⟩,⟨Z3983,(R Z7005 u108 108),Z3983,Z3983⟩⟩,⟨⟨(R Z913 u84 84),(R Z5115 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1949,Z5625,Z1949,Z1949⟩,⟨(R u126 Z3199 126),(R Z6448 u119 119),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4239 u117 117),(R Z7179 u75 75),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨Z185,Z4535,Z7605,Z185⟩,⟨Z1193,Z5256,Z1193,Z1193⟩,⟨Z2320,(R Z5762 u42 42),Z2320,Z2320⟩,⟨Z3550,Z6739,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z418 65),(R Z4763 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,(R Z5450 u117 117),Z1560,Z1560⟩,⟨(R Z2611 u118 118),(R Z5986 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3780,(R Z6890 u88 88),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z716 7),Z4877,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1771,(R (R Z5545 u42 42) u93 93),Z1771,Z1771⟩,⟨(R u121 Z2949 121),(R Z6206 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4122 u84 84),(R Z7058 u28 28),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨Z958,(R (R Z5137 u84 84) u127 127),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z5648 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,(R Z6506 u88 88),Z3322,Z3322⟩,⟨Z4342,(R Z7265 u75 75),Z4342,Z4342⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4356 u117 117),(R Z7309 u88 88),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R (R Z5144 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),Z5656,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,(R Z6524 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z192 u84 84),(R Z4558 u42 42),(R (R Z7639 u88 88) u108 108),(R Z192 u84 84)⟩,⟨(R Z1205 u56 56),Z5262,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2342,(R Z5769 u42 42),Z2342,Z2342⟩,⟨Z3569,Z6745,Z3569,Z3569⟩⟩,⟨⟨(R Z436 u75 75),Z4771,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1574,Z5457,Z1574,Z1574⟩,⟨Z2631,Z6000,Z2631,Z2631⟩,⟨Z3787,Z6895,Z3787,Z3787⟩⟩,⟨⟨(R u7 Z725 7),Z4884,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1793 107),(R Z5559 u93 93),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2954 121),(R Z6224 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7064 u108 108),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4399 u93 93),(R (R Z7352 u88 88) u119 119),(R u65 Z28 65)⟩,⟨Z1049,(R Z5172 u84 84),Z1049,Z1049⟩,⟨(R u57 Z2100 57),(R Z5683 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3385,(R Z6588 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z294 u78 78),Z4643,Z7769,(R Z294 u78 78)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5290,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2391 126),(R Z5819 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3615,Z6770,Z3615,Z3615⟩⟩,⟨⟨(R Z519 u43 43),(R Z4809 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5486,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6047,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3858,Z6924,Z3858,Z3858⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5063 u42 42) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1854 116),(R (R Z5582 u93 93) u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3020 57),Z6352,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4168 u84 84),Z7110,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4431 u42 42),Z7494,(R u1 Z45 1)⟩,⟨(R Z1101 u30 30),Z5215,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2187,(R Z5707 u127 127),Z2187,Z2187⟩,⟨Z3471,(R Z6652 u119 119),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z322 71),(R Z4680 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1388 u75 75),(R Z5418 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u16 Z2461 16),(R Z5843 u117 117),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3658,Z6810,Z3658,Z3658⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4830,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u65 Z1700 65),(R Z5509 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2741,Z6108,Z2741,Z2741⟩,⟨Z3880,Z6965,Z3880,Z3880⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5098 u84 84) u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1902,Z5603,Z1902,Z1902⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6412 u28 28),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩,⟨Z4206,Z7146,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4494,(R (R Z7578 u28 28) u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z5236,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2266 u42 42) u43 43),Z5736,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3521,Z6724,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z340 7),(R Z4732 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,Z5437,Z1461,Z1461⟩,⟨Z2560,Z5958,Z2560,Z2560⟩,⟨Z3737,(R Z6859 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u14 Z657 14),Z4853,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1755,(R Z5530 u93 93),Z1755,Z1755⟩,⟨(R Z2850 u56 56),Z6160,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4006,(R Z7040 u75 75),Z4006,Z4006⟩⟩,⟨⟨Z919,(R Z5121 u84 84),Z919,Z919⟩,⟨Z1957,(R Z5631 u127 127),Z1957,Z1957⟩,⟨Z3229,Z6468,Z3229,Z3229⟩,⟨(R Z4252 u127 127),(R (R Z7204 u75 75) u88 88),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4371 u93 93),Z7320,(R u1 Z15 1)⟩,⟨Z976,(R (R Z5150 u42 42) u84 84),Z976,Z976⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5661,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3351,(R Z6536 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4571 u42 42),(R Z7698 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5267 u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2348,(R Z5774 u42 42),Z2348,Z2348⟩,⟨Z3575,(R Z6751 u75 75),Z3575,Z3575⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4776,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1585,(R Z5463 u127 127),Z1585,Z1585⟩,⟨(R Z2637 u52 52),(R Z6014 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3805,(R Z6901 u75 75),Z3805,Z3805⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z4890 u117 117),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1814,(R Z5564 u93 93),Z1814,Z1814⟩,⟨(R u121 Z2958 121),Z6248,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4146 u84 84),(R Z7084 u88 88),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4404 u93 93),Z7363,(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5177 u84 84) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z5688,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,Z6604,Z3422,Z3422⟩⟩,⟨⟨(R Z298 u78 78),Z4654,Z7800,(R Z298 u78 78)⟩,⟨Z1355,(R Z5294 u117 117),Z1355,Z1355⟩,⟨Z2415,(R Z5824 u117 117),Z2415,Z2415⟩,⟨Z3623,Z6793,Z3623,Z3623⟩⟩,⟨⟨Z550,(R Z4814 u93 93),Z550,Z550⟩,⟨Z1659,(R Z5490 u117 117),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6056,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3862,(R Z6931 u119 119),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z843 65),(R Z5068 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z5588 u42 42),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u57 Z3033 57),(R Z6360 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4174 u84 84) u117 117),(R Z7119 u88 88),(R (R Z4174 u84 84) u117 117),(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4448,Z7506,(R u65 Z65 65)⟩,⟨Z1110,(R Z5221 u127 127),Z1110,Z1110⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5712 u42 42),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3489,(R Z6672 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z327 71),(R Z4691 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1393 u75 75),(R Z5423 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z5849 u117 117) u127 127),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3672,(R Z6818 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u14 Z605 14),Z4836,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1706,(R Z5514 u93 93),Z1706,Z1706⟩,⟨(R u62 Z2780 62),Z6120,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3885,(R Z6978 u108 108),Z3885,Z3885⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5105 u42 42) u84 84) u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1922 u117 117),(R Z5609 u42 42),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6422,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4224,Z7155,Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z141,(R Z4510 u127 127),(R Z7589 u28 28),Z141⟩,⟨(R u7 Z1148 7),(R Z5243 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2302,(R Z5742 u127 127),Z2302,Z2302⟩,⟨Z3530,(R Z6731 u75 75),Z3530,Z3530⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4755 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1471 u30 30),(R Z5442 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5966,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3754,(R Z6878 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4861 u42 42),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1759,(R Z5535 u93 93),Z1759,Z1759⟩,⟨(R u57 Z2941 57),(R Z6184 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4022,(R Z7046 u75 75),Z4022,Z4022⟩⟩,⟨⟨Z935,(R (R Z5128 u42 42) u84 84),Z935,Z935⟩,⟨(R Z1975 u118 118),Z5636,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3234 u64 64),Z6484,(R Z3234 u64 64),(R Z3234 u64 64)⟩,⟨Z4322,(R (R Z7217 u28 28) u75 75),Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4380 u93 93),(R Z7328 u108 108),(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5155 u42 42) u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5666 u42 42),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3357,(R (R Z6554 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4583 u42 42),(R (R Z7714 u88 88) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5272 u42 42),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2362 62),(R (R Z5779 u42 42) u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3593,(R Z6757 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4799 u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5468 u42 42),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2647 116),(R Z6028 u119 119),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3823,(R Z6910 u75 75),Z3823,Z3823⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z4899 u117 117),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1827,(R (R Z5568 u93 93) u117 117),Z1827,Z1827⟩,⟨(R u121 Z2962 121),Z6264,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4151 u42 42) u84 84),(R Z7096 u88 88),(R (R Z4151 u42 42) u84 84),(R (R Z4151 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4414 u93 93),(R Z7379 u108 108),(R u1 Z36 1)⟩,⟨Z1079,(R Z5185 u84 84),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5693,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3428,Z6620,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z310 7),Z4667,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1363 u28 28),(R Z5299 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2429,Z5830,Z2429,Z2429⟩,⟨Z3642,Z6797,Z3642,Z3642⟩⟩,⟨⟨(R u16 Z557 16),(R Z4819 u93 93),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u1 Z1672 1),Z5497,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2722,Z6074,Z2722,Z2722⟩,⟨Z3868,Z6950,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5088 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z5593,Z1879,Z1879⟩,⟨(R u121 Z3059 121),Z6380,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4184 u84 84),(R (R Z7124 u88 88) u108 108),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4463,(R Z7515 u88 88),(R u65 Z69 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5225 u42 42) u93 93),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z5725,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3501,Z6713,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z331 71),Z4704,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1439,(R (R Z5427 u93 93) u117 117),Z1439,Z1439⟩,⟨(R u57 Z2518 57),(R Z5858 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3706,(R Z6832 u88 88),Z3706,Z3706⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4842,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1734 u42 42),(R Z5519 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 Z2792 62),(R Z6132 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3967,(R Z6993 u28 28),Z3967,Z3967⟩⟩,⟨⟨Z909,(R (R (R Z5111 u84 84) u93 93) u117 117),Z909,Z909⟩,⟨Z1934,(R (R Z5613 u42 42) u117 117),Z1934,Z1934⟩,⟨(R u62 Z3191 62),(R Z6435 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨Z4232,(R (R Z7169 u108 108) u119 119),Z4232,Z4232⟩⟩⟩,⟨⟨⟨Z163,Z4524,(R Z7594 u28 28),Z163⟩,⟨(R u71 Z1172 71),Z5251,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2316,(R (R Z5749 u117 117) u127 127),Z2316,Z2316⟩,⟨Z3546,Z6736,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z396 1),(R Z4760 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨(R u116 Z2590 116),Z5978,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3763,Z6887,Z3763,Z3763⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4866 u42 42),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1764,(R (R Z5541 u93 93) u127 127),Z1764,Z1764⟩,⟨(R u57 Z2946 57),(R (R Z6196 u28 28) u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4042,Z7055,Z4042,Z4042⟩⟩,⟨⟨Z943,(R Z5133 u84 84),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5642 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,(R Z6500 u88 88),Z3319,Z3319⟩,⟨(R Z4331 u42 42),(R (R (R Z7244 u75 75) u88 88) u108 108),(R Z4331 u42 42),(R Z4331 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4391 u93 93),Z7336,(R u65 Z23 65)⟩,⟨Z1041,(R Z5167 u84 84),Z1041,Z1041⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5671 u42 42) u127 127),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3375,Z6572,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z265 14),Z4624,(R (R Z7744 u28 28) u108 108),(R u14 Z265 14)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5285,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2380 126),(R (R (R Z5785 u42 42) u117 117) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3609,Z6766,Z3609,Z3609⟩⟩,⟨⟨Z514,Z4805,Z514,Z514⟩,⟨(R u16 Z1614 16),Z5481,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2665 u119 119),(R Z6036 u75 75),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3833,Z6920,Z3833,Z3833⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z5059 u84 84) u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u104 Z1845 104),(R Z5575 u93 93),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6280 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4162 u84 84),Z7101,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4419 u93 93) u127 127),Z7489,(R u1 Z41 1)⟩,⟨Z1086,Z5210,Z1086,Z1086⟩,⟨Z2180,(R Z5698 u117 117),Z2180,Z2180⟩,⟨Z3455,Z6632,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z318 71),(R Z4671 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1368,(R Z5306 u127 127),Z1368,Z1368⟩,⟨(R u107 Z2440 107),(R Z5837 u127 127),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3649,(R Z6802 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z586,(R (R Z4825 u93 93) u127 127),Z586,Z586⟩,⟨(R u65 Z1692 65),(R Z5502 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2729,Z6092,Z2729,Z2729⟩,⟨Z3876,(R Z6958 u119 119),Z3876,Z3876⟩⟩,⟨⟨Z859,(R Z5094 u84 84),Z859,Z859⟩,⟨Z1894,(R Z5598 u42 42),Z1894,Z1894⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6404,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4199 u93 93),Z7138,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨Z88,Z4470,(R Z7523 u28 28),Z88⟩,⟨(R u7 Z1132 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2261,(R Z5731 u127 127),Z2261,Z2261⟩,⟨Z3509,Z6718,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z335 7),(R Z4716 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5432,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 Z2542 121),(R Z5868 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,(R Z6840 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R Z651 u93 93),(R Z4848 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,(R Z5525 u93 93),Z1746,Z1746⟩,⟨Z2842,Z6140,Z2842,Z2842⟩,⟨Z3992,(R Z7023 u108 108),Z3992,Z3992⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5116 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1950 u40 40),Z5626,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z3205 126),(R Z6452 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4240 u117 117),(R Z7181 u75 75),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4540 u117 117),(R Z7608 u108 108),(R Z188 u84 84)⟩,⟨Z1194,(R Z5257 u127 127),Z1194,Z1194⟩,⟨Z2321,(R (R Z5764 u42 42) u117 117),Z2321,Z2321⟩,⟨Z3563,Z6740,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4764 u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1563,Z5452,Z1563,Z1563⟩,⟨Z2613,(R Z5988 u88 88),Z2613,Z2613⟩,⟨Z3782,(R Z6891 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z719 7),(R Z4879 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),(R (R Z5546 u42 42) u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2950 121),(R Z6208 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4123 u84 84),Z7059,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z961,(R (R Z5138 u42 42) u84 84),Z961,Z961⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5649 u117 117) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3323,(R Z6508 u88 88),Z3323,Z3323⟩,⟨Z4343,(R (R Z7268 u75 75) u108 108),Z4343,Z4343⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34485 ok34485)
