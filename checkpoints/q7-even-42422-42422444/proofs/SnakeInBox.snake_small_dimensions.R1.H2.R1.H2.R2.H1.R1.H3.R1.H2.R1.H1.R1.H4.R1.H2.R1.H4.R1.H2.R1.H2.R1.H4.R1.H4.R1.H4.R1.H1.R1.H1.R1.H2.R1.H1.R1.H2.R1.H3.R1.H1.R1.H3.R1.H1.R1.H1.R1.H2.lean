import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828891312324652) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 112156226453544) (lf 15369347237) (lf 15369347237)) (node (lf 8707854107422429315212) (lf 137999716450340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577650871) (lf 936836693758705690) (lf 16577650871) (lf 16577650871))) (node (node (lf 109960357789828) (lf 136348770959450) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 900819985864589366) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568621101266) (lf 1130534362313244752) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3277079) (lf 792723701350400036) (lf 3277079) (lf 3277079))) (node (node (lf 14026940553) (lf 126450682822680) (lf 14026940553) (lf 14026940553)) (node (lf 33539064422427) (lf 1026932871938015296) (lf 33539064422427) (lf 33539064422427)) (node (lf 7181492323) (lf 909828288926007304) (lf 7181492323) (lf 7181492323)) (node (lf 3277145) (lf 12348883014) (lf 3277145) (lf 3277145))) (node (node (lf 1286173) (lf 1116978477548437532) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 1117019159479009382) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941677) (lf 972854492306014220) (lf 1941677) (lf 1941677)) (lf 9060171800))) (node (node (node (lf 1597575) (lf 6040272907) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 1117019159478976552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 1130534359360454692) (lf 14966972619) (lf 14966972619)) (node (lf 1711431637323710524) (lf 999890387479543846) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 80999653353768227677749252) (lf 963856087935844376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 8412679167994082541622) (lf 1450033) (lf 1450033)) (node (lf 12691900403601495359512) (lf 7969660047360073564168) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3457321) (lf 909828290939273254) (lf 3457321) (lf 3457321))) (node (node (lf 14161240211) (lf 1035945568885194776) (lf 14161240211) (lf 14161240211)) (node (lf 105015575691422) (lf 1117019159478976576) (lf 105015575691422) (lf 105015575691422)) (node (lf 130307497435301) (lf 972852292208869384) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457381) (lf 111063425941578) (lf 3457381) (lf 3457381))) (node (node (lf 720662262378037388) (lf 8486529180390187106332) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852041) (lf 1130517864806744072) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248936113) (lf 747678908983590932) (lf 17248936113) (lf 17248936113)) (lf 85770966990876))) (node (node (node (lf 4630683653) (lf 126450682822667) (lf 4630683653) (lf 4630683653)) (node (lf 58827026571307) (lf 94564040310828) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728595) (lf 1130525563669954602) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 12349341800) (lf 3195139) (lf 3195139))) (node (node (lf 647179) (lf 7113867288) (lf 647179) (lf 647179)) (node (lf 12416606373) (lf 136347495432250) (lf 12416606373) (lf 12416606373)) (node (lf 761885) (lf 882793497022201864) (lf 761885) (lf 761885)) (node (lf 3522875) (lf 8191327237512327004198) (lf 3522875) (lf 3522875))) (node (node (lf 30238650343447) (lf 900805692213231644) (lf 30238650343447) (lf 30238650343447)) (node (lf 15235375299) (lf 1026930673317609544) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 828747003226963980) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391859) (lf 972891874627551302) (lf 3391859) (lf 3391859))) (node (node (lf 12819095703) (lf 1116987273641295912) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 1130534357749841932) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 747685509140365334) (lf 974899) (lf 974899)) (lf 85771235967004))) (node (node (node (lf 581639) (lf 1026932874555457612) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832672917) (lf 16845881414) (lf 14832672917) (lf 14832672917)) (node (lf 3178765) (lf 111061412675658) (lf 3178765) (lf 3178765))) (node (node (lf 1695903) (lf 1026920777309929496) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 136347495645242) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967029918) (lf 855775197792616456) (lf 14967029918) (lf 14967029918)) (node (lf 3293511) (lf 101166881488944) (lf 3293511) (lf 3293511))) (node (node (lf 48929945346069) (lf 819740900128636956) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907840344261) (lf 1026938369496268886) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930564976683) (lf 855777397084340236) (lf 59930564976683) (lf 59930564976683)) (lf 3506557)) (node (node (lf 11476967587) (lf 109955995140136) (lf 11476967587) (lf 11476967587)) (node (lf 59928551661581) (lf 1130525562327777302) (lf 59928551661581) (lf 59928551661581)) (node (lf 991349) (lf 999900282413105174) (lf 991349) (lf 991349)) (lf 117657073008680)))) (node (node (node (node (lf 286731) (lf 1116987274916986924) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 117653784674344) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 12349341813) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583256) (lf 909828290133966874) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 106507) (lf 1117018060974129252) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 7527172402059630149686) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553951382) (lf 720652915320127496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490073) (lf 7969930278730879074340) (lf 3490073) (lf 3490073))) (node (node (lf 1204243) (lf 963880277192015896) (lf 1204243) (lf 1204243)) (node (lf 1414163272302936090) (lf 117653784674368) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15504007363) (lf 101164197412872) (lf 15504007363) (lf 15504007363)) (node (lf 3473755) (lf 114361558171728) (lf 3473755) (lf 3473755))) (node (node (lf 10478164998020038606860) (lf 8412616103305648078876) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729796874311) (lf 1130485978969063432) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 792721505279934484) (lf 1957999) (lf 1957999)) (lf 109960491499544))) (node (node (node (lf 1335443) (lf 126450682773515) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 8486322023603420708908) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 138001058676774) (lf 1712209) (lf 1712209)) (node (lf 2105581) (lf 999892586502799402) (lf 2105581) (lf 2105581))) (node (node (lf 112710479126669) (lf 85769020735512) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416572945) (lf 1026920777310224438) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711885001) (lf 6493929528659879837704) (lf 16711885001) (lf 16711885001)) (node (lf 3326251) (lf 101166210678822) (lf 3326251) (lf 3326251))) (node (node (lf 10182728842672787832836) (lf 126450683035672) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 21475369020) (lf 918844282260521032) (lf 21475369020) (lf 21475369020)) (node (lf 1062975421309026468) (lf 909801898499457032) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457383) (lf 118760007336024) (lf 3457383) (lf 3457383))) (node (node (lf 990879889489035404) (lf 9150620974244193681436) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99135754527527676485861384) (lf 1130534357481406472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140753462198480) (lf 999900282278887444) (lf 140753462198480) (lf 140753462198480)) (lf 85765799510027))) (node (node (node (lf 11074084997) (lf 136347495432203) (lf 11074084997) (lf 11074084997)) (node (lf 58827831861283) (lf 1116987273641459756) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728707) (lf 138000521019440) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 118760007794776) (lf 3260675) (lf 3260675))) (node (node (lf 1187979) (lf 900814488306286616) (lf 1187979) (lf 1187979)) (node (lf 12349489316) (lf 1035937872303685690) (lf 12349489316) (lf 12349489316)) (node (lf 14832738461) (lf 999887087334047752) (lf 14832738461) (lf 14832738461)) (node (lf 3440961) (lf 1071947978162110502) (lf 3440961) (lf 3440961))) (node (node (lf 84023517546404981246148614) (lf 1026906483658653724) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55530505183301) (lf 1117002666804592712) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 101165808320524) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424633) (lf 118754235842630) (lf 3424633) (lf 3424633))) (node (node (lf 88521290514576) (lf 100061598367784) (lf 88521290514576) (lf 88521290514576)) (node (lf 99740291233317385855918090) (lf 1130496974890811412) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13651122103079349665842) (lf 87970997125142) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94567060045864))) (node (node (node (lf 22541666230281) (lf 1117004867103031372) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 9150548925446248644652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120960373522580) (lf 16845881448) (lf 120960373522580) (lf 120960373522580)) (node (lf 3162383) (lf 1071975469308297304) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 109955995090968) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 126450951569466) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376104025) (lf 8191102041038283653128) (lf 6376104025) (lf 6376104025)) (node (lf 3162443) (lf 936845484885590064) (lf 3162443) (lf 3162443))) (node (node (lf 1261056275853246472) (lf 918820090991296540) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15369609413) (lf 8486529212276024311894) (lf 15369609413) (lf 15369609413)) (node (lf 13355938164705535279146) (lf 765688909446594572) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408255)) (node (node (lf 12013854883) (lf 125351036977192) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114897932) (lf 1130494776270176282) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121147495) (lf 999903580947988502) (lf 8121147495) (lf 8121147495)) (lf 126452897726504)))) (node (node (node (node (lf 1106053) (lf 900819990360948790) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 125351037190184) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 16845635654) (lf 6375989323) (lf 6375989323)) (node (lf 140754200477912) (lf 972867690203643940) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1155211) (lf 1117019159478976523) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 8486403093894271664182) (lf 12819243183) (lf 12819243183)) (node (lf 5973401625) (lf 5682263782215928414216) (lf 5973401625) (lf 5973401625)) (node (lf 3391773) (lf 855777398829170726) (lf 3391773) (lf 3391773))) (node (node (lf 10134659219) (lf 1117002666804314136) (lf 10134659219) (lf 10134659219)) (node (lf 4094124061) (lf 1117010363385823296) (lf 4094124061) (lf 4094124061)) (node (lf 59930430971941) (lf 972881982244192264) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375457) (lf 936856487383924804) (lf 3375457) (lf 3375457))) (node (node (lf 88521223397517) (lf 918820091930968092) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259986953) (lf 1130494775062216712) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927759) (lf 936836693356052500) (lf 7449927759) (lf 7449927759)) (lf 9060433944))) (node (node (node (lf 1089541) (lf 136348770959418) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 918828887084318764) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396576851988690042896) (lf 999890384593862694) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986864223) (lf 96767761514544) (lf 7986864223) (lf 7986864223))) (node (node (lf 112711552966797) (lf 3892641816) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686289) (lf 9150611981338590085174) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287955625000986) (lf 8191029983444245594120) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244337) (lf 999903582021730342) (lf 3244337) (lf 3244337))) (node (node (lf 10537312403) (lf 1117018059967332376) (lf 10537312403) (lf 10537312403)) (node (lf 5033730115) (lf 8486466154184659615816) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 8191327221019652587528) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391851) (lf 972885277557702724) (lf 3391851) (lf 3391851))) (node (node (lf 6375596055) (lf 94562295316520) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013001) (lf 1130496974353940492) (lf 119311039013001) (lf 119311039013001)) (node (lf 140753461969072) (lf 999880487445512212) (lf 140753461969072) (lf 140753461969072)) (lf 900805696709787676))) (node (node (node (lf 13221601413) (lf 109960223211592) (lf 13221601413) (lf 13221601413)) (node (lf 95669055742090) (lf 8412616112101741101100) (lf 95669055742090) (lf 95669055742090)) (node (lf 14832836819) (lf 1130534360165761072) (lf 14832836819) (lf 14832836819)) (node (lf 3449251) (lf 972885282389688388) (lf 3449251) (lf 3449251))) (node (node (lf 1695889) (lf 1026915279751708696) (lf 1695889) (lf 1695889)) (node (lf 12349374612) (lf 1117004865827602490) (lf 12349374612) (lf 12349374612)) (node (lf 778327) (lf 6493992579054663139336) (lf 778327) (lf 778327)) (node (lf 3178821) (lf 104465013719082) (lf 3178821) (lf 3178821))) (node (node (lf 118209782145171) (lf 774704901707366428) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953940561512800755716) (lf 1026932871938129996) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500755017) (lf 936836692819181580) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539321) (lf 8191327257303536304202) (lf 3539321) (lf 3539321))) (node (node (lf 10805821584) (lf 1116992771199516712) (lf 10805821584) (lf 10805821584)) (node (lf 113263389532298) (lf 1130534358286712852) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023603) (lf 1071944682311630870) (lf 2023603) (lf 2023603)) (lf 3892641803))) (node (node (node (lf 79791760533807327459983364) (lf 1035945568885194763) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 1116987273641672748) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 138002668585030) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326223) (lf 828753601907441700) (lf 3326223) (lf 3326223))) (node (node (lf 5435957257) (lf 125351036928024) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 963880277192015936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520355475536) (lf 765686710423339016) (lf 193520355475536) (lf 193520355475536)) (node (lf 3539277) (lf 12752191558) (lf 3539277) (lf 3539277))) (node (node (lf 50031738740763) (lf 85769020981276) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412634141899923931268) (lf 1117010363385987158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742821) (lf 909828289194442764) (lf 7315742821) (lf 7315742821)) (lf 3539327)) (node (node (lf 1351717) (lf 918844280247222312) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 138001461231642) (lf 112713566560397) (lf 112713566560397)) (node (lf 974935) (lf 999881586957139990) (lf 974935) (lf 974935)) (lf 9329000488)))) (node (node (node (node (lf 1597573) (lf 4295442443) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 1035953265466703912) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449862223) (lf 16845635688) (lf 7449862223) (lf 7449862223)) (node (lf 140754200232120) (lf 101166211137574) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1155085) (lf 774704900767711256) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 8412634131997808754742) (lf 16040452267) (lf 16040452267)) (node (lf 8120901705) (lf 855765302187819016) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 792724800862027814) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 112157300195352) (lf 10403111059) (lf 10403111059)) (node (lf 105015575691422) (lf 136347495645248) (lf 105015575691422) (lf 105015575691422)) (node (lf 107598678058756990325784612) (lf 7674728314962298044424) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3514795) (lf 118760007204934) (lf 3514795) (lf 3514795))) (node (node (lf 88521223348365) (lf 963856088204754972) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745221) (lf 138001461084168) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407076245678) (lf 6494001592850987663380) (lf 131407076245678) (lf 131407076245678)) (lf 126450682494987))) (node (node (node (lf 1409392645) (lf 117653516058635) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 1116987273641410604) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724066449) (lf 138001461362730) (lf 114912724066449) (lf 114912724066449)) (node (lf 25636487262) (lf 111063023747146) (lf 25636487262) (lf 25636487262))) (node (node (lf 7527046286980976582794) (lf 117653515862040) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466531) (lf 117653516058682) (lf 1466531) (lf 1466531)) (node (lf 761947) (lf 747685508200841224) (lf 761947) (lf 761947)) (node (lf 3359035) (lf 972868784883286054) (lf 3359035) (lf 3359035))) (node (node (lf 1286293) (lf 774704900767809564) (lf 1286293) (lf 1286293)) (node (lf 13624713411) (lf 1035937872303833160) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 720657313635139596) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3285391) (lf 972885278631592004) (lf 3285391) (lf 3285391))) (node (node (lf 14966595743) (lf 94564040146984) (lf 14966595743) (lf 14966595743)) (node (lf 118760746287240) (lf 1130514566540247052) (lf 118760746287240) (lf 118760746287240)) (node (lf 958547) (lf 936830093333495828) (lf 958547) (lf 958547)) (lf 85771235835932))) (node (node (node (lf 1105927) (lf 1035937874518523976) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 918828888023990316) (lf 26941055131685) (lf 26941055131685)) (node (lf 14161584277) (lf 138003608961118) (lf 14161584277) (lf 14161584277)) (node (lf 3211529) (lf 118757993939014) (lf 3211529) (lf 3211529))) (node (node (lf 1302663) (lf 100059450884120) (lf 1302663) (lf 1302663)) (node (lf 1396180759362289702) (lf 1117010363385823290) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6376087631) (lf 738665112659066888) (lf 6376087631) (lf 6376087631)) (node (lf 3162439) (lf 93465468256298) (lf 3162439) (lf 3162439))) (node (node (lf 963870385950048390) (lf 774704903854850076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13758931139) (lf 1026932872340865100) (lf 13758931139) (lf 13758931139)) (node (lf 66527500738601) (lf 828753600296828940) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391869) (lf 999917871512141912) (lf 3391869) (lf 3391869))) (node (node (lf 2885984291) (lf 125351036928040) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 138001058545686) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 7969786155846221561878) (lf 1859795) (lf 1859795)) (lf 109960491499560))) (node (node (node (lf 110510650499205) (lf 126452897726554) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062946280693907596) (lf 9150620983040286703660) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 999910175803162698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326229) (lf 855777398694952996) (lf 3326229) (lf 3326229))) (node (node (lf 11879456909) (lf 109955995140120) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 109958276907072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 792708308187611144) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 107764488126532) (lf 3359063) (lf 3359063))) (node (node (lf 711654513434574986) (lf 963856087936139292) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768226848774) (lf 1117019159478976602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 104463000731660) (lf 7315693613) (lf 7315693613)) (lf 9060024344)) (node (node (lf 11611185315) (lf 1035937872303685672) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301325) (lf 1130517866014703642) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130775) (lf 101165808435226) (lf 16712130775) (lf 16712130775)) (lf 94561892663307))))) (node (node (node (node (node (lf 155653) (lf 94567328858156) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 1026932871938015272) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898083468) (lf 137999850668070) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039929) (lf 828753601236353050) (lf 2039929) (lf 2039929))) (node (node (lf 109960827576454) (lf 1035953267681312868) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719399) (lf 963870381587300406) (lf 3288719399) (lf 3288719399)) (node (lf 999917878962176150) (lf 1130534362850115672) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3293463) (lf 104465954013220) (lf 3293463) (lf 3293463))) (node (node (lf 11879587985) (lf 7114063896) (lf 11879587985) (lf 11879587985)) (node (lf 32439015923739) (lf 1035940071326974016) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 936849886690279432) (lf 15504023779) (lf 15504023779)) (node (lf 3359067) (lf 130854232637510) (lf 3359067) (lf 3359067))) (node (node (lf 15944730714125) (lf 7527172387765978988572) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 137999045009434) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676941) (lf 720658413683654676) (lf 15906676941) (lf 15906676941)) (lf 9060220952))) (node (node (node (lf 1204363) (lf 9328869434) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 136347495776296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 1130496976098770982) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 91270203375654) (lf 2105595) (lf 2105595))) (node (node (lf 81000833945388945089052676) (lf 85767946993688) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622121) (lf 8486466144289054965814) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564384969) (lf 666607518621007880) (lf 14564384969) (lf 14564384969)) (node (lf 3522857) (lf 936849888703545382) (lf 3522857) (lf 3522857))) (node (node (lf 7748434236364146507923) (lf 117654858416152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015575691422) (lf 136347495776320) (lf 105015575691422) (lf 105015575691422)) (node (lf 129757741859012) (lf 999873890375745544) (lf 129757741859012) (lf 129757741859012)) (node (lf 3506533) (lf 999913479236993104) (lf 3506533) (lf 3506533))) (node (node (lf 990879889489084564) (lf 1026906484061798428) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729796874249) (lf 1130522262853320712) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040730801) (lf 7969786154746709934100) (lf 16040730801) (lf 16040730801)) (lf 85771235426332))) (node (node (node (lf 4630814725) (lf 7114063883) (lf 4630814725) (lf 4630814725)) (node (lf 58826892337187) (lf 1026915279751872556) (lf 58826892337187) (lf 58826892337187)) (node (lf 6107619411) (lf 1130534359763107882) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 12751994950) (lf 3219847) (lf 3219847))) (node (node (lf 385055) (lf 136347495235608) (lf 385055) (lf 385055)) (node (lf 12416606357) (lf 963880277192015930) (lf 12416606357) (lf 12416606357)) (node (lf 6241755165) (lf 87970057601032) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 972868785957175334) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 918820090991149084) (lf 47832447000599) (lf 47832447000599)) (node (lf 1017928978064244931) (lf 9150611991234194735176) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130857387704486) (lf 855768600991186956) (lf 130857387704486) (lf 130857387704486)) (node (lf 3252619) (lf 999913472794427462) (lf 3252619) (lf 3252619))) (node (node (lf 14966579351) (lf 900819985864507432) (lf 14966579351) (lf 14966579351)) (node (lf 58829979639883) (lf 1130485979774369812) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 792721505414152214) (lf 811091) (lf 811091)) (lf 1116978478555529244))) (node (node (node (lf 1122439) (lf 1035940073541779532) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651620) (lf 963864884297777196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 120960776290500) (lf 138002266832970) (lf 120960776290500) (lf 120960776290500)) (node (lf 3195149) (lf 114359947558992) (lf 3195149) (lf 3195149))) (node (node (lf 1695919) (lf 1035927976698888216) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 1035953265466703930) (lf 105015777091735) (lf 105015777091735)) (node (lf 14966964382) (lf 747672309632122888) (lf 14966964382) (lf 14966964382)) (node (lf 3342663) (lf 972878686393663536) (lf 3342663) (lf 3342663))) (node (node (lf 48929945346057) (lf 8486322014807327686684) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369576645) (lf 1035945568885227606) (lf 15369576645) (lf 15369576645)) (node (lf 61030076604459) (lf 765688907164893196) (lf 61030076604459) (lf 61030076604459)) (lf 3539325)) (node (node (lf 12013838499) (lf 112155286831144) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939109294114947140) (lf 1130534358420930582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958565) (lf 101165136936982) (lf 958565) (lf 958565)) (lf 9328869416)))) (node (node (node (node (lf 548883) (lf 100059450884107) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 1026938369496236072) (lf 56627600613411) (lf 56627600613411)) (node (lf 6376005711) (lf 16845832352) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988130267224) (lf 909831588668850202) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 221195) (lf 1117018061242564708) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 7896107283534492270646) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 828739306377019400) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 972867686445547556) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 109957203165208) (lf 1543675923) (lf 1543675923)) (node (lf 11584825526706189451290) (lf 1026938369496236096) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15504007331) (lf 882809989696618504) (lf 15504007331) (lf 15504007331)) (node (lf 3490139) (lf 118759604682840) (lf 3490139) (lf 3490139))) (node (node (lf 85837127663780156267462668) (lf 8486403079600620503068) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535120453641) (lf 1130488177992351752) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960551) (lf 101165808386068) (lf 7449960551) (lf 7449960551)) (lf 112159246352408))) (node (node (node (lf 1597587) (lf 7114014731) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 9150404810258172526636) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465229) (lf 138001461329958) (lf 5436465229) (lf 5436465229)) (node (lf 2105565) (lf 104465417109552) (lf 2105565) (lf 2105565))) (node (node (lf 95118293049477) (lf 1116978477548142616) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215841098488869093392) (lf 100062672404534) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354006221000) (lf 828744803935240200) (lf 136354006221000) (lf 136354006221000)) (node (lf 3391789) (lf 1071957877524906022) (lf 3391789) (lf 3391789))) (node (node (lf 10182728842672787832836) (lf 7114276888) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 175926223011888) (lf 9150503904843137646664) (lf 175926223011888) (lf 175926223011888)) (node (lf 129757741613220) (lf 7969930263337716285448) (lf 129757741613220) (lf 129757741613220)) (node (lf 3228009) (lf 122058542219358) (lf 3228009) (lf 3228009))) (node (node (lf 1302559) (lf 1116978477548781596) (lf 1302559) (lf 1302559)) (node (lf 119311039013061) (lf 1130488178260787212) (lf 119311039013061) (lf 119311039013061)) (node (lf 140753462198448) (lf 882786895523250196) (lf 140753462198448) (lf 140753462198448)) (lf 85771235573788))) (node (node (node (lf 13221568645) (lf 136348770959424) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 7527172396562072010796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728659) (lf 1130514568956166192) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 122058542678110) (lf 3293443) (lf 3293443))) (node (node (lf 1187975) (lf 918828887084204056) (lf 1187975) (lf 1187975)) (node (lf 12349489300) (lf 1117002666804314170) (lf 12349489300) (lf 12349489300)) (node (lf 1826911) (lf 87970057879560) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 855780697632538666) (lf 3506497) (lf 3506497))) (node (node (lf 84023517546408279781031942) (lf 1035913683047612444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505150469) (lf 8486466156383682871372) (lf 55530505150469) (lf 55530505150469)) (node (lf 66527500755045) (lf 104464343203852) (lf 66527500755045) (lf 66527500755045)) (node (lf 3449251) (lf 122052770775110) (lf 3449251) (lf 3449251))) (node (node (lf 88521290514576) (lf 1026920777309929512) (lf 88521290514576) (lf 88521290514576)) (node (lf 99740291233317385788735498) (lf 138001461182484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 972865490509299734) (lf 2056439) (lf 2056439)) (lf 94560953106443))) (node (node (node (lf 40134926016521) (lf 117657073041494) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292645) (lf 1026915279752085548) (lf 97318390292645) (lf 97318390292645)) (node (lf 120960776175764) (lf 138004682752110) (lf 120960776175764) (lf 120960776175764)) (node (lf 3211535) (lf 122056528953438) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 112155286781976) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 1117019159478976570) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376071249) (lf 747672311913824264) (lf 6376071249) (lf 6376071249)) (node (lf 3195211) (lf 972874282441424944) (lf 3195211) (lf 3195211))) (node (node (lf 1269787) (lf 963856087936090140) (lf 1269787) (lf 1269787)) (node (lf 13758931077) (lf 9150611998930776129622) (lf 13758931077) (lf 13758931077)) (node (lf 13355929156955920744490) (lf 855780695619272716) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3441023)) (node (node (lf 15235080355) (lf 126450682822696) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 1130496975293464602) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147479) (lf 104463671820310) (lf 8121147479) (lf 8121147479)) (lf 126450682626059)))) (node (node (node (node (lf 1138821) (lf 963870384875814966) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 126450683035688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 138002266587210) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477880) (lf 999889287967916068) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269899) (lf 1117019160754192486) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 900819988146356278) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 720657313366704136) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 828759099599880230) (lf 3490077) (lf 3490077))) (node (node (lf 10403094675) (lf 963882476215304216) (lf 10403094675) (lf 10403094675)) (node (lf 4362575917) (lf 125351037190208) (lf 4362575917) (lf 4362575917)) (node (lf 57731139018789) (lf 999903580008464392) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408225) (lf 972885284402954308) (lf 3408225) (lf 3408225))) (node (node (lf 121506840682651) (lf 8412634117704157593628) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933703852101) (lf 1130496974085505032) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503516619794991923246) (lf 972865490375082004) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9328869400))) (node (node (node (lf 872488965) (lf 109960223064128) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 94564040261676) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448525) (lf 1130525563401519142) (lf 14027448525) (lf 14027448525)) (node (lf 210014640652382) (lf 12752191648) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6346382602072256233604) (lf 4295295000) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 1116992771199942710) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287955624935450) (lf 675614717875765256) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3359031) (lf 104464745562150) (lf 3359031) (lf 3359031))) (node (node (lf 1220755) (lf 126450951569432) (lf 1220755) (lf 1220755)) (node (lf 5033746499) (lf 963880278534307912) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 972852293282758664) (lf 57731273252903) (lf 57731273252903)) (node (lf 3441003) (lf 107759119417412) (lf 3441003) (lf 3441003))) (node (node (lf 10805829787) (lf 900814488306286632) (lf 10805829787) (lf 10805829787)) (node (lf 118761216090308) (lf 1130500272888872972) (lf 118761216090308) (lf 118761216090308)) (node (lf 140753327751344) (lf 81370840350740) (lf 140753327751344) (lf 140753327751344)) (lf 918820095219302428))) (node (node (node (lf 11074183301) (lf 109960491647048) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 8486403088396713525292) (lf 94569476931722) (lf 94569476931722)) (node (lf 14564352197) (lf 16845881528) (lf 14564352197) (lf 14564352197)) (node (lf 3514795) (lf 999906880153960516) (lf 3514795) (lf 3514795))) (node (node (lf 1302667) (lf 1035922479140667416) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 117653784674362) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 828752500516749320) (lf 778319) (lf 778319)) (node (lf 3195205) (lf 909831589742592042) (lf 3195205) (lf 3195205))) (node (node (lf 118209782210711) (lf 774704902110019612) (lf 118209782210711) (lf 118209782210711)) (node (lf 112713432342723) (lf 1035940071327088716) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500754985) (lf 855774098549407756) (lf 66527500754985) (lf 66527500754985)) (node (lf 3187075) (lf 972888577166475338) (lf 3187075) (lf 3187075))) (node (node (lf 10805805200) (lf 109955995090984) (lf 10805805200) (lf 10805805200)) (node (lf 112163810721930) (lf 1130488178931875862) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056419) (lf 828753600967917590) (lf 2056419) (lf 2056419)) (lf 9328607272))) (node (node (node (lf 79791760605864921497911300) (lf 1035945571368353878) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 8486529189186280128556) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 138003608223814) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178773) (lf 8191102056431446442020) (lf 3178773) (lf 3178773))) (node (node (lf 5436219409) (lf 126450682773528) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 109957203165248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520355442768) (lf 828759097586614280) (lf 193520355442768) (lf 193520355442768)) (node (lf 3178833) (lf 114361961480272) (lf 3178833) (lf 3178833))) (node (node (lf 85232590831888008332066826) (lf 1116978477548388380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630687899719) (lf 1035953265466703962) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742797) (lf 101164465848332) (lf 7315742797) (lf 7315742797)) (lf 117656804573195)) (node (node (lf 24741763391493) (lf 963880277192015912) (lf 24741763391493) (lf 24741763391493)) (node (lf 121510062301381) (lf 1130511268944838682) (lf 121510062301381) (lf 121510062301381)) (node (lf 974903) (lf 7969930271034297679894) (lf 974903) (lf 974903)) (lf 136348502523944)))) (node (node (node (node (lf 1138823) (lf 109960491499578) (lf 1138823) (lf 1138823)) (node (lf 127005875298467) (lf 125351439925288) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 138004682506350) (lf 14027448523) (lf 14027448523)) (node (lf 893021) (lf 104464746020902) (lf 893021) (lf 893021))) (node (node (lf 42333143965709) (lf 85765799510040) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226791) (lf 8486421108292781178934) (lf 12819226791) (lf 12819226791)) (node (lf 5973286937) (lf 666607516339306504) (lf 5973286937) (lf 5973286937)) (node (lf 3227943) (lf 104465954029606) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 1117004865827602456) (lf 12013723795) (lf 12013723795)) (node (lf 12819284142) (lf 1035953265466703936) (lf 12819284142) (lf 12819284142)) (node (lf 107598678076771388835266596) (lf 7969876220142187741192) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375461) (lf 122058542137414) (lf 3375461) (lf 3375461))) (node (node (lf 121506840682645) (lf 1026906483659063324) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166948361) (lf 1130511267736879112) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960209) (lf 828753600833699860) (lf 16040960209) (lf 16040960209)) (lf 136347495104519))) (node (node (node (lf 2483134469) (lf 9060433984) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 900814488306450476) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432081) (lf 138000118366250) (lf 14027432081) (lf 14027432081)) (node (lf 2105593) (lf 114361558630480) (lf 2105593) (lf 2105593))) (node (node (lf 7527046286980775231620) (lf 6040125464) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466515) (lf 6040322106) (lf 1466515) (lf 1466515)) (node (lf 6241869901) (lf 792721504474628104) (lf 6241869901) (lf 6241869901)) (node (lf 3391803) (lf 999890383050162214) (lf 3391803) (lf 3391803))) (node (node (lf 1220741) (lf 819740897712603164) (lf 1220741) (lf 1220741)) (node (lf 14161584323) (lf 109958277054536) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 855765302456254476) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342703) (lf 1071964470836527172) (lf 3342703) (lf 3342703))) (node (node (lf 10671579287) (lf 1026915279751708712) (lf 10671579287) (lf 10671579287)) (node (lf 118761216090248) (lf 1130517865075179532) (lf 118761216090248) (lf 118761216090248)) (node (lf 958515) (lf 972858890352525332) (lf 958515) (lf 958515)) (lf 1026906486007955484))) (node (node (node (lf 73735) (lf 1035937872303685643) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 8412634126500250615852) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832836805) (lf 16845832296) (lf 14832836805) (lf 14832836805)) (node (lf 3227913) (lf 122056528871494) (lf 3227913) (lf 3227913))) (node (node (lf 1433735) (lf 900819985864507416) (lf 1433735) (lf 1433735)) (node (lf 1396180759362289686) (lf 125351037190202) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6376087583) (lf 8781388844198808289288) (lf 6376087583) (lf 6376087583)) (node (lf 3211591) (lf 909820590197129258) (lf 3211591) (lf 3211591))) (node (node (lf 963870386419851398) (lf 8412490002516081475612) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 125907840311491) (lf 9150611993433217990732) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139051561) (lf 855775198061051916) (lf 57731139051561) (lf 57731139051561)) (node (lf 3416479) (lf 1071975465952804952) (lf 3416479) (lf 3416479))) (node (node (lf 6644080675) (lf 126450682773544) (lf 6644080675) (lf 6644080675)) (node (lf 44535388921869) (lf 138001461198870) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 104465953898518) (lf 1859763) (lf 1859763)) (lf 112159246352424))) (node (node (node (lf 79174032212100) (lf 126450683035659) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 1116987273641803820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441748119) (lf 1130525565817438282) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 765702103586127908) (lf 3162391) (lf 3162391))) (node (node (lf 14026940557) (lf 112155286831128) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 1117002666804314176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 104465953783816) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 107764488405060) (lf 3424599) (lf 3424599))) (node (node (lf 86871888846986) (lf 85767947288604) (lf 86871888846986) (lf 86871888846986)) (node (lf 98531217821735768159698950) (lf 136347495776346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315497005) (lf 972854491232124940) (lf 7315497005) (lf 7315497005)) (lf 9328459800)) (node (node (lf 125905692565667) (lf 109958276907048) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323533) (lf 1130525562596212762) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130743) (lf 104464343318554) (lf 16712130743) (lf 16712130743)) (lf 94567328596012))))) (node (node (node (node (node (lf 286725) (lf 1035922479140667403) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 1035940071326973992) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 138000119103530) (lf 1695823) (lf 1695823)) (node (lf 13872496543863466164312) (lf 855775199000576026) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 109960827576452) (lf 1035953265466703883) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449485359) (lf 100061598449718) (lf 7449485359) (lf 7449485359)) (node (lf 1108004270019068054) (lf 1130534363252768862) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326231) (lf 101166076461092) (lf 3326231) (lf 3326231))) (node (node (lf 14027071633) (lf 136347495432216) (lf 14027071633) (lf 14027071633)) (node (lf 1414163272303001642) (lf 112157300195392) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15369789635) (lf 972878683709308936) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 111063023288394) (lf 3391835) (lf 3391835))) (node (node (lf 33537050976269) (lf 7896107269240841109532) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 16845881461) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 855766402504769556) (lf 15906676909) (lf 15906676909)) (lf 4295163915))) (node (node (node (lf 1335435) (lf 125351036928011) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 7379517379178834346028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 1130500274633703462) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 792727003643379754) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017446539126980612) (lf 1026906483658555416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 963870382929657910) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885015) (lf 720658412878348296) (lf 16711885015) (lf 16711885015)) (node (lf 3195179) (lf 972878685722574886) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 1117010363385823256) (lf 1220629) (lf 1220629)) (node (lf 175926223011888) (lf 8412634141893413404744) (lf 175926223011888) (lf 175926223011888)) (node (lf 129757741858980) (lf 74773770584072) (lf 129757741858980) (lf 129757741858980)) (node (lf 3539301) (lf 114361960824912) (lf 3539301) (lf 3539301))) (node (node (lf 990879889489084556) (lf 9150611967044938924060) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57730333745161) (lf 1130525561388253192) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906513073) (lf 792714905257377812) (lf 15906513073) (lf 15906513073)) (lf 774704907143184412))) (node (node (node (lf 9463472261) (lf 9329000512) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 1035922479140831276) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586579) (lf 138001058758704) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 111063426400330) (lf 3227907) (lf 3227907))) (node (node (lf 647199) (lf 94561892663320) (lf 647199) (lf 647199)) (node (lf 12013838485) (lf 109957203165242) (lf 12013838485) (lf 12013838485)) (node (lf 1810637) (lf 936836692550746120) (lf 1810637) (lf 1810637)) (node (lf 3375425) (lf 999890383721447462) (lf 3375425) (lf 3375425))) (node (node (lf 84022336846697872777953286) (lf 963856087935942684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 1035937872572366920) (lf 1613893) (lf 1613893)) (node (lf 135255434215590) (lf 7453178237092054122508) (lf 135255434215590) (lf 135255434215590)) (node (lf 3375481) (lf 114356189265990) (lf 3375481) (lf 3375481))) (node (node (lf 14966841503) (lf 918834384642424872) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 1130488178797658132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 101165808402454) (lf 811059) (lf 811059)) (lf 1116978478823964700))) (node (node (node (lf 1237127) (lf 1035940071326973963) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 8412679162496524402732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120960776290452) (lf 138002669486160) (lf 120960776290452) (lf 120960776290452)) (node (lf 3244301) (lf 999917875270238296) (lf 3244301) (lf 3244301))) (node (node (lf 7600842271574581133446) (lf 100062672109592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505339063) (lf 125351439925306) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609909481630) (lf 7674593206973476683784) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457353) (lf 101166881767472) (lf 3457353) (lf 3457353))) (node (node (lf 48929945329673) (lf 85766202408988) (lf 48929945329673) (lf 48929945329673)) (node (lf 13490495621) (lf 117654858448982) (lf 13490495621) (lf 13490495621)) (node (lf 13355938164705535475786) (lf 7453250294686092181516) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359103)) (node (node (lf 15235063971) (lf 117653516058664) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947084) (lf 137999447965722) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 104463671541782) (lf 2023543) (lf 2023543)) (lf 125353386082344)))) (node (node (node (node (lf 548899) (lf 100059853537291) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 1035945568885194792) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449747535) (lf 12751994997) (lf 7449747535) (lf 7449747535)) (node (lf 136905775325369) (lf 104463940255770) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 352267) (lf 126450951569419) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 900819987072614454) (lf 11879702699) (lf 11879702699)) (node (lf 5973401673) (lf 7969624018563054534664) (lf 5973401673) (lf 5973401673)) (node (lf 3293467) (lf 1071946878650482724) (lf 3293467) (lf 3293467))) (node (node (lf 1812111379) (lf 1035937872303685656) (lf 1812111379) (lf 1812111379)) (node (lf 4362575931) (lf 1035945568885194816) (lf 4362575931) (lf 4362575931)) (node (lf 1035953273856082082) (lf 104462732017672) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539291) (lf 122058139566174) (lf 3539291) (lf 3539291))) (node (node (lf 10478164998020038557708) (lf 900805694495195164) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 57730333745223) (lf 137999447818248) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960527) (lf 104464343269396) (lf 7449960527) (lf 7449960527)) (lf 117656804573208))) (node (node (node (lf 1597603) (lf 9329000506) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 94562295431212) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448841) (lf 137999849930790) (lf 5436448841) (lf 5436448841)) (node (lf 1941725) (lf 96767761236016) (lf 1941725) (lf 1941725))) (node (node (lf 112710479093893) (lf 94560953106456) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681310224) (lf 1116992771199811638) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909840411) (lf 855766401699463176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 104464745283622) (lf 3457325) (lf 3457325))) (node (node (lf 1243006692703223812) (lf 136347495645208) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1597507) (lf 963880277460566088) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 8191291192222633558024) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 130854635290728) (lf 3342697) (lf 3342697))) (node (node (lf 2080595991) (lf 819749693805658152) (lf 2080595991) (lf 2080595991)) (node (lf 114912455598217) (lf 87970326421516) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857723101360) (lf 936830091722801172) (lf 130857723101360) (lf 130857723101360)) (lf 85766202163211))) (node (node (node (lf 10000375941) (lf 963880280480464968) (lf 10000375941) (lf 10000375941)) (node (lf 96218878664867) (lf 7896107278036934131756) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430134467) (lf 1130517867491098672) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 12751994984) (lf 3318163) (lf 3318163))) (node (node (lf 1302673) (lf 963864884028997656) (lf 1302673) (lf 1302673)) (node (lf 101167016476820) (lf 112156226453562) (lf 101167016476820) (lf 101167016476820)) (node (lf 6376087639) (lf 1071944681372106760) (lf 6376087639) (lf 6376087639)) (node (lf 3522881) (lf 792726999885283370) (lf 3522881) (lf 3522881))) (node (node (lf 100615985488019) (lf 85769020833820) (lf 100615985488019) (lf 100615985488019)) (node (lf 11953832472922519257092) (lf 963882477557563468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273498697) (lf 87970326036492) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473785) (lf 1071978764487606342) (lf 3473785) (lf 3473785))) (node (node (lf 10805821596) (lf 1035927976698888232) (lf 10805821596) (lf 10805821596)) (node (lf 927853687049044106) (lf 1130517865612050452) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 999887088273571862) (lf 2023651) (lf 2023651)) (lf 94567328481320))) (node (node (node (lf 40134926082057) (lf 1026938371845161046) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292621) (lf 1035922479141044268) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 999906877268279364) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 130852622024808) (lf 3244303) (lf 3244303))) (node (node (lf 5435957261) (lf 117653516009496) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 136347495776314) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585318752055656528) (lf 8781397851398063046664) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3244363) (lf 972874283515314224) (lf 3244363) (lf 3244363))) (node (node (lf 50029859676187) (lf 85767947239452) (lf 50029859676187) (lf 50029859676187)) (node (lf 125907840311429) (lf 1035945569153761366) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355938164155175485482) (lf 792710507210866700) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473791)) (node (node (lf 12013887651) (lf 7114063912) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 1130500273828397082) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147447) (lf 936831191234428950) (lf 8121147447) (lf 8121147447)) (lf 9060565032)))) (node (node (node (node (lf 1204357) (lf 100061598367755) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 7114276904) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 138002669240400) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315055288) (lf 90170691747876) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1400971) (lf 136348770959466) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 9150485880549023481910) (lf 11745452199) (lf 11745452199)) (node (lf 48934106505241) (lf 6124985639985762959368) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522845) (lf 855780697364103206) (lf 3522845) (lf 3522845))) (node (node (lf 12013707411) (lf 112156226453528) (lf 12013707411) (lf 12013707411)) (node (lf 4362575901) (lf 126450683035712) (lf 4362575901) (lf 4362575901)) (node (lf 107598678076773038304280644) (lf 104462732296200) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440993) (lf 107764891058244) (lf 3440993) (lf 3440993))) (node (node (lf 86322065875085) (lf 918820093004709916) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874309) (lf 1130500272620437512) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911055) (lf 999887088139354132) (lf 16040911055) (lf 16040911055)) (lf 125353386082328))) (node (node (node (lf 1409359877) (lf 112159246352448) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 1026915279751823404) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448521) (lf 1130534359494672422) (lf 14027448521) (lf 14027448521)) (node (lf 25636552814) (lf 107764488863812) (lf 25636552814) (lf 25636552814))) (node (node (lf 7526974222789667537028) (lf 109955994943512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 109955995140154) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287405265141786) (lf 720660611901636616) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408183) (lf 1071961176059789350) (lf 3408183) (lf 3408183))) (node (node (lf 10537312389) (lf 1117019159478976536) (lf 10537312389) (lf 10537312389)) (node (lf 5570650179) (lf 9150548940839411433544) (lf 5570650179) (lf 5570650179)) (node (lf 61029808136231) (lf 999873891047030792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 909834883848290372) (lf 3457387) (lf 3457387))) (node (node (lf 10805829783) (lf 918828887084204072) (lf 10805829783) (lf 10805829783)) (node (lf 972891882211803272) (lf 138001461116940) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974965) (lf 1071938082557181972) (lf 974965) (lf 974965)) (lf 963856091224653852))) (node (node (node (lf 13221666949) (lf 1026930675263766600) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 900814490588217388) (lf 95668988559498) (lf 95668988559498)) (node (lf 14564352149) (lf 16845832262) (lf 14564352149) (lf 14564352149)) (node (lf 3383707) (lf 107762877792324) (lf 3383707) (lf 3383707))) (node (node (lf 1433739) (lf 94565113888792) (lf 1433739) (lf 1433739)) (node (lf 30239992635415) (lf 1035945568885194810) (lf 30239992635415) (lf 30239992635415)) (node (lf 778271) (lf 855774098280972296) (lf 778271) (lf 778271)) (node (lf 3227973) (lf 104465013997610) (lf 3227973) (lf 3227973))) (node (node (lf 819742003734659206) (lf 7379472334386467536924) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13490495683) (lf 112157300310092) (lf 13490495683) (lf 13490495683)) (node (lf 57731273269289) (lf 738667311682322444) (lf 57731273269289) (lf 57731273269289)) (node (lf 3219847) (lf 972891875701358672) (lf 3219847) (lf 3219847))) (node (node (lf 1335331) (lf 117653516009512) (lf 1335331) (lf 1335331)) (node (lf 113263322349706) (lf 137999447932950) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056403) (lf 855775198732140566) (lf 2056403) (lf 2056403)) (lf 4295294987))) (node (node (node (lf 79791760605869319544422404) (lf 1117010364392734806) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 792728653582860428) (lf 1026915280154820652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 138004682096710) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 747687705076613156) (lf 3195157) (lf 3195157))) (node (node (lf 9731940489) (lf 7114014744) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1026930672914726976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520221225040) (lf 855780695350837256) (lf 193520221225040) (lf 193520221225040)) (node (lf 3244369) (lf 122058542874718) (lf 3244369) (lf 3244369))) (node (node (lf 85232590957989897410068490) (lf 900805692213428252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98530627489893313900199942) (lf 1117018059967332442) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742765) (lf 909831587729326092) (lf 7315742765) (lf 7315742765)) (lf 85770966892568)) (node (node (lf 55528357437477) (lf 109957203165224) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323589) (lf 137999044624410) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986667575) (lf 972859989864153110) (lf 7986667575) (lf 7986667575)) (lf 136348770959400)))) (node (node (node (node (lf 1204359) (lf 112159514787898) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 1117018059967332392) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966989007) (lf 1130500274499485732) (lf 14966989007) (lf 14966989007)) (node (lf 892989) (lf 91270203097126) (lf 892989) (lf 892989))) (node (node (lf 42333143932933) (lf 85766202163224) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452263) (lf 9150503894947532996662) (lf 16040452263) (lf 16040452263)) (node (lf 8120901657) (lf 7453151213295266594824) (lf 8120901657) (lf 8120901657)) (node (lf 3260711) (lf 882806693175001126) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 117653784674328) (lf 14161207443) (lf 14161207443)) (node (lf 12819284126) (lf 125351439925312) (lf 12819284126) (lf 12819284126)) (node (lf 107598678076773038304034852) (lf 882780300735184904) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391845) (lf 12751536198) (lf 3391845) (lf 3391845))) (node (node (lf 121506840682637) (lf 1035913683048022044) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259970569) (lf 137997836664840) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960177) (lf 747678906701889556) (lf 16040960177) (lf 16040960177)) (lf 136348502523928))) (node (node (node (lf 4630618117) (lf 6040322059) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 918828887084367916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027399313) (lf 1130514568553513002) (lf 14027399313) (lf 14027399313)) (node (lf 3162371) (lf 118759605141592) (lf 3162371) (lf 3162371))) (node (node (lf 253969) (lf 125351036780568) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 125351036977210) (lf 12282388643) (lf 12282388643)) (node (lf 6241869853) (lf 101165808287752) (lf 6241869853) (lf 6241869853)) (node (lf 3473723) (lf 7969930279830390702118) (lf 3473723) (lf 3473723))) (node (node (lf 1237015) (lf 85765799608348) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 1117002666804461640) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 720660612170072076) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 972888576092618822) (lf 3482023) (lf 3482023))) (node (node (lf 12819095707) (lf 1035922479140667432) (lf 12819095707) (lf 12819095707)) (node (lf 972891882211803272) (lf 999876090942701580) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974947) (lf 999880488116797460) (lf 974947) (lf 974947)) (lf 1026906486276390940))) (node (node (node (lf 188423) (lf 1117002667811340360) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 8486421102795223040044) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832836757) (lf 138004682702958) (lf 14832836757) (lf 14832836757)) (node (lf 3260681) (lf 10738270278) (lf 3260681) (lf 3260681))) (node (node (lf 1695879) (lf 963870381587218456) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 126450683035706) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967029966) (lf 6494001586253917896712) (lf 14967029966) (lf 14967029966)) (node (lf 3227975) (lf 972870984980430890) (lf 3227975) (lf 3227975))) (node (node (lf 7896026205551422750854) (lf 9150359765465805717532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15369543875) (lf 9150621000632472748108) (lf 15369543875) (lf 15369543875)) (node (lf 66527500509225) (lf 747674510937079820) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441021) (lf 1071978764487688286) (lf 3441021) (lf 3441021))) (node (node (lf 2886000675) (lf 7114014760) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 1130514567211335702) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 101165136658454) (lf 1728691) (lf 1728691)) (lf 112159514787880))) (node (node (node (lf 900799099506311300) (lf 126453166162010) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 900819985864540214) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881943) (lf 1130534361910591562) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211543) (lf 828759099465662500) (lf 3211543) (lf 3211543))) (node (node (lf 10805715081) (lf 6040322072) (lf 10805715081) (lf 10805715081)) (node (lf 16711622839) (lf 963882476215304256) (lf 16711622839) (lf 16711622839)) (node (lf 6778806339) (lf 882806691161735176) (lf 6778806339) (lf 6778806339)) (node (lf 3490135) (lf 114361557975110) (lf 3490135) (lf 3490135))) (node (node (lf 85772310036618) (lf 1026906483658850332) (lf 85772310036618) (lf 85772310036618)) (node (lf 1646665) (lf 9150621013826612281444) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 8191264172823892541452) (lf 1941733) (lf 1941733)) (lf 94567328481304)) (node (node (lf 15369281699) (lf 1117002666804314152) (lf 15369281699) (lf 15369281699)) (node (lf 121509793800333) (lf 137999044902938) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781975) (lf 87971265560602) (lf 16577781975) (lf 16577781975)) (lf 94562295316491))))) (node (node (node (node (node (lf 548869) (lf 94567328989228) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 1117004865827602472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 138000521756720) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583272) (lf 855777398023864346) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1138699) (lf 125353654567012) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 1035927976698970166) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568621101206) (lf 138004682096744) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3424537) (lf 972867685371658276) (lf 3424537) (lf 3424537))) (node (node (lf 14027202705) (lf 918844280247222296) (lf 14027202705) (lf 14027202705)) (node (lf 1414163272303001626) (lf 1117004865827602496) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15369789603) (lf 999900281473581064) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 972891881070067792) (lf 3440987) (lf 3440987))) (node (node (lf 10478164980977407000588) (lf 900805693421453340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852103) (lf 1130480481410842632) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 747685509006147604) (lf 15906480301) (lf 15906480301)) (lf 109960223064088))) (node (node (node (lf 1597579) (lf 125353654517818) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 819749696221659180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978771065200842) (lf 101166210785318) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056413) (lf 104465014456362) (lf 2056413) (lf 2056413))) (node (node (lf 81000834017453136196747268) (lf 1035913683047514136) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055115281) (lf 9150548930943806783542) (lf 26941055115281) (lf 26941055115281)) (node (lf 136903762043081) (lf 6124994647185017716744) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244331) (lf 999900283486847014) (lf 3244331) (lf 3244331))) (node (node (lf 15944596496403) (lf 125351037190168) (lf 15944596496403) (lf 15944596496403)) (node (lf 175926223011888) (lf 8486421118188385828936) (lf 175926223011888) (lf 175926223011888)) (node (lf 125909249589412) (lf 7969903241739952013320) (lf 125909249589412) (lf 125909249589412)) (node (lf 3424615) (lf 999917877283504216) (lf 3424615) (lf 3424615))) (node (node (lf 990878240020267148) (lf 1035913683316555804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99135754527523827993837576) (lf 137997836943368) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 17248690353) (lf 104465953882132) (lf 17248690353) (lf 17248690353)) (lf 819740903148535836))) (node (node (node (lf 10000343173) (lf 136348502523968) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 94565114052652) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761491) (lf 138001461411888) (lf 1761491) (lf 1761491)) (node (lf 3252619) (lf 114361961283664) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 94562295316504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416491669) (lf 1026930672914726970) (lf 12416491669) (lf 12416491669)) (node (lf 1810589) (lf 972865489569775624) (lf 1810589) (lf 1810589)) (node (lf 3408193) (lf 8781650069469870669862) (lf 3408193) (lf 3408193))) (node (node (lf 84023517438318590189256710) (lf 85767947091996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55530505150531) (lf 9150620998433449492552) (lf 55530505150531) (lf 55530505150531)) (node (lf 135255904018598) (lf 765699906978791436) (lf 135255904018598) (lf 135255904018598)) (node (lf 3408249) (lf 999917870841004102) (lf 3408249) (lf 3408249))) (node (node (lf 8191210140627843104918) (lf 963870381587218472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291179273090748661770) (lf 137999447916564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 882793497961725974) (lf 679987) (lf 679987)) (lf 94560953106439))) (node (node (node (lf 1368199) (lf 112159515033676) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 8486466138791496826924) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118761350267028) (lf 138003609010270) (lf 118761350267028) (lf 118761350267028)) (node (lf 3326221) (lf 118757994070104) (lf 3326221) (lf 3326221))) (node (node (lf 1187857) (lf 4295442456) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1117018059967332410) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609909481630) (lf 7969741112153366380552) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490121) (lf 104465416650800) (lf 3490121) (lf 3490121))) (node (node (lf 1261056275853262856) (lf 900805692213379100) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 125907571875973) (lf 1117010363385856086) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355938164705535475754) (lf 8191120057635816423436) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3383707)) (node (node (lf 11476983971) (lf 6040322088) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939107644646129676) (lf 1130493676758532122) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 991351) (lf 972881983183716374) (lf 991351) (lf 991351)) (lf 125353654517800)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900819990092513334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 1117010363385823272) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 16845881504) (lf 5302214727) (lf 5302214727)) (node (lf 141303956054201) (lf 747687708834709540) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 614411) (lf 1117019160485757030) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 8412616117599299239990) (lf 11879702695) (lf 11879702695)) (node (lf 8120901719) (lf 5534689829625983565832) (lf 8120901719) (lf 8120901719)) (node (lf 3375389) (lf 828755801064947750) (lf 3375389) (lf 3375389))) (node (node (lf 1812127763) (lf 109958276907032) (lf 1812127763) (lf 1812127763)) (node (lf 4094124077) (lf 117654858416192) (lf 4094124077) (lf 4094124077)) (node (lf 1876069) (lf 936853185225162760) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 107764890779716) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 9150485866255372320796) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166964745) (lf 1130493675550572552) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960495) (lf 87970862907412) (lf 7449960495) (lf 7449960495)) (lf 117657073008664))) (node (node (node (lf 7158066364012550996100) (lf 136347495383051) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 900814488306401324) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436448785) (lf 1130514568285077542) (lf 5436448785) (lf 5436448785)) (node (lf 140754267504860) (lf 972874287273410608) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 112711552835717) (lf 100059182333976) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702701) (lf 8486529194683838267446) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287955625001034) (lf 7969669054559328321544) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178801) (lf 909831589474156582) (lf 3178801) (lf 3178801))) (node (node (lf 10537312403) (lf 1035953265466703896) (lf 10537312403) (lf 10537312403)) (node (lf 4765294659) (lf 8412679177889687191624) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 936823496263729160) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359083) (lf 936856480001867844) (lf 3359083) (lf 3359083))) (node (node (lf 6375596059) (lf 94561892663336) (lf 6375596059) (lf 6375596059)) (node (lf 119310502109321) (lf 137999447851020) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153052362329948336) (lf 972858889278636052) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 900805696441352220))) (node (node (node (lf 11074117765) (lf 963880280748900424) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 900814489514475564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134419) (lf 1130525564072607792) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 107762877513796) (lf 3350935) (lf 3350935))) (node (node (lf 1433745) (lf 94564040146968) (lf 1433745) (lf 1433745)) (node (lf 11946721428) (lf 112157300195386) (lf 11946721428) (lf 11946721428)) (node (lf 778331) (lf 6125057697579801018376) (lf 778331) (lf 778331)) (node (lf 3547567) (lf 101166479114282) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 1116978477548240924) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926681079912863791333380) (lf 9150548943038434689100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 909815095054909452) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506553) (lf 130849266532422) (lf 3506553) (lf 3506553))) (node (node (lf 88521290514576) (lf 100062672109608) (lf 88521290514576) (lf 88521290514576)) (node (lf 927853687049044106) (lf 999880488989212692) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 87970997403670) (lf 2023635) (lf 2023635)) (lf 100064618266664))) (node (node (node (lf 79790579942186610048679940) (lf 1035945571099918422) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 94565114265644) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 138002265882694) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293455) (lf 6494001601647080685604) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 6040272920) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 918844280247222336) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520355475544) (lf 828755799051681800) (lf 193520355475544) (lf 193520355475544)) (node (lf 3457357) (lf 107764891713604) (lf 3457357) (lf 3457357))) (node (node (lf 50031738724379) (lf 1026906483658801180) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369543813) (lf 9150621006130030886998) (lf 15369543813) (lf 15369543813)) (node (lf 1941613) (lf 104465953816588) (lf 1941613) (lf 1941613)) (lf 3506559)) (node (node (lf 15235113123) (lf 136347495432232) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 138001058578458) (lf 114912724082829) (lf 114912724082829)) (node (lf 974951) (lf 972859988790263830) (lf 974951) (lf 974951)) (lf 7113867275)))) (node (node (node (node (lf 1335429) (lf 1035927978913873974) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 136347495645224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 138003608764510) (lf 7449731143) (lf 7449731143)) (node (lf 136905708208312) (lf 792724804620124198) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1663115) (lf 85764591550488) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 918834385582129206) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882073) (lf 6493920521460625080328) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227941) (lf 7969786164642314584102) (lf 3227941) (lf 3227941))) (node (node (lf 14161191059) (lf 1026932871938015256) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 7114276928) (lf 4094009373) (lf 4094009373)) (node (lf 107598678076773038304280612) (lf 882780298453483528) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490145) (lf 114361960628294) (lf 3490145) (lf 3490145))) (node (node (lf 121506572230797) (lf 9150503880653881835548) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120437257) (lf 138001058430984) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 87970863185940) (lf 16040911023) (lf 16040911023)) (lf 126452897726488))) (node (node (node (lf 4630585349) (lf 117656804573248) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 94565114003500) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027432137) (lf 1130500274902138922) (lf 14027432137) (lf 14027432137)) (node (lf 25636552798) (lf 12349341766) (lf 25636552798) (lf 25636552798))) (node (node (lf 7527046280383705464964) (lf 112155286634520) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499315) (lf 112155286831162) (lf 1499315) (lf 1499315)) (node (lf 1810525) (lf 738678308946083848) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 936839987327451174) (lf 3424567) (lf 3424567))) (node (node (lf 10537312389) (lf 136347495776280) (lf 10537312389) (lf 10537312389)) (node (lf 6644392003) (lf 1026930672914874440) (lf 6644392003) (lf 6644392003)) (node (lf 108203214782563847118798886) (lf 1071931485487693832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506539) (lf 936856481612562500) (lf 3506539) (lf 3506539))) (node (node (lf 12819112095) (lf 963864884028997672) (lf 12819112095) (lf 12819112095)) (node (lf 114362699776136) (lf 137998105100300) (lf 114362699776136) (lf 114362699776136)) (node (lf 958563) (lf 7969930269934786052116) (lf 958563) (lf 958563)) (lf 85767946993675))) (node (node (node (lf 13221798021) (lf 1026930675532202056) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 9150485875051465343020) (lf 1417261) (lf 1417261)) (node (lf 14832787605) (lf 138002669437008) (lf 14832787605) (lf 14832787605)) (node (lf 3178761) (lf 114359947362374) (lf 3178761) (lf 3178761))) (node (node (lf 1695883) (lf 1116987273641295896) (lf 1695883) (lf 1695883)) (node (lf 65424633159703) (lf 117654858416186) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087639) (lf 8191093033839028895752) (lf 6376087639) (lf 6376087639)) (node (lf 3342661) (lf 882798992432857130) (lf 3342661) (lf 3342661))) (node (node (lf 963857191810515078) (lf 7527046286976412385308) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125907571876035) (lf 1117004865827717196) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738633) (lf 6272640659568023879692) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375485) (lf 999913473465630800) (lf 3375485) (lf 3375485))) (node (node (lf 2617548835) (lf 6040272936) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1130496975025029142) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 7969741119849947774998) (lf 2056371) (lf 2056371)) (lf 109960223064104))) (node (node (node (lf 79791760605869320014209030) (lf 125353654517850) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062946280693907620) (lf 9150611975841031946284) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151174) (lf 1130517869235929162) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227925) (lf 8781397866791225835556) (lf 3227925) (lf 3227925))) (node (node (lf 10805715085) (lf 136347495383064) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 1035937872303685696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 7969786148149640167432) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 12752191592) (lf 3342673) (lf 3342673))) (node (node (lf 87421711769747) (lf 918820090991345692) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217785703672605851654) (lf 126450951569498) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 999903580276899852) (lf 7315693645) (lf 7315693645)) (lf 85771235328024)) (node (node (lf 88255274378863047984037892) (lf 1026930672914726952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724033677) (lf 1130514567479771162) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 765699907918315546) (lf 16712130791) (lf 16712130791)) (lf 819749693805658123)))) (node (node (node (node (lf 1335431) (lf 117653516009483) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 126450951569448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040730831) (lf 138001461313572) (lf 16040730831) (lf 16040730831)) (node (lf 761917) (lf 972868789715271718) (lf 761917) (lf 761917))) (node (node (lf 42334217805837) (lf 900805692213133336) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 963870381855916086) (lf 16040583343) (lf 16040583343)) (node (lf 66526426767385) (lf 7674512142180183867400) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309863) (lf 101166210400294) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 1026938369496236056) (lf 12013756563) (lf 12013756563)) (node (lf 12819218590) (lf 1117018059967332416) (lf 12819218590) (lf 12819218590)) (node (lf 125909316706469) (lf 936823494653034504) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424613) (lf 130854635290694) (lf 3424613) (lf 3424613))) (node (node (lf 121506572181645) (lf 1116978477548650524) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333810761) (lf 1130514566271811592) (lf 57730333810761) (lf 57730333810761)) (node (lf 17248936145) (lf 7969741118750436147220) (lf 17248936145) (lf 17248936145)) (lf 136348770959384))) (node (node (node (lf 2483200005) (lf 125351036977163) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 963864884029161516) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 1130517867088445482) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3187075) (lf 122058140024926) (lf 3187075) (lf 3187075))) (node (node (lf 647185) (lf 126450682626072) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 7114063930) (lf 12282388627) (lf 12282388627)) (node (lf 761933) (lf 104464343171080) (lf 761933) (lf 761933)) (node (lf 3506491) (lf 8191291208715307974694) (lf 3506491) (lf 3506491))) (node (node (lf 30238247673875) (lf 85766202261532) (lf 30238247673875) (lf 30238247673875)) (node (lf 14161633475) (lf 8486529204579442917448) (lf 14161633475) (lf 14161633475)) (node (lf 135255904018658) (lf 6272586616372495335436) (lf 135255904018658) (lf 135255904018658)) (node (lf 3359091) (lf 111057654333510) (lf 3359091) (lf 3359091))) (node (node (lf 14966579355) (lf 94565113888808) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1130525561656688652) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 738678309885607958) (lf 974931) (lf 974931)) (lf 1035913683047514123))) (node (node (node (lf 319495) (lf 112159514902604) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 918828889097732140) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564237461) (lf 138001864179780) (lf 14564237461) (lf 14564237461)) (node (lf 3326217) (lf 972888580924571722) (lf 3326217) (lf 3326217))) (node (node (lf 1433759) (lf 100061598367768) (lf 1433759) (lf 1433759)) (node (lf 101717107957911) (lf 7114276922) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609909481630) (lf 828753600028393480) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260743) (lf 104465954111536) (lf 3260743) (lf 3260743))) (node (node (lf 13745439023113) (lf 7379517370382741323804) (lf 13745439023113) (lf 13745439023113)) (node (lf 13758963909) (lf 1117004865827848268) (lf 13758963909) (lf 13758963909)) (node (lf 13282196222757233557544) (lf 828755799320117260) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3473789)) (node (node (lf 11208532131) (lf 136347495383080) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 1130517865746268182) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126035161941164210) (lf 972878684648833046) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 117656804573224))) (node (node (node (lf 900799099506311300) (lf 9329000538) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 100061598400566) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 1130525566220091472) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227927) (lf 855780697229885476) (lf 3227927) (lf 3227927))) (node (node (lf 11879456905) (lf 125351036977176) (lf 11879456905) (lf 11879456905)) (node (lf 16644513974) (lf 112156226453568) (lf 16644513974) (lf 16644513974)) (node (lf 6778806307) (lf 101164197134344) (lf 6778806307) (lf 6778806307)) (node (lf 3178841) (lf 118759604551750) (lf 3178841) (lf 3178841))) (node (node (lf 86871821664394) (lf 85769021030428) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535120453701) (lf 1117018059967381604) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941709) (lf 8191327223218675843084) (lf 1941709) (lf 1941709)) (lf 100064618266648)) (node (node (lf 11611185285) (lf 963882476215304232) (lf 11611185285) (lf 11611185285)) (node (lf 8707854109071898132620) (lf 1130534358689366042) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781943) (lf 909815095994433562) (lf 16577781943) (lf 16577781943)) (lf 900814492534374444))))))
set_option maxRecDepth 524288 in
private def p27712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41ee20b8c48a0f3158c19984ad079541de2068419187e3e4462050758212043c8188beaa0e7011c03d505d8836039282dc29b00ce416c0ef905d17c641c60db8c0aa0df1d0c33f506d8cfe41ae3a1866ca0d33e442d74be1835a06bc5f05067800e0dda832c08b011a2faa831c0f301de2e82830cbeb035a2f5a82fc7530cf540968128656a0bb0b8410f505b8bae0c6c17082c8a0af09142c589daa0a726fc2c589bca0a3079c12a4fb58a5a0dea62ec2e1063530d614b831e9753031c33686470d3630d218ec31d20a2314218ecba9063a18941508277052e40cc60d4c438506017c063866d0c8e0c6c34d82d304212ea67da8ba8986b40ac169831a97c70a6c18f4bd1835a05125d4c31b05a6414c18e827118a2415c5d480ef00b6306c1378c430502320418f81c90536066461a8bd1045e40ac01a86990c7e195c0378c5d02be0b8c5f15059832240f282bd053009e018c82acc8100f5414e18e904d20a3410c60d504f8eaa1a2a826c62504f209f404a8297209532060668c80a097078412a50498842138a823c7530db141163aa866aa08706dc820c291063d0c7618e8c5ca07b024c0bd5033836e0c7a818c1bd20393086088815497831a0434ec7390d390c7618e80db20610c7618e8a4f1886189c18f80cd01a606f40db82b318a2096412d8c2117820b1c02781a3016540c618d82e1186a0b8c5f1831d149e310c067829118a2096412d8c2117820b1c0278bd100f62ea40af822f1162091446050238eaa19d218ecfb5063e0c7406780db05360a4461a8c51045e08a45d48c21009201ea7dac1b71835293e04a90328f970fbc1e847c9812e3ed23e3c64d0d3d0c762ea85cb137240c418e81c5190a135c24489b6863b26fc4d787cd2066310c1238249149e0c742b884fb0f8e1f243e589b920460c6c18f82d3019e0a6c1488c3518a2084434d86470cda40f406380eb01de2f045d4903f808a01ea81ed01b078618e42b2903b8ed240e63ad8730a06f0b8c0aa50358d3e031c326866ea0670a5c128503198ba40be171831aa05b0ebc04050238356408c18f5029812640a2815c1dd0421408e0d580d501c6408c0d881af17c62ffc814c11902fd409e06386af204b1d4c334502389c6321280dc41518e9293e527831a9fc7033406783229f1b077c10f408180c60202643c2fd0c25320e033829b03be0882640c0cf063d293e64086250c46174c2928523190616a41d583cd149e295463e83c106d2292a641c6250c4616a402b8f8d190e0e4463a4c818c4a188c2e985cb19063f8c80d85250a461844643805714ae0e7c1d28c811f1b3e345d4502180963e3280dc6250c46174c2e585230c220d841ab8a7b14e2202453083d3078231f27f1cfe32035407e07e807aa03b024c0bf501ba036320c2ea85d30b962f8c6438541090a40742398c74a03b299c2a989b69eef179c7bb501b85c231727f1c2e318b90c7653584cf190a07147f180e309c50c6e18e80df06354066070831ea02f0d7c80ac4c508c53f8e0e28fe30645404e2528614a02307a40f585de9ff313042774fe39fc629dc7fc849d11a1403636283289ff317848068ff8815302a4201500f8bd21544302500d899619563a286550eca402e2f386369faf3f5c35c4fe3a00e3f8a804c2b705953f8e0e28fe3063d401e25290049fc318842788fe10eb1400e2fd9002a00b17ec31d900385fa1852800c5bf0c6d194e38b86530d960ca27ffc0e3063d3ff63b286550e2213ba7fdc63b0c213fe62f386089fef3edc0174ff58d8a19543b28fee9fe7078402782069fe3111c2528fea9fdf17cc31b4fed888e131c7f5c13908c93fa6194861f09dd3f9e19482db1fcb1b14359c7670d653f8e07184e49fc31d6c3894fdf8bc218227eec14305b53f6e2bf862e9fb305a4344c6530d111c0e3b387029faf1d9c3a24fd582060aca328c6510d6e0b6a37cc7670df13f4e2ef8029005614327e8c4ed1f9f1d243a587149f9b17cc16c4fcb80c603fc03d4d2b9f9634ac1c48d209f973f14697838d1a3d3f2615586990ea61aba7e3c0cd01a2138a7e2c39f070e349203ec06301fa01f2000c00700060004204838708e60dd40a38fc38dbe3f0639c86809f7f06e42714fbd81ae03740174fbb8bc614747dcc6210e3e1d2c3ae4fb783c607942ef4fb588420f527d9c5f909b93ec60318105076201f27d7c5a90b660a4c7d6c42501c93eae20e8fa98372137a7d3c5f70c2d3e9626784f09f4703f47d0c1b503953e7e07e8f9d80c601ea7cdc0fd00c60ebc03e4f999f223e4a0e9c0cb01b2073a0e6c1d3019a07327cbc5870c5d3e5606f81ce890f018c07f807e8907121c2e784829f272e7c2568ba489c306e40e543cd812e0ce41e644dd89c2038426e4f9183723e3e20e84e29f1b018c08083ad00f90f361f5841b07993e2e31083270eb21d6c3634f89840a07f40174f878bda12743044f85899218ba7c1c4bb078215cc25786210e063e063b387569eff178430385171efb1d1c38ec75b0e393dee31086ad0e7a1d7a26cc4d9096a104c3194f79897212c27bbc6071eeb18d47b9c7451ee31d9c3b24f6f8bc217ac24b86089edb17642e785450a7e0a7410f4f6b8bc2157424c860a9ed317842f686089ecf1124225802e9ecb0c341824f63891e12645784f619622123457d4f5f841e08f2302c5e10c09) (q (ReplayFast.packedGroup 6 0x2fa41178233064e2114857d0ab0d912f4e0af8bd317ca06d41738be9045e2fb4856c10303a142a609285d703e20b3a84cc1e7052a0952839c6070c421d1c3ad87588d431cf43505025818e4094038506b802a01140d4817ca01b0b1c5f34f8d819a036483948e5851e3e323f6cfcf09dd1ae647286b9058e0c6c80646b98d72175c167831b20ee2f2c3f688f4a0c7175c16748458bce181a35cc6b9108a0c6c6299077058e2f2c3f68902908b1ae42eb8845059d40362eb82cf01822fc460f8093022605f480e813501b2033403d8b99047231a2422c31b108a40345f850618ed21c163ad87048fdb1fb40af804917314036089859102fa063c60748e58bae418462946b98d721fbe18684d88d730c6c5f8809320ee239435c8c67037e05fc00a811317961fb60af8c0f1f3e2e6235cc4cf155503064ee89ed061a03044e784d998aa1ae43b3900c818342643f8906b036605fc08989dd13da0c34854813d0bae172c0608b8505ea2f2c19486c70d921d6c3a586bb0e920c1c46085c102c2182483140c185a61fc48359099036605fc084801520b227744f6830d215204f450a87ef0fda175c2e59043063e033c13f829b053e0bdc19486c70d9a1d6c36786bb0e0a1dc4183807b0b8e170426c86370362135c06090b7176603a45ca5099a0d642645f85001a0023de2855c74b0e9142a683590772133410c819829f215141de5f88f9917b541d6821904ca0d71fc43138c0f17ca3e642c881bd206205ec5ea8bc7002a06a43f688c12172057c5c646fd8dfa1c643b7506385fa288a830c2cb0b222fba82ac0ff20e5414e12a8c38a06f17c42688636a05f06f41915029836641627e4c54b1efd3e660dd902898b7024c62d4f93812600cc01a8bb51796316e089819502f9315615a830697b3081c16746758cea1d5432c43c38ba6172c5ec831d20b60f0c2a0905289b72fac2b18bf68787416c1e18c290462316a0b8c17109b62fea5ecc29f17b20c7a621c6230c4a3e442d94bd98786293c2e585d5035606f40e081c520ca0c6c24482d31886315462c8bd91372135c4db4bd9882a0a8c1548bd917de11d408790b69887290451f84d718b130ee21284e2976f06f418f4ba9a0662f922c8c11320610f0e85e83c30b220a7c81982a120a926fe03186230c4a01ec08085b28c8f01940e090368787293c1e1903120ca164414f9033215e191c60289bf045e2e324dfc29f0506017c0ee8c43080a16642968fc921090f0e2c8829f206642bc32382830412017c52785d70baa008c0158ba901c207042cc83d50a5a06f48328123058e430460289b9137e409c1e19098975316445cfc29f063d191e2c8829f03560c7a321c0fd039118fe8558bd48b230a8485442a780be0a145d440c1a17a017c18e828520b6174c2e590bf018242bc5c6822f0a92304420b85350fd6287c10a8c0520ae409a10ac095052e09540ea8c42818342fc8178285036e40cc06780d501c60a5c18d81c905a606040608215209a02c482c83d1054e1644077906317262e2c7cc8563162e0aa450a4591a0ca3e4a153d06517ee2f745cf810f01de190a060c0bf018210342098419082e41dc5ce85910c7e19841538c771f2231ea153c3d1176e0f5c01980a2842b0c6c1699033052e038c06a805f050a0a9c1ea90b1005640c483280c70cda191c34d8215045e2e4c5ce81dd0a6a085a10ac05f2056085429a8c3a854f0c6c1699033052e017c14282a7173e30f4077822f011a031c835902a854f060418d82d320660a5c07181b7205e017c142808f218a41648308563054e3e4e861822f17122e2c0878642854f03bc8318b8b1f3228541538a6e8c87017c06390c3216e19ac117846d0c862e2c273868b1f2605ca830cbd720ea42b483050c5811e06040db805f050a4314063866b0cda190c32386a50cfe1a6c8648bd720ea41840c790c6a193023c02f828503ba40ac2b1822f0496096c5c350c797ae2f245c9815f0289431607780eb170d430e832805f018e19b4323869b20562f5c83a906118794306114822f171d42fe0319055036e03f40e4807b212e005480e505580c641543138015008a01240239031209a2ebc0d28c01178e2f940c18261045224e232dc7430cb5164602f82850cd21a640638417173a08bc2c89084a14b017c11790a4a17b416c60190bb836e40cc06781d0a17303d403d4c2d882e30b285bc05d018e41b40a550b58ece1ae2859c10503a142c607780eb20c61f2c5c34bb7812e0f445db83ef18e142be0778b8ca0c3023c8308beb018e19ac33686430c8e1a2c33f8173029612b423684e7188142b652780e7180a06dc0e850ab835a2f92854c6250c4616aa853c18102e5429601a806e98df30bc29a8c6ea1471d543315027a04e0aaa850c2d320553e065f4853517e91cfe2e486211f021cfa84fc6370ecb18847c087649f333e645c6509d809e02ca835d06b0d35426e02f9084a13330bc5cf908501de3f2284bc627212b011402381a68f97106c3e550678826105c637464f8dc6031c32786708c9b1a6434f863f0c9a195c3709066a12719b40635091818e19a4336863f0c8e195c36e9067a0ce01ca847c7430db9423634f870f0dc1422e21084e6a113075412a5087a05e3162842c1dd04251f2e04887caa1070ccc23a837aa10300a412a507f852e095283ed059180d) (ReplayFast.packedGroup 6 0xc0c12e80312182038406f80d901a618c41ea833706722fca345c3d707a119c60af81468c9f033406f82b28c6300c449990c109b7030420cc4db17fd0f262b183ca866f19b43a186dd065a00b402d838521960dda19ac2d3043d0c0e12e8417082a32140dc8c1a84bb09742d18303082a102463f81b918290c0e01890c106062fc462e8bee86070c0c63481b718310c0e12e80e101be168c2cc852d218200c449990650356034c02d839104220c0c6078c65036a2f6c087847506f21b6436d87530eaa1bcc345843107ae0f4463184ad214e0732181c03118ba41c2108c21118ce06dc60b430198ba316216ac65b0de90976018825d20b6311a140c23b0722016c848425d84ba00c407080df0b3214b4860893320ca06ac02d821105aa30146078c191822305c14081c1072210545ea80c708ea19c216ac21104ba00c407080df0b3214b4860893320ca06ac02d81b5036e2f6c3408c6918c2319c1c88475082a193c1bc425da18200c449990650356016c82d86810422303c5f88b8518d630e463381b505aa2f6c063810f0cd61abc3aa8563095a1a2c35286eb02ea05cc1e483cb06060c042618631001a0cdc19a825d04950b5616a8419082e06e4639425d84ba1cfa357c1ab0c96031c33687430dba3ed41698c6108ea42da34fd06718ea103c63e469d98ce070c5ed468d8cd2031a341c7cb18c51a068668c388cdf41945f581dd05ad192e20a8c608b9331ac1458c2a806300c40da81c1181d0b5e81a8212806300c406f8bdb20662f5216ac417182100c660182d521920b5460180df0422436c01882d718d6038406f85990ba6172c2a242d7a1822fc404590530356037c02d828b08320b5c62385c904261a7c387866f0dc2031c34680e918c62ed42569075162e158c61c42d78516016c07786ae85ab037c10890db180643048198be521b21a02018d0c101be08440188ba917e108460dc81c5181d00c660180df006208cc6349033183100c606f813d21b6300c07080d30c4e175c2e586250d020bec0188283050e0a2c6238c3918d6095483a802d176a168c1ea8c6507fe318c1ed84ad140100c6829808b0356038406f805b00623194078840b018e19b43a1869b0c96084a018c21105ae0b54829810f00b61a0c109869f0e1e1b843468c63082212b4018468d81c2034c1ea8c61065a11d420a837a8d07038406f864b8a5a166463585c98a6231a2192c13908d100c65c2808b0356016c337864b0d1a031c0b980ef03020c540188325001e1b1c19a83370eb61d042e44211a0a6043c0d5805b0d3a084434f870f0d0613440a5469d81c2037c06986270c4a0a0c143828b188e30e4635825520ea00b45da85a307aa31941ff8c6307b62712340c10f1806037c02d86270c4a40cc18d82d30d02304c256869d05060a1c1458c07180a306c83a8baf0b4630541ff83db14011a7602d810f0356422434f870f0d06052c23a8c108d0306ac07080df01a60f54608802d08ea09540a58c050d020a1c34e902aa1b7319c8198c16a1b308cc60c4c0381be300c8198c2aa1af196c3584031819a034c0188033006e2ed486b8c5ea0a7037c06981d503ba414a86bc3f7016943561fb843ea1a711b426e50d1811a3012866c281188d3ed607080df01b2034c63183d518c200b419684751f6a089a865c52d0441422606f80d3205608448448c04a037106480d50c9846631a2357c0c70cd21d4c35782aca18306cc0de8c0ea08b003c06390450c81307660e8c372097025482550bf8526166236ac7430da919c633883790dc71b0c3715075812209b41284fd5852616a25e1c675025124ce04a909891cb42bc195474981f20aca35cc65b0cc91a8603388e48b8306f482040c18d722e0c06090c10e9224cc2e0423d908a08f4350874c92673e6404985d70b9618940d9901d20b2007483a82fb213209e4081828f01ca182411048458bc22112304c59502f7174c2e5853e81832e0c85f8b830126030435c85d70ba618948668749040e18242e081b302f6063c16582fd126e01b45a483630a451d267cc85d70b9600a40ef903105f518262e080c1170617847cc80930d72175c2e98625036605ec0c782cb0a4624cc364874b0e922114304823b0466410c1708c249267432c86446098bae172c17d85e70bc22114304823b0aa62f0c4998c47043a3f525e1c16502c62f0a865d0cb00da433c1b18af8a19f0c4c152832aa19b024c313801500a6013c0be817f036606a2865c8f512060c3c19450c9946e291c863c30d0651431614782b2a1870c3419350c1970642fe04985d70b8206cc0bd818f059d4146312827d04f64036146825498031da435dc75b0d7517065c18f990d72175c2e585c105ea0bdc5e2c1bd17c517065c186b901822f1447a8903061a0ca449588f50d8e1b343ad86cf0d761dc418385c1178f133c31b4bc59f322f147cc80930bae172c3128c0717aa057c5e3859118b6044c17d817f051e033482882b3058e09ea5e2c23517aa30040af82c7178d2e0e5f28b83178a40345c590b180c6011c80f505580c64152854c6f70d86199a806d00d17f9427607c8271056540365c18bc5018208e48068bee97cf024407c827121392f4e8218bec97072fbc8548be717062e2c031804900f6033c066831f17e12e0e5c186b901820bf45e988f5120624dc1868bf105c2))) (q (q (ReplayFast.packedGroup 6 0x3142108c1710602084416b831d20b60a9c1e4c5d30b9628542c5854914250b5e108828180622e7a108cc6104220a0412e858f0116016c18081ab05ae24cc34080c70cd61d5437586690ea619840b88c6517520f2463180970f96106c3458bb4860711b4273421184220b5a140c25d0b1e022c18081ab05ae24cc340829d18ca107c2cc852d18c20a0463442d798c209742c7808b00b60c0c2e480c70cda1d0c34d830105ae30ac5d4822f0a6a421216bc3030b9209742c783010116016c6158c39175208bc04a853505ae07541298257204d0c0e12e858f060631822c7cc1118ad0c0e18181ab219a0c04045805b018e30ac33687430d36016c1178c3321090c0e2c783031871163e12e8c64860309740d58171189a0c042c7863f9892416c6128c510ba6172c31285350a922ddc56e8a13045618fc11f8563048a312c53687cb04f118fe61b82971839163e180825d03563134018829f083e166419185d30b9615141708c44860306ac62342a7845e42f212ec4290e1e06ae01882a10602097456982a70356406c5d78c72854f2b4c202828f082a0a9c35285a30d3d0a9e2718c7e84bb0c04147803117c2097431f90431816315a12ec301051e00c418f8c6117c20c04147893302e200c460d832318ba0b4c177825d10f20c745ee858f09c60a9a12ecc1b060200c4147832305de0b4c5f0893302e2022c02d825d063a2f742c782a7083a108461f8c77051231022c7c5cb0baa132c244858e97bb306c1808031051e0c8c1778be1126605c4045805b17be2f5c352828917ba310606383c918d619aa2c7c08b021e11d45b2858f216d097604585cb0baa109420f8c41091230fc5ef825d021e11d45b28247216d306e5f08301051e24cc0b8808b0062016c60d85a318c93106212841f18fd306e34e80c70cd61d543758c3918ca2ea435283c918c52f8660d8be108520c04147806702e200c43138625181e040c0728091012e2ed41ff8c6307b6217a1e4c33307910a9e1538c4097c32f8460dc30100620a3c18f4be1983610a45f04c1b9836318262bc1af18cd306e629842506020a3c03381710b9617542ca822504420b9c0ef848918ce2f6c6348c1f08ea08e45044301806241041804ad3880a10242718c5890f3168c62b46dd8bc23dda180c17100620c0463281070dba101443c46dd86021b7443ecc1118cd1b761808c65020e05c401881af0dba21e62d18c61175230ac2e985cb0a6a152443c887d16ee2b74072828d18720abc1228a6c8dbb0c046328c2b0116016c20d841f18c631842e48ba9066614d4063866d0e861b741bb839118d10c0660d8baf1856306c01884e302e2022c212842118c22ea4631853506662b4c1808c6f8db631ae3aa86ea87a3025c1e84c1b9836318262cc40b18e5313e15880e486030f241e28c3907b60c045da4c1b8116016c204838b183604f42e48c67035e031c33687430dba13441ba8379065a0ccc6018c6f18f9306e1c584090116016c6338c2b035e306c5d485c90a6a031c33687430dba13441bc4c1b881205c4045805b0846318c1998c1b15a630ce2998c6898371b6c36e87550e861bac33683c5018e0f6c1438c19976a0c0461c4c1781a207425f7c0c720da051a0b8c17100622fbc2714c1198ca3e44607463f82d618fc60782ef06452eae1488baa98173e448218c649807025c1ea4bef82e2109420e8be18c4618942d44bd580ce0a3c072413d8ba6172c09e4baf8062101427147318e621d6c357c7690c6504f6149813c882700c42714337883a139a0b8c6af099e05c46398baf066e319c153908717c10a9e64282a70512105c045805b03ba2ecc29a841305ad0cde07480f1066d2efe1eb8430975f133c6208baf18cd104e1178c4e82e3133c0b880ef182e313c8218c6686030a3483a41718d5e133c6428c7b0826319c5d78c410ac605c4153c301186505c635784cf190a2ebc620808b02d62ecc627822f054e05c44ee4bb3806241025d7c03118691a2e12d868b17092eae352904318291a9604b841b020e1a941ea4ba9863a31aa5c2c03301491b6611782a68d4f196c35346af899e1b643574ad3880e016c199838b06ed1abe26786ae8e8303bc0748bb28e7f1d4c37984308e1f188c31285b28db30a7c63346af80620c7c63346a580420392341c259078518c604a829904aa00b421183d48607107c2e985cb012a426414c813d8a8a1662018d0c1027a03bc07480f100622fb45d58bf90f96168c318425d89a22b4a108c933187106ae62485a318e100c6018825d0d5d00c635781b9036e06d409e80f101d200c449981ab060630e42ea85cb0912319c5ed8c6b18ca2ed423a87cb04222d92181c6af037206dc09e80f101d20c0a19bcbbf0f9631fa181cc6718ca2ed4256868283571abc0db813d01e203bc63285a3188d04f609e81ab04bb06dc63041ab982204f68608031126641940d5805b04ba0c0c09e8bff17d61a9414480c68423158c631413d8d5e04f412e80311266172c2ea81b70372084461c8c6b066e2f6c244847518c6158c2568b648d3b30e41448c6a827b0c0c12e90c1006224cc83281ab00b604f40e0869d187231ac14480c70cd61d54375833720f2318a19bd0c1006224cc83283030356016c12e8c6b18720a2406380e101be036406983d5066e0ce462f46af981e00c462e8c0a8d4b) (ReplayFast.packedGroup 6 0x2e22334c031170d198e0188b8a8c9700c45d3440580ca101231fc1b50b93019461045918e7a1ab22c7c0ef2149163607b81d0883303dc0e54413894e17e43084405808a407a19ac19903990a9e2688a6282ff01ec8218084818f01ec148831f019a0364069904302fe031c806417f80f60a4418f80cd2086021415980d9207e18940d5827a8183022407582610076028203dc0c1012600c403d81b302fe007400a901f173101ee0608085080a0cd4031862700f642e406682a6880b044c7c6901c87ab00c45cb4335808e024c313906a854f06a481e40c197e2030460782a7188e00c45cc80fd126630e463180670c4e189410a807b183e09dc0238045212e012c12c8bcb176a0cd462f42a780622e6407e893300ce189415343358802060c1ee8956854f0cd4153810321890f260da80e4866b019c024901e863b077c10342a7a07e09ea060cbf10182188c3128c63181e0c7483482a6863b0a9c0dc8c3a854f30ac63384ad188e00c45cc8215183e08a41538c47183e189461c827704b226e2180c063009201fa153c0fd00c6025410a82a700f50b5e0da81d0854f005c022905104a50a0620e85ae84bb011403190b8842b01247cf41ab80923f2a063c01700f60212060c0311732030404a828d04aa03fc00f801700f5030661c80c1018e172c01885d30a922e646318c2b18c22ea403180ff0a6a158c0d582a681832fc406085d70b960bec2ea813d042a12246318c2b18c2319c5ed8475095a2a7c504820f0b2a2d8a0d5cae902de269c84b807a818f10645c140c1981e030c03280c0818700c45cc40c19f46425c80f408580622e32034c04b010900c60d58335035600c416b809700d205fc0158fff07a901a60d580690062030461a8bea818309740348bed17d208bc16b8bf5018e031405e80c30356030402d85d30b960a0418e85491f02415c4de9085209a19343e5838b17f10b5e0d5803105ae024c0bf802920fe0b5c018825d035601a40608281063a192c1809059209a0f0c1e4856304b62ee21e4c093006205fc084903d030206ac2c88f9904ba031c05e8bc907922f5c01a815f17850c0603480c1180a158c6094281850206aa16bc1ab006230d40d58031173e0b5a10ac4250279031e0d580c70602085419ac03117c50c060d5803101e20c045d585c8842b031c04b8031042a05fc01583d501c60cd210ac0c704ba06ac034805b0ba6172c5f48bf517da08bc141858f063a152420b85350cde1fac10a40c7835600c45f181ab018e0c042e085c8860303bc0d5806917a62f92063c1ab0062031c13f831e818f031c0d5806901820c042c6831c8603031c2028301012600c40bf801d207a06ac2c8825d053e18fa063c1ab066a0a5c063808d011e30f2063c069018209740d58301066a0a5c14f864b063a016c06386690ea6195c1e485630db230ba19ac031063e06aa180c25d00d22fb45fb8be906021014208841317f50c06117806917ee023c0d5803100b6031c10a866d05ae2fac3a1829f0d364284191425d976606ae034803100b609745f8907701263e640bf85c9005200ac0848113066a318c1ea83d318c2038c2028423083610841eb81ab04aa1a74633808d03620c04063433580d241dc5f88093006205fc0898bcb02be042400e802904ba1724060808f0cc630ac4998c390d02158c5d4829d0cd60cd40d88c671886303a19ac05b066a031a335c40f18c10cd602d866d0e8619fc19a81448cc7023c034907717e2024c018817f02262f2c0af903d030209742e48f93188e429432c87550cc619ac0d88c67181e304482c8bb507b6028a335c25d188e01a483b8bf1012600c40bf81131796057c2e490a50cae1d4c33d86690506023c084805b018e051c202841108da139c633430180b619a433687530e861bcc33f866b17be0c0463f466b871610c22c7c0690062016c2118631180600ac19c901d17e62fb45fa8be917d600dc1c280ef045e01cc32b87530d32163c842464b989630dc2b18c508c7f188c31280e50b66189c08280fb0351172601880ef20fa1d021e4c093006205fc0898f99186e2f245eb83c91845136e1e089f48793057c852425d80d20304018805b04ba2fc483b8ba9012605fc7c9802b02262f2c0af84db011a0a242b18c6307aa3184202841b08420f246328c67071606c481244db83560a3461c42d780d2136a12ec0690062189c14985a307922fc46328093207a05fc00e811305ae01a483b8bf1012600c40bf81131796057c7c9805b080a108c2128c6318ce3184199825c8b1f14cc5fe42d785ae03921e4c069006203a40788c15177641645fc430188ea19c45e642d781f2040c0d4425d871611d403883750423411c32b41ab80d200c45f88c39012642040bf4171818e1cfc334406982e206ac07780f100d208446038c4d0c7e0a7c8194211976601a60d580ef188e09740188171035603c41088c6505ae0a3c3528ba918c6158c50a8171035609741088ba901e200c416b828f18ca1a94631856300d224aa16bc25d02e206ac07480f1042231945da8ba918561f2c631856321922852153cc2b1752174c2e5854918c214d45bb425d835603bc62381ab01d23062108c2110b4606ac0778c46842306ac0788c64835705c40d5821104ba0b5c18e905b054e30b411783c885af0a0412ec21104ba192c43e42a7a0f6)) (q (ReplayFast.packedGroup 6 0x110623184410e1216445f246f18de21e642308841100a161c3f588911842317a611c7190e6530863f5863b112121063cc86f106d2318444285e30af204e43df88410982308c5f04be58af202240468be48de31e6443286f10986308262cc57d0b651bc61a28089011e21943cc8c4707ce1bc434a8c5898c30c5c6104c5f8c5e172c3084c5990822f8461047998f32216a62bc63b0c5d313e07d80b6983b18442e68524980b176c2944bed8afa148c2e686108f33022c047808910f61e6425b84c510ca10b460d87090dde311c1f2479990f6023c044846b08ca111c22088710e0a135c389879909ba12e42768f511afe10b41f888648f3312543cc4829899e12e427747eb90521d1c4228c050fd622125efc57117d920a6414861d0d76022c0468c4e90531c1435d871d180a22145ef808b011a307462b861f097e21942208469068a0d7c414885b0616155c2e2851498af178462686f2983b1c14045808f096e3072220c08b011e1104223887b10e2135c25a4c518afa18ba627c30910513136420830d1051312e10082ce98930c3c4144c43811602240c44c05980a1d1c3828c42988f15cc4464c4584021492621c08b011e3074620c4b910f530fe1b48468980b301442d85e709323f7a61ec601091130e630082f4980b179c6028bdf0bce3f7c2478871186f0d8c619c44708cd30be1b1846a985b1b6439a856a9857111c23247eb8ab21faa5efc13917be1efa612c3690a512f7e2608bde98471a4c3874bdf97be12743cc4c2182721efa5efcbdf10f5307e283802e97bf179c045808f099e2f7c2594c1d90f6306e26784b2983315ac4464c158bce3f7a609c13708d130462838505005d2f862608be0981f0abc6274c0ba15e0ca2603c59b0c5d30162458fde97fb04e41674bfb862a21025fcc6ef0e112fce2548ffa97e307841274bed811e02345ed4be584ce07d43f54be3a1561cca5f0c08b01120c540c44bdf8e0e2f768558fde97b713ec2b54bd7852e40ba004c05f0dc2423c3e390930012084a5e9c09101ee03925e8c05101692f3685186da97970ddc10880729793017423a873b1f86052a5e1c037070a0ddc10880709777011405a4bb5837604640bc4bb38b0e10025d7c11f02f11a9e0dd8154831f03bc117828703ba1a9a089c1130366063c0bc4bab840e0ae41654ba981da00f41ef80a48b3b16743174ba78762020a5d2c1c509c92e8e28685de974302440d34b9d81be0742569c4c70c5d0fee0ce8ad284e709cc1fd4b9b856e0b225ccc065038203925cbc29105652e56019839707be01c45c9c6b901452e460e18154971f3f941934b8d80263e725c5c4b90c91169e14982b2879301941e445a58b4e16943174b898512424a5c3c0e3087d2e16262862e97070acc574c58104f52b4e2d3862e925707144954a9f8946111c80b49a7865e0dd2495c29f1f5921f6086812890f30f7c05147cb898a11921fcc2c10bbd003e0a38fc1001d067e07d819f07f202d23b3c02d06e11d8e7db82068d4f096c01986a68ec301247ce475f865e0dda1fdc3fb016d1d7636686208eb706dc0e44759886e16ca3abcfb90a351d5607d83f7016d1a9e12586a700dd1d4e31086cd06510cee19e833b0bbd1d2e31d86188e87011c7ce47418e1e1c5c27642f985f2055a39fc105087d10660cc841885f3180417942f185e2174417c473da11a0dda326c0610c991cee20890828e733d8c7b0472b81122e12393c3a11f8901ce02d807280df016c037407580b601d2038c05b00e101de02d80768a33178c28c451b8bc6146a052c0890149029e04480a6849702341254173811605ca0bac08b02e90dde03083768143022405043c7811e0f1a1bac06106e90dee030837a86f301841bc421780be085a109c05f0425052e02e814a828f01740a3414980ba05220a2c05d02890f1604783c48147022405143cb811e0f2a303c5e10c0d182e2f0860a8a3b178c28e45158bc6145228bc5e30a2d1c7e3a587268df71d2c37d46b78e961ada343c74b0d0d1c663a5871e8de71d6c37946ab8eb61aaa348c75b0d2119163a186448dd31d0c39546978e861a5a33bc7430ced1a363a9868c8c7b1d4c31e46cf8ea61ba2366c6cf0d991b0636786c08d471b3c35146958d9e1a5238bc7190e2d1c2e38c870a8dcf1c6437346938e321a4a39ac73d0e691ca639e87288ddf1cf437746e58e7a1b92390c73d0e411cbe3b3872e8d871b0c39d472d8d861cb237bc6c30ded1b5e36186d68e031ce438046418eaa1902369c7550da518863b186208e1f1d8431046f38eb21882375c7570c411b663af86208c931d74310400f8c92003a322c645001d1906320800e8c7b18f400746ad821e01745e846a5898e3fc234fc5f9202502ee04880ba816f024405b421f80ce087a1e7c097079d0f4e04b83d2844f019c113422380ce088a110c06704410896033822484ab025412a424f812a093a128c09504a1094e04a825282ab01940aa415b80ca056a0aec06502b9020e0318082816b024405a40b3812202ca05cc09101710566032815882af01940ab407f80c601fa0bcc09302f105f6049817c818f0efc063469d8bee3fea243c049090d1a6e0258f9a806300c45d2469980622e8a345c03117411a060188b9c8cff00c45cd467b80622e52338c031172519be0188b908cdb00c45c7466b8062) (ReplayFast.packedGroup 6 0x15f4291503f8af240fa862d0d7101d050625c909e827f050409f90449d83018c69a8f4b0746348a69ac38b071234d275dd0db0c9a10a403190d91b52431486680671d763b0286dd0cd0c9a36a40318d3107163d1a86cc3bb0fad4336862864d074210a403190cd02c60eec3c350d78bf60bf485050cd81b2032c0e880651b523732862c0d90196018c0e88da919912f0e1978bc2a05f17e46584ce380ce018c1c383a119c50aae86b82aa8c9b36a43264f5d80ce387a763cec70922126c4264ec78f0e12343c64cb180ca111c242464d8c9a32c406c80cb03a2399275dc2331eb132c67ae8ec708e6193465881630ef2019c75d82331e9532c603280631a6232c42398d229d8f3b1c06c80cb00c607446644ec79d8e3d7606c80cb00ca07446e64ec780ca193424180d9019607443c681631cc93afe2728d068c9b36a43264e5b80ca37840318cbc9bc3362c0af8dc49b53037406c84e29b4b0374065857f087d193632687cf102e36947358e5b07221f5a40bc06319911f3e06c878b81960742326c0dd01b2032c25384e50c9a074403287cf1b99193631d878b01b2037425384e51d8e431486488171d7e3d742cd8da91b4a19326d4c063006203640658065039618bc0cd8d071bc2057c6d4481781b203742728065102e40bc43747cf81b2032c0e88da505fa1f3a763c0d90196019c0e88e209d8b3d747628ebb0a5e3b1a7aecf5d1e9614c47a64f5d8a6614d47ae4ebf80ce3d5c7a185331d7d432e39b8710a19317dc1f3478b8f16431406e80db01b20c8477a84a509c9431606d80d900ce019418f82f08f17122c307878b05fa1dfa3c5c0db01b2018c16983211fde030c3b7871709da12dc25f862f0afe1e2a860cfef217b0c9c85cc6cd0ee133e61148cf88f2b416c3ca50a7997208c465d4e17846608ec70b4da580ce018c7108cc9046639aa6c3c06700c6361a64bcda5192e08cc6cc47cf8ef21f7c0a187cea14b08bc1158e7ca143019c03282b705ed416e0338ee18a06151232ec06319fe08bc770464d8fbe037406d80d90c2617ec19084e520b5001e32e86df07160dd4003807080130a0c00442138c9a084a84ccfe506514246197838106e942361458212a113131c2314593808a164a816c04b205938c6718822f1c45305e0708c16a10f03440678598a10b0ce41e746c3850a03ac84946a9a022087a0bac4ad02e9052e0d6810f029516c61a085de8b5b16b431485b08b2703d403f424b84961aa43618592a107302c30550818db21cd42b2507f80ce088401280e4a0fb1d1c38e8514a0f7111c83cc6010bbd41de0238080a0eb12a480b507189f61452398c7310ac941ae18b906aa0db140c291506b8af6027c1f4c6d90dde0fa2834c6010901419e15d8133059d12be25c84cf095d0d9e2c380b104f10d5e1ab8367005d41962bc831303ea0a94134506180a202ea82dc4d11de9416666f8e9d070a3a7a29bc58b0a6d415e7478ea10ac63aaa829c5e1093213045ee50518a4a176c164503f83ea147230ac4a70c2940d61999044a05f050c6f0502b804a087a812c5dd0595407e5fd84ee98eb0ad463a501b89920ffa7d6c57b1f59404e37987470c1540362b988069fff024404a8f638b0a3d8a7f8c62d04f13fae0488093098e3f9e09c81a69fbb17f42424b8d81922e325eecbdd0c9135ae12f82591ad5354e6a9825b1cfd3f1606a80d3012e0c8c03d4fb5a15630527d6c57510cd3e8e1e084ae9f3f17d47ee4d879b0e324c1198d969f370b1c0d04ed3848a0f047694f99878215aa7c9c58104f13e0639a86bc9eef1b6439085149ec7080413d47658eca18d263ac30f18e93d862ed82ce9b1b02440498d4b9bf636340c18d4a9ea31aec35a46518ca21daa6bfc30d0bda0ad47f346158bf21852642c02301a6055263fc29503ce088263ec39d0472144c4fb4c7b851e31ca63bc051016d31d62ba82450dd642d418241ed83da07bc2ef4c7383be08821e5c40f06660dec63783ca98e308ec7544c6781d63222632c0f904da02da631c5ef0c6931860db80e498bf040c626c1b901c931267b3888c988f3df43034c4386260ca2620c065090530be2238fea984313ec28d4675a0c212c2094c1290cea01c2148c29106410b5616a843098331ae40504bfb8e2e1c3a5f7c0410255047e08f901c97cb01745f7489180ae00ba446c509110b17fc2ef487b882e14bc1bb4871837604640ae486581f202da3f5cf691ee618da3dfc4c9016206a239bcf710c651a4e27c85168b6f1c5c3b743e78c76184a0c5c3e70f7e2fec0c585b70e6d062e626818b0b6f310434983e718861efa0c5cc4107ce1efc3f58891011602242db861d0316122c252887109a23fe40c488058d221c4a0c5c5b70316131462388648317062c40288848f330d7c23545b798823134387808f011a16dc60c47098b9618ba1f3c08f011621ec25c8c1b0e121bbc3cc84c702720f9a0c5c18b0afa0d8c231885b8bb2148a402c57111190f9e0c5808f011211ac617834506be2214432857707cd1e6643d848b0116023c25c84cf18361bc6382871309dd1106186830883171fac448863b0f32049442d808b011e022422084b7098a131c43287bf10f610b460d87090e1a1bbc34a83e50c3a062a220c6f10882201423185d51081110662486f108c611042ea862f0afa2212420c5810c5d)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3424184cb0c9a12643ce426b8e2e1b2a0eec0630f9e331a035c5cf0bba0bea00fc01f0012049475d401f80c601ac00f90c51a05007e6488063003e01ac67e401f8012018c032806b1956042c648837d041a322c01c858f07ae0fac6808333003e19f465781b11b52341a00fc08900ce018c66f80db00b2007c851864103ba075c6778cd3049e095c13580a501d633ca657c06b00c600240328cab1922042c06e80d9028e11b423a8ebe8b1f0df406e80cb087d083606e80cb21a901ae106806b0ef10836648839107163c246488391041a00240338ea90b1e3b9403183d506fa390406e80cb087e32bc2d2420d99220e441c58009006a0df406e80db0196019c0328059003e1964851820d1d52378c784810b087e0f5c1f583f71e0a35cc19980a503ba095c1278ece9a3311d43c64ce3836211d40a34c918f9e32425e5cbcb072e0e747a24caf81b2032c26481ce992332440048caf1c5a34646718e5d06fa037406583a3087e395a671cce31cb9346601a8d4d01d2349c68c86650142095c06d80cb056534666a680e900ce387409290e9006a3462693c0d9003a06040bc8dfc9a33196c03782331cb932be0048c91024a019c70e822f195d338e1d1839d1cae0fdc7274cafa1d21de20eec08d03ba1902650c60105f5327e620878c993b00e40c1812a9937148c018c5d908d100260048031191e324603190e0991f018c64787cf1981323e0318383191b1f3c6654791871236f2018c791073a00c46d24be584c202925e5cf2f07463cca3c8c009006236aa32ec57d20d900c61c883851b3a0026004837d01ba032c32e803108be1e441c58391087e36e23c8c06306fa117c06e80cb179610fc64f40318012117c3c880310cba2f941c887cf1b2d2f9603183d7082a0364033806500b2007464f8c8f192a0fcc1f583f7193a0ccc65185330e761b6c63583c5095a32440bc87cf03511e4632e806307160e2465147738bb21734244465d8012117c3e78d8e8823133c3c843a18bba1744244419b8bd63f7a004c00906fa066c06e80cb098a10fa0cdc0090062438c64d819b082243b472c839b0742118479744118336018c208838f070e0e042308d188823132c620806700ca43bc1c58ebd1be60b1c23a8e8904561f7a0cdc0d90196066c0e5400980623adc00484111e62018c8074411899631040328f5519c610441d08ded1dd211c464644118f9e3962004c0311d6e0024208865c8007105402c81b108ea1dcc077822f05061a345f28657000601ba208c4cb18823284033806508220e447768ec3195e37d2208c4cb188232841be80dd019610fc033806500b236bc7758def1d720e9407781b1045e0a0c1f583f71e7a35ec0478411204e0984743465d80123adc01884cb1882019c032865d1dfe377c7528ee3195f11d4646c22f0fbd197601884cb1882019c032838f1bba3a7c32e84710fbd002675b8031099631041be8ec706fa0374065843f00ce0194031805919ee34846578ce7082a06c469983830a6608c468d83eb07ee349c646873b01d600221ccc38d0732345a6d6c0dd01b60084601903300f532861be8ec69937326c6508daf074236b2650c38f071636da64dc0631942326a871d0e321e20e3c783c38b1e0d43c677f909b87423bf275bc0631d6e3cc477d900f9a563492798c0631eaa34ac84d83871a5d3ade80785a4874b3adc79883a51e653ade1cd8eb69e730e141c8838f1e713d561c78f54a1df018c66350ed80c6330a84dc0631a5634ca7aac38b07223d52143c28721353a1e1638e86a1d7195442250e380c633fc68283871a05436e69283811a391a0e3418670a01f037403180211e93300c0bf4f419c760e2c71b4cfd9a120e0c67e47378c0a1cdc3a24eb7873a3d22671c0671d72338c75b4efb9df60e841d18f489df73d041d28f44994332841c38c9e9b7b0e0c68c479589f615c428b47158f3a3f7c807860b0bca1e5c2ab8794806300c486d864d21c613cc38a90ab0d0e05a43bc8f6b0f3936d62818524910715442ab88829b6717642e6848499f333e46754cb189f214522a3c8750bfa32c2018c03101b2032c2a38da5074a0e746d981d11cb136ce22f8dab8f9e393a6d2c7cf1cb9151e1c283910a8e36763e78e548a8f0e3c1c8803101b2032c22f81d11ccd00c601883911b5236f2018d0db06fa00c406e80cb00ce36b46ce8db3087e36941ce82331b560fcc2a38db50b3e18ba2a3cdb300ce36742c485310fd2150e2a385cd0a853be62628c2a841b08341ce83851e01083677c83911df50516044803301461994330865b20de1a34037820d028937f66fe81831a9941f630584fb0ae241f2874c0651b92439e0af8d8e987f111c2628c3ea1cb179c31950e38932126c3ce50e181b2032c0e88cc2a1bb161c058840280230084008857f0afa0dc286cc4c7064932d619983c48063037406c806309c600c2644cc931912060c65a4ebb81b2032c0e88e5a8c9b3aec252864c9d83036406581d11d8143160318cff071234225e5c06317953b0687090dc9797328c1c48c9a8c9b436475d864d1d822f2c0a184a921892f2e3268ebb09522132002c00d000a2f2a760c0d90196074406e806509ca3732326c0d90c9a03742728ec0a1c30e8c86fc38b1cb943760318ccb0712330a86cc64d21b2436e6d48ec0a1b33aec2548786a19b) (ReplayFast.packedGroup 6 0x450614e821e8c7b18f4368834ea27f15f46da513d8afa14aa7e8cfd11fbd44ee0d181a701ee02da442c50311091e1e0048786a27310ec1ff4bdd8bc22f7289bc1b703450c96263857d0a461764192513591ae12445345133925a12445b34909893a123c24c8908a263034426f4e479c9613ac7234ba181262e82897c1d10349245625f84b9122916360d1858d034d3cce7998400851b0a34127512d81a6138a895c49b03b944a689485730aea2982894ca7b0af62d7a893c4d1161144962be8c56a247173c2298610a17b42f431a50e589ae4392763c5831d8d44862688ff8a23f10b46d5470786720f4a37dc6fb0e0d44762c485aa847b0a9411e4f2f899e3cba88dc28f0b55446625c84bf16ad2016402818ca22f12e4260899e82d301b40b45115898a02b41b5840289db10b42765113897212fc57f51118aae2782887c4b9128d44361a28468a2170ce4884c05506e1441e26087c2a20b13044c051038bfa177a7facff50651440625f84c1132543fe25f84c112ed327e2ff8c9ea1fb015c0298468a1ab0a947c5503b8b16435481d8c62a1c315f48704efb9df61202623c571188e41c287dd0d5207643e2054c4c9015143e62c585ef0c653dfe0fa8f7ea0a713443194fc989f217a47e44c1f8aea414a1b6c52b0a4a0db460f4fd59faa16ca85fd0bf0b6543de268909ea1eb17fc17b50f38d9a433a878c5f91ff543be0818f95056543b604c818ca1d310dc2d4500f8bd2403a05dc04f0175438e2c48ef48b630cfc2d850e18c7616a286ecdb50a8616b467286a0a18b15c486250d58a02162c2b24b59820e0aca52fcb590af215dc52f4b5994ea15ec5ac50c58aea15cc52d508d9ef6099a841c04f016942061508276a0d715cc2b88b5aa0d303ec05a505b9efa182a824c3410a1940ce20d84230b5d40be20d83cea04f026413e500f8a96181a806c5fd0a7d3e961d9804b07753e1e27d85711eab3ee428b4f4d89f615c4840463f8c7e120a79ec55d0aa228624c4c16f131132be2c58cae9e7317c426b909e9e6f16dc2764f339806106c2014f3189de3f3c3024f2f89a22d82609c4c506d6304a42ec00910b920ce00488329e0b00a4015825501c6300a774c0df01c23ba2135c26b06553bee2ec853e91cb23947ef4bdb8ae22f6a77ac5f30c693bae1a083390a4507be0f781e10a493ba612a8ee3805a300a767c5d90b9a1202763c36120d93b063a386069d7f140c75e4caf89ae32ba75ec5f70a7d32be1b98f4c8e4f32bc3934ebb889e054461e4eb99f3a0eda75bc4cf16f53a2626b8ef482e303cc0b84e879f9e182a718cfcf09e9195632a8fde9c5b14042c5856c9c3b13442774e1798163da26f9c43706c20eda6f7c6f30e8e21126f6c5e71efd378e825827c8f5f00243d74dbd8bc636f26efc1b3039d377660086349b7b15c427d8c2c9b57130c8354d6b893a420a3f5c5f30fd504b6020812c800f03c40034d5381fa020a695ce171c6133be6b58d528d8702243614bc983622f2264ec42919dd319e0868c9c97cb00ec5f2479187221e421d2cf39074905d60d7817490f303b443c4c1b8972306a3acc57f0eb12e560768b948e77018439d4c2189723e920f4c1e91a552ffe0df904897ef132486e4bf5836a055a5f5c57118412fa60778c668d4f0464353427381f609ca395c0e90e5518c6045808f17ee2fd40468beb12662fa43188bff0ba6172c6d54db982fa00ac81e80e1180606f403d4db78bc23e1a6d7c4a5205d36b62bd900c833f01340cf4dab8a6a15240c54da583be087a31fd0690c7d3676251846284cb1aac1324d7b8a9e07d42bc86929ae70a3c1124d4d9df20dc2695c2dd0445349e0ef8222800b03bc0024d198bba0bda109c0fb0171001600282129a0f1094680c1c509c533f6186831112f133be1c58bca99cb17fc281853e995f32bc6954727995e34bc3938d32995f3d5477d406f806601ba5ddc0f5177532ae0f08206993f177c19d8c198a1600ba39bc5e70e6d01be0748c1900dd3246090901c991f04643234c8d8b020aca5fdc11105be0552113c1df044d220e2bb851490df13e438987110e3a3dc428a852f0c651a5e29a908c80130194031800919221a5c3e78ca48d2f0e4403287cf1b9d07de332869703ed016615b82ce80131f3c02c8c9107220e140048e548e2b1314234405999220024647401f832202d2008c1470cfa408c09640099d820df402c801f1922002406e80cb00ce018c38a815f17f621bc00887cf19723314299888f11060da421f401182be0df40338543193e00446464c9f80c61f3c2cf8cc4991b116c3178c8b80c636b4042486f8c1a0df4252864d08ea21bc4368bfb0ab61f7a5fdc063191921be06e80cb00ce018c1b4905b087e21bc697853319c91c5602c8c910e2a129468c864c8e2b3b0402c848b0012042c648837d00ca114c25587150e8e1d3c35d871709e613d426581b119c6187c26084b9091219f4300904f0efe05cc62a8780841b18cc7b98fde83bb2fec27a4145870a3cda02cc00903ba057c6488059099611d464f405980b20774004815f0c9a1e7202cc37d01ba032c645843f07ae32440ee838f0012057c1c8838b0216019c02c860b0e9e1c5c79c8ec3079a08347a98d81081e03a427984f5036213040a24c8b9e6232422c7c0651b52120a0eec00903ba32440b0847300ca)) (q (ReplayFast.packedGroup 6 0xe5c01b8070a42312ec324520f808e01fa24bc5eb092e1812906c1f10a39482e1498c5ea17f42fc2d45209899e3fba897c093012244ba690c091012e100268dc3a51a3634846994f5982a236ca7a3c15105ed34c67ac8f47072234c28c4c093012203240699188a40f165480652058b9e174409140f581ea02da901c50506ba148a900c499093a1e228ffc497093e213a29ec53d0bbd47f60e2831ea3f7106c21f51f98bfe15128d4c36f235107ee28381fb0a492e760678b9ca347133c8d151f787a201ea8fac50723b547ce7458d3304563b0a2d7d0870b5d47a613d827d055e09523a0c4d10e81471e10291c6834b06a40d2812f23d147c615b888c9bc30bac2ef4ba1848a098a3c5c55315ed19ee6f08cbc8cd316a42d385b2874f01b41d343c38cf60f0c3344117898e045c09c81a7035206cc3c5857d098e04e45d091f123de045c0d491f3034d47c623485d923e147ce0d9836f235207f48e38f891ece464c08c82ff0956305c30084e3091147c68f784690a52112c7c451ef86ba112423445b59ee216d431b4acf8af615d456751ed897212fc56651eb8af615d458251e9812600ba8f3c63523cb1dc48f1c6cd218d39e60d9901c99df33bc7658d6104c239e2897c0c901a644ba8ebc09723ad1a0e33d807b0d0619b28f0c0c901aa0aca527c0e3149d477e0258080a2b303348ac41bb8376055a8eec2bb03412e5e6408b968b4f421c2d351db8afa1492527c0d105650f0e52783c304b619c243cc03d10f147660f08252a3af0ce401751d58216051a8e9c29704a91a0e5278682a3a300b4014901d206203848e7cc0300f5045e08b84c7027211a423591cd888e12aa8e5c2f705e607040ab51c3858e0f52898c0cd226146de14d8220a34f0a7c2cc519f82ee068c0da8122a02717848095079861a3152819c2b720f10be617c82f09e833d0465e4f75840214aa690c3831a413d5e81983d08c6716cc8db85aa8b7327f42168a06822f3d5c2be8db500a202442dc8257239616e412b87551eae140c2be80510122122c263836906ba117c2298c77019603e42d685b30b12188c89d816b236a177c44285e50bfa3dd488c8117162218cc58c4117822e0c3c31a919f0ed2091435d91c28b733d5c2be8db500a202442dc91a723970da41ae8c77019607f48c951c79f1246d48e345b99eae140c2be80510122122c263836906ba117c22991a70eaa31dc06580f90b5a16cc2c48623227605ac8da85df110a17f48e58a49147244a4538911914560c342dc51cb854e083215ec5ff057a177a8e4c57d040236d28e3c12f0595471684385aca387315455951bf89a22b628dec03500e142962bd826899e733cc66990a51ce13d5e02891a7237e03e48de4f4b9e9634d47ab51c187120e8c67f51bfa34e1d542d68051210e46f61b480b6a37714942ed85050a0e0b3c8dcc12f005d46d615c82bb005d46a61ae91a8857b0af48da475580a21d5216fc2df0bbd466e23f847b0bbd33ce8cd8cf2a36f107c21f51b5857e00ba8d9c41d087d469e10091a6a3633b9c68a822f1d6546be00487d6a35b0a7411051ab8bce3dd2106c5e7041946a609c919ca34f469c2558139098e15f423285d90a49469e7f6845f2035469625f91a4a31b46342c651a5885a13d28d1c4d116cd4686186863718020c228cfcd93022d467683382cf057200ba8cdc2350452337a8ccc30d1c2d465e09c82d083df07bc12a51959a123b941178ea8a327131c7b3802f02621192650cd0709c613740e18ca0a0370b4416782b705fd3776058901a9b270c346ee83088df71bec6c9519189a2133c5044cf39d264294679518f833a18ba8c5c1531879045e8c58ae0822b045408b85de8ceb179c33a5185a30a3a4c1198cf2a31b06e40d14bb389922eca0d0d01d0341462e3198ad8a31307440d04fcd856a083c7e65187823612128c2c2310476337a8c1cf711de92e462428b91090146061dd8fa51f3945fe11f83bf0ad5159627d8564a29f17fc2a04aa7a29e1baa33ac5f10be62a9a319c5f109ae110c33a8632a07f0d242ad903ea2fb131c232517b891e127448f45b9899e17cc7f78769213e1c142dc8f78a2f317f42ef8c198a12306237ec35908d111e637e8478a0b7171c2584f7f89f615c47bf46558bce19527dad05b0a2d1dae81b8fb50ed5430618990c0a2ef123c24e891c89672fac1e0871b0e0612ca8bac4a3185517d622185f4a2e7015c3b14f7f8ab23dfa8b8c57f080545be35586c6a2db15e42b88a7a97f3133c49646fb998e057c6e545f58bea050c26686fb09610f8e5fc83e287cf0bf41f3516b85fa3e9a8b4c5f10886135c33a86368753156c03683a9207d459e2528c2a9ffb3ff431b475d86261d7462151658bf2129c7fd4c878c7617ec64351638992457a6ecc15f1bb1432e86584ee854f133c1535161899e134448e5127899e449a8afc57f18ad431627d85669f733ee4838472381fa06a237dc6fb08f11b9e252869c87531c8c37383a894bf431452f515d948207d44f3515b8b6606ac1db4f878bc63e1a354c29d0d513dd67ba8fdea2b3038421f50d5862643528abc42107a1455620d83d0a2a7408c36d515185fa40228a7c7030961453609a8205059d452e89d914980a2069a8a3c5ef1661430615290c0a28b077c2a246af8de61aba31cc6f30ed218e28a1c421079d) (ReplayFast.packedGroup 6 0x25c04987d907ce201c3fd8803878205bc6ff47d98fc2025c04887d91006027c40e882d0782353a40ec7e10122024c0b78d3c9007207412288668fb3025404987bd103a05bc6fb47bd812e024404a8093013e359469f83c102de20b23dcc091012a1ee442f8803013e208c6a345618afe025c0488561098a0ffa2b0c09b086e15844298557170621da2b0c4370afe158457487d88ac3026c21b920108521f8400d85e1012e0254049855717061ef4413923f02de221c6ff85611bed2e0e2bf8ae88037006c04880270026009425b84c1034a12e43dc47a38f7a15643d14ae9898a0da46904861897e12e442f47dd813621842ac87dc90af024404a8ae88fb3026c42b85590fb121ae7d68dad07cd1f8606980c903a11cee119823b1b311cb617e8fc501aa03246468c5689cf178c7a642498b0e3e120e7c5d10bb614fa0bac0330abe3b94396865e82bb057c6d3409d87222f2a04dc175039e321c04e809b04921e8c06a80d30632057427382c71b19139e06980c90391057606a80d3063202740648091012a0572124c0d501a60324048809523120b1c18c815d97061cec3e6409d813a006c06980d701920354815823302ba024c1908e05190a035406983210466006c06b80c92056025c7578dd51d5a12b423a839110a64594435415d81aa034c1908eb08137006c06980d70192035481580970122021c01180950126432431d86130bf205742738599049208cc7478ea71ba63a846ac8e031d3e3aac297809a8493034c06b84e701aa0c843f18e890fc1091e119823b047239ba0e7c7f5112a05d4119805b01ae0354069801b0192025c0488087012a024c0e7902b1062321418c8e911c0a356c7578dd51d5a092412380e9006606b4087840f2069222e1228830839f073c3fa889502ea08ec06a80c9012a04fc418888b056620241228eca9117035406980c901220094049888b191a47a492590ad1f35222e04880951f25073e41887c50fea05d411d888b112a035406980c9012a073c7ff82b310120914712488b8fea22540ba823b1116178c2b8884b10ff13041888f8a9047208c122887e979337f46c74b8d8982077239dc091012a33ba0bacb8d02e90f2e670822d19a905d665f813f81aa034c18f409d81ae44b204dc1ad021e0ccc2078475095a2f2439d83cb0db61b7c8278c6b1f8205d40b983c5028e091c124809b013a04fa65fc0d30192074465f436d8b060db23ccc4a90f314a3e2e882c8a51b160c291528b8b02315a018c4c506d200c461252898ae6130c379528784f603e405a4f7d862e130437945199efa1462942cbd50a81052608581488dff411c37f4211842248ca941d0470da14a061fb8bd0a42703c49094fb98ae23ee293fc43d0b6537360208dcca30f461c5c8527d83ea1e525d0c30f17411d9e00b8766a4f700b410f520b85720b2274cc5850a4939d6262836908c533e6212920a99b339d467c8cd89ceb39d4117822b1d0139d673a82351d3133ae11b822919d511e62f884790c6d4916263924481eb011407a4c4f809e313a93cd1cf067201ea93bc05508c53e8e2218fa283ef07dc6a452758b0614aa939c4c708d136762238d9ca4e33bc42998e9a9dcb03a40394e858532095273ece7d1d0a3b941148ea89cfb39f411b822d1d2539f673e82311ce137e6262846a98873bd485c8c4283ef060c6fc403b807609840fb8be4a05740ac0724077847601da937c22504420ba4808526d804e0dc2935c033014112ce25d84b2a4d3043c0a3424f83da093a933c03300e1499604f88d6a4bf005492f52638386056a930c08d011634fa92fc02b06e1199e36b8666974f04045d3525d8b0a148a724c0fd05ad261e26789869c8f070c7c742959c8e39220f3c1e7052a087a92dc1111f1a055292ccda50092033c7ce52578b1a49560da81a2837704640dd52518672450a926c62904ed29760888158855703bc155807294b7130480f476b891e1daa1f3ca5d136a0f9c2fb924c87cf29744da924d14ba26d41f3925114b6156c5f98a4a8e2313d438892539ee240da928c63b0a0644fc2be92510b56165c6d28544a4a31a842a24a5d936a29742a985550a9e29845258a5b249f2fcc2e6922487cf0f9c6438a6087cf26d42a983e714b9493653085590aba49321f3c5ff249e0f9c530524f936a154c2ac855d14ba493652d92151495492e09c9008a4930c541945247898a100a922cf6708c51db6394876ca4870c4437952418f92120291fc31103b900161418004a47b2dfc2bb8b5ea0bb06cc049810520b948ee0798430a473404411147cd812a024413a87cca46f06c423891d4a46b10548485233881e0ccc1ba4dcd865e0e041a64d9581f6106c1f78817816a00641e746d58daa0d3a3e3c065102e36540af8dcc8ca317c43289036842f1f1c10b52318d7648be36390c6a45b134441b522b897e1bca34bc41703ae1a5a914c5890419489e268878ca44b0d8c86652239d3e11d4753522182be332a90fc06700ca176c2e682f6a43b129c620521b8ae21c7481c869320e207c411f8276a433177c22a82cea42f17fc85052158afa41b61b1906ca18b07b412a40078812001a5d9c0b1176515962b88564a0e315c48624c498ae241c2612c58318492f960758be483f716140fd486f805a312209fc05d027d1cf62f7886e8d2f14d439e8696a427))) (q (q (ReplayFast.packedGroup 6 0x103679d8ed70ac63cd20b8c40d02e14886804831aa41b11b448484911221358e04680891ac531be65a8c6f246543ce2c290f303f60d5a8cac909124a126c59a4de588de11c46f24b5ba32a2d6c2bd8a76a32b15e42bb8a60a2db45b453b857516fd3ee62119084978f17bc5e342d985b20ca25c7cb8f1f993d4662a8f511f9904860be8bb5024212227bcc5e31f710c1e35d8705060e171c7bc5185837e40f20b4c49b02d145de009926ca28f17a42a98606a267262c2a989409b0b133c32a4953899e254a64ccc9902c63612896c329215f42bc42250f3a1e6148a888c1510245440e88185590aba2bd2881d11113d143ce60882030a5543a61dd883292a705bc25e8952a1bb13043a950cb82463062829cd971fa748846e74baf975e3f4c0bc4ae395c63e0458d4bc1a4be11a2143cc55060a3e6c5e0828688ef110c26b84769fb713147ed43e3899a10b41f14ec9820a3b2229bc5ef0a6d3e8e2f890528f470e243d14ba18aea2e82675c4bb1f4508d611a8cea80ef03bc03b50b9837207427f9c40d247531c61178c70996b103c65a48878812221a69fc5fd1a7d09be1378ff2a09b06d485946fd898a1bf21e1d04d07851e662628798a15303a49334ee580663b92853c161246d422e2379234986f128c61b4fe58afe3f926eac1991ba941a61d887c0a0b70224930486f81f64a02013c02710dd40d62c091e899431094650502ba2ee44ca7fbc57d21b93f9631d90e89e7b155c79e4b2d89a22cb27e2c0f717a1007e07b801e9f3f014c7fb4f9b835a49a27cac25b24d53e4e028833907e20dc214cc29917e120761c1881c9a33173c68c4e87893a3a1c7fc4f81a18e1a7e8578e76838712940e1869e9ef717e425286109ec316045694f4da0ea173c5f94ebf89a23a4263dc22118f6141c2924db58afa49fa3f6c1431e99066e3f6819a9b4b17dc75f8ee11b6a0a746d24f4d856a19426a3cd471af53d0e15a8f9e8c6f17c486190b90c6d2a9e25e816f154d3bee2fe8efa9d9b17f422384809bdf17846f74ec9883e0a7a757c3690cb93a467f790b9249114de280853684d30c5c04f84c31ef609a2746c50b04a93a26100901a9d0315ec7be4b6f890a04445c8429b85ea0bdc14d8b6e98570bf45cd445788ae18ba5fdc4cf1ff1070e2238c2b08c601541b8802b067a0ce424084850386191c0aa8bfb00f641ea16ccfe505b110c620484308ccf00f41a68667014539ee60a91e30ea139de24e8c149ce7156c4f24e6f891e066a712c2b70bbd13b625f84ec8b430b1c17b459d8b4216724b2c36124e9254e80587690d761c1482d830692a325944a9830d12a12596189830f12c9383e18b8311147134f62108d3c9c0b033c7ca4dff826a04bc60c40bf8db619641ba80bf00e137f6029804f034d159e2b38f81060937e631d869e9bef304492e4de1840246726eec04d20d1375607b8d2b809a02d2602c62d1a56301416743f987f2184a6d3d1b5239e177a6d0c4cf21951bc62bd857714d512c625c84cf0de212c26ccc029002a081a676c04901010d061a083d296ab13148af47d38aee15c45aa422b8fa63b24746822b1a6d1f4e3e98ced047239da3dec7b90f79335e739823319ad1ef63de8e149b1f3d842934d8386d61c526b6c62b0805359619486cd098618826adc55903ea15e428b8d47a1e61c9269fc5090a7d34f619c8c029a772aec188897a989b0c54186896c84bf025c2108c4c84b3097c6b68d5504b235a269cc4d116c5190e0d986429a5b06fc84543e3897615cc1e083e31f452f2e0338bca9a570d741b784612339348615d812f1895347618b857b013e130c8464cdd86be37e233bc5850a5104ae33b812a99b7091415a830f0609336616783452419334e2638465075649ca668cec7022d333e81081ab0b6532fe00a812f2275328e0ff813b059d325e0178f6706b249ca64ac0fb0165318626380ad06d61002616c5871bb90a7e14f8c60971b0fc4383425f971a3b3412f8e80971b098412d8e7a90bf18ac0d4431f9a762e34067885f063d2f2e0ef886a971b217c0e88d3896df4044110475f80963e7223dc40906fe1d7a16fc15702aa11ec23f82de90f70e4443d4ae9873a22d2448c4211f5114f629d853c86ef105c29a8376823b0afc08e8de0910f0dfc4d3485f90be34e243bc103079121ae19d889090cf005403e407381e201ca42fc1b71a75092e144824a905b38f4413ccbd02c63712411c16302ca360a0fbc1f71b152076197887a900f2dbc2ac8a0c900742a421847fb862a2e323f8c00b06e91f8e3f18233045a334a3f1ce710472337a3f0d18523291f7669590a719951f665d382468fa708b41198cda8f7b388c1158cca8f731ee47078233196d1ee611c822d19711cee64b873b194608bc6d0473b8e7608c464a424799b21ef412387b919b21ef41238cd08f83040490747bd99b208dc11c822d19b91ee61188cce8f670c5418689668f5717c48a344ef8aee292a135c26b09dd1e96189831512a91e8e1c5837f1a39170e07f80828b6f34b41c88f428ac3111c88143e78b6e308204dcfeb0ac20f9c04d87dd0f461f8404d80970126170c2ac87e30fe2200c3e945c3812e024c43b88271006221a257c2450f790f9e2b087e10036026c2f08fff10d61ee41f387ab0f661f043d2824507820c3c3758c2d0e06170c25743e78fc2) (ReplayFast.packedGroup 6 0xc08a4c0f800648da602c00321952f560018f9e97a7000c8794ba580063b22495c0031bc1223e0018df684bf000c12f488980063062441c00322f121d60018dfe90db000c602486b8006369a431c00310d50a7e001829e90bb000c64b42bd80060af242cc00318212156001924490a3000c82e484d800633e241bc003237520d600191d6834b000c0d248278006471a411c0032325204e00191b4901f000c8d447f3800646721b6c00306d91fa60018c9e86af000c1ab40278006009a3f2c00318bd1f7e0018c0e8fb7000c5e947d7800624aa3e7c0031f5d1f1e0018f8881cb000c072402f800600ba3e1c0031ecd1eee0018f6c8f6b0c5419544db89b627ea3d7c3151ac9066e266819a8f4b1e944ba831714751e76186831112e913be2bc84ee8f1b15dc2b88b288f0f15e42b88a548f07161c058827a8eff15642a589f88ef30c3c1868a3a8eeb48348ca4653891e3f4227ac65309e91a5e73c81a88c9b0d6480a44df800604d48dc442f816213243df81a7206a00a473c44118436453a135c10717a90686197834c81bb0cbc34b40db8402161482840d98aee4842065c77f059d019e09c8bfd0bba49ca032c13917fa17742324063885e411200ece9b19f608cc77b40098a9e32c2002cdd91b45000e06d80cb00060acc20840038006001420880d9215a019c100801d00ca037403184df0f5e1bec15080090f06068442a87bb1112128c18a88e50bd621b20d0c0dd0822001406c90ad00ce137c6c381a1003a019403187af0df61e0c150855910ba1f0c88384a3062a21d4268826a834301940318fd28007019406e8411000a0364856806300ce137c3d786fb00060024306864d1b5e2fcc42684cd10a1007600280db08220364856806709be427400e81a089bf0b1c001406780ce018c3de4411800a0364065806700c6074e0e887dc81bb1e1c06e879d03a636a43c380dd0f3a310424584110ca9037632684cb243a489a002c779235e001425180d9019607443ba878d01ba04e43ef84df00c6439c66147a188120dd226fc4df08ea1f1a3bac06700ca1dd406c80cb03a237023bac7750fd2036406580650f4207446e447a181b2032c29981d100ca373a3cbc5790eb91e368d78005094600148d784a909161f7c3f987a1098243a23bfc5dd08d11dd600487d70eea001425487f28eeb019c2a18589000a122c8d540058eea1dfc3ba800900ce001442e878710b212742a3c543004316248d540058eea0374033806300420eec21484370f1a150c1e785a30ef2036406581d10eea0024002849d0922151a002c0631eba331c72c8e5f1c5e103c002478d8f2e223c431849d1cee12fc718477f80121a743c688588eeb1dd431d86110bf21dfa3bac7750fe51ebe03280630f4f208c652816119251e368b2877f8c9a13443ef477580121dd43eb806307711dd63ba91af06c61f923bad00f0e9e1c5c3bc87750efd1e0609c92608eff018c8d783b5085210dc3ed849d097e13d23bac54b09f2403c3a3871d068a220c8d7835f0fb517a68f88de88b1f17745fe44e5817a01c2001c5e90006128c2c7400381b2032c0e884e5106a1e743c1878d1cde1d1c3d386bb0efe000c2638139034605ac83c8780800720d4272879d0f1a39bc3a78717091e17ac3ba80031ff11e9e0328067243e3464645903303a71dac3c6400383a638dc0328dc508ea13943c1806700ca018c0e987b51b8a38dc70c8cbd062a000c47244e581b2032c0e885e9106a1e0c06e80d900ca018c4168e5b1c6e128c09c8dc50f4e21d423a84e51c7d1e9e0328dc500c620b42458e3700ce03743d787a705e242842f28fdf174a1d4471f86cd08ea0ca418a87b48f4f34947ef874f0e2e204c3d384751ff11ebe0a187b5062a385a2f4c8350f060194031800910ba20dc1a287cf0ffe1ebc3c38315104e17a470b880e8fff04e481292728bd3002490f85e90c3a0c4c3ff92171736080442c81f11f9221522f4c00900ce0ca436490ab23f23f7c2f48858906f1f3c41b806500c61e1c416884788be38d241dc3211c6520de03280630cf61e1a41ad0d701b60364065832103a238ca419d1f11bcd1e0e4198835108e1e0c41d883709463d1241dd149097220ea8a4c48f21d313440cd4835a2ca48b43264783906610dc41a84bf0852179c41987831fa2132c2688837094631023c1c49d0f053d1603190e89a5f01548a44d258bd617b440947a3861e0c444ae46a98d521e8c5be855b168d1e8e2aa854f16851aa64fe8a1d0a9a28820a2c7a31a5e05147a241cf8bb617442eb85dd0a8a1aa40e74c9d80ae2eaa3d1cc9d0f46349264dc58306d2131464d4f5f8a9e3d7a930c4c708d549762d485ab24ba2d6208ac11508b23e7a92ec0cf01c610fc7ea52598a0e077c292523f87b61caa2b2cc49184615926c8c93304e935466a881831b2148ee2678b7488f70f7c01e837f065e11ec941834e9a8b02240478d44a2d305bc8b452379ece11a28f8d1f108ea11c478c51f19e3611cc793433f867e47c2865c5d9219526fe92c80491f3a033c63980c90356077c0319237137e0adc7b3853ca46f01247ce8101035616b291ac3150ea53e360888f8d02ad41ce1b98bc89ee7058c7344f3b82c6387a0aec15d19f52f362f090729753221c5e68ba89e6b3da47b98ef49daf3b5c4a7854b12953b5e2a785591351)) (q (ReplayFast.packedGroup 6 0x8421b85ff00f2180c21e814d04d617642ea84510a7e167c6034297841a01e401084370136180c21e814d04d61124223844b0bb23e74017821b082216242d18ba5033509ae15b846709160b2c1708546829b0adc2ff809b07560d9413583650756142c6f48889052e05346a680b51fe23232010c20d00f2008422b813b1d72320403c44578bfe0adc04d813b026622241af84590e0e177c3128623190216cc7ce817e838f328c64540218042071c03c426b84d6109e2ef862708c9071e15b91f905c20b2a010c20d0bfe1764010835f084e071a010c46708d2122c316862b004216a20e3c079056e08341b2809b190205342d6859717322edc602414da08217040e08c0480f30adc10685ff00f205340e3845708aa117c22e85df0c4a182403d8df707a1115e03c820d08ae13c62bf84c506be37da22bc5ff056e071c106814d00f2180c21383d100f6177c229901b1b4e47e2177c31512d5071e04d850b0a122bcc106814d0946179c24580790c06071c29d85ad20360a840d58fdf076e1d441af86cd1bce3f7c3a787171c3a20a43ef41c781360adc2ff8603185e0bec17780210b59053603c820d1d9a053415b85ff0136071c09d845708b21f0c1de821b1f1a0bea22bd0170bbe109c8fb41c78bfe0adc03c820d1d9a0534301809b19ba109c1e8807b0bbe071c135c9890f85071e1b283bd0092406a0a6c2b7041a17fc301809b0a161f3c6a68c2f05f618b431582ef0b6501e60a6848b004201e20a6c09b041a01e42cb8d3f0b36167c21a8437056e17fc1e8807b029a177c22b820d086a10dc03c83d100f6026c2cb8d3f029a26242ff82b7041a10d421b807907a201ec04d85971a7e05342ef844908961f0c1b28a7d039a05f416581c705ce47e20a6c2b70bfe176428585090a762bcc17d8467029a0d943f44079841a10d421485ff0136150c10d84f100f20eac2f3853f0bb214246f48af304d611a2278c09b041a17fc2a1821b08523b342f3853f1bd23534135c4b71afe0a84278865304d6282467e8315093a226a278c4f10ca7134432944f184d61f7c26784f08fbb05fc1e1419b8bce46ac3ee8dff0336479c247826a8337275c0cd89d49bff47b48f3911289e30cac365871709e137de1db825d080536be1b28daf077937a62ec887519a5379e8f690c3222536fe3e182bc9b5f011c2334a7d94fa49826d3c9bf076d34fe21a843d01c9109e2ca8427068214fa3efc7df16c1109e2ca84269413369c7e88f2f0fbf15645044297852e3a32177c50b056e1f7c327814d05de22223efc1570fbe0444646cd9920351f3e29d83bb1f4a3f2c2d642ef83fe0b3c026903485db09741db417b8852122c7188c1480f317fc176821b043a3aec04d817b1a7e403401785d91b5e462c17380e5087a01e41db8bcb17350bb62ee82ed0911009e00c802684d727942ac8b0a841b0bbc30184ab1212083426592290bfe026c2a1821d043609ac06880e1083a16b429f8c8d1a9a18ac3e7420d85de24246df8589041936fe17789090c0612ac2a18dbf04d7086c2ff809b04d614fc6a6c5d90a122bcc232420d9a9a08326dfcd4d182e3992579c13b15e51e366df878d1681378626385d910ea1192135c09b0c5a18ac2628d7f0b5245641354d4d965a155c79742ef85de16246a691aa8cab155c4ec42ef85de132c6a686549b930c544a842ef888e17fc177854305ce1222177cd3f0a86086c22385ff01363aec244802f05de37246ecc1cd1c653726263813708d2014434b4dc5839a38f26d7c5d9091135362458d4d088e36bc2238dc89a9b122c69f809b056e37146a68133111210440174d4d888e35342334dc98bfe12026e2c4470276328c6d48ef90c5a18ac92e4dbf8f1a15cc5924daf9fba054c61d4da9a4ee11926d3c5e70972133c7e84d7f8c5a18ac2d54c2f8b2a150a52dc31514b509a62bd826895e704cc0174ac5854a430a53ec1371045262610d91f8930f12742f38e7711ca1d3c11d8fd892cf13447fe49538f861932055c0ab06e11fae1889209099e05bc183876889b30a1c57d8acb061a369a238c31112a50a1e3f5879d14fa261c4b38287093a23e2143c4d9056a17b4194912d1fea35fc16c86c70a9615642388f81050d259e55a8967158a3a424c3c79d182a195461787470ea21aec3668c55130e05bc8638af289b3262426c42878d760a1a617c79d1c2e2ad23f5ca7d1b5230bc47c849d0fd530be6178e7a965b133c5964c2f8916131c61787749b5323a424e8da88fd71fac2678af29b531954562c4cf158929f653e8a811f02236a328c1430ca1050626781409b4f2cf457d8a95099e3fd2620cc410162327a4c4c989166d368e0f682529b0f178c7bb4d658af24352697c0cf087d34962608bcc9a33015c3e14cf9854a09a20cdc48f03352cfe2a98b3e8beb05bc2fa4cc789f62be2441c447110532de3e18464996318b413e4983898212fc4c147b388d2032c225844903fe07e4017479d8f661e7455a4ca5a4be218a64fc4c708ca112c34b4c97996e38440b18dbe98df12b463746978d2e069a620c4c708ca11ac225844906e231040288696992711a48e69260991707e43e14c5fa1323d0a620cd2f06e13046608858c945f06ec92b47798ef22ad41898a2e98331a9c92b4c11837a44da351c0f9017104560fa8d7b054a1c943518f5e8007) (ReplayFast.packedGroup 6 0x1547994ae39e3a34541c28f14954f17f422384a3172129f622c85de94a712ac785401b8192034c0e8801a94973fac033859717f928b60af8df4943f07c4163910d0a39282603d8d3d09110ae62ee86fd05722bcc6c18812940b05ec6f749eb8bfa111c5b78c3292c72a1c18a896293bb27744b7831515792776186831112f9149e281915507a2149c211854292d7131c4b549db86be1eca4c3c3630272019c9398205130d2196138886489af110c26b8aa691cb128c76646899fbe23943a382a10d2243b413e45838b061a222f6c5eb0bda2a824dec4a318651eee1b1913c82f705ec001860301361eec001860313670bfc0e6831b1c65262e579901a92eb133c69c435786ae433242dc13910b525ae09c917489a7134c4ba897c929b25ac49f83131271250e4a185731299066e027819a90b7498463b8c9e8f770bfc3bfc1390ffe194e165859786ca0d54409455d8bba461a09ac2c905a204d440944df89be0b3a2a9c4df10260b2a2a8c4bf0982250a228c5970a850a1e8a287ba841b084c228417b841a180c4c585510ca608342ae85e122660a1c0bd885b0aa626cc74087471b6e1dfa42dc20d0aa20a1c329817b226615742f08a531d021d1c6db890c8ca7194c42d4551841a15742a8860313151576001860304d6036e17f80da8aa315442ae820d13b626f418b894a93b7276c2f6820d13b9276e2a8855d041a276a4eec5510aba287c4de8c1f1295276e00189cc9317045c135485b841a09aa143c0031386154c548420d8006180c106885b23920a1a4c3c1fd0f85257e263813923de0194232844b0f8d216e10680030c06178442d8117227e3abc0f889d503fa1e944c3895f0c06045c2f0898313161bac2c4918292bf2894540895f151233e44e149d593aa292c2b98a5493ab15d42bd8b2890b7083442d47878f0e29442ba8b4092ab161c5c2492b86ba0ae4579420d9256472410647e984e22552106c5570aba1fa4881820d093246623c8c4c52271027604e87911a2e0e5468f49c5a382340c1c88efc81f703ec841493b898612f454b492b893224ac301865d068a140c3c5913f022e157400185e103fa24ec4c3898b0b123cd24c5c5431fee34bc10f498781c6165410f8542927726b449d911f138925d618b8a42925712642ab855d0fd23da47eb892a92d70c5c18a89b08fd727744a687eb142924ae4dd8a1b19b6083242dc0030c060a1a3f4c0031396157454747dd8a06026c2918545043619a2093c51f024d0d6e1ad928c8d3331fc34c466986ba19a23c5c3692519152e282854a8d33088414782768a4f369c29346698a060dbc6df465595e624aa1e7c4bd09862d4a14dcaf308d105ee4f88553164d00863ee807a8007000c010857d01360a6c1b19225240644f42ec850704022bcc234862b0cd200842be8003244a141c1b185d90136480c5798469096e05ec23343b3844246b488d429b8042485400141f78bfe165c10e8540833702cc5f391c4824f114c2ef40038caa066c3018021022e15f416985e700061dfc24e8fdf0e9e1c5c4b5878b05360ecc0fb85530316049c4c543b380421f3c3bf849d0d320adc901809b20f6141c6d98af302a21f1c167429b8bce3f7c3a886cd056e008414d8c4b07661fa214dc45f04070b1c89e41f7928244844f940038042066c2f386550c06045c3bf81cd0006127471e40038efe00842be87cf07aa073490186030136122c2558fdf0c02111c3a787510e2e1b344b5800302a2216c5ea8fb7005e013c1018bb503ee1fa2001c57d2406026c1e7829b0cf6000c866496b8aba15448d28a0492ab21bc2d6478b8f1627824a8c601088e109a1e7c5db079d216e04d852b0a4a0dbc42c429b8a56149422985d30bb6173414d47e992ea255486789408fbf026c42c886321991f3e67691df0a551dfe3bf85530aba24323bfc8b50aa222fa344c36910b639d21e7c5cd079d195601086538afa026c90183691936148c2a5c50715e50f3e17b82f524b246da0cdc603004215f404d85ff0cba44fc2818057033612ac48492030a8a086c4df86991b7d066e010865d227e015c28185ff0afa026c0cd8eaf2406111c1e782bd0c4649e4640863300fe05fa2a3c3f318a114ee0ab82f489a70c4c18a895a88a3418407a83bc8553138c61d841d0b510a8e1aa882282cf15dc91541279cee1d44366874f0e2e1a2418a8ff90f6a261c26a84d309a208ec15182a9024e42dc0b343b39cee1d4436692488043008422883b30a76154c571453b93b2115e7c089e888a3152c2ac89db117e3e044f5441192a23724188831714590f0e0168019040d0ece45e8553125d0a5e223848884d73cf43bf8f3d167e27da106c65513a5066e2ca853e80f333ec11c8e8280430834010807909ba066c22384a31c8e3f720cdc2b7013604ec09988890336137422b84a30765066e26e84a30ac2481c93c83b280f3008415b820d0bfe01e426e84470946109a03cc021041a176403c814d88ce128c26e4079841a17642e98021056e026c1b287e909ba128c7ac4021856e08342ff809b00f2008421b843d029a04ec09981391bba3e74444819b0772115429f85df0b460f0a0cdc09b027604cc444835513122bca0a6c20d004201e421e8437056e180c0a6826b088e0a5c6518b97082211ac9308d7f039a0b2c80d858905c201240cd4411841a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x406a1d3c07b172e1a0a1b9c373074d26d62bb8579136928c65d98acf146133a62489120937726ec2bd8a0297bb2f345ee917b0ab2363266bccd7047208b46744e31854a3b2a6fec2331d2d013e6cc8dfd0d2e013c71847cd81a6025406480d501ae41fc7ce87cc93db26c42ba89ec9e1f0cec5d14f09812a1f32783c09120691f3604d809104b2091c3e64c9d993a44d200dc01b202612ba781c92d0782246a6c6cd8d118612445074eff929e281c04f89c09dfb0c5486e42638626098c8b790ce97473edc5d14dfd9bfa44ea76ccfeb02721ecc1b2835519f200ba432c04f10c93b36407882712be0c9416081269d9341ac91e4c058bb63012756c1f519193a361118d272415228624e88a09d17328c16481f912ad397e24e848f11d9370e0fe8356993b127464e4d8d893a123c45c42299d863a2c8f9822920aa3bb2500c4b9097e2802083c107087d0d5e42c83569b1304ec4414b7f8d2e3a348a5492f9b1226041888ac090d3222490c4831914a24bc839891e85430a8481347578bc61d5a329c4a3088e194c23347c59cbe2dfa257c8950f8a20c44048869095e22023bbcd8d0eed2f0622391751781146e28d8beb09f22e026c4c315061a25ca65dcd891976057c6e14e9986ba2bca4a9c13b12a62bca746c0511c61226626088989cf30a8488e4e778aee188273ad0f90b16486c3b44bad813e2eb2737c6f116a1398e57d9235131d38be2bf843706be491a59ecb4916560f0459e4df786aa2bca685cdf702b21bea592ce2f16492cb65968e4a95c7342c5714d0d90c60b32685cd0d1a160e447874d0d873a0e0c6864dff9cde398c6ff4e6f9e1e342c1c78f1298bf0dbc62f4e6387360e046864e5f95ce091453b4df7863637da72dd1611cb538c671886969c2332f47088e349c6302dc066901c9c5f0c3c1898ac09a6b241418688f6964b28e41868a4894a314c42978eac872b29447178f0f072a3c5a528cf1d1c623c922dbc5b7074634d469144ef89de2c942bd8a509cb7344c78d838b1e4536b6943827690033eb46d688009117222c4044c0d839a3032718c37f1e2938be1c483831e2138461c28e36991b178c7aa489d991a22723c7c78f1979383e26788fc9bff34441c28f189bef13748b08f269beb128c1aa83b89bd3175c6f3cced20ee0b3a13ad0c504e9376e09a81f903fe154a0aec15d1bb5158e313862500f649e42b147a38f46383c4b942c5858a15826ebc7c7240618b48f74dbb899e242a516cdbb145a34ca6e4c44721b12e465c8802b248110367a9840d1db936fe62582011b4f176c74c4d0f8bc6343a6d0c1f514ad34f618b809f2149346e2ed8d4c9a0b437c73143a587e23c1413c43999a360e941cc8d3c90db21b46828385072e3c5a436cf111a160e2c787401182160042065c86d0195367e231862d0a51360e24d8499118535362be85289a33131c8bb87670272019468c84649a8b3f6c1b84d3f8afa141c2944d37862e37ba687c1f504d13416686837f1a1d33fe67f8d049a071dd478549cf939e337a3bacd030ee9255e40989569a0724246814401898a1002697cea502c6374a694cd290a6214cc7814d299d3e14bc7554d059dfe3c1c68249cf9d3e0e2c7514005939e08bc00249cf9b3e057c6eb43ed87da47ea3c7c78f1c751fae3f589ce99e30fb481744d78622135a2b1c40307a110362b18f5a863f33c420683851a5d051601a8033063d027604e814499e334a467885631a6d34f61d290da850f17642e782869a5f3d3c79f85631db127164e28d2e9a07126c246892499ff34f4681838719fd34f61c7909a85a341dc67682d09a730b3c2ee84669a5f3424784838b1e01347e2ed85090a16255e57982ca8f1f0e5c71a4493a3fe1e3c24987888977255c26184bb12b1255e4ab84bd14b1345e446888905790d1e24c91a51f9e3daa031c34700c533f604a809104f52f9e27d8c4717ce1e525e9cbd3022d28c62b98a30819747bc065836f0fe533e60fc87f286db0d6c3e3836c919715d42b988ca993b123c4664c8d862a0c4c44c48a1891e2282645c20106c6223a617c827185d15862818560904f1ffc7f5835d104d1c8e041859320ee1c8a29bc20f0a6d31fe17f8c7b839a390262fc35d102530ee09b813110b130be8cb8139193a1ffa612c60305fe05ec18d8ef6983f09142c59070980f35ac46a4a3d8ae628f22aec5d10ab920de7ff85850a4a176c41b4be783e20d1455b487182b621c452e9254906f453441b4bb78aea3df2018cc25170600c25d9cacf146d00c62a58030932312e44c84ba58636030a447d067111e19dc2ed8ca28cab3ffc2c2920303f614ac1b786548f2315fc3c84b99861a317a354c30d1ea109ae13586a888ef17c423b4b5381d23e521b6c35b06d9203e40783248eff3fac3bf495f9fd6257a5a0c1bd20790196263806486b714141ad4b3f8116351237ec4490df9011e0239096965318948f44047802a36e43138045008e1a5a0e1c5f903852c9e25c8da082e30a140b8428f851e31ea447cfff111d209e4138134956f1e0c8bf8bb285df33f41778ab691372c9c18a830d1135227644e8317118d2c9e44e831111cd2ade67e8ab8901f3fac4074977956e25dc18b8a3c956f0c4c18a895692d325a455b831112ed2afe5938abf062225fa593c315061a25c24b4c315061a25a2057c019015e) (ReplayFast.packedGroup 6 0x10a40f482ff0c76080c5aa915917ba118488487671082315c2d28339044615bc2cd8247066e25342a88a1b04a60c6c2f1912b16592f761cc81e897b71c9c0f44bc989ba0c6c72d49f7863627da596c8ad116222dc45d8ed311811e9e89891b28cef41dc1cc44ef8b0219da0f4c2ff0c7607a442084c713b507a617f8b2d23be13bc4ed9163098e0b3c8a581e90f4e091c327811e93ef32640b28161195913be09c8b2d04060bfc5aa876709de088c5e489f7128227844f885e30f5d2f268ef824721de1ef2596c06713b70c6c0e684dd165904de16081f9026e183c3068249194904de26381371a31069e0d489db034d1cee26387b2800b1cec5e4800502c205946548231194d00160028ce7046233da5e4ca2d02c205946594bb3a0ee097404182cf019a03f48ee4baf99ae3caa59bceb11a2608cc795446b88ce11ac2e7862b0c2119de12e80ff010510067298e13199231f4735420385fe15f410184c718ad0fce60b873e84070bfc10183f30c1a117c20043cb80da0f2c82944019b7e18ec62f836f06d2114c2ef885917662eba1f9c2ff0c7615f41018c1d058e15f462b863b183a080430885d10b9e2ebc1f98bb31bad080e19282030cee0bfc59b860f1b1e0814160857d18ae43342ec850510b22ebc64a8cf108022ece8ac815b207a048a5c3c0cf170d2ebe87085a718b12d7618d8ae2966f0bfc31d8bec960b0c6c6ff4a658f86119a3d3ca65116919de62582010bb619da37dc7a70df52c0e45a88b9117e41cc44b4a65938627844e98b9913e51ee60e687b8911707343dc905287173224532838b1791202674f84151d4d1fd68f080950fea212c4048e3111162252580cf9d137e32041794aef986a410413c4acf854a09a254cc201173529f68b48ae693bb0adc2fd9009026627745cd44df86c6137c2914a659aa23802523c945099a251a1a3c4cf068d276e0d990ac932718044ed42bf857e264a522c5ef1ff916de2db8f4a947b133c59b4a1b943627dc50c8a0b195e28424f6c3450ead27a60998d88933317fc4cc41678bc6059a29dc5fb0a76129430b453b8bf614ea4eed1cb190631cc17a80df02ad276e15f8f46904716c41e9464d897e2d7209bc64d10460dac09b846a93771f2c1b88466896307b46d64443888612c24d1c897097a22ea48ac603093212e448a890b153e40aa4c8c4c11321266687a81112395265694181a09327113c8884969812a024413c44038202100a29dc2b70046034c09f853a90ab037c070859885470a8c42a443989923fac09c89da815310e405449198af23ab2344cf1d0a6a3aca2f6c4c11bdd17ae260910e892f12e42608958868f13444cc423f803608fc1508b0113260c541a38a99091f000c8964347862a385c24e89168543006c11f8347091e44044da823f0036123c8808347054217b43018bdc891f006c11f89dc868f0a842bd8347047e006c30d848f056e15bc30e85e7092e0b3c8bd81251cf61a244b7448f80062c2c2f5848f09a23cc224bc61b047e006c8a48a64868f0a841a3801b047e17b424b917b1fbd125e30e8c0a864f15bc30e87450ea23dc436686351cf20c9a1a3c01b047e0a843b58b0a85430a8400d823f220205ec24b42a1984a0adc0bd8347047e006c30e856f0c3615cc52f89a3108a0b3c3a38751024a1a4436687b50542063224bc9dd1bdd0d1e00d823f0c0627a447f81cd068e127457a84a31c7a0bfc0018e66847f24644b48919184a0adc167813b092e2654208889b05de3dbc3a39039157e16046d6823f17b60f0462644979232309415b82cf0276265430e80030822226c17784970e8e40e455f84fb0b0236b411f856b078234ea4cac995184a246415b82cf0276111c30080030822226c55f849d0c161d1c38e8c49068a367431686271b5a07b41d3c3a723d1265661289190006226c3ce8abf093a0d2483e4919923230940018def225a43fa48ccc25056e26ec00d856f0c3615c452f8b05132a24642f3849d059e049434449bb897e30942bb89b5800637ba2fac4910be9264625f89909247005c67c4903856e073a41bc201106d223e100888e8cab080432a464d8892193247dcdb9175d23562f890f68beb13042fa463f888e18fa3e6c0130f991a8e247849d124518ce0808632842726d44dd40b98d46084c8e280b8874f01341d348c7a3d628f4523474d8ba614a2372c0e32031137e2ec8c3b24e503fe07f827c893f3bc4779838b19f5006e00d8fff06e6127a25dc6010bbe1214171807a893f127c6d3801a893f00c400d82cf0b0a328c0fd9035074f36b469580cf04a90dce1b991da803744fc00d43738bb6141428384de8037006c3018c25056e4534167812f022e476c8fa835723c21f3442c401b8f76309415b8373059e04ec09980310c0605ec6a6885910021044900801a86e730941b191df00620adc30183730bfe140c38383a714f90dce2088363006205ec42287510d9a231c1b984bb13aa28c424f88cb12062b1446a4373918e05ec42287510d9a10440188373097712ec6f74373918e05ec612836323be0dbc1a28031056e200451883730dca419c42c46e5a0f61c1c1d34373908a1d343728e7b06e5231e0bd88450ea21b3420880310aa237bc4f690c7146112ee87f90cf09750dce47d857b147e29144638373147523ee5818afd15de0dcc47d4a7d94fa)) (q (ReplayFast.packedGroup 6 0x11f46e947aba4b245023d3c5d70b960bf46158b0107a91e462e987908c9b3ba480e451b898e04e43d9430795d6224c510851b03e20c1c4d4864d14f207d41b98b7c8c9b2c84917830713521e9c5be87b10bc62c8418686f30f5619323d3c3071352146c0f8889306e5146e28d89a9060f2c8418690c70d8e2de4267816f060d146e3d388930a3634845e9451b96fa146c3d8c57117011eae2648a21027210e43df8b4704d624d439187aa8a372df43d38b21112604e439d83450a36478c39247aba17601b468a47a794422c8453c8ac5054a1b1c3558ba117011e4610091da89bf137c08b47778be605023a4c4cd0972407a221c49108851cb6910815c826f04dc41946dd89a23cdc7d145db8bb2176c0914637811a2e2228cc5190c6e0e441c48cc48c6f395c1d18cc28c2f00645d285638b2601fc06881011fc6158a306c4c7038517d68f290368b6f080400d4235846a2cc42fa89f3046a2cc430b831b0b6e2cbc2a7860d0dba277459a461793e608d459885b7165e153c3068ef68b6f18344f98235166216dc54c8e8d1516083c18d8e9a8b6f2bc44f982351662293418982a50b6e2a2c5c78ac28b6f2bc44f982351662433c3648c87215616da306c2350f56027417e8b350006181c3a28f711662318c11a8b310beb162c59945e985fa02722dbd147166908d611a858905562cd42b7c17b0db90aae2fb8c870ac908f60bd8dec846b08d42b78c25166908d659982b70bfe2bc44f98c87166a05ec42285e70e8e1d4438e86cd047a2cbc7bf8795149a07c42c082cf09de0aac11a423d8bfe2bc44f985032392006c2a08a4d03e2082411e456f8bee159631d809d0c250aae56189332102430a11ac84f0a8208d443a87b513090a0e7778e9b1de233ec76f803705060e1411782aa8a7315f477583d2828b051403845199a0a332a22ac4d10c6d10ee4f08e91128108ce8d8843b047608cc74a443b99ea08c467043b7968e162c5a442dda19a141481783b6853b0a74937853d05ba073a219c061011e103c849442f8c5235b2200cced17650d0e71582311c350cfe263917d24c2112c5bf42bd82720af4263850f0c06406c02786030272309480d81f1056e3fac0fc873b19461f0c1a2917d091640b432585df09ee0d0a15ec2bd0bb213dc2e985db18263fac6f0887509161c541a2833f085e07c41a1c5190c150cfe287876317f90af6200845508760cfc1a18feb18260af4612434386b20d0a19fc40108aa10ec2198c03067e309221dc437182610ec03f864a88ab1004609857f08aa10047128c2488ab188c3258fcb0b6511262ca8548880315fc2638401222a10c461287c304361512218c091012e0ffa200c4490afe10cc6018c6108023fac3e14401931230921fccb79155a083c50b439d82c6332a111c22307060e7466143cb8ae2178c7bc8f870db20d140f88735156d0c961b18324872b07d44e8438b863601ea18fc8d7048a23da159c54f09f214e211cc5fd16dd08de11b89fd02f6390211bc8b5046e12944f984d109ba38fa11bce3d0c2e12442fc89f283d30dfc21841e5a0be411c23a84150fe2338a09bcde50bd1027617f809d0bee04dc2e9831b00f63af42a28423053a49ec601413785fe02742fb81e91d9a0acc17f81e9013a08dc8c485f70472015c09b8207063a07942a24239a4e611ac2ec860f071508de0e78bfc840708dc67a82391cfd07a617f809d0bee080c307831f07161764281850903d2015c1b889550ec507a60f4831e871717dc14383f8863f0acc04e81cf059d098e1528262846f08dc11d8cd4856741dc163809d05fe0acc01280d5043e1a7422e872d1e110ace16382c305fe02742fb820320ce04ec43442239c9e0e44660420385fe1a7404ec09d02fb175c6f38ba4813b02740be9189058e1f3442b91e082fb027406980d50632008c0ac80130102026c06481c902fa0bfc04e82c70406117439687cc84070bfc04e801301022d5406b80c9087e1c9c4088789109e214c40d85f50f6105f68298776813b0bfc101863b013a0b1c0be91631ec2084e263804e82fb0274160820305fe05f430681e900ae0cec5aa837083d333b45ae89da82fb027416382c119da0bfc10181e916aa497c3b3815902fa218c4ed81cd1f661c9c18d886f17b627dc8b08b031062156c79541e9813a33b458289da813b0bfc31d809d22c6019c09c8f61098e419c5bf41dd936e26b44d88b99135d02760f4809d0106477c06780cd02020c641ca409d83d20bfc31d82030446122c306809d05660c7c22d8453108248e45aa886f0852497c8ac815902f2073418d84dd13222cb418d8411039a30341e5821303b90c7e5ae81e88567027417f82230c1a07340f4863b04060b0c22e845f08aa177c5aa8c571082169491c859b048e368c3d38341143610043f589750a9a0c7a04ec2ff044618340e681e90c76080c2b7809d068a116c2298841247216dc2bf85b30b523f54327858905661d240ad8791077e23ec1c5888b160620c445487b90ac9222e0e69053111625242a6894a8b6f0274830925f063605640e6817d09ba2f241c585b70796291a2b7c45f0139088e0e682ff0c76080c2b78d3904462ebc5edd25f1a15088e2b78d3917b60bfc31d820304462ebe89187ca844721bc92f87670f4e05640be8223039a0c6c4fb8b2da2c22ebc581456f97b6) (ReplayFast.packedGroup 6 0x4a407383af00d104a675180131b3600e40068cdf172a3a744e790a90396195c1eb83db1d42001c74f812924a23a9a094c00d03ca38646e98bf5023204a20b0c0e707e22f4404b83391bb631da003c46d012e0034073800706fa0ebc1d58e9f19be3a8c75490a90812195c82383791a52108c0b08e18800f001c751841b01ef0fac39f8e18800f001c1818cde800f386423683391d3e03dc076800d0026366c01c80710cbe1bdc2048657208e0dd400580071ba611f4753809701ce0c64211816086333a7c20480611d563a6c00680131b3600e407680710cb6410c74984d50d85001e00680071f8210246718ea7177e450a181c0e700d103de2148e9f070e03dc4e742dd8026366c701818319be003474e8b951d463a7c82c832f21523aa432b904710f63aac2cd85a30b3e3d5a094c3df1d3a03b40098d9b1c06060c0868039001a039c216875f0252337a16bc0e72366488a130d08b22a62fba108cc59090e476a096ccdf24261964811812c83c306b4006905f0d1a1ab413f82d306323a6a0e5d0a901d22e4a0d0cb0d0a9e2c2a0cfc41d1f5238620ccc41d0605051e7de84e28227411c82f83750016051a03bcea5009b13ac751403d8f720282019c4eb1d4d004e0198ea500263a8c07384eb1c3242e47534037910e00f41ef89948067004c75180e708be3a7403b803307ae00dc3a18cde806f0134006803680ef004c751811307ae01da089c0131d46117c74e804d001a039c9078cdf006f00dc90986590da6068474f404d86fe3a7a019c03308be3a740098ea3001a039c251891307be356409c8d2a8067004c751846d009a00ca03bc45f00ee3a72026c4a908be3a74754804d00ef0f7c0e5404d801a05ec48d40339d3e117c74e845d00263a8c1bf800d01ce30a448384ab07be3564026928b016d004e00680e7002600cc74e807723663a9c089906920b236ea089cea71d3e3a941c0846f046a18fc70c4077806601dc750807306fa3a74198846d1b3a067c6ac803d07ba0d34368904724663a7a03bc0771d4a41a400680330026039c20d843f1d520b7425484a3077e05ec764891b126e12fc49284a90852134436e90fb0b12150c1834073801a137403940778026039c20d843f0066122c1dc90b11c3100ce1e681991d520eb466f837d00263a7c22f8ea508c23a840898ea721a6003461492330dc6197c03b8032822700342378113039738646ea8d58836f1bfc25041998026039c22f843f083e3aa43a585431a5205ec1834113871e0282060c38f08e6028610890a8802738640098a9f001a3eac039d1611d4d004e262800d0026117c1f58ea51d423e4475381131c0612b44858499091a24b46fc891c80271f0466f800d18523a742d28ea90fc22ba2006ce190182337c00680e705ae34ba006ce19039a030466f8ea9001a0e4474f400d8142060400680128067169474940139d52030470c85431a5227e400987e0801b01cc6ac80c119be00cc074800d1d4638642d1841f1d261cfc40d83d7172502860068ea31c32039c1d58ea9013610d40508161853e3a6a050c00d1d4610dc74e8e9f1d520df40c080731ab2030466f803301d23aac40e86db0dc6428c32f80a301423b941ee82570fc63a8416e83c3205d03060068ea3174e386406090b11b3503067528e1902c239246e940739c3201cc0cc8d9b0182337c0af8dd3001a413475140c19c3201cc0c881991b3606740068ea30b260ec4752816124ae374a039ce1901ce072c12e8cdf1c3206d46e9815f066a366a006ce19039a003470c80e70332366c0398cdf02be0b5c6e9407384ba003670c800d036e3a6a006c00d215a3862006c0e7001a3a743af8cdf00e60e8c754407384b606046ac80e7001a3a743af8cdf00663a4c0f08e7119e6030435c807283c3096c0c08d5901ce003474e875f19be3a4c02b82611d42025c19c881b0cb2428c5a981e11d1d098612d81811ab2039c0068e9d0ebe337c01983db080e00ea0f0c1e10aa5096e0e68e18807703b440180a2801b039c006837d072e020c66f400d9c320034009d0431d3500360068cdf1d26356441883df0cca1bd43958be51fe6095c12d8e710fd63aaa006cd5907be00f41308013002a01247388ea90a260d3c7498e7d17ca00ec332800d0da90d3e1a78e9e878b06040c186431c050d3e1ef803d1c320cbc23d834f1a521b4442690471d4e221c23a846d05332fd46e9426181ce3e720b8c3df0ccd040e12e8d5881fb411c4438e9e81ef40b475240e78fe203dc6ac87b51d463a7c20480fd01a2033c0648cdf1c321f9474980e707ae03f407b8d590f6a3a8c1ed8ea107be494474e40f781ee3862073c8110f6a3a8c07382d5103503f674f80cd019e03447538e190fb635641e28ea11066033406780d10f6a3a8c70c87db1ab2022407e8cdf00b6040c74988110816095c130825b1ce23a3c14c8eab09aa05c2205c0cd019e03443da8ea31c321f6c6ac80fd19be102c40880e710061caa1e2c7b51d4638640818e93019a033c06887db1ab203f466f840b10220ccc1ed884f247e1994330908f0d9e48cc26683c4909f033c12b826104b639c45f88e8e90671ed475180d107ae0f7c8428e9c9063196c40dcc711dc920463da8ea31d520e8c66f87f181fa38623e6c7cd19bd1fae14c8e8e8f9b3a7c3dcc3911d511ed60828e188f63))) (q (q (ReplayFast.packedGroup 6 0xf2020c425234d00fe6838e9a807b3a7c0038ea10666103c6e9800100660dec00f867d18d60f1c2c58eaa803f001c7508e9f1ba60004019923306fa0ccc207800f0026366c0858061011e0034073814919c63e6c1698ea71c063a6c1808e71007e007c1e386ed0c8a07645eb8e8e803f039c04987d7000e007a019c0131b36042c0038ea10666103c00680e70db61b7c6358fc1078e05246718f9b05a63a9c7018e9b01261f5c00fcbd720ad003e6e98e9f000e3a840098d9b001a337c01a800f0f9a00cc919400f99be00046e98e9f1c3211b423a8ea70372003c19b89ce801f004c6cd8035000e3a8474f840f001a067c75180f105aa01c2000c0131b36374c08580071d423a7c2078e19001a0f5c0008ea3001e3a741ee8d59003e337c82c80b51d4e06e40cc8041134e00ce36f86e31f82197c27291d4803f004c6cd810b000e3a842078e19001a01145dd801f1f6206047018ea5035a0e042398bef022619ca007cdd300023a8c1eb8e9f01ce003c6ac803319be0eb48d98ea7036238640198cdf0d363a9423980131b36001c750800d23aa1a143719233071a3aa2019c0071d42003401980c11d4900ce0038ea1001a0eac16b803c801f374c0008ea307ae001c7508e9f081e38640098d9b001a30a443787550322067470181ad001e3a4c8108cdf006a03bc0198ea507561cfc20f928b0a863aa408b826a80670e3c23980710226195a007c86f00a209cc1fd400187ae004c6cd810b000e3a8474f833300c23864047800d01ce0f6c1ec8d591d3a01447e28c77003e060470181ad006603c40798cdf1d261a6c13682711d4a3a3c7388473000207640074033835a004c6cd810b1d3e38640038ea1006619f4837904f086605cc13f84ad1d4e06e43ed84251d560a141448e9304da3a3a019c1ad0852004c6cd810b000e3a8474f840f00c23864047800d23aa338c2398ea71d4a06e434d8cdf139e00d403881e10cad001e70c80131b36001c74e8041006600340738c29018a356402d841b07de1cfc74f837d0762018466f8ea9009a09fc03b8eab0a8634a440e841703162f0c05e807480ef0fbc20d859f0b36463c40b407599be003484786e32126197c07780751d2621943f1404d80b6106c0628d5907de1cfc1be8e9f000e3a7404b80131b360034073825f10a20f2475388091c06374c23a810d009a338a02dcea31d3e00340038e9d01d2337c909865f0dee196c078805b01ee03146ac80fd1ba62fd403b81b5002a380c04580e5035e02ca072c409000e3a7404b80e7212609fc07284231d5618dc1428e8f03d23a4c1eb8c6481fb102407b80fd001a001c74e80e919be484c32b905f0cb603c402d80e719c63a9c696825f1c0609fc04581ad212503f60098d9b0212042c14c40f7800e3a7400680f70cae484c0748cde81ef11b400380fd1d3903a608180c58066004c6cd80c5174e0f1400540c581ee026466f80e919be11b40038e9d0066004c6cd800d1d3e41640a28657208e417c4d380c5101247543d840f7800e00cc0098d9b01ee380c0c1800b174e41640098033000e366c07b8e030306002c5d38cdf1d3a010400681cb07ae0b7207bc0071d3a004c6cd800d00ee374c08588911d4e3a7c4048ce308ea1a1437189a707063aa205acce308ea013634286e3134d001e01980131b3600340b08d59000e3a7c0268ea3001603b40c18e191c061a6c66f89cf028a195c03b8dd303ca02ce4488ea680ef04645fa404d8066106c1d580f6806700cc6ac804d008a02cc7538ea50026366c0738e9f08de01dc05a83d707de0fc47518e9d110e4a0c6e6407781663a9c7528e9f0026366c03b8e03021a00cc6ac800d030209840b08e9c809b02cc75380331ab23a941df8c2919be01340b880ef1d463a4c70c83ef10ca3a7c1c78129033a1692094c46f001a21bc11f8e9d036e422a059c0331ab2455c05980b101ce3864702825e8167004c6cd8ea5006635648ab83f11d3a01041f78ea307260f5c03b8e03021a00340738129016606045f786790dae0d442878bab002600cc6ac915707e23a740738d9b00ee380c08683d707de3a8c09480b3030200347528bef00820e4c33c86d7069a0cb404b81348253004c6cd800d008a04b203bc0331ab201dc7538129230901de095807682e3337c078804c825700cc6ac8d950253064470c40339c320efc019812902563a9a019c1711d3a0f3401941719d3e3a940c283031ba611cc1c0803702e10c0e00980e7036a01fc00a804b1866055a0c2ce9f1d4a004c6cd800d06fa00cc21483cd1d3a3aa40b88dd31f223a9c237908b0db61b7c811870118ce128470180030d4d05c674f832f0026366c01c800d184e042c2398171030a42440628010830b00e436d86d320460d345f784bf07c206147f04171a14e3f0c84540339d4a3a8c019812b88423efa094ccdf01d201367528ea1009a3a940098d9b19be00d400680e7083604a421f837d00e2195c82383cd1d4a3a748458e9e8253004c6cd8035001a039c1eb83ef07d6356474e839b039606040c18e191bbe380a01dc87d1c05002e75180ed0026366c01c800d02523a9401d8e9d072621e40b88665001604aa01dc1291d4a3a8c0098d9b00723a7c1c3840900760f5c1ed8ea124a23a8c0198ea482533a7c75180131b3600e420481291d3a0f7c1bf803a8253) (ReplayFast.packedGroup 6 0x85c2f385e111361bcc69284b9114508de10b81e90c0608dc3be88d101e2085c0f482370bc2226444e86f2846f16dc47885b7042e05ec2f082370de60c3447f42378b6e187c111d12d11fd085e2f3817b1d8107a6612825702161d147b881e903ca402a0f4c2570aea05ec0f485e1042e23bc25c86f30626239a10bc6bb0aea180c2f0830f19b61bcc48a84b90e6e1e4c46f858b125203c42ff82bd124d07a62f084cf119e23bc2ba830f03d21d1c37989151cf6383a0f4c5e70bc2042c30288df122a31d20f2c4cf0bc2227445188cf03ca23bc26085750e8e1bac08590b519b6237a0f2c8a3176e233a003c007121d072e186912c800f072c31d81e50b12001c2c081e90206178c2b8858b121a1a742d4848b11f210a410b85d30ff62b4c44f421783ca16240e5858b1d7a24320f4c00703ca162c8e4890c800f07942c481cb0c761e240f481030afa001a0f4c8c9025607d447c88e900ef15d403b4007a1c216ac2c5890d16b2193c52785f70a06001a0f2c1e511f223a418681030ae2178c48584b9099e18e20f2c1cb0256079446488f9006a321c46d41e5a39224342f788f923ce23a20e5c1cb122205ec3c4812b108a1d1c08b871d0206312493e83450a3623220e5c89f122205ec0f088f9108a179c3a886cd0396430c47441cb91f20c540bd82a5119216dc08185711a4904ae459812b1186309400181cb225904ae0e5812b117a178c46088bb0ae21ddc64388ae83c3078409681e5025622f42ab88450ea21b3445990c71161079646181e503c204b444b8df9055622e445f84c109a2123452241e583c203142f441e183c2230c4598897025622f42f18f4d116e15dc77e41e19346072c09588bd0c06309400188451bde1d3c2bb8717116e2a7c45c8d8d1c390756525877f0f0204e41608cd8839722cc18688b08257075409580c5117104ae0ea84d1025617dc45f81cb118104ae0ea812b1ff507563bd81d51b1a360c09680e7186d07564618c150e8e230c2f0877b0b6e03c444b88ad176e23020e5c63b025618442e690f90ede1c5c9128583025a22dc24684ec83730bf44ee41b7839a06d611180be8257321c2be846d091612a43e7812d025615940e685cd0a321e2c21485510e2106c67638526806b17cc01a403786fe00da0d7c4c71db106b624d91a4833f142c4c4419d804a248a08fc1bd023d018e21580628333161c1d24185889a12120c1c2b70ab905ce2ff87dc824346140904171840a370a0a2c4a313d500ce1878032825b04b40a241618c761a947b0809d185d04b608c8149025a458c67683d501860bf418d4149825a0464615814522c60c6c83190770185051609a810313e215dc4fd81190c7604b426d903b13f218341554135823204b4095c80f0256209a096c135138604b46158118826b10ec26789f4825b046409581cd046d04ae17e82c7013a04a68b3862b1ef5046645a89fd13c23e044e941138ae22f9a086c57d1b49042e001884482072b1c57a830d02062d0c24784d882072bd41868c87151e28f47fa40fd99da13ba07bcfe5086e16546168bf706a6300a026c04d12c903ce2b98f9881e315f426f40ef86d213143e1829a81d7433c18982650d8d03a62c9808323be100a039c31700e5039637382aa818b1294878404d8c760d8421b804c817f397472a83851995016e02d8a2a816b12a425180b5124a1e7c24580bf018a261c09c89310e76178c49688d70af21d2418788f6818b02d425480c501ca235c2ba893681cb031425480b5191624c42b88936818b02d425488ab09462494268848b01ca322c06240e5816a12a445584a3124a13443cf848b01ca039c062c9310bc60312073c1330276370c3dd40e5895202d445584a3124a134449684dd01ca178c49892250f76326c1a080bb00e2028c6be40e589ae23da062ca5b1209030627d8756817f02d425483631262178c1af891b0aee128c492848b1a6a1d2449640bd87ae0a8205ac17b0916182c25180b480d70d7c26284a3149604e418e8d990e2a28bc0359031182102d605a8d85123902d6929874481673c846f58d151af23c740608f28814f162c29b876d1de9028e78189368143174c628409396b216a203bc24504c501d6282852880e7130c2bd864880e3246c93288aa80c303e42d7405b872a2ac2028c17b0c9501362be915a808b04fc3fa403f86ee14d410b86e0807b3a3400040338a02162c019403b9e7632e201ac313054a42f2019c575048a0ad42b3401f801e0c1a009cfc70905003e9388ef6801b0d0c726400b81a606fc2ed802e800f033c14992848003004c12d8001000e40845d39260800f3a7c66f87b90026366c01a825b0302003c0038ea11d3e0ccc70c800d014202fc6ac9023032200ea000c00104b638640c0800b1ab206740c8837d139e425403e400184b638640c0800b1ab23a8c000803301e2007a019c0071d42003c74f92330dc6197c12d8e190302002c6ac80010026366c00691bd003f101466f400f88da01ca000ce9f1c32039c6e9800f000211d42398ea71d4a13840c0825d1ab22e9c0054001801e00040098d9b1ba6042c0038ea11d3e0ccc20780611c32023c0199233003e19f463590a3196a0f1c01e8ea7095a380c01f81810322356401c80a301d6029c3208e9304ae0754121828d1d1d00fe70c81b306fa219c0bc403d807e)) (q (ReplayFast.packedGroup 6 0x180406840d780ae18047ee80d182a205241718b00817f010415b82dd001602bc30084471f6e128c7878fdd02a2015c1aa8fbd11ca054c27140af894618042238d9d137a189c0298fb7015e2e8c24081851f8e391c3b083b4815f128c2238fdd11ca22340a88153028d002e005804105ba401c15b8601088e02bc03f8f0e815f08dc00582dd200e02bc0e6826b1c8102be2238601056e0b74020800b200e01fc78781cd20f62e8c7db904909ee07c467682c70dfa30cc245826b036a3984081878d1f6a2cf203fc26b00bb33b4325400b808207fc00580af00ba264c163804080bb0adc02e907b0c0201042238fb700fe02bc005815105f6131405f802308d230140de8b9f0b0e1fa457740bf8b0e131415b8131033102be02e807f0b0e131415b8883015710c42d2896880ff002c22382b700ba2234300804105ba0dc403f846902661604055407f888e0adc02e888d00160104300862d00fe04cc055cbd5058e034c4b4904105e501fe02e8601056e131c25b8447111a0b741b8800b20f613dc0208fb703e2020403f88831f7a032404d813f087e21b4081878d0f3a323203fc60102a20afc5a082fa8017111c300804100ba0adc446907b0016131403f862b0c5a14f416582e70ee63f1c8d985a880ff3edc02982c700fe255a005c2b700ba0104223800b08d227a4163807f827e0a4a005c05d0c0201042238fb705ba43f403f82b720f622341b885870016117c4f484850902391c218400b8082111c87e82b705960b9c3b9800b09c501fe3008041088e3edc16e90fd056e223406b80d101c23ef44f481d11d762f043df81be80bb0104223862719da0f5402e80ab058e11a202ec041088e189c67683d500ba0b1c170927908d1017602084470c4e0adc16e805d005633b41ea802d0ba618943008549027a3a14163827908d23e4c6508319052d0176223807f00ba02ae2e9860101a20c041ea844905c20b9c504407f8c4e111c234805d01a2483c8e1405d8c02473c6018d011d760a5c6768318808301044b5804100ba128c54f82b7088e01fc2318da906aa2e6c057907b015604642858f06815f180431283a71b5a1c1c126807b23fa0b8c24440ab953e0b7415b8601088e41ec2c082d680ff010402e8a9f0c02111c316862701fd01762518a9f05ba0adc300844722ea0b544de895122fa18b43138365057a33f444182d6808702ac9394041856e0b3c2c082b7194633f430084470086010402e901115e501760578601056e0bec021804119fa111c242829708ba07143178af303da41049264041856e010c83d80af00fe0a1416e90070c02142414b805d05f6010411b81cd04d639b470a8e551c4602fc72e87bd01b9017602182b720f614240168698808702bc03f828505a611b4336867f0cd6010c02e817f005a0cb48f48c5b0c62198c0a5810f0cfa19040eb81d90cde24cc338417f8c46111c181832f0f9201ec680804102fe0a02197c601052d0c0e1ea86010912174c30087c900f60b846838548850b1804223845f0909046622381331a2d02be67e82dd200e0adc300844702a2054c057845f00aa01fc0a4907b06760dc401781ed03d61e0c13d841910de1c9c3de811882930c6419c9240815f0b7480382370292189c1428017015e0e9a142c5d300fe0f5432582e723f209aa0a4c2370c02111c07f84c5202a0c0c03f8b9b039a0b9c14285a50fb206dc0a442858f7a0a1207fc0ff074d0c661ea864700f50c0e26280ae85bb0adc62582b70f2241ec2c2820119fa152a16bc50d174603fe00b84b080ff164c07f807e85ab0d544de4199888e11a405891890f7e21748cf90b3215a06641ff41bf82660afc0df8133207a0afa15ec15102660afc300844f230a1222150c9ef1dfa253a14dce67073a373a14cc9bf07a90a4e04d8ef6851b13e42a7891884ef1f0c8be41e783ce35cc13b40478cde011c2b1428b96d629f45ba42898c2e473a0eac289091605ec30181d50d4645ec4af85b7114232742ba8d3683ab1a8c2b8848b02f6242414588450e8e1c740ea428b8ae20a240bd8def11420c4472f42898c0612e48154285839a14640964273848e04aa01fc28b007d09c610082c884db129425485e884cb0c343a9403b807637020b1ce511982058c6e34263999a3dcc6e84261891a1d0211bcfeb0a35085e09f8f2883cb08dc10b826103ca226c31d8c87063631a47b041e583ca23c447a85710bc6085c64388d90be60504477426191ce2314095825f042e098446c90c109a212944764261990e085a0f2c26111d623d40f288ee84c33abc47982610bde23bc12f848b164d0986479858b11e9097e12f88c5025608dc10b900511ce0c6c1528ee70c9e42b4726425f846e085c12f862b200623bc267861106363ecc795425f842e08dc802831b18d24a2a12dc0b5054508de10b812b046e493c05a88f10a9e1a7447942378256085c003855501ca23ca111d27d0255085e47b806711e907a6001860683cb019c47b863b0ae6133c1e090fb11e619741a2924f1ef6001c1f188ec80cf07a40bd806703ca43aa033c0670ae205ec2db88f1108a1d4436690c711fd07a603385710c3a05ec0f48837044507a610b81e900ce15c411b860311a23344469858b0add08de2b98571119616dc48b4067842e08dc38e817b04b61e540f884fb0a2a0d14033425b82f6) (ReplayFast.packedGroup 6 0x21c61280d70316023c046856d0b12037407f8747021503fe044808b011a03b635d8441104903760438ce51849035e047808d1c5902f60858be317bd022604481f1010e210c06b874720722f7c00d883e811302f43d680870c06023c044808d108605ec06e883f01ae1d1c81c801b0b6e045c8ec8d691db638b45c681b10315035e06b878481bb1e546118bde817b021c06e883f003616dc0f887fd062e130405e80870bc20224046908c81bb021c0458089184a0adc08587470d2203b406e81f1059e0494260818681db021c612810b0e8e1a4404580890c3a186c0c440dd810e309408587470d761c743ea85590116023428b85c510320c4418540d7810e12746db860b0006203205ec5751085021e043808b011e035c3db8c1b0e1a1b0405e40d781ae0c4418a881881af1304045808f0112035c41e8c1b0e1a1a540c440d797c2037434740d18bc639da05fc441105502f6043808b011a1ea422087ac810f021c424808b011a047c4174087817a0bf405e80870116023c0448d710232382205ec0870636022c04780891c1635d40c88e44810f035c04580bd0996021c05f87fd103220341878c5518023fba05fc087017a132c06b808b011e023406880bf0882468435f85bf0be61c2c25a881481a3022c04680d10ff1021e07680bd17fe17ec3188087011602248a8812f05fa0adc6158d410b621f1c13740ed817a2ffc07640bd811a02f408780ff0112359c0c88e28821f035c045808d021e1ff43fc811fa4621102087c10f0316047c26886e7103d047e087818b0116023418783090d761b1c35e8735011e023408f85750ad615a427b85891d79047e8638842823306548a8410f81fe043c0ca80bd032202348a8831b1c4d043e07f80bd021e02240468d61063606f46488d5f191e30f2087c10f0116023426885ef103e364c41c410f817a043c0468ed10a5e3b52087c0bd01fe043c0ca91510635043e044808d1ac614d46ab8bc51ac102f605e80ff81ae03b4128825301c63b8a076c08d0116381c643831a81af035c076808f01122cfc5dc928b0326353a076c0ff01ae416c044808d176203b42e0831b023e0d9c2fd882281db035c07640ff9dd230d405e80d7011602246a140ed811202346b040d781ae18c431d8f6081bb022c04690b501ba20f4220882081bb1c0c045808f1835035e0cb928b011e0224046863101ae2ec405e8bb881af18c48e880b1205243448e9825500f6038c1e840d18fee17cc8d040bf9032202c86087d0817b3c1432640af990e0c1c92581cd00063902056c1d51e15008e011802b1d163662052cc87060d01f600581b880d7002c09c84ab1881012e2bc82570c06012c03e800302161d1c38e80a5098e143c09c901b03e2366434b851d015a0d143c0806b1925029602584c704ae143c3018139009e406a03ec04b04ae180c029c2ff185d012e61285790bce000c12b8411179a012c029893f1efe25fa029cc2502161d147b8804b00a624f4037ce7b09d2402a029cc2502161d4436685e700962b147bf8970809730942bc8317000617b2021c043184a000c2bb85e7097e10445e6404389a6010c4ad8a430096431c51a404b8bc21b1c9448a74808715ec1eb910109a602f40f885e10c421b34021897d219e2522021c5e104d2010c58984711579010e15290c713b100a62458029002a04cc53283630ee9010602080190399010600582ff0086010400c801300163024025806f0206260c0298c250aee398a037c0132216352412b806f083610fc0808e1080df11b40378e3a809701046a480430026002c23682571c72012c71d83db00a601be71b83871752211c71e404b8026002c0254053984a2caa021c46d0016004c00c82ff039a362c0208d491c6e010c71c83330072095c0298e3b01da0f6c0528665211e1e841688f4080a70bfc0e6804ba2b22e1c41d4043801600640e682ff008238dc6a4801308da010c015925f205e38d401b8e3a8087002c0098019039a0bfc0208e371a92111c236804b08d238d401b8e3b07da0404021404b8ece20d41e6804b1e821362020c0191776004c00580411baa34ac6ee80cd00a61724037878f09b101be22f882d19fe001a029c00b05fd010600582ff0032004c0058bbb039a0104021ce1109b101060e68bbb24be21bc5e880cd1fc6055433d849f000d006609c8019098e1a9400582ff183246341d082ca803304e400586a70026006426380430082161c05887bf034e2e746f183668087131c8b38013022d0106005831b098e459c17f844724e60604009825706e2010c87e804b034e35bc6c88cf302ba01bc67d4019898e459c61282ff088e49cc1a286a700321bf41ae8ec9008206a460b8b9d0e7e06cc03e8321093e1362020c0990322164c33d8007123624c425f85e3085a34d41f4401380260d94251800b088e25ac02080230192034c7ce815500a6032406981c90046055417f882d184a1e7a020c041001607e4009835515e6194c8b282fe80a717e424240138946002c12b8d9d137a0514315804100a602bc17f8e8d00260c6c14140138ec2496c0094053801626f46ce862b008202bc17f81ab00a607e418d8df50526255a057c2c70c2901068b2800b05fe128c0c182c88017111c30082b705ba01040058a9f094602bc1aa80bf0ba6109c1e9807b01ae180464185a100ae)))) (q (q (q (ReplayFast.packedGroup 6 0x8401290091c22015609c81cc804b33b45cd40218042477c02a85ff004a015c1738ee080af0adc1ea888508b24022012c0550bfe477c15b819f004a0f54043809b0592025c0118d0c804b015402b80250156015401082e723f2009422f85d30bb217fc048402580aa0084173854323f20cf42e98057033e17fc8ef82b70e4e167c012805901ad024615b808a810f3c04684838f1e16117c16540578bfe477c15b82fd1f4e0f5429d84531a3e177a02ac05723be0084643808704d604e40108c8708be0adc02a860105d6340a02ac1cd08b2477c22f87270c96177c7238ecf00a9021e088845f0e4e11641b4915902ae18047c7848080af477c01082b7190e021c08b80910596321c74482eb03fa147c02b8c87022e07348ef82b7010a047443187df01a6011490082df1ccd02460e682b7059a006c17182e7176a14643de886f1a96253a043c02120120bac8ef8c8704d6192c15b80870016111c045d173059d021e0dd8087098e495a043c26b23be12ac393808700ab1dd4733402580ae3512010c025015a0bf48ef82b7004217fc0cf80550c960cec02c82cf23be2ff422f8af3012a024406480d323c2072412c829b0ef9016619d91c920364424579858719f90156010819f004a02b417e91df056e026c02c901b00aa01ec22f8727026611644378b291a2d01ee15b8bfc80b3026c02c80550042067c01291df056e44fc03d845f0e4e254c099845916b2442c3418d1680f708742284021804a0adc010845f059d008601280ad05fa477c15b872700f60b94170802117fa04fc2ec85d3067a0b3c02a813315e607b442c833d10de477c135910907ea09ec0e6829b172e09ca010cbfd10de477c1e680210bbe1164167407b804a02b417e82b700f60bec2e68bfd23b6477c13581cd011501ee02c91df0e4e02b415b82e901aa08840f584590bbe0f3403d40d5815a016417482b701aa038c10c9279012f0cec579405980b2009605682fd058e009430085ff012e12ac13591df01161c9c7c88775145a45846984097815a0bf40128601058e477c08b84ab039a1bec045800300c500960568097004a14840fe851f00ae0adc1ae80dd05f631cc06a80e30f8621aa06ec1fd058e0bf415b813f1bae1f0c09185df09be36e2012c0ad05fa025c02b91df056e01fc19d8371004a0fac39384530ec602ae00584aa804b0adc04b80ad05fa01fc02b833b06e209ac16391df004a0c74655876308a6111c39383f707ea2e142cf84c50b4a1dd47768a2d1dba10346998ec3031e3602012c2b700fe015c19d8371098a009400581f9095632da04bc0dd015a015c16382fd056e0094055800b03f202f404b8339095626ea055c057033e081a04bc0ad01ba009402b82c723be0adc0fc809724be218c444862700f60084170903119021b948418549053e068a04bc2b7017a0bf400584ab0f95009602b8025012e04fc8bb820700f613142c380aa81bb02b417e82b70a3e07f4290820123f214fc1708eaf1f7201ec3348561024e05cc3fa8493042d02b615b80ad0bfe43d417a813f0592086c2ff91df07aa0adc5e582b70cd2008a056d1df056e03b417a8c3905e217ec947805718e6077c4e280d5019e038c075831d01ba00ac2a98e05095620b40318003015903b615b80ed0bf60bdc6418c2a81db0adc16482b719060bdc300805723be271409f8c810dca03ac5cb87e1025603b40fe80dd0056154c3ad882d08be19ea076c26b1c82492c3ad40eba3be09c41358f011a120e3c52940dd86da10fa06bc98b23c23c22065cd2703cd02fe0fd857d03de3a1415785aa817b328c3e140a3814608bc11d8ec2814737f47764087820a3e82038c9cd141a017e0a1865109a2171c23c403999160c9401c8b83095d00e60738363064a322c287837d186e137488b91a3019607f410287c3181e1c54316862b017641b418385ef244a0d5c1a08109076644a401c8ec50b121e8c3574039810e2ef45e78c3118da31e477f803900be082c19883dd0c79018e03881e5120a018c05185f51249028e00589b280e3241409581e511ae01c449881f5014501c603888d7120a0794095803103e2028e03b893680e3241409588d7054a246c2bd806300e203ac18f8936811b0c4c146406b862e0a32031c79f027203c403182b901460b2c17f806b0272018c05189050f3e03c4498812b000e156c46b808d0e4a088c49b40638f3e03c449881390256246c2bb8063000e0d242ad901b03e234d425f8fba80c71e7c078808f00c5028e05a8cdc811f292c3bf82c1011d018e46b8063061e0792031c0870256246c25f8931126e13ec2b885e30f361b6437587210dde1cd438180bd11ae07d481f875712220d141a580b50f0224b40518bf9115601c47c180f318360f942228241048605b403140bd926224dc48d85710bc612fc3758703008224942688ceb1259023e6518bfd03f2096a046c6cd158a0792045c29b1cce3974003838f199502261a28236810f023c0438c25017a022c0468089010e02fc612408f810e0224612808f0116023405fc10b0e8e1aec05f408f810e309404787332156042a047c0870112309406b818b0116023406e808f021603b43a3408f810e3094281913f03ee021c0bd808f011a412c29c8eda81bb021c61280d7031603742de85c503d21d1c35d8eaf011202347b2882481bb) (ReplayFast.packedGroup 6 0x153c27c80ad0c3a17bc3988e750782031c8b18a88814f153c053404780fe14b4051812d0122032c31d8a93041e011c7b040ad825a0294549858b0a02028c04a807f0066040c546854f09ce0f041e58a88814b024429680a3019604b410780a5000102ae57c8ff5099e2cea052c0a300fe00642f440a380fe00cc09680950206028c0468005144a153c0538a548147025c0818a3b012a04b43bc828c812f00cc03f4095896e01fc04a8097000a2894050c31b0c7621042eb80c31946158a04bc2d3096e024403f863b02fa18ba04ac095025a01fc01981031a8e00145404095825a01fc04a8033020502566bd81150e361acc7e68ab48127184430c85f90bd1024603f8091190e0c6c03f8c870c5a18948af8629038605842f48dd8812318b4312912500fd021e0028c2480ff0014612807f14ae001406d84d880ff00140968afb152a433c36386bb1596336c5a4407b88ba19ea026c57d20da0132037c3e7178d018606d830713822744621858b1445013608b8005136500ce31d8c87021a01842be803301be215403d4033806618ec2be82a88067321c03780610c9e0a4431d86030afa143c019852b0cba1a840d585a700fe0df4209804d00ae025c0438975166e0242043c0871d6a14cc796407f8afa00cc291850500de0184527863b0cba42fc2e68613012633c4295864f052206ac85681070bd20f5c264846d02422b8c72580a11c8500ce03780610c9e0a44527863b0afa49e408680a30066307404a807e8067028c03780610c9e0a4452792790c7600cc03fc547020d00ce31d806f00c2478405180a50c9e0a440869021215a104c0b883ab02b6184437d825f240a04ac0b58137006a01fc466803311b902960fe8e988147043403780610b4e4382050ce4518de37ea04bcf1f1e36021c4ba40958c7615f429583ab217d02466bb8d1302ea3caa037c57d0c7616cc2d5841f00de307434e90f10c2218642e685fb0a461eac163809d204236d48d3885502b6074437d8233025501be2be863b0b662e9c2d58c870f5601bc0488093075602741b4845f104e0fcc8ac815b0fc219ec0f040938c7615f40508522812315f431d806f0b56321c2d9841f094e0c6c1448c5080df12942be863b0b56321c3d585b3174e043403787e1013a36d442a81d280df018431d857d0b56321c08684b70b662e9c2458429083e180c287812b00de0df46da8759075614ac2918c4f0b9a21542cc861302b6074413f81dd058e414c65d855f17d21ba435882ad062613d2037cc870c4e2e9c0b0813508b606da030c585188a18ec2c28503017e01bc7ff820106e63dd40308f6280df18ec05f85d30b0a3dd442083fd1ec50186437806117a100d601a806f16d2161443982010b6e0c1c4478c8b00b2317c2f48e8a80df01bc2b88b6c80df2c342f18093190e02441838ad50e8a42ac1868f7100de1922049caa3161a178c56a8b63061a1dda048c10b014900d60488a6701262da42bc85e3161a0c4c6438a0d15460a9486780351f161b1c2c480950ab608d47f284bf1695025638e8a6701262da493e8b6c81230c1c0498b6914ce024440390ae8127299c4908093060e1a7c048409392422c345338313141a0a9419586c90d961a1c38b924f046a05a40d6812519362d2a048ca0d161a2b1456a408794a21a2203fcad7154a2c3c3548b6c80f7024c2d5405986ba01d202bc86501f231dc29540278afa149424386330421009628192250009001e33d8062800b008401280270402040c2f18005190e33b400381cd0156015c0018afb131e2d2418a84c10ae21d4a02bce411996399c16381651b2d009e01080050f4a321c01281f1025a073401380bb13aa260c4da8afb131e2cac52b8bad159d009e0028027004a07f4102835b00ae026c077405798f60b1c64d4027990e00940f8802102061e1c013823d198e0084096810b047a1d4427d86cd219e2952013c08702590016643802519da015c03f8c87022e009c012807b004a00840968ced0fc20b1c0038059000a0b8c119407f990e045c135807f013621d42ec8c87022e009c012807b004a01648be407f990e045c13585ff004e009403d8541098e167203dc5cb0ba6151403f4027804a33b4013807b07a9009e0108c87022e040c048802519da015c04d805903be07fc09c8276804b0adc04a8c2b059e41dc0138097022e009204bc0950b02009c15b82cf20ee30ac010812d010a1a640fd802584d60092042c1cd0f7901ee62e80c2804f02542c08cfd00420adc1679077025a01ec0e680850f7a009c10d8af28123008400380910259025604a8021025a30ac00380a3227e040c048c0910006025a051c021025a0adc1679077048e30ac00385a704560edc001801b012e040a04ac2b7059e41dc6158b9b004204b417080a315f6295c15280950122040c2be913f051d028e010801b0206000c00380978ef2012c6b58a3a812b080c77340919b42021e57d8b4914ae01dc56540578042001c325812d00b2015c7f6877480b312ac300844700163724766917280af34cc78582c7231228b473382e7173a305c43b80a2804b008400382b7059e30ac164812d001604e42558775039a08a4173829a80430084012805719da0e6202bc025004219dc69c4025804a0bf401082b7095637240e68057059e41dc0da4057895633b46e481b6804b)) (q (ReplayFast.packedGroup 6 0x86010803100da29fa010c023190e00c401089c9144e07d403b8aaa80db321c01140218022008c010804b008d0086018837d0042237c018837d0042008c18d89c9061a0044036849b218e1b1c0b38a970992161c074807f19f6183c688407f89920264124404b827212a40d7844b22f900c60118011006218ec7b0802305a60e2c1df862700fe00c40088a15009615c481d8a1281331c8c061407f80621604169807f0a5a032c2a7820f06363aca03fc02305a600c403f85810c7612dc3848bf3014101fe04c8b770ae2178c1328adc80974a2c03f80f70095026604f80228063008c01889b914de029c04f8a6c8063008c0088031219e1b1c3559065013204e4617826d193d00c60188023002204e461786a514021e642f4409fa19209b434e403180460044352803080f7178c3cb40318be6178c01883130af202448c8909e8063233c53182a709223ff2011c023184a008c2f3807b0062027c7bf8023017e04aa04fc011013e0c9408b409f8062095c011809f021500c6018807b004600442db8005015a02fc3c9808e815b008c56d80c9124d00c65198031148101ee03d802302161d443668b1715be29bc5628a14813f1d4436680c680f7004400c802302161d147b8903716c900c601180030395008e011911900f629c4570830f00622dd450b81f500462d5c2bb85e30db21c842c88b7b048a36f45f583dd04cd0256002809c80f7004400c8b6715c22c64186802316ae00c45ba85770bc6446446a4031910203c4008402395c200442648023155a2c640188a7101621fbc0b58fe680632b8458c8023155a00c466d8b7a80631aec36390cf142d008e58c8ae1002200144b585f516cd00460188023002201ae2fb8bf28023025406d807b0062008c00880d501ba173c2f29075015a037c2f1806b13ce154491a406b81aa004406d8095006203742f280230b9e41d403d80ad01be01ac58a8a6d079e0242035c0d50022036c04a803101ba179401185cf20ea01ec05680df095208342a7806b150a2bfc520915d041e027c6aa8d271ab901ae008807b015a025406d80e5144e24ec03540e58bc601ec06a8115092e1d4a06fca1116262dcc5548b51041e1ebc2dd82d881bb00c45f9802281b700c44bd80db190e258206dc94700f62564008899b0046430408a84cb133a23941a3407b80f600c47a68022812b321c018407b8062008c00880d500f628444cd8c87155217cc04a8b73041e2c4c16c82b515b5025658992491d7e3a443628b6109963dc425390e31df501ee4c88031004618ec2f187d3095201ec2148031004603548b28fe10ea6449a03dc5810b660ac48c0404b8b02321c31d8c570bae0e2c65191550e0e3d5c1588eb88063012c58c804b00222dd44cf8b7b0ae2178c77e4023809600140118a1705fe025a011c047002201ec04d80230ab615545b980312191008e0118011137228444f385790bc617ac3ae407b8c763dec2f48c7a8047011c0088023124e04ac2ad863b1ef613748b085e91e19008e07e8005002218ec2c08f7b012617a42b280230e12073403d40318bee0014136809d0252025416189e8804709b425281590576008c83340118caa012c06a803314e2267c50b911701b6011c0028aad163217cc86090cf1d7e13548d186c70d921b2c35b87170022012c0198eaf187e00c416383f900790046355869114e20a945ab809f1d0206b469e818d0b7607cc00882da81b7012c019803881af15f44b2843701b9012e06b80db0afe309400284370096006c06ecec706c2066c217915a8097309408587510d9a035c063804b1466431c52040c794222b6c0638a6a81b7264406d80d51409036e06b80db159a15ec51940db81b63092028c05118a1036e08587510d9a035c86388c681af309406b80d5091d035e085874f0e2e002c4bd88fd19d22c2206acc4d1a75032605f8f811625031e5628b12817f15c405f80c701923e044bd40c982f6179c30387470e3a1e540f88a4b010d031e2f3817b0c0e1d1c38e879503e215c404380c7149608fa063c5e702f6181c3a3871d0f2a13ec81c80c7022628cc8ae8d5b13ad031e4b680bf8bce05ec30387470e3a1e540f88c47068a021c2f08181047e02fc25b8def24860c5455d40bf886e0bb48b840bb808625da056ce6f0de215e452c40ab85162692052c03900090186002806113dd028e42580a3125e260488280ab160e13141af8a9f162238bc04c80a514921ecc0928063100a33a2052c0ab160e2a7c58880a3130200e458f85e30af23df438980a48157028c4c08039163e178c4f780ab149207d468e8245164502ae01c8b1f014624bc0b387131302004c58880a599d2018a051c96b16221dfc52582c10272131c42580a303f206bc04780bd233e16340b584431631028e0518a4b0272131c01c804e814725ac588813900722c7c2f1843919ba2c94524848b163215e43a4409780c6011c00282d100da0c6c67d40958baa2e441c54047800a011a03fc38b0c2e1824601404780fe03940238a9115ee025c08185e30be6028c04a830d1591028e0238571168902560238141167102462f18d64808f025404886c7008e26349248af8812b02443b4858b18c50246023879d00fe00cc08185e3000a0254379857101562a4a023c005014a2a34267807f0122028c0528a8d008e162c09680330206) (ReplayFast.packedGroup 6 0xac056406b99d2018a015c0b50bea0282012c06b016e037c057806b016e02a4063802b004a011a057c06b016e02a405880c7098602bc023802b816a00e40158003054a343a058c07700d602c405b40df80ee02c605880b501be3a42057c0b5062610b427a406b815202bc078800301d2178c00880a1097201aa058c005016101ae05a83130de61b1c562802a8007000c03540a58006029204bc003012d018600180608147000c0514039800600e207cc003237d001e001800680c7000c03140f780060a8202dc00300b5007e001801e808b000c02240f580060c1a079c0030b7103be0018efe81db000c76440eb800624ba074c00322d9039e00187a281cb000c5ad40df80063ada06ec003222d036e0018ad881b3000c56040d780062a7206ac00314c103260018b4e818f000c5af40c380062c1a05fc003129d02f600189968177000c4ae40b7800626aa05ac003164502c60018ab2815f000c44a40ad80062dc2055c003149102a60018a7a8143000c576409d80062b4204cc003147102260018972810f000c4ef407f8006281a033c00314d1015e0018a0e80a3000c4e04043800627ba01fc00313a100ae0018a228053153402340258006126c031401b9c1a3cac2568f208007000c2be8c25000616dc00d862b096e009401489b50b6e02842084029984a042c46385e7064d00962db80870992035a00dc0030b6e021c01280d7004a000c00d81fd007e16dc0438029005610442db8c2502161d4436689b5118e28c40218f81119500ae4308088804b309415b8003003607f401f85b700ce009407a8215137e1d840d281a9019a320401582c705f10096028912f00ce3094001801b0b6e021c0b8843d025e009484385ad00ae069a028d12f00ce000c2db801b007e021c05b817100a232fc097885f02ee0742033c0030036021c1b080a90ec237cc04340438086433c51b404382f62b1460340038086000c0bd88450ea21b3457290c71639010e021801102f6133c7438066808705ec021800312de000c0e5897c80873094008810b0e9e1c5c414848b1fda0752014c0430b6e02844a6808700ee02842a8817b0b6e006c3018def108a20043a780e702e21c5c61b802912862fec00840438006180c043807714060264021804100fd02660438077000627643f3806508ae02d2044c0e706c6303a01fc2050035000e612800302161d1c38e809d007e08fc0f887952156004405585e1157e036201fc08903e200fa044c0ab184a042c04c87470e3a000c2bb80890a3900fe2c78c25015615dc04e80990006042c00587470e3a021c15b80b1047e07c428b869309ee00fc80480af0bfe02b44cc403f813202ac2bb800302161d1c38e80870162027411f81f10a3a0d140e6851709fa13fc27b869306fa0adc3a286f91ee2002c16982c7143e119c0a686270022122c2ef85ff05d200d44ba8e2121ca00fc23b40b1898e292c50f924a815b0a642ef40ab82f621143a28f710e8e1c7404e850f0c06026402080ab206e2d32055cc490f2a0d140f88237047d029e82a825d04f9026604e80110a1e297c612810b215602642f08b8a809f131c5fe8139009d027603b80868133143c04380770176292c09c821280ff1dac505406b963e01fc03589a4805b00b40ce407f80fe004425e818124763a44558800500ee2d6c02080aa80ff004425e831524760262035c06b003201fa035c06b14ed026619487530b6a1b1203fcb6b09a240dc3b8876f0d9a1c5c49884911fd101ce36386c50e0a3dc4800406582721e04032917d067e34642cb81c680d72b9c58f8257143a0a9486784550d8e2dac35d807300fe21fc4d2896b00d630ba03fc25722d901ce58f85bb0f8a3d92036c06d000901ae00282fe804302c403b81390042327a01ec03d05de01cc6438033161601ac03f831b09ba449c795406b814e00f603980ad017a01ac04c8b0b0bc601cc2f9803d006a0aac5878fe50ae216243b2403d93ca083c29682d3017a00f403b809c817b02645858afd0aee01ac2f18073190e279454186d90e522c3c04f8035034214da056cc87150501ae03584bf15f901ae03b8047096e01cc31d809916160df464382ab0bd2279418d8a83006a2ae46298fcd1f2e1ad40358a3e813300cc039c073162101ae38e81f51af601ac01a407380e602645854073814201ca053ca3f061e2ae2050c325010d026603980871496279403b817b03e2211457e87470aee01ac7e4803480ff01fc0bd804b162101fe739804680d71c7403f855b0ab2011c0358b1080e7021c4bc8077047e2bf4612810b0e8e1c74855800303e217840398a3f0b6e2c2c03fc795161d01f617f81cd1c7d01de21b84f080db12a48b5807c806343f43b140238bba02f2010c01909550046011803300ee00840188047002210b457f4011804618ec018806d002215fc18d84c91f0a03a4061407780422c4c03b8099068a01fa04cc06d00422a1447e8031008e279c011863b00ee2c240a184950022131c1d48a4101fa3d84438866a80ff00c401180110bd21ffa03bc0230d4a0042018c02322ca008447e80211612008c6438021150a1fb455d4021804601dc010806d00622aa450880110d4a012c79790c114d501de011801100ee30bc35285e880ef008403680310022008c26386a5027203f42f488710e5a249a018c0330045))) (q (q (ReplayFast.packedGroup 6 0x2ea015c0770056037c0808077000602dc017800700ad00be06e8710805701dc00380050636025477b4027800e12ac6e2401f800e23540644019807201dc52581af0efe0b0402740138ae60082005c0030ae20082003c0c50016001c00c89b2800f00dc26280c5005e001c009802704d617f4001800b088e0bfc18d8c5300623a0c2898eef0056007c07e902d19f500de00580c50026001c0138041000602dc0298036807f0304010403780be01fa017c013018a001c0018027016e00dc03f80ad005e01442f18fed017e03cc6d54037818a004c00584471df2405409c8042805f031400380130016111c00c804100864052013c0c5004e00640058c7e804f031400582ff185e31fa00fc0c500160bfc02240078afa00dc61f8013018a002c2238007227a1974234804901c60384113832305fe007a003c013018a002c013836f022e02040034027805e03140238013006e30fc005847f02aa046c167851f024e188c02e8027005600fa017c04706de15f49018013018a002c22380d301c2012c23f81c1029e473c42c802f23b6078c2ef404b819a01a408b8006808f004c062800b008d012631590bf170e041c2cc8d7e808f045c021c2ff009100de00980c50016111c01b8043022e011c22f82c7009307347208e3d005603a40244047822e011c23140438272010c00980c50016012c83b8006809715f402c80c51a7e02c4579404785fe073471a8e37008e03fc02490691979012617f81cd1c75011618d8ef28087002c06282ff0592010c0058c851255010e68d800b190a00dc22384630092152c8cd40378016111c316846108ba010c01b8d9f00ea141c6428af2806f189c1628013018a00da021c0c5002611746d984610c5a14a422e84c7058e0b440e68042806f0b1c04b8060802700e401b8045006e002c0e78013059e36645534037818a004c2518fed01ce03142518fed01ba000c07a84f90bc601dc00980e5001601340f8805b0c42192438786950e321c7c38b80371b0e002404d84a31fda004c03b80c500c6165c02582ce80c7128c7f6801300ee0314619804b824a012a01bc0c509463fb406e85ef002601dc236834518660044092804b03ea083c05d82b3184200dc0c6404b81ba012c05f404d818a128c7f680dd000603d427c8077002603944f680c509463fb406e800301ea13e42f180770026039461981250c42323434a854f1dae012e077818c808b128c00584470471002e0058045249e0012024c6250e990116052800b8c02002c223804d0276018c001800b000a25ac2238601009a04ec03180e7088e002c30082b7009a001409d81330092128c031807701ca0084022804b11ca22248ab84bb1735012e07a85e312d60374375872f0c921c640258d9d068a00240288c1f010d01263b182c700920f52031c7a70ec630aa026c6010016111c15b800522ea26f4313808a8097131c07a8011009a012c00886270c5618b45c280c3017a133c863816f00e5013607585770bc617bc0a0404b81ea131404384b701b2023404c808901d6178c287809d0aee1c3c38b804100d6036a021c82d00c500fe34081010d1500a6015809f0051001e03181cd05fe20b422f8006805700a404d83452042012c001803f00ee0eac1b28355086a010c06e802b009a07c401080ed09f603ac3ab404d8b0221bc3f9827d08c23d242d2402b805200fc04d804b07560d94481806f033e00ac81082ff009901be1b28df717b1013618d807903be0072015c0030056017c021c09b0546292c048819f050d00fe0258003013602dc026800300fe15dc02185e3000a00fc043830d0eee0042026c0030bc60d141ac836b004215c44098005007e01340f88beb0e363dc49048010809b2ff407b404b809a00a601480f50136012c03b83ab06c6000c2a7802b00ca017e2bb85e301ed012e07a826b018e0182014c345009618ec8918029075601bc08181051d7e017c048812b0a9e229a082c4d1086e18ec7bd8091039a04242a7812b13c624fc2488577020a33a2084c1cd05a6240424881431b96498c73241058e7a3962081c06f005218ec8918f7b006a18ec7bd803d0a9e10dc2f189ff0aee3bf4048894480df012c31d8f7b224600a4019806f123e23fc75f88a5012304e4669406f809618ec7bd842900be00d4037801080bf124402f4029809618ec7bd8429015e02440828029006a02d408141058c763dec0198a0b016a3dec505810389a240dc3b7871709e5024631d8f7b00660b4c06380b7006a13445d28b1b1d7e43044d08f6114e5012e643863b22463dec019804b0206024421b83ab17e610f43a585cb021204140e68f6110b50426470854f025504162488e590a5e14cc734829d1c3d02464e3854f1541012e2148c870c7600cc7bd8aaf006a040c21b8a9b0aee12fc54389cd0bc6238c24880910e8228a402589628207040c01480c71395040e4e680b7155d011e1bf804682030e2402340ff870a011a07ec3a3008d03c61c8804681d30e7c02340df871a011a063c555008d02de2ad8046816b123402340498b960122032c95f00c9023e7f5808e81633ffc0224039a49e00e2024c049160102be5d381010e86408423540ad8692011a054c727008d02862168046805701dc03f402584c2011a010c0250caa00ac063802101be02da010c021004900ae01283d70082) (ReplayFast.packedGroup 5 0xc6c5ce8e32801b3bdc104822d0462007474181ab1dbd002e8648002800b0b440018593000a0c6c04a8ced080241dc04080831bd2354c2e185f9002e005406780cd043e05e416785dd04ea093c6a58cef001a24e2004c0030c56024c001862d0c5600242d986110b9e36bc7e583ba8013000c3158619000e184404a80af0bee1314263800b0172073400884dd0bf600241dc400b8006131c0e680070022137431586110bf617442e78619098a18b40058461012a0b3c66780130776002601483cd063600240dd801a802703ec5dd83ba8017118c80a84672112002c00980030d3a02bc00c8ddd0c5a001c03682c714ba032c0e68cb10b4602140958c970536098c0b1803b0a2614c450c40198066000a005c4630016004e001862b0c31002e00582c708cd002e231862d08ce002c05383bc801741dc0544009853602ca001c007000600247ff8039111e317c04a82708013000c0048039014a001c17f8775004d002600180390031000e00180130006002c01040038016004400f80030bc6001c00480dd01d63ce401780da80133fac0038011099e1374263801f004a002409c823700ca023c1d78db1145e348c0af8df08027004c00f40218006178c07380dd0de61c4c003803100ce01ac05d401f804a001c01680dd003e03242f880b512cd007e01680dd003e000c2bb80ad01d600fa00fc01f000602dc012807f005a000c00f8511016e178c00380dd01d6008c02b401f805a001407580dd005600940018007003e15dc06480bd1d7e035a00fc0250006178c36c801f0e4202b46248020805b00940038feb09560192015c0250186001c01e84bf00561ce405087108057028c06c4025800e004426784dd004a01dc002807c804b01dc0038feb02720ae404a82ca8047028401240098012001c011802b185d008e0168009000608dc1a2802300ee292c05181f1061a004401080ed09720302011c023001100b601b800900060264020802382723fac016802322fa001c2554041846e0d147f58139005a008c263800700ee292c0d78597013a07c407c919f0b1a05ac00884b3004100de0048257185e001c015c0130129006661780070129004e5258d990031002606e80030bc600ac0758009013a004c3798713000e036c0358088801300ac0038009018617d406440098012000c2f18013005f028c06e8264801300bc00185e301ba03ac00986eb1ee21b6439080d10d82095c00380ad000a19d407b8009016e427c31a8d871ef2147420a85c503b6092c182402f805600bc072803181ce037400185e3000e1bac7b88031206e00f2018c0dd00f6000a017c0e50006178c05580d50f5e)) (q (ReplayFast.packedGroup 2 0x118a001c00b0012015423285cf1ff6000a008c6110005003e2548002801b18ec0014001800e0002005c003000e12a4000c0950001001664380028003000c643831b000600440058225000200148b2800d0016003c0958035092201c2002c31b1de20c6c0028cfb01e23bda007c0110a5a089418d800e8023) (ReplayFast.packedGroup 0 0x50006001c26e8001001e0c6c14a8009001a004472685cf0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27712 : (runProg 6 (evenMask 217) (s27712,get4 s27712 0) p27712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h31 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h106 h109 h112 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4212,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z908 90),(R (R Z5140 u84 84) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1975,(R Z6296 u16 16),Z1975,Z1975⟩,⟨(R u121 Z3060 121),(R Z7302 u16 16),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4644 u109 109),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5431 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2236 u99 99),Z6688,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3427,(R Z7520 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4833 u76 76) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1455,(R Z5602 u96 96),Z1455,Z1455⟩,⟨(R u57 Z2518 57),(R Z6842 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3729,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3729,Z3729⟩⟩,⟨⟨Z652,(R Z4989 u96 96),Z652,Z652⟩,⟨Z1820,(R Z5864 u117 117),Z1820,Z1820⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7032 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4391 u93 93) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z5185 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),Z6400,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7420 u16 16),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z268,(R Z4742 u76 76),Z268,Z268⟩,⟨Z1182,Z5475,Z1182,Z1182⟩,⟨(R Z2266 u42 42),Z6744,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3512,(R Z7591 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z431 65),(R Z4871 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5645 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2605,(R Z6865 u99 99),Z2605,Z2605⟩,⟨Z3780,(R (R Z7785 u31 31) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R Z699 u94 94),Z5042,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1836,Z6012,Z1836,Z1836⟩,⟨(R u120 Z2913 120),(R Z7105 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4451 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,(R (R Z5239 u96 96) u109 109),Z1027,Z1027⟩,⟨Z2083,Z6484,Z2083,Z2083⟩,⟨Z3319,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 Z1316 90),(R (R Z5519 u93 93) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6785 u16 16),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3596,Z7627,Z3596,Z3596⟩⟩,⟨⟨Z499,(R Z4909 u84 84),Z499,Z499⟩,⟨(R u65 Z1704 65),(R Z5694 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),(R Z6922 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3835,(R Z7823 u99 99),Z3835,Z3835⟩⟩,⟨⟨(R u71 Z748 71),(R Z5071 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z6100,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z7189 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4532,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨(R u106 Z2180 106),(R (R Z6576 u31 31) u99 99),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3372,(R (R Z7477 u16 16) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z331 71),(R Z4807 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R (R Z5564 u93 93) u109 109),Z1372,Z1372⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R Z6809 u31 31),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3649,(R (R Z7690 u28 28) u99 99),Z3649,Z3649⟩⟩,⟨⟨Z550,(R Z4958 u109 109),Z550,Z550⟩,⟨Z1750,(R Z5790 u109 109),Z1750,Z1750⟩,⟨Z2729,(R Z6973 u31 31),Z2729,Z2729⟩,Z3878⟩,⟨⟨(R u65 Z843 65),(R (R Z5115 u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1943,Z6224,Z1943,Z1943⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4248,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R Z5157 u84 84) u109 109),Z917,Z917⟩,⟨(R u7 Z1984 7),(R (R Z6309 u16 16) u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7356 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4686,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z5443,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2241 u99 99),(R Z6716 u16 16),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3437,Z7557,Z3437,Z3437⟩⟩,⟨⟨Z387,(R Z4840 u76 76),Z387,Z387⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5617 u96 96) u109 109),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u121 Z2547 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3738,(R (R Z7761 u28 28) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z676 u16 16),Z4996,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1824,Z5964,Z1824,Z1824⟩,⟨Z2825,(R Z7071 u16 16),Z2825,Z2825⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4403 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z5217,Z971,Z971⟩,⟨Z2030,(R Z6412 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3201 126),(R Z7431 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z288,(R (R Z4747 u76 76) u117 117),Z288,Z288⟩,⟨Z1199,(R Z5482 u109 109),Z1199,Z1199⟩,⟨(R u106 Z2282 106),Z6753,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3525,(R (R Z7595 u28 28) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4878 u76 76) u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R Z5659 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R Z2611 u122 122),(R Z6872 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3789,(R (R Z7792 u31 31) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R Z704 u94 94),Z5049,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1844,Z6028,Z1844,Z1844⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z7134 u28 28),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4463 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R Z5245 u96 96),Z1041,Z1041⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6508 u99 99),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3323,(R (R Z7457 u16 16) u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z318 71),(R Z4772 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5527 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2394 126),(R Z6790 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3616,(R Z7632 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z517,(R Z4915 u84 84),Z517,Z517⟩,⟨Z1724,(R Z5703 u117 117),Z1724,Z1724⟩,⟨(R Z2665 u99 99),(R (R Z6936 u16 16) u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3860,(R (R Z7828 u99 99) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5094 u84 84) u109 109),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1895,Z6124,Z1895,Z1895⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7195 u16 16) u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z158,Z4548,Z158,Z158⟩,⟨Z1102,Z5283,Z1102,Z1102⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z6596 u31 31) u116 116),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3382,(R Z7485 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4814 u76 76) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R (R Z5577 u93 93) u117 117),Z1376,Z1376⟩,⟨(R u48 Z2455 48),Z6815,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3661,(R Z7713 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4968 u93 93),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u106 Z1755 106),Z5802,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2743 u61 61),(R Z6980 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3882⟩,⟨⟨(R u65 Z851 65),(R (R Z5121 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1950,Z6244,Z1950,Z1950⟩,⟨(R u57 Z3020 57),(R Z7262 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4324,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R (R Z5166 u84 84) u109 109),Z938,Z938⟩,⟨(R u7 Z1992 7),(R (R Z6324 u16 16) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7407 u16 16),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4703,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z5449,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2249 48),Z6732,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3452,(R Z7569 u31 31),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z415 65),(R Z4847 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1510 62),(R Z5623 u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2573,(R Z6852 u31 31),Z2573,Z2573⟩,⟨Z3758,(R Z7771 u31 31),Z3758,Z3758⟩⟩,⟨⟨Z680,(R Z5004 u109 109),Z680,Z680⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨(R u63 Z2842 63),(R Z7077 u16 16),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨Z35,(R Z4416 u93 93),Z35,Z35⟩,⟨Z977,(R Z5224 u93 93),Z977,Z977⟩,⟨(R Z2053 u56 56),Z6437,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 Z3228 63),(R (R Z7442 u16 16) u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z293,(R (R (R Z4754 u76 76) u84 84) u93 93),Z293,Z293⟩,⟨(R u120 Z1224 120),Z5497,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2318 u61 61),Z6761,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3547,(R Z7602 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u106 Z473 106),(R Z4892 u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u1 Z1666 1),Z5675,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6878,Z2620,Z2620⟩,⟨Z3803,(R Z7799 u99 99),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5060 u84 84) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1862,Z6056,Z1862,Z1862⟩,⟨(R u120 (R Z2929 u116 116) 120),(R Z7155 u99 99),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4482 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5252,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u106 Z2163 106),Z6532,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3333,(R Z7464 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z322 71),(R Z4778 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5540 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6795,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3632,(R (R Z7653 u31 31) u99 99),Z3632,Z3632⟩⟩,⟨⟨Z535,(R Z4923 u93 93),Z535,Z535⟩,⟨(R Z1738 u42 42),(R Z5726 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2674,(R Z6941 u16 16),Z2674,Z2674⟩,⟨Z3864,Z7837,Z3864,Z3864⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5100 u84 84),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6168,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R Z7201 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨Z163,Z4603,Z163,Z163⟩,⟨Z1114,(R Z5290 u109 109),Z1114,Z1114⟩,⟨Z2196,(R Z6636 u99 99),Z2196,Z2196⟩,⟨Z3390,(R Z7491 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4820 u76 76) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1388,(R Z5589 u96 96),Z1388,Z1388⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z6827 u116 116),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨Z3679,(R (R (R Z7734 u28 28) u31 31) u99 99),Z3679,Z3679⟩⟩,⟨⟨Z615,(R (R Z4975 u93 93) u117 117),Z615,Z615⟩,⟨Z1761,(R Z5812 u117 117),Z1761,Z1761⟩,⟨(R u62 Z2777 62),(R Z6995 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3886⟩,⟨⟨Z864,(R Z5127 u84 84),Z864,Z864⟩,⟨Z1957,(R Z6260 u31 31),Z1957,Z1957⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7275 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4371 u93 93) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R Z5178 u84 84),Z954,Z954⟩,⟨(R u7 Z1997 7),(R (R Z6344 u16 16) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z7413 u16 16) u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z247,(R Z4734 u76 76),Z247,Z247⟩,⟨(R u71 Z1171 71),Z5458,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 Z2259 48),(R Z6739 u31 31),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3498,(R Z7586 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4855 u76 76) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5630 u96 96) u109 109),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2584,Z6858,Z2584,Z2584⟩,⟨Z3763,(R (R Z7778 u31 31) u99 99),Z3763,Z3763⟩⟩,⟨⟨Z689,(R Z5021 u109 109),Z689,Z689⟩,⟨Z1832,(R Z5996 u31 31),Z1832,Z1832⟩,⟨(R (R Z2877 u117 117) u127 127),Z7096,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4435 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z5233 u93 93),Z986,Z986⟩,⟨Z2069,(R Z6460 u31 31),Z2069,Z2069⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7447 u16 16) u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z297,(R (R Z4759 u76 76) u84 84),Z297,Z297⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5512 u93 93) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6780 u16 16),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3589,(R Z7614 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z4904 u84 84),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨(R u65 Z1692 65),(R Z5682 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,(R Z6886 u16 16),Z2637,Z2637⟩,⟨Z3823,(R Z7813 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5065 u84 84) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6080,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u57 Z2936 57),(R Z7165 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨Z88,Z4494,Z88,Z88⟩,⟨Z1077,(R Z5260 u109 109),Z1077,Z1077⟩,⟨(R u106 Z2171 106),(R Z6560 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3352,(R (R Z7470 u16 16) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4799 u76 76) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5557 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u63 Z2415 63),(R Z6804 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3642,(R (R Z7671 u99 99) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z543 u76 76),(R Z4929 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u106 Z1743 106),(R Z5739 u117 117),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2681,(R Z6961 u28 28),Z2681,Z2681⟩,⟨Z3874,(R Z7849 u116 116),Z3874,Z3874⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5109 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z6196 u28 28),Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z7244,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨Z180,(R Z4630 u109 109),Z180,Z180⟩,⟨(R Z1126 u94 94),Z5305,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,Z6661,Z2212,Z2212⟩,⟨Z3420,(R Z7503 u31 31),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4826 u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R (R Z5594 u96 96) u117 117),Z1392,Z1392⟩,⟨(R u57 Z2509 57),(R Z6837 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,(R (R Z7741 u28 28) u99 99),Z3716,Z3716⟩⟩,⟨⟨(R Z646 u93 93),(R Z4982 u96 96),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1790,(R Z5830 u109 109),Z1790,Z1790⟩,⟨(R u62 Z2790 62),(R (R Z7007 u31 31) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u90 Z895 90),(R Z5133 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1965,Z6276,Z1965,Z1965⟩,⟨(R u121 Z3047 121),(R (R Z7297 u16 16) u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4224 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R Z5142 u84 84),Z909,Z909⟩,⟨Z1976,(R Z6300 u16 16),Z1976,Z1976⟩,⟨Z3071,(R Z7322 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4674,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5434 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2237 u99 99),Z6700,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3428,(R (R Z7522 u28 28) u31 31),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4834 u76 76) u96 96) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1464,(R Z5603 u96 96),Z1464,Z1464⟩,⟨(R u121 Z2535 121),(R Z6843 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3733,(R (R Z7753 u28 28) u99 99),Z3733,Z3733⟩⟩,⟨⟨Z657,Z4991,Z657,Z657⟩,⟨Z1821,Z5890,Z1821,Z1821⟩,⟨(R u126 Z2815 126),(R Z7038 u16 16),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z3998 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4392 u93 93) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z5188 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z6404,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),(R (R Z7421 u16 16) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z269,(R (R Z4743 u76 76) u109 109),Z269,Z269⟩,⟨Z1187,Z5476,Z1187,Z1187⟩,⟨(R u106 Z2270 106),(R Z6746 u116 116),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3515,(R Z7592 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z436,(R (R Z4872 u76 76) u117 117),Z436,Z436⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5648 u96 96) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6866 u99 99),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3782,(R Z7788 u31 31),Z3782,Z3782⟩⟩,⟨⟨(R Z701 u94 94),(R Z5043 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1837,Z6016,Z1837,Z1837⟩,⟨(R u120 Z2914 120),Z7124,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4455 u96 96) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,(R Z5241 u96 96),Z1030,Z1030⟩,⟨(R u57 Z2095 57),Z6492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,(R (R (R Z7454 u16 16) u31 31) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4766 u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 Z1317 90),(R Z5523 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 Z2368 62),(R (R Z6786 u16 16) u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3613,(R Z7628 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z503,(R Z4910 u84 84),Z503,Z503⟩,⟨(R Z1706 u99 99),Z5696,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6923 u31 31),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3854,(R Z7824 u99 99),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z749 71),(R Z5090 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1885,Z6104,Z1885,Z1885⟩,⟨(R u57 Z2945 57),(R Z7191 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4534,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1098,(R Z5277 u109 109),Z1098,Z1098⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6580 u31 31),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3373,(R (R Z7481 u16 16) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z332 71),(R Z4808 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R Z5572 u93 93),Z1373,Z1373⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z6811 u99 99),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3651,(R Z7693 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z555,Z4961,Z555,Z555⟩,⟨(R u106 Z1752 106),(R Z5791 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2735,(R Z6975 u99 99),Z2735,Z2735⟩,Z3879⟩,⟨⟨(R u65 Z845 65),(R (R Z5116 u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1945,Z6232,Z1945,Z1945⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4160 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4315 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,(R Z5159 u84 84),Z921,Z921⟩,⟨(R u7 Z1986 7),(R (R Z6312 u16 16) u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7364 u31 31),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4688,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5445,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z6721 u28 28),Z2242,Z2242⟩,⟨Z3443,(R Z7562 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4841 u76 76) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u61 61),(R Z5619 u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2548 121),(R Z6848 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3739,(R (R Z7764 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z677,Z4997,Z677,Z677⟩,⟨Z1825,Z5968,Z1825,Z1825⟩,⟨(R u63 Z2836 63),(R (R Z7072 u16 16) u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4407 u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z5220,Z973,Z973⟩,⟨(R u48 Z2032 48),(R Z6416 u31 31),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u126 Z3202 126),(R (R Z7435 u16 16) u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z290,(R Z4749 u76 76),Z290,Z290⟩,⟨(R Z1205 u56 56),(R (R Z5484 u109 109) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6754 u28 28),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3528,(R Z7596 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5661,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6874,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3795,(R (R Z7794 u31 31) u116 116),Z3795,Z3795⟩⟩,⟨⟨Z705,(R Z5052 u117 117),Z705,Z705⟩,⟨Z1855,Z6040,Z1855,Z1855⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7145 u99 99),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4464 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,Z5247,Z1046,Z1046⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6512,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3325,(R (R Z7458 u16 16) u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z319 71),(R Z4773 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5530 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2401,(R (R Z6791 u16 16) u116 116),Z2401,Z2401⟩,⟨Z3618,(R Z7634 u31 31),Z3618,Z3618⟩⟩,⟨⟨Z519,(R Z4916 u84 84),Z519,Z519⟩,⟨Z1731,Z5720,Z1731,Z1731⟩,⟨Z2668,(R (R Z6937 u16 16) u31 31),Z2668,Z2668⟩,⟨Z3861,(R (R Z7830 u99 99) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5096 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1897,(R Z6136 u31 31),Z1897,Z1897⟩,⟨(R u121 Z2954 121),(R Z7198 u16 16),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4592 u109 109),Z160,Z160⟩,⟨Z1103,(R Z5286 u109 109),Z1103,Z1103⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6600 u31 31),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3384,(R (R Z7486 u16 16) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4815 u76 76) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,(R Z5579 u93 93),Z1377,Z1377⟩,⟨(R u48 Z2459 48),(R Z6816 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3663,(R Z7714 u99 99),Z3663,Z3663⟩⟩,⟨⟨Z599,(R Z4970 u93 93),Z599,Z599⟩,⟨(R u106 Z1756 106),Z5805,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2744 u61 61),(R Z6983 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3883⟩,⟨⟨(R u65 Z853 65),(R (R Z5122 u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z6248,Z1951,Z1951⟩,⟨(R u57 Z3021 57),(R (R Z7263 u31 31) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4334,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R (R Z5167 u84 84) u109 109),Z940,Z940⟩,⟨(R u7 Z1993 7),(R Z6328 u16 16),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7408 u16 16),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4704,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5450 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,(R Z6733 u16 16),Z2250,Z2250⟩,⟨Z3456,(R Z7578 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z418 65),(R Z4850 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1515 62),(R (R Z5626 u96 96) u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2576,(R Z6853 u31 31),Z2576,Z2576⟩,⟨Z3759,(R Z7772 u31 31),Z3759,Z3759⟩⟩,⟨⟨Z682,Z5006,Z682,Z682⟩,⟨Z1829,Z5984,Z1829,Z1829⟩,⟨(R Z2848 u56 56),(R Z7078 u16 16),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4422 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R (R Z5227 u93 93) u109 109),Z980,Z980⟩,⟨(R u120 Z2059 120),Z6440,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7444 u16 16) u28 28) u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z294,(R (R (R Z4755 u76 76) u84 84) u96 96),Z294,Z294⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5504 u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2319 u61 61),(R Z6762 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3572,(R (R Z7603 u31 31) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R Z4894 u76 76) u117 117),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u1 Z1672 1),(R Z5676 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z6879 u116 116),Z2623,Z2623⟩,⟨Z3805,(R (R Z7801 u99 99) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u71 Z733 71),(R Z5061 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1865 u99 99) u116 116),Z6060,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R (R Z7156 u99 99) u116 116),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4484 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5253,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u106 Z2164 106),(R (R Z6536 u28 28) u31 31),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3337,(R Z7465 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z324 71),(R Z4779 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R (R Z5551 u93 93) u109 109),Z1341,Z1341⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6796 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3633,(R Z7654 u31 31),Z3633,Z3633⟩⟩,⟨⟨Z538,(R Z4924 u96 96),Z538,Z538⟩,⟨Z1739,(R Z5727 u109 109),Z1739,Z1739⟩,⟨Z2675,(R Z6950 u31 31),Z2675,Z2675⟩,⟨Z3866,(R Z7838 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5103 u84 84) u93 93),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6172,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),(R Z7217 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨Z164,Z4604,Z164,Z164⟩,⟨Z1118,Z5298,Z1118,Z1118⟩,⟨Z2198,(R Z6644 u99 99),Z2198,Z2198⟩,⟨Z3412,Z7498,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4821 u76 76) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R (R Z5590 u96 96) u109 109),Z1389,Z1389⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z6829 u28 28),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3689,(R (R Z7736 u28 28) u31 31),Z3689,Z3689⟩⟩,⟨⟨Z621,(R Z4977 u93 93),Z621,Z621⟩,⟨Z1773,(R Z5823 u109 109),Z1773,Z1773⟩,⟨(R u62 Z2780 62),(R (R Z6999 u28 28) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3939⟩,⟨⟨Z876,(R Z5129 u84 84),Z876,Z876⟩,⟨Z1961,Z6264,Z1961,Z1961⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7283,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4376 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,(R (R Z5179 u84 84) u117 117),Z958,Z958⟩,⟨(R u71 Z2007 71),(R Z6348 u16 16),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3191 62),(R (R Z7414 u16 16) u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z262,(R (R Z4737 u76 76) u93 93),Z262,Z262⟩,⟨(R u71 Z1172 71),Z5459,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2260 48),(R Z6741 u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3501,(R (R Z7588 u28 28) u31 31),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R Z4857 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5638 u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2585,Z6859,Z2585,Z2585⟩,⟨Z3775,(R (R Z7779 u31 31) u99 99),Z3775,Z3775⟩⟩,⟨⟨Z691,(R Z5030 u109 109),Z691,Z691⟩,⟨Z1833,Z6000,Z1833,Z1833⟩,⟨(R u120 Z2907 120),(R Z7097 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4438 u96 96) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R Z5235 u96 96),Z989,Z989⟩,⟨(R u120 Z2072 120),(R Z6468 u99 99),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7448 u16 16) u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z298,(R (R (R Z4760 u76 76) u84 84) u109 109),Z298,Z298⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5513 u93 93) u96 96) u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2356 62),(R Z6782 u16 16),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3591,(R Z7615 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4906 u84 84),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R u65 Z1694 65),(R (R Z5683 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R Z6892 u31 31),Z2652,Z2652⟩,⟨Z3825,(R Z7817 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u71 Z742 71),(R Z5067 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1869 u99 99) u116 116),Z6084,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u57 Z2937 57),(R Z7168 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4098⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4495,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5262,Z1079,Z1079⟩,⟨(R u106 Z2173 106),(R (R Z6564 u28 28) u116 116),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3353,(R (R Z7471 u16 16) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z328 71),(R Z4801 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5560 u93 93) u109 109),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u63 Z2417 63),Z6805,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3644,(R Z7676 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R Z544 u76 76),Z4931,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1744,Z5741,Z1744,Z1744⟩,⟨Z2682,(R Z6962 u31 31),Z2682,Z2682⟩,⟨Z3875,(R Z7851 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5110 u84 84) u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1928,(R Z6200 u31 31),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R (R Z7248 u28 28) u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4631 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R Z5308 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2219,Z6664,Z2219,Z2219⟩,⟨Z3422,(R Z7510 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4827 u76 76) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R Z5596 u96 96),Z1393,Z1393⟩,⟨(R u57 Z2512 57),(R (R Z6839 u28 28) u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,(R (R Z7746 u28 28) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4983 u96 96) u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1791,(R (R Z5833 u109 109) u117 117),Z1791,Z1791⟩,⟨(R u62 Z2792 62),(R Z7018 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨Z897,(R (R Z5134 u84 84) u117 117),Z897,Z897⟩,⟨Z1966,Z6284,Z1966,Z1966⟩,⟨(R u121 Z3048 121),(R (R Z7298 u16 16) u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4235,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z910 90),(R Z5143 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1977,(R Z6304 u16 16),Z1977,Z1977⟩,⟨(R Z3092 u64 64),(R Z7323 u31 31),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4675,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5435 u96 96) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2239 u99 99),Z6708,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3430,(R (R Z7529 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4836 u76 76) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5604 u96 96) u117 117),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6844 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R (R Z7757 u28 28) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z669,Z4993,Z669,Z669⟩,⟨Z1822,(R Z5918 u31 31),Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R Z7044 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4399 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),Z5210,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),Z6408,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),(R Z7423 u16 16),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z270,(R Z4745 u76 76),Z270,Z270⟩,⟨Z1193,(R Z5477 u117 117),Z1193,Z1193⟩,⟨(R u106 Z2271 106),(R Z6749 u16 16),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3519,(R Z7593 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z440,(R Z4874 u76 76),Z440,Z440⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),Z5657,(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6867 u99 99) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3783,(R (R Z7789 u31 31) u116 116),Z3783,Z3783⟩⟩,⟨⟨(R Z702 u94 94),Z5045,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1838,Z6020,Z1838,Z1838⟩,⟨(R u120 Z2920 120),(R Z7126 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4456 u96 96) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R Z5242 u96 96),Z1032,Z1032⟩,⟨(R u57 Z2102 57),(R Z6496 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,(R (R Z7455 u16 16) u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4770 u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1322 90),(R (R Z5524 u93 93) u109 109),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z6788 u16 16),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3614,(R Z7630 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z514,(R Z4912 u84 84),Z514,Z514⟩,⟨Z1712,(R Z5698 u117 117),Z1712,Z1712⟩,⟨(R (R Z2663 u99 99) u116 116),Z6926,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3858,(R (R Z7825 u99 99) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u71 Z751 71),(R Z5091 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z6108,Z1893,Z1893⟩,⟨(R u57 Z2946 57),(R (R Z7192 u16 16) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4535,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1100,Z5279,Z1100,Z1100⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6584 u31 31),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3375,(R Z7483 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4809 u76 76) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1374,(R (R Z5573 u93 93) u117 117),Z1374,Z1374⟩,⟨(R (R Z2452 u112 112) u127 127),Z6813,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3656,(R (R Z7695 u28 28) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z561,(R (R Z4966 u93 93) u96 96),Z561,Z561⟩,⟨(R u106 Z1753 106),(R (R Z5792 u109 109) u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2740 u61 61),Z6976,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3880⟩,⟨⟨(R u65 Z847 65),(R (R Z5118 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1948,(R Z6236 u16 16),Z1948,Z1948⟩,⟨Z3018,(R (R Z7258 u31 31) u99 99),Z3018,Z3018⟩,(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4319 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z922,(R Z5160 u84 84),Z922,Z922⟩,⟨(R u7 Z1987 7),(R (R Z6313 u16 16) u31 31),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3107,(R (R Z7368 u31 31) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5446 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2247 48),Z6727,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3447,(R Z7566 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z392 1),(R Z4844 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1504 62),(R Z5620 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2556 u117 117),(R (R Z6849 u31 31) u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3741,(R (R Z7766 u28 28) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R Z678 u16 16),(R Z4998 u117 117),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1826,(R Z5972 u16 16),Z1826,Z1826⟩,⟨(R u63 Z2839 63),(R (R Z7073 u16 16) u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4408 u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,(R (R Z5222 u93 93) u96 96),Z974,Z974⟩,⟨(R u48 Z2041 48),(R Z6424 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 Z3207 126),(R (R Z7437 u16 16) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z291,(R (R Z4751 u76 76) u84 84),Z291,Z291⟩,⟨(R Z1207 u56 56),(R Z5486 u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2310,(R Z6755 u31 31),Z2310,Z2310⟩,⟨Z3531,(R (R Z7598 u31 31) u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4881 u76 76) u109 109),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1659,(R Z5672 u109 109),Z1659,Z1659⟩,⟨Z2613,Z6875,Z2613,Z2613⟩,⟨Z3800,(R (R Z7796 u31 31) u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u7 Z716 7),(R Z5058 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1857,(R Z6041 u16 16),Z1857,Z1857⟩,⟨(R u120 (R Z2927 u116 116) 120),(R Z7153 u99 99),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4478,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1050,Z5249,Z1050,Z1050⟩,⟨(R u121 Z2123 121),Z6516,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,(R (R (R Z7459 u16 16) u31 31) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z320 71),(R Z4775 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5534 u93 93) u109 109),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u48 Z2402 48),(R Z6792 u16 16),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3619,(R Z7641 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z531,(R (R Z4917 u84 84) u117 117),Z531,Z531⟩,⟨(R Z1734 u42 42),(R Z5721 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2669,(R (R Z6939 u16 16) u99 99),Z2669,Z2669⟩,⟨Z3862,(R Z7831 u99 99),Z3862,Z3862⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5097 u84 84),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R Z1919 u109 109),Z6152,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2955 121),(R Z7199 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z161,Z4598,Z161,Z161⟩,⟨Z1105,(R Z5287 u109 109),Z1105,Z1105⟩,⟨Z2189,Z6617,Z2189,Z2189⟩,⟨Z3385,(R (R Z7488 u16 16) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4817 u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,(R (R Z5582 u93 93) u117 117),Z1381,Z1381⟩,⟨(R (R u48 Z2475 48) u64 64),Z6817,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3665,(R Z7728 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z603,(R (R Z4971 u93 93) u109 109),Z603,Z603⟩,⟨Z1757,(R Z5807 u117 117),Z1757,Z1757⟩,⟨(R Z2745 u61 61),(R Z6990 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3884⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,Z6252,Z1952,Z1952⟩,⟨(R u57 Z3022 57),(R Z7273 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4339 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R (R (R Z5168 u84 84) u109 109) u117 117),Z942,Z942⟩,⟨(R u7 Z1995 7),(R Z6332 u16 16),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u122 122),(R (R Z7409 u16 16) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5452,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2251,Z6735,Z2251,Z2251⟩,⟨Z3458,(R Z7579 u31 31),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4851 u76 76) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1516 62),(R (R Z5627 u96 96) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2581,(R (R Z6854 u31 31) u116 116),Z2581,Z2581⟩,⟨Z3760,(R (R Z7774 u31 31) u116 116),Z3760,Z3760⟩⟩,⟨⟨Z683,(R Z5008 u117 117),Z683,Z683⟩,⟨Z1830,Z5988,Z1830,Z1830⟩,⟨(R u120 Z2857 120),(R Z7079 u16 16),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4426 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R Z5229 u93 93),Z982,Z982⟩,⟨(R u120 Z2062 120),Z6448,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7445 u16 16) u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4756 u76 76) u84 84),Z295,Z295⟩,⟨(R u57 Z1248 57),(R (R Z5509 u93 93) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2321 u61 61),(R Z6764 u16 16),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3574,(R Z7604 u31 31),Z3574,Z3574⟩⟩,⟨⟨(R u90 Z483 90),(R Z4896 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1677 1),Z5678,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2632,(R Z6881 u116 116),Z2632,Z2632⟩,⟨Z3806,(R Z7806 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z736 71),(R Z5062 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1866 u99 99),(R Z6068 u31 31),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u57 Z2933 57),(R Z7157 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4490,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5254 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u106 Z2166 106),(R (R Z6544 u28 28) u99 99),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3341,(R (R Z7466 u16 16) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4780 u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1355,(R Z5554 u93 93),Z1355,Z1355⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6797 u31 31),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3635,(R (R Z7658 u31 31) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z540 u76 76),Z4925,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u106 Z1740 106),(R (R Z5728 u109 109) u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2676,(R Z6957 u116 116),Z2676,Z2676⟩,⟨Z3868,(R Z7844 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z811,(R (R Z5106 u84 84) u93 93),Z811,Z811⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6176 u16 16),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2959 121),(R Z7218 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨Z165,Z4614,Z165,Z165⟩,⟨(R Z1123 u94 94),(R Z5299 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,(R Z6652 u99 99),Z2207,Z2207⟩,⟨Z3413,(R Z7499 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R Z5592 u96 96),Z1390,Z1390⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R Z6830 u31 31),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3691,(R (R Z7738 u28 28) u31 31),Z3691,Z3691⟩⟩,⟨⟨Z625,(R Z4979 u96 96),Z625,Z625⟩,⟨Z1787,(R Z5826 u109 109),Z1787,Z1787⟩,⟨(R u62 Z2781 62),(R Z7003 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3974 u76 76)⟩,⟨⟨Z877,(R (R Z5130 u84 84) u109 109),Z877,Z877⟩,⟨Z1962,(R Z6268 u99 99),Z1962,Z1962⟩,⟨(R u57 Z3034 57),(R Z7288 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4380 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R Z5181 u84 84),Z961,Z961⟩,⟨(R u71 Z2012 71),Z6360,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3192 62),(R (R Z7416 u16 16) u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z265,(R (R Z4738 u76 76) u96 96),Z265,Z265⟩,⟨(R u71 Z1174 71),Z5462,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2261 48),Z6742,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3503,(R Z7589 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4868 u76 76) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5639 u96 96) u117 117),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2586,(R Z6861 u116 116),Z2586,Z2586⟩,⟨Z3776,(R (R (R Z7780 u31 31) u99 99) u116 116),Z3776,Z3776⟩⟩,⟨⟨Z693,(R Z5031 u109 109),Z693,Z693⟩,⟨Z1834,(R Z6004 u99 99),Z1834,Z1834⟩,⟨(R u120 Z2908 120),(R Z7100 u99 99),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4439 u96 96) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R Z5236 u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u120 Z2075 120),Z6472,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3317,(R (R Z7449 u16 16) u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4762 u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R Z5515 u93 93) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2358 62),(R (R Z6783 u16 16) u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3594,Z7623,Z3594,Z3594⟩⟩,⟨⟨Z493,(R (R Z4907 u84 84) u93 93),Z493,Z493⟩,⟨(R u65 Z1695 65),(R Z5685 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,(R Z6917 u16 16),Z2657,Z2657⟩,⟨Z3830,(R Z7819 u99 99),Z3830,Z3830⟩⟩,⟨⟨(R u71 Z745 71),(R Z5068 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1870 u116 116),Z6089,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2939 57),(R Z7170 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4506,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,Z5263,Z1080,Z1080⟩,⟨(R u106 Z2175 106),(R Z6568 u28 28),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3355,(R (R (R Z7472 u16 16) u99 99) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z329 71),(R Z4804 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,(R (R Z5561 u93 93) u109 109),Z1369,Z1369⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6807,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3645,(R Z7683 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z545,Z4935,Z545,Z545⟩,⟨(R u106 Z1746 106),Z5745,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2686,(R Z6969 u116 116),Z2686,Z2686⟩,⟨Z3876,(R Z7852 u116 116),Z3876,Z3876⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,Z6212,Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R (R Z7250 u28 28) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4632 u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1128 u94 94),(R Z5419 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2222,Z6672,Z2222,Z2222⟩,⟨Z3424,(R Z7512 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4830 u76 76) u96 96) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1424 90),(R Z5599 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u57 Z2515 57),(R Z6840 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3722,(R (R Z7749 u28 28) u99 99),Z3722,Z3722⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4985 u96 96),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7024,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u90 Z899 90),(R Z5136 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1968,(R Z6288 u116 116),Z1968,Z1968⟩,⟨(R u121 Z3058 121),(R (R Z7300 u16 16) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4203 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4240 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R Z5146 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1981 7),(R Z6308 u16 16),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7334 u31 31),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z194,(R Z4680 u117 117),Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5438 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2240 u99 99),(R Z6712 u116 116),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3434,(R Z7548 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z370 71),(R Z4838 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5606 u96 96),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u121 Z2542 121),(R Z6845 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,(R Z7759 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z674 u16 16),(R Z4994 u109 109),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨Z1823,Z5956,Z1823,Z1823⟩,⟨(R u126 Z2818 126),(R Z7069 u16 16),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4400 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z5214 u109 109),Z969,Z969⟩,⟨(R Z2024 u99 99),(R Z6409 u28 28),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3198 126),(R (R Z7425 u16 16) u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z272,(R Z4746 u76 76),Z272,Z272⟩,⟨Z1194,Z5479,Z1194,Z1194⟩,⟨Z2276,Z6751,Z2276,Z2276⟩,⟨Z3521,(R Z7594 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z441,(R (R Z4877 u76 76) u109 109),Z441,Z441⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5658,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6870,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3787,(R Z7791 u31 31),Z3787,Z3787⟩⟩,⟨⟨(R Z703 u94 94),(R Z5047 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1842,(R Z6024 u116 116),Z1842,Z1842⟩,⟨(R u120 Z2924 120),(R (R Z7128 u28 28) u31 31),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4462 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R (R Z5243 u96 96) u117 117),Z1038,Z1038⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6500 u31 31),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3322,(R (R Z7456 u16 16) u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4771 u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1328 90),(R Z5526 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z6789 u16 16),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3615,Z7631,Z3615,Z3615⟩⟩,⟨⟨Z515,(R (R Z4913 u84 84) u109 109),Z515,Z515⟩,⟨Z1718,Z5700,Z1718,Z1718⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6934 u16 16),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3859,(R Z7827 u99 99),Z3859,Z3859⟩⟩,⟨⟨Z754,(R Z5093 u84 84),Z754,Z754⟩,⟨Z1894,(R Z6112 u16 16),Z1894,Z1894⟩,⟨(R u57 Z2947 57),(R Z7194 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1101,Z5280,Z1101,Z1101⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6592 u31 31),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3380,(R (R Z7484 u16 16) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z334,(R (R (R Z4813 u76 76) u93 93) u96 96),Z334,Z334⟩,⟨Z1375,(R Z5575 u93 93),Z1375,Z1375⟩,⟨(R (R Z2453 u109 109) u127 127),Z6814,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3658,(R (R Z7703 u31 31) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4967 u93 93),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1754,(R Z5794 u109 109),Z1754,Z1754⟩,⟨(R Z2741 u61 61),Z6979,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3881⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5119 u84 84) u96 96) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1949,Z6240,Z1949,Z1949⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7261 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R Z5163 u84 84),Z926,Z926⟩,⟨(R u7 Z1990 7),(R (R Z6316 u16 16) u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3116,(R Z7398 u16 16),Z3116,Z3116⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4702,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5448,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2248 48),Z6731,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3451,(R Z7568 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4845 u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1509 62),(R (R Z5621 u96 96) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2560,(R Z6851 u31 31),Z2560,Z2560⟩,⟨Z3756,(R (R Z7769 u31 31) u99 99),Z3756,Z3756⟩⟩,⟨⟨Z679,Z5000,Z679,Z679⟩,⟨Z1827,Z5976,Z1827,Z1827⟩,⟨(R u63 Z2840 63),(R (R Z7075 u16 16) u99 99),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4016 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4415 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R Z5223 u93 93),Z976,Z976⟩,⟨(R u48 Z2045 48),Z6428,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7440 u16 16),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z292,(R (R Z4753 u76 76) u84 84),Z292,Z292⟩,⟨(R u120 Z1212 120),Z5494,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2316 u61 61),Z6760,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3545,(R Z7599 u31 31),Z3545,Z3545⟩⟩,⟨⟨(R u90 Z472 90),(R Z4889 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1663 1),Z5674,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,(R Z6876 u116 116),Z2619,Z2619⟩,⟨Z3801,(R Z7798 u99 99),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5059 u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1859,(R Z6044 u16 16),Z1859,Z1859⟩,⟨(R u120 Z2928 120),(R Z7154 u99 99),(R u120 Z2928 120),(R u120 Z2928 120)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4480,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),(R Z5250 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2125 121),Z6524,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3328,(R (R Z7461 u16 16) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4776 u76 76) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5538 u93 93) u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6793,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3620,(R (R Z7650 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z532,(R Z4919 u84 84),Z532,Z532⟩,⟨Z1735,Z5723,Z1735,Z1735⟩,⟨Z2670,(R Z6940 u16 16),Z2670,Z2670⟩,⟨Z3863,(R (R Z7832 u99 99) u116 116),Z3863,Z3863⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z5098 u84 84) u117 117),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1920 u117 117),Z6157,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),(R (R Z7200 u16 16) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨Z162,Z4602,Z162,Z162⟩,⟨Z1108,(R (R Z5288 u109 109) u117 117),Z1108,Z1108⟩,⟨Z2194,(R Z6632 u99 99),Z2194,Z2194⟩,⟨Z3388,Z7490,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,(R Z5587 u96 96),Z1384,Z1384⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),(R Z6819 u28 28),(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,⟨Z3675,(R (R Z7733 u28 28) u31 31),Z3675,Z3675⟩⟩,⟨⟨Z609,(R Z4973 u93 93),Z609,Z609⟩,⟨(R u106 Z1758 106),Z5809,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2772,(R (R Z6992 u28 28) u31 31),Z2772,Z2772⟩,Z3885⟩,⟨⟨(R u65 Z856 65),(R (R Z5125 u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z6256 u28 28),Z1954,Z1954⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7274 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R (R Z5170 u84 84) u109 109),Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z6340 u16 16),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7412 u16 16),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4733 u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5456 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2252,Z6737,Z2252,Z2252⟩,⟨Z3491,Z7584,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z422 65),(R Z4853 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1520 62),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2582,(R Z6856 u99 99),Z2582,Z2582⟩,⟨Z3762,(R (R Z7777 u31 31) u99 99),Z3762,Z3762⟩⟩,⟨⟨Z687,Z5010,Z687,Z687⟩,⟨Z1831,(R Z5992 u28 28),Z1831,Z1831⟩,⟨(R u120 Z2858 120),(R (R Z7080 u16 16) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4434 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R (R Z5231 u93 93) u117 117),Z983,Z983⟩,⟨(R u120 Z2068 120),Z6452,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z7446 u16 16) u28 28) u99 99),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4757 u76 76) u84 84),Z296,Z296⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5510 u93 93) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2348,(R Z6779 u16 16),Z2348,Z2348⟩,⟨Z3575,(R Z7613 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4899 u76 76) u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u1 Z1678 1),(R Z5681 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2635,(R Z6883 u116 116),Z2635,Z2635⟩,⟨Z3808,(R Z7810 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R u71 Z739 71),(R Z5064 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6076 u99 99),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u57 Z2935 57),Z7163,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4492,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z5256,Z1076,Z1076⟩,⟨(R u106 Z2169 106),(R Z6552 u28 28),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3351,(R (R Z7469 u16 16) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z326 71),(R Z4782 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1361,(R (R Z5555 u93 93) u117 117),Z1361,Z1361⟩,⟨(R u63 Z2413 63),Z6803,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3641,(R Z7665 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R Z541 u76 76),Z4926,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1741,(R Z5730 u109 109),Z1741,Z1741⟩,⟨Z2680,Z6959,Z2680,Z2680⟩,⟨Z3873,(R Z7846 u116 116),Z3873,Z3873⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z6188,Z1924,Z1924⟩,⟨(R u121 Z2960 121),Z7223,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z4628 u109 109),Z166,Z166⟩,⟨(R Z1124 u94 94),Z5301,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2210,Z6656,Z2210,Z2210⟩,⟨Z3415,Z7500,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4824 u76 76) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,(R Z5593 u96 96),Z1391,Z1391⟩,⟨Z2507,Z6835,Z2507,Z2507⟩,⟨Z3696,(R (R (R Z7739 u28 28) u31 31) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z626,(R Z4980 u96 96),Z626,Z626⟩,⟨Z1788,(R (R Z5828 u109 109) u117 117),Z1788,Z1788⟩,⟨(R u62 Z2789 62),(R Z7006 u31 31),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3976 u76 76)⟩,⟨⟨Z887,(R Z5132 u84 84),Z887,Z887⟩,⟨Z1963,Z6272,Z1963,Z1963⟩,⟨(R u121 Z3046 121),(R Z7295 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4387 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z5183 u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6368 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z3193 62),(R Z7419 u16 16),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z267,(R Z4739 u76 76),Z267,Z267⟩,⟨(R u71 Z1175 71),(R Z5473 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2262,Z6743,Z2262,Z2262⟩,⟨Z3505,(R (R Z7590 u28 28) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),(R Z4870 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5641 u96 96),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2596,(R Z6864 u99 99),Z2596,Z2596⟩,⟨Z3778,(R (R Z7781 u31 31) u99 99),Z3778,Z3778⟩⟩,⟨⟨Z696,(R Z5034 u109 109),Z696,Z696⟩,⟨Z1835,Z6008,Z1835,Z1835⟩,⟨(R u120 Z2912 120),Z7103,(R u120 Z2912 120),(R u120 Z2912 120)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4447 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5238 u96 96),Z1023,Z1023⟩,⟨(R Z2078 u112 112),Z6476,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3318,(R (R Z7450 u16 16) u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4763 u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R (R Z6784 u16 16) u31 31),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3595,Z7624,Z3595,Z3595⟩⟩,⟨⟨Z496,(R (R Z4908 u84 84) u96 96),Z496,Z496⟩,⟨(R u65 Z1703 65),Z5693,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6920,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3833,(R (R Z7821 u99 99) u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5069 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,Z6092,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7188 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4524 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5264 u117 117),Z1082,Z1082⟩,⟨(R u106 Z2177 106),(R Z6572 u31 31),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3359,(R Z7475 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4805 u76 76) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1370,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1370,Z1370⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6808 u28 28),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3647,(R (R Z7688 u28 28) u31 31),Z3647,Z3647⟩⟩,⟨⟨Z548,Z4954,Z548,Z548⟩,⟨(R u106 Z1749 106),(R Z5748 u117 117),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2692 u56 56),(R Z6972 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3877⟩,⟨⟨(R u65 Z840 65),(R (R Z5113 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z6216,Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7253 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4636 u109 109) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R (R Z5423 u93 93) u109 109),Z1129,Z1129⟩,⟨Z2225,Z6680,Z2225,Z2225⟩,⟨Z3425,(R Z7513 u31 31),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4832 u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5600 u96 96) u109 109),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u57 Z2516 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3725,(R (R Z7750 u28 28) u99 99),Z3725,Z3725⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4987 u96 96) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1819,(R Z5858 u117 117),Z1819,Z1819⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7031,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u90 Z907 90),(R Z5139 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1974,Z6292,Z1974,Z1974⟩,⟨(R u121 Z3059 121),(R Z7301 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27712 ok27712)
