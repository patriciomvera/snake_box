import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36923 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440961) (lf 8191120068630932701216) (lf 90117)) (node (lf 864779649745649808) (lf 1117019160754192486) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356162593) (lf 1117019159478976566) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635))) (node (node (lf 106507) (lf 3473785) (lf 7453367402570055188518) (lf 106507)) (node (lf 101166882275492) (lf 12885491776) (lf 101166882275492) (lf 101166882275492)) (node (lf 56629748359235) (lf 1035947767908483144) (lf 56629748359235) (lf 56629748359235)) (node (lf 110621361578709332299202606) (lf 7231817308207136849932) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 17046757502) (lf 7969885260326791331908) (lf 11879587985)) (node (lf 1450033) (lf 954848888547246108) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1103464381204840456) (lf 14966972615) (lf 14966972615)) (node (lf 136905775325369) (lf 7010483405318030360596) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043618171440365453450) (lf 139647305891894) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11437512784544503578662) (lf 1035926877187407924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 1103500669249847366) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 972878684648833046) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3195211) (lf 8781559994178788212768) (lf 1597575)) (node (lf 11476983971) (lf 136349911810076) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305052832) (lf 1144016568389795898) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 134155788124324) (lf 909828288926007304) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 112710479126669) (lf 3539327) (lf 7453340383171314171946) (lf 112710479126669)) (node (lf 11745452195) (lf 16107044936) (lf 11745452195) (lf 11745452195)) (node (lf 40136939708425) (lf 1144046255204073544) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762097385646) (lf 7453223273088327909388) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013756563) (lf 1144000075715018763) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 8043591158634331406380) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 909804098395127820) (lf 1728595) (lf 1728595)) (node (lf 140204310388927) (lf 7010528441314304147476) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914386186381) (lf 954868679756480523) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559963) (lf 8486529193584326639668) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 5682263782215928414216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293473) (lf 6272613645666841002010) (lf 3293473) (lf 3293473)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 972878685588357156) (lf 2483200005)) (node (lf 15369281699) (lf 105565196386356) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 1035933474257174592) (lf 14161600707) (lf 14161600707)) (node (lf 1108012517094375590) (lf 8781541966586139164680) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647199) (lf 12483354682) (lf 7453376415266868084784) (lf 647199)) (node (lf 97318390292621) (lf 126458467762266) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 9371954912317672259668) (lf 13893214411) (lf 13893214411)) (node (lf 2023635) (lf 7231979437793722482700) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 837768490630152203) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12148170899) (lf 1035922479140896812) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 1103492970118201376) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3318163) (lf 8191237155624174780436) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 981901273039798283) (lf 4228112411) (lf 4228112411)) (node (lf 12953559213) (lf 105557948629046) (lf 12953559213) (lf 12953559213)) (node (lf 8523604047) (lf 7231799291609604079624) (lf 8523604047) (lf 8523604047)) (node (lf 3440941) (lf 7453232287984164061210) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3244399) (lf 828759099599880230) (lf 188423)) (node (lf 88859811120685952352403462) (lf 14630469686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 9372062987713613070400) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040878283) (lf 7453151215494289850380) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695919) (lf 14630871130) (lf 1071965575314260038) (lf 1695919)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (node (lf 13758931085) (lf 9372026973210245202010) (lf 13758931085) (lf 13758931085)) (node (lf 8121147495) (lf 6272568606372032331796) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 102263909990454) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447573) (lf 9371981911925203976236) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376022039) (lf 1103492970789290026) (lf 6376022039) (lf 6376022039)) (node (lf 3260685) (lf 7453205264187376533526) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749213) (lf 1035951068658057312) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251527134608856825886) (lf 981901273039798326) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 193520556818520) (lf 7010483398720960593928) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408183) (lf 7453367395972985421850) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3457347) (lf 855785095008075808) (lf 286731)) (node (lf 1008911880453079184) (lf 94568469331996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421881) (lf 864793387868880954) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 6494019600652427411464) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 3375485) (lf 8781541983078813581350) (lf 1155211)) (node (lf 101166882259080) (lf 123158187999296) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302181955) (lf 1026943867054456904) (lf 5302181955) (lf 5302181955)) (node (lf 16175194319) (lf 8781343810401557757964) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 810733704162213916) (lf 7969903275824812474438) (lf 1543675923)) (node (lf 62126769446929) (lf 1035913683047874588) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174932173) (lf 1103489669972656136) (lf 16174932173) (lf 16174932173)) (node (lf 136905573990584) (lf 7969714097152671875092) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 18143888236557) (lf 102259413696523) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 8412634130898297126964) (lf 16711622837) (lf 16711622837)) (node (lf 136354476007636) (lf 5534653800828964536328) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277083) (lf 7969849206241004863510) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3342667) (lf 7453232293481722200100) (lf 1335443)) (node (lf 15235113123) (lf 105564659515436) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 9371954898024021098554) (lf 4765294659) (lf 4765294659)) (node (lf 6912794663) (lf 7231979435594699227144) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 10469212167) (lf 7453376411968333201450) (lf 112711552966797)) (node (lf 1417261) (lf 119860458373196) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 9150539935839179931724) (lf 5973286981) (lf 5973286981)) (node (lf 16175194289) (lf 7453232280287582666764) (lf 16175194289) (lf 16175194289))) (node (node (lf 46731190509587) (lf 864785690750451723) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953460881) (lf 864785690750533676) (lf 12953460881) (lf 12953460881)) (node (lf 745555) (lf 1103489670912180246) (lf 745555) (lf 745555)) (node (lf 140204243271870) (lf 7305703368091958116372) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 103914386137229) (lf 1035933476472012864) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911211163) (lf 8855473082258443518004) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489244874) (lf 7305577260705321746440) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211559) (lf 7305631313796454940698) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 7969849213937586257956) (lf 10000343173)) (node (lf 15369347237) (lf 119858847760436) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 8486457142587358347328) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 8781623031379431981064) (lf 8121016421) (lf 8121016421))) (node (node (lf 1187975) (lf 12885426187) (lf 882809992917844030) (lf 1187975)) (node (lf 103915728511117) (lf 125359358771296) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 8855473099850629562452) (lf 14698537163) (lf 14698537163)) (node (lf 1728691) (lf 7305793435686459179020) (lf 1728691) (lf 1728691))) (node (node (lf 954862087519248516) (lf 98960878764043) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1482805) (lf 8486457131592242069548) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 909817292534661156) (lf 119311307530389) (lf 119311307530389)) (node (lf 3514795) (lf 8781559987581718446100) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 1117009263874179083) (lf 6375858207) (lf 6375858207)) (node (lf 12684992669) (lf 1026926274868150326) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862863) (lf 8191029983444245594120) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178801) (lf 7231889373497756303386) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3457393) (lf 855785095410728998) (lf 1237127)) (node (lf 1035923583015338118) (lf 16107044918) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 1035940071326974024) (lf 117111747289221) (lf 117111747289221)) (node (lf 15973761226) (lf 5682272791614206427148) (lf 15973761226) (lf 15973761226))) (node (node (lf 2214731789) (lf 15301927012) (lf 7305793463174249873470) (lf 2214731789)) (node (lf 7449468967) (lf 8486276978811053899804) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 9371972933313251541088) (lf 6375989323) (lf 6375989323)) (node (lf 1040503) (lf 6051225691885624573972) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957989897410068490) (lf 116557561364534) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002857885867424759956) (lf 981883680853508148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986536471) (lf 134703329247300) (lf 7986536471) (lf 7986536471)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293649) (lf 1144037459110920203) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200686117051) (lf 1117009263874179126) (lf 140200686117051) (lf 140200686117051)) (node (lf 193520556769312) (lf 7969714090555602108424) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391803) (lf 8781559990880253329434) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 7453340377673756033056) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 10469572636) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 8486367067296275890234) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806341) (lf 7969759126551875895304) (lf 6778806341) (lf 6778806341))) (node (node (lf 1155085) (lf 3473789) (lf 8191327237512327004198) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 136352327729216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217785703672605851654) (lf 1035953265466703944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735727) (lf 7231844329804901122060) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5570256915) (lf 954848892238331932) (lf 5570256915) (lf 5570256915)) (node (lf 11879702701) (lf 8486529180390187106332) (lf 11879702701) (lf 11879702701)) (node (lf 16174915729) (lf 1103500665089097736) (lf 16174915729) (lf 16174915729)) (node (lf 2089087) (lf 7010501419716539875348) (lf 2089087) (lf 2089087))) (node (node (lf 1279039888305635340) (lf 1080966172666970123) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 9150539922645040398388) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 6272523563778688778248) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 7453376400973216923670) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3375445) (lf 7305676355290286866468) (lf 1089541)) (node (lf 55528894275619) (lf 119858310889516) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 8855473085556978401338) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 8191210127429340741640) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980976582794) (lf 11543830572) (lf 8191264189316566958122) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101460469257547055112) (lf 8486529206778466173004) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 811059) (lf 7305676342096147333132) (lf 811059) (lf 811059))) (node (node (lf 10182981046450943836164) (lf 1035922481355735084) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8855301943827497320592) (lf 7084387488397454164012) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916739) (lf 1103489671180615706) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 909828289731313684) (lf 3162371) (lf 3162371))) (node (node (lf 846763051944411276) (lf 1144019866924613643) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855787295844155546) (lf 9372026952319524274228) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1826911) (lf 5682272789415183171592) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 6493992588950267789338) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 125905692565637) (lf 131953475846196) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 9371954901322555981888) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121016393) (lf 6051198665889813790732) (lf 8121016393) (lf 8121016393))) (node (node (lf 1302667) (lf 1138760) (lf 999903583229689918) (lf 1302667)) (node (lf 846773498580123788) (lf 139653010145376) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 42336231399437) (lf 8412724223781565628506) (lf 42336231399437) (lf 42336231399437)) (node (lf 958549) (lf 7969885229540465754124) (lf 958549) (lf 958549))) (node (node (lf 86871553228934) (lf 1026919677798285323) (lf 86871553228934) (lf 86871553228934)) (node (lf 11363716796102272647188) (lf 9150566939844758159404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098997070630109332) (lf 1103489671985922086) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529))) (node (node (lf 14966595743) (lf 1008926172627337306) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956091) (lf 116553870278710) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621479630) (lf 7010456377123196321800) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309873) (lf 828759098794573850) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188959098322862084) (lf 3473779) (lf 972878685722574886) (lf 1188959098322862084)) (node (lf 12416589991) (lf 12482838586) (lf 12416589991) (lf 12416589991)) (node (lf 954875284410613892) (lf 981901273039798344) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130857051963562) (lf 7453160222693544607756) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288604689) (lf 15435874315) (lf 7453376422963449479230) (lf 3288604689)) (node (lf 12819243183) (lf 8486313007608072929308) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 974903) (lf 7010456383720266088468) (lf 974903) (lf 974903))) (node (node (lf 120407060603027) (lf 123154631229494) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680295) (lf 864790089333997620) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 118759604789336) (lf 5973385289) (lf 5973385289)) (node (lf 3178773) (lf 6494019608349008805910) (lf 3178773) (lf 3178773))) (node (node (lf 10625756967207516225552) (lf 1080989262411497483) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200551866527) (lf 1080983764853276726) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272225) (lf 7453223270889304653832) (lf 15101272225) (lf 15101272225)) (node (lf 3522875) (lf 7969732118148251156512) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7453376406470775062560) (lf 1335429)) (node (lf 11208532131) (lf 123155772080156) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 1026922976333332538) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 7969786148149640167432) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 8781442906086034505770) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 14630469704) (lf 102816082665643) (lf 102816082665643)) (node (lf 126457663250566) (lf 1080990361923141704) (lf 126457663250566) (lf 126457663250566)) (node (lf 17114718415) (lf 8191075021639542636556) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 1026906486276390940) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 9371981903129110954012) (lf 16174686383) (lf 16174686383)) (node (lf 131955221430416) (lf 1103475376589717516) (lf 131955221430416) (lf 131955221430416)) (node (lf 1720444884563640382) (lf 7305658332095684329492) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223397517) (lf 1144016569262653498) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814563866) (lf 8855419039062914973748) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 7453115184498247565320) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178785) (lf 8781559988681230073878) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 7231916400593078714404) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 131952938975276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713411) (lf 918839882200711232) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 8191237149027105013768) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 12080734260) (lf 7453340386469849055280) (lf 385041)) (node (lf 1351104630041640972) (lf 136353669906516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99739700883462732043010058) (lf 9150566961834990714964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 7453277316283856453644) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626117) (lf 1116987274916986924) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 9371810775139363586092) (lf 3959873587) (lf 3959873587)) (node (lf 981901281160872082) (lf 1103489671583268896) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227907) (lf 7305766418486741418004) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 139647037456456) (lf 2214846487) (lf 2214846487)) (node (lf 12685107381) (lf 1026922976333217846) (lf 12685107381) (lf 12685107381)) (node (lf 6510338127) (lf 6272568599774962565128) (lf 6510338127) (lf 6510338127)) (node (lf 3260715) (lf 7969732114849716273178) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3506533) (lf 6494019617145101828134) (lf 13221798021)) (node (lf 56628540137507) (lf 12885426230) (lf 56628540137507) (lf 56628540137507)) (node (lf 97926090784102505085681668) (lf 8855473088855513284672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121098313) (lf 828743704692031500) (lf 8121098313) (lf 8121098313))) (node (node (lf 1433735) (lf 14227767307) (lf 999906881764573252) (lf 1433735)) (node (lf 3288719403) (lf 139653278580836) (lf 3288719403) (lf 3288719403)) (node (lf 182524098150412) (lf 8855464095949909688410) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007253) (lf 8781559983183671934988) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 1116991671687872523) (lf 1269787) (lf 1269787)) (node (lf 103915996995749) (lf 8486529189186280128556) (lf 103915996995749) (lf 103915996995749)) (node (lf 6376071239) (lf 1103512761730449446) (lf 6376071239) (lf 6376071239)) (node (lf 3326217) (lf 8191048005539336503318) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 1144034161448697946) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148527) (lf 126450682888246) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144037465621381278) (lf 7969687068957837836296) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3473717) (lf 909828290133966874) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1188989885118226438) (lf 3375481) (lf 7453340380972290916390) (lf 1188989885118226438)) (node (lf 11879620745) (lf 126456320278586) (lf 11879620745) (lf 11879620745)) (node (lf 1026937276964839556) (lf 1080980466318344264) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826572574799) (lf 6272586616372495335436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187981) (lf 16107266160) (lf 7969903271426765963326) (lf 1187981)) (node (lf 16040452267) (lf 837755297430192156) (lf 16040452267) (lf 16040452267)) (node (lf 1958095) (lf 9372026979807314968678) (lf 1958095) (lf 1958095)) (node (lf 139654621749478) (lf 7969687075554907602964) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 120409073868947) (lf 131948911968267) (lf 120409073868947) (lf 120409073868947)) (node (lf 65425170161703) (lf 954862082686779444) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901705) (lf 891820486211190852) (lf 8120901705) (lf 8120901705)) (node (lf 3162391) (lf 855785094336987158) (lf 3162391) (lf 3162391))) (node (node (lf 106113677893777) (lf 1144039658134208523) (lf 106113677893777) (lf 106113677893777)) (node (lf 9371810785588751483038) (lf 1035953265466703926) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6778806339) (lf 828753600028393480) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 7453232291282698944544) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 7305703374689027883040) (lf 155653)) (node (lf 1008894837821505680) (lf 1144040758518464614) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 175926223028272) (lf 1144040757645852726) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 7969741112153366380552) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 3506553) (lf 7453376409769309945894) (lf 221195)) (node (lf 96768164659336) (lf 112163071557696) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302198343) (lf 1080983764853276744) (lf 5302198343) (lf 5302198343)) (node (lf 13503584176538181550126) (lf 7305604284502109274124) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1319057) (lf 17046683659) (lf 8191246189211708604484) (lf 1319057)) (node (lf 35737416622125) (lf 981870486714122268) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714439) (lf 1103472077786349576) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437720) (lf 7231844334202947633172) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8043618172539877081226) (lf 864793387331960843) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11437512784544503578646) (lf 1080962874132201524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 1103512763877933126) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162395) (lf 999900282413105174) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3244363) (lf 6272640672762163413028) (lf 1204363)) (node (lf 12013854883) (lf 139648446742556) (lf 12013854883) (lf 12013854883)) (node (lf 869299194036617376) (lf 8265096210403906191418) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 972878683709308936) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 94567060045835) (lf 8191210146121038413866) (lf 112711552868493)) (node (lf 12550791339) (lf 16643981384) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 1144050653250650184) (lf 5973286983) (lf 5973286983)) (node (lf 1974385) (lf 6272640659568023879692) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 810742494416699403) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 8412526040109193527340) (lf 106114751766673) (lf 106114751766673)) (node (lf 696403) (lf 1103475377126588436) (lf 696403) (lf 696403)) (node (lf 140204310257855) (lf 7453250299084138692628) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88521223348365) (lf 981890277923356683) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399648939) (lf 8855464075059188760628) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066907) (lf 5903624711100845686792) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 6493974574551758274586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 7231979450987862016036) (lf 4630683653)) (node (lf 125905692565667) (lf 12080185396) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 1116998268757803072) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720617126) (lf 8191264170624869285896) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647215) (lf 12482723851) (lf 7969885249331675054128) (lf 647215)) (node (lf 103915460059301) (lf 131956025983066) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 8486529211176512684116) (lf 13758980291) (lf 13758980291)) (node (lf 2023603) (lf 7305766414088694906892) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519248530) (lf 864790088797028363) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824099) (lf 1116987273641525292) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 134702523777060) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3416479) (lf 7453376399873705295892) (lf 3416479) (lf 3416479))) (node (node (lf 6375596059) (lf 981901276328181844) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 954868679756480566) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 7305586267904576503816) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 6494019610548032061466) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3285391) (lf 7453277330577507614758) (lf 319495)) (node (lf 11745419427) (lf 15033172022) (lf 11745419427) (lf 11745419427)) (node (lf 125907840311491) (lf 981896874993221704) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040878251) (lf 7969660049559096819724) (lf 16040878251) (lf 16040878251))) (node (node (lf 7600842271574581133446) (lf 15033491552) (lf 999910180299456586) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 139654083887216) (lf 4228243499) (lf 4228243499)) (node (lf 112713499443340) (lf 9372063002007264231514) (lf 112713499443340) (lf 112713499443340)) (node (lf 991351) (lf 7010438369321756573716) (lf 991351) (lf 991351))) (node (node (lf 85231410240267290920763402) (lf 105557411676171) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101716973625493) (lf 9150666019036560490540) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986733127) (lf 1103500667370799146) (lf 7986733127) (lf 7986733127)) (node (lf 3293453) (lf 6272631657866327261206) (lf 3293453) (lf 3293453))) (node (node (lf 35736342732817) (lf 1080987063388209163) (lf 35736342732817) (lf 35736342732817)) (node (lf 96114251527134608588390430) (lf 1008922871206674486) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457315872) (lf 7231844327605877866504) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424567) (lf 7453376403172240179226) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 891813892027105312) (lf 548875)) (node (lf 1008911880453062800) (lf 98966515908636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691421873) (lf 7822284280641524072506) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859779) (lf 7010528434717234380808) (lf 1859779) (lf 1859779))) (node (node (lf 1269899) (lf 3391869) (lf 7969903258232626429990) (lf 1269899)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (node (lf 56630151012419) (lf 1035951066443415624) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175194287) (lf 6051252709085342334988) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 85771235541020) (lf 8191327255104513048646) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 1116978477548503068) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16175079631) (lf 1103490769484300296) (lf 16175079631) (lf 16175079631)) (node (lf 3113076) (lf 6272631656766815633428) (lf 3113076) (lf 3113076))) (node (node (lf 15944730714125) (lf 954865381221548043) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 8486421107193269551156) (lf 16711688377) (lf 16711688377)) (node (lf 16644776148) (lf 5682227753418909384712) (lf 16644776148) (lf 16644776148)) (node (lf 3293467) (lf 8191210135125922136086) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3440973) (lf 7969741127546529169444) (lf 1597587)) (node (lf 8338730055520019054755) (lf 11543314476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 8486529196882861523002) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 7305766411889671651336) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 6346382602072256233604) (lf 10470088732) (lf 7969885246033140170794) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 136353133035596) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 9371900864724097204300) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175186096) (lf 8781397853597086302220) (lf 16175186096) (lf 16175186096))) (node (node (lf 46731190509573) (lf 94562832187403) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174817457) (lf 94562832269356) (lf 16174817457) (lf 16174817457)) (node (lf 680003) (lf 1103490770423824406) (lf 680003) (lf 680003)) (node (lf 140204243140798) (lf 7453277320681902964756) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 720662262378037388) (lf 1035933476740448320) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816351084699) (lf 9150620987438333214772) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489244826) (lf 7453151213295266594824) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227943) (lf 7453205266386399789082) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 7453367401470543560740) (lf 11074084997)) (node (lf 12148056197) (lf 123157382692916) (lf 12148056197) (lf 12148056197)) (node (lf 42336097181763) (lf 9371900858127027437632) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040457) (lf 5534689831825006821388) (lf 6913040457) (lf 6913040457))) (node (node (lf 1302673) (lf 12886040640) (lf 891817192172601406) (lf 1302673)) (node (lf 103915460010125) (lf 126458870415456) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 9150621005030519259220) (lf 14698504387) (lf 14698504387)) (node (lf 1108019663920054450) (lf 7453367388276404027404) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237015) (lf 981883683873701940) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 8855392013067104190508) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 1103500666968145956) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 5903651740395191353366) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 1117009265149542484) (lf 10805829787) (lf 10805829787)) (node (lf 7084401006900703232156) (lf 1035933474257109046) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862815) (lf 8781325793804024987656) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211569) (lf 7305676349792728727578) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3482023) (lf 882806693175001126) (lf 1368199)) (node (lf 11879637157) (lf 16643981366) (lf 11879637157) (lf 11879637157)) (node (lf 125907840311429) (lf 1080976068271767624) (lf 125907840311429) (lf 125907840311429)) (node (lf 15973761194) (lf 5903633720499123699724) (lf 15973761194) (lf 15973761194))) (node (node (lf 3288473613) (lf 15301640203) (lf 7453367415764194721854) (lf 3288473613)) (node (lf 7449600047) (lf 810733699665920028) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 9372026976508780085344) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 6125012668180596998164) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008792731) (lf 119852807667723) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 1080962874132054068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856315781190) (lf 134703463465030) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808796176) (lf 1144037459983581280) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200686117039) (lf 1144030862041055286) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321433) (lf 8191075019440519381000) (lf 15101321433) (lf 15101321433)) (node (lf 3440955) (lf 7231862355198526914592) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 7305793446681575456800) (lf 1106053)) (node (lf 2886000675) (lf 112160655638556) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 9150449853951027707962) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806309) (lf 8191120055436793167880) (lf 6778806309) (lf 6778806309))) (node (node (lf 24740957921293) (lf 3506557) (lf 7010555475006696325162) (lf 24740957921293)) (node (lf 10994466657705893576714) (lf 139650862661696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 113263053914246) (lf 1080989262411497544) (lf 113263053914246) (lf 113263053914246)) (node (lf 17114718439) (lf 7305631306099873546252) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 981870486713761803) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 8855464061865049227292) (lf 106114751783085) (lf 106114751783085)) (node (lf 16175079569) (lf 666609718516678668) (lf 16175079569) (lf 16175079569)) (node (lf 69826975096895) (lf 7453223277486374420500) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1279038238836817932) (lf 1116994970222805003) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 32439015923739) (lf 9371900851529957670964) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 828739306377019400) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440925) (lf 7969885235038023893014) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3391829) (lf 7453250307880231714852) (lf 872488965)) (node (lf 29140078338053) (lf 123156845821996) (lf 29140078338053) (lf 29140078338053)) (node (lf 6644392003) (lf 9371981919621785370682) (lf 6644392003) (lf 6644392003)) (node (lf 127008828350631) (lf 7305793433487435923464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980775231620) (lf 11543085067) (lf 8781559999676346351658) (lf 7527046286980775231620)) (node (lf 11068262641749675245580) (lf 125358553464916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1663051) (lf 8855464088253328293964) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987))) (node (node (lf 99516339626131) (lf 1080958476085461003) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1103490770692259866) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 972878684514615316) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413179532) (lf 116553870278663) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 846779546229620890) (lf 102259413696566) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510338139) (lf 5903633718300100444168) (lf 6510338139) (lf 6510338139)) (node (lf 3162411) (lf 828752501724708890) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 8191246171619522560036) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 136351522422836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 8855464081656258527296) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121098341) (lf 6124985642184786214924) (lf 8121098341) (lf 8121098341))) (node (node (lf 1433739) (lf 13691314252) (lf 891820490707484740) (lf 1433739)) (node (lf 846771849111306380) (lf 126459138850916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 182524098199620) (lf 8855446081551400173658) (lf 182524098199620) (lf 182524098199620)) (node (lf 958517) (lf 8781541968785162420236) (lf 958517) (lf 958517))) (node (node (lf 86871553228934) (lf 1035926879402246196) (lf 86871553228934) (lf 86871553228934)) (node (lf 1387172460461588500) (lf 9371927868729675431980) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9002984002601856041108) (lf 1103490771497566246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 7305604289999667413014) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 1080983764853276679) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211759) (lf 119852807815222) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 7231817306008113594376) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 7305703371390492999706) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3506547) (lf 999900283486847014) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 119859250413626) (lf 11879637129) (lf 11879637129)) (node (lf 1026932878448541828) (lf 1008922871206674504) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 7969669056758351577100) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 15436177510) (lf 7969885257028256448574) (lf 9731940489)) (node (lf 16040468655) (lf 8855247889082935050268) (lf 16040468655) (lf 16040468655)) (node (lf 1695947) (lf 9150666049822886068324) (lf 1695947) (lf 1695947)) (node (lf 17114800375) (lf 7231817312605183361044) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073885339) (lf 125351036895243) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307680279) (lf 8043645206227906461748) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901717) (lf 134704671424600) (lf 8120901717) (lf 8120901717)) (node (lf 3195157) (lf 7453250300183650320406) (lf 3195157) (lf 3195157))) (node (node (lf 106113677910173) (lf 1117018060974129252) (lf 106113677910173) (lf 106113677910173)) (node (lf 864796144299262110) (lf 1117012562409111606) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709958062240) (lf 7969732104954111623176) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162431) (lf 8191093047033168429088) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 7969885240535582031904) (lf 1597573)) (node (lf 11476967587) (lf 125354795368476) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 1035930175722291258) (lf 106115288670369) (lf 106115288670369)) (node (lf 134155788370116) (lf 855785093397463048) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 909828291207708714) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 15033172040) (lf 11745468587) (lf 11745468587)) (node (lf 1035941177349128326) (lf 1117019159478976584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718383) (lf 6272631652368769122316) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 1035913685262712860) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 9372026939125384740892) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069697327248) (lf 134702523580428) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1720444884563509310) (lf 7453232284685629177876) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 103914654638235) (lf 105562176553024) (lf 103914654638235) (lf 103914654638235)) (node (lf 1414162721943142426) (lf 9150566944242804670516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224209946) (lf 7969624018563054534664) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211553) (lf 8191327228716233981974) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 7453277329477995986980) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 136350985551916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161584323) (lf 954868679756546112) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 7453376393276635529224) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647185) (lf 1105974) (lf 7969849220534656024624) (lf 647185)) (node (lf 1351106279510409228) (lf 139652204838996) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12175202411205714526218) (lf 8486511196778003169364) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007251) (lf 891813890684928012) (lf 2007251) (lf 2007251))) (node (node (lf 117110136348821) (lf 1144008871808172043) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 954857684640268332) (lf 3691405347) (lf 3691405347)) (node (lf 1744981) (lf 891800695001890848) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 7453340371076686266388) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 954875280517398604) (lf 4228128799) (lf 4228128799)) (node (lf 12685107373) (lf 1035930175722176566) (lf 12685107373) (lf 12685107373)) (node (lf 8523620447) (lf 6493929528659879837704) (lf 8523620447) (lf 8523620447)) (node (lf 3309867) (lf 6272640667264605274138) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3228009) (lf 828755801064947750) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 589878) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 9150620994035402981440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621361844068073572) (lf 7010429357724455305228) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 1695879) (lf 14228217940) (lf 909835988728627270) (lf 1695879)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (node (lf 13758980293) (lf 9150612001129799385178) (lf 13758980293) (lf 13758980293)) (node (lf 2007221) (lf 8191327223218675843084) (lf 2007221) (lf 2007221))) (node (node (lf 32437673631771) (lf 1116991672963498036) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996995733) (lf 9150611975841031946284) (lf 103915996995733) (lf 103915996995733)) (node (lf 6376071191) (lf 1103489672254357546) (lf 6376071191) (lf 6376071191)) (node (lf 3178765) (lf 6272613643467817746454) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 1026943869403299936) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148511) (lf 131948912115766) (lf 34638576148511) (lf 34638576148511)) (node (lf 1144036915530023070) (lf 8191047997842755108872) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3506485) (lf 7453340374375221149722) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9731907717) (lf 3408249) (lf 7969849215037097885734) (lf 9731907717)) (node (lf 12416491657) (lf 131953878499386) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 1117009263874179144) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 6493947545257412608012) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 16644104312) (lf 8781560010671462629438) (lf 10805715081)) (node (lf 12819226791) (lf 9150422815860589019164) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 1103458883646619656) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 6051252713483388846100) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 136347495350283) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 65425170161687) (lf 981883680853655604) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287332425) (lf 1103490773510832196) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211543) (lf 882806692101259286) (lf 3211543) (lf 3211543))) (node (node (lf 123705863938193) (lf 1080990363466727526) (lf 123705863938193) (lf 123705863938193)) (node (lf 1144019871287591070) (lf 1080989262411497526) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6913024067) (lf 7010510420318724866056) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 8191102054232423186464) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 7453277327278972731424) (lf 286725)) (node (lf 1008911880453079196) (lf 1117024658312331376) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 175926223028256) (lf 1144046255204073526) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892579) (lf 8191102041038283653128) (lf 1892579) (lf 1892579))) (node (node (lf 352267) (lf 3187075) (lf 7969885243834116915238) (lf 352267)) (node (lf 101166211170440) (lf 116561118134336) (lf 101166211170440) (lf 101166211170440)) (node (lf 56630151028807) (lf 1117012562409111624) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194343) (lf 7453178237092054122508) (lf 16175194343) (lf 16175194343))) (node (node (lf 1450129) (lf 17046790270) (lf 8781541999571487998020) (lf 1450129)) (node (lf 35737416605713) (lf 1008892084880998428) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845519) (lf 1103475376321282056) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437688) (lf 7305631310497920057364) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 864793392365174842) (lf 1286173) (lf 1286173)) (node (lf 11437512784544503480342) (lf 1116991671688036404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354476007636) (lf 1103503968053215306) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195163) (lf 7305766419586253045782) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3260747) (lf 828753601907441700) (lf 1335435)) (node (lf 15235080355) (lf 98967589650476) (lf 15235080355) (lf 15235080355)) (node (lf 869298094524989600) (lf 9371900854828492554298) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7449927751) (lf 999900281473581064) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 9328574471) (lf 7305793452179133595690) (lf 95118293049477)) (node (lf 12550758563) (lf 17046683720) (lf 12550758563) (lf 12550758563)) (node (lf 48933166964745) (lf 8265096220299510841420) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584210993) (lf 828753600296828940) (lf 7584210993) (lf 7584210993))) (node (node (lf 7748434236364146507923) (lf 94561624227851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 8486313016404165951532) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 1103489670777962516) (lf 6107603027) (lf 6107603027)) (node (lf 140203773386943) (lf 828759098391920660) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 103914654638229) (lf 1008911876090232843) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399583387) (lf 9150611980239078457396) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 6124985639985762959368) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227941) (lf 7010483408616565243930) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 7305766427282834440228) (lf 4630814725)) (node (lf 12148121765) (lf 112162266251316) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 1144019866924679232) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 8781559980984648679432) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 12483387450) (lf 7969903263730184568880) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 136354072559706) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698520779) (lf 8855464092651374805076) (lf 14698520779) (lf 14698520779)) (node (lf 1859795) (lf 7453340366678639755276) (lf 1859795) (lf 1859795))) (node (node (lf 954862087049461892) (lf 98960878764039) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 1144008871808401452) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 1103489671851704356) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3449251) (lf 7969885233938512265236) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 1008922873824018516) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 981890277923356726) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862875) (lf 7453160220494521352200) (lf 140202833862875) (lf 140202833862875)) (node (lf 3506477) (lf 828755800259641370) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3309935) (lf 7969786164642314584102) (lf 581639)) (node (lf 15503515811) (lf 15301640246) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182403) (lf 1008918473160097864) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040681643) (lf 8191020978444014092300) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187857) (lf 15033171979) (lf 1071967774337515594) (lf 1187857)) (node (lf 7449468971) (lf 139654620758136) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 8486529217773582450784) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 7305586274501646270484) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 4832280587) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103915996881045) (lf 9372026947921477763116) (lf 103915996881045) (lf 103915996881045)) (node (lf 6375923735) (lf 909823889604427824) (lf 6375923735) (lf 6375923735)) (node (lf 3162383) (lf 7453223278585886048278) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777233) (lf 1117015861950873696) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691405487) (lf 1026937269984591926) (lf 106115691405487) (lf 106115691405487)) (node (lf 193520556818464) (lf 7305631303900850290696) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522871) (lf 7969885237237047148570) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 909828290536620064) (lf 286739)) (node (lf 1335331) (lf 10469425180) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 8265006138411358617658) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859747) (lf 7305676339897124077576) (lf 1859747) (lf 1859747))) (node (node (lf 1400971) (lf 3416479) (lf 8191264187117543702566) (lf 1400971)) (node (lf 32438747504683) (lf 126456722931776) (lf 32438747504683) (lf 32438747504683)) (node (lf 6912794691) (lf 1117015860944044104) (lf 6912794691) (lf 6912794691)) (node (lf 140203907735783) (lf 6272613637970259607564) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1812127763) (lf 837755296490422283) (lf 8781623065464292442182) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 1144000075715379228) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16175079629) (lf 909801899371872264) (lf 16175079629) (lf 16175079629)) (node (lf 2007229) (lf 6493992585651732906004) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 1026922976333217803) (lf 18143888187405) (lf 18143888187405)) (node (lf 136352328261812) (lf 8265096207105371308084) (lf 136352328261812) (lf 136352328261812)) (node (lf 16644833497) (lf 5903588682303826657288) (lf 16644833497) (lf 16644833497)) (node (lf 3326235) (lf 7305793441184017317910) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3457357) (lf 6494019616045590200356) (lf 1597603)) (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 8855464078357723643962) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 7453340364479616499720) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7526974222789667537028) (lf 10469212171) (lf 8781541985277836836906) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 139651667968076) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899512329) (lf 8855419052257054507084) (lf 4899512329) (lf 4899512329)) (node (lf 974931) (lf 6494019602851450667020) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 1008900880973791243) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686353) (lf 981879282806997036) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 1103492969447112726) (lf 6107586627) (lf 6107586627)) (node (lf 140203706269886) (lf 882806691967041556) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 846764701413228692) (lf 1080969471201902603) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 855787295844221098) (lf 9371981916323250487348) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122060489179290) (lf 7969660047360073564168) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260711) (lf 7969714100451206758426) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 8191237164420267802660) (lf 13221568645)) (node (lf 15369412773) (lf 125356405981236) (lf 15369412773) (lf 15369412773)) (node (lf 46734412128323) (lf 8412697187890150195264) (lf 46734412128323) (lf 46734412128323)) (node (lf 8121098343) (lf 5682263784414951669772) (lf 8121098343) (lf 8121098343))) (node (node (lf 1433745) (lf 589831) (lf 909831590682116158) (lf 1433745)) (node (lf 846773498580123812) (lf 131956428636256) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8043708269824413548682) (lf 9150666041026793046100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991349) (lf 7969876222341210996748) (lf 991349) (lf 991349))) (node (node (lf 3691241495) (lf 981883680853491723) (lf 3691241495) (lf 3691241495)) (node (lf 1387172460461703204) (lf 9150539918246993887276) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 119311307415701) (lf 101166210785318) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 6272586621870053474326) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 1144030862041055243) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 1116998268757737526) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 5903651732698609958920) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244337) (lf 7453250302382673575962) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3359091) (lf 891813892429758502) (lf 1630343)) (node (lf 12416508069) (lf 17046683702) (lf 12416508069) (lf 12416508069)) (node (lf 125908377182341) (lf 1117004865827602504) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973564586) (lf 6272568601973985820684) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214731785) (lf 15301959780) (lf 7969876249829001691198) (lf 2214731785)) (node (lf 11879702699) (lf 8043591149838238384156) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 9372063005305799114848) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 6272586620770541846548) (lf 974951) (lf 974951))) (node (node (lf 120407194837147) (lf 119856096297014) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002857884217955877012) (lf 8043618184630142189620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 111063023394890) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 7453232285785140805654) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884652048) (lf 1035953267681312868) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200686117023) (lf 1008926169741606966) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025179297) (lf 6272631650169745866760) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473723) (lf 7305649331493499338784) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 7453367399271520305184) (lf 1138821)) (node (lf 6644097059) (lf 116558702215196) (lf 6644097059) (lf 6644097059)) (node (lf 106115557171377) (lf 954865381221662778) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778560549) (lf 7305703361494888349704) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3539325) (lf 7305703380186586021930) (lf 42334217805837)) (node (lf 10994520702001000833034) (lf 13690830920) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1035941177349128326) (lf 1117018059967332424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 7453205258689818394636) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 1008892084880637963) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 9371972895929856196636) (lf 132503030849709) (lf 132503030849709)) (node (lf 131956429406412) (lf 1103463281961631756) (lf 131956429406412) (lf 131956429406412)) (node (lf 69826438225983) (lf 6272640663966070390804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279039888305586188) (lf 1116994971498381370) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629418) (lf 8412697181293080428596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 7010393326728413020168) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 8191246163922941165590) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 8781415881189735350308) (lf 1409359877)) (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 97322144410151951708749891) (lf 9372026955618059157562) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805726941383) (lf 7453367386077380771848) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 11543863340) (lf 909828291610361904) (lf 139275)) (node (lf 1351106279510458404) (lf 126458065109076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 50033081294923) (lf 9150611993433217990732) (lf 50033081294923) (lf 50033081294923)) (node (lf 13651122103079349665842) (lf 8781415867995595816972) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108525670547) (lf 1116987274648551468) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 9371783753541599313964) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 909811794976522266) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 1071957876316946452) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 125353654517832) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 954865381221548086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034767) (lf 6051207670890045292552) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195179) (lf 7305649328194964455450) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 7969903257133114802212) (lf 11074183301)) (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 9150611986836148224064) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584129097) (lf 6272559594774731063308) (lf 7584129097) (lf 7584129097))) (node (node (lf 1695883) (lf 13691347020) (lf 909834889216999492) (lf 1695883)) (node (lf 846773498580074636) (lf 131956697071716) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 182524098199564) (lf 9150593986731289870426) (lf 182524098199564) (lf 182524098199564)) (node (lf 2040053) (lf 7969903243938975268876) (lf 2040053) (lf 2040053))) (node (node (lf 10134634630) (lf 1080962874132037643) (lf 10134634630) (lf 10134634630)) (node (lf 103916265447603) (lf 9150593961442522431532) (lf 103916265447603) (lf 103916265447603)) (node (lf 1098995421161226388) (lf 909818392046288934) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 7453178242589612261398) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 1117012562409111563) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211743) (lf 123151745351734) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144037465621479582) (lf 7305604282303086018568) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391797) (lf 7453277323980437848090) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3539315) (lf 1071957877524906022) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 123157785346106) (lf 12416508041) (lf 12416508041)) (node (lf 1026937276495052932) (lf 1026937269984591944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826572574823) (lf 6051225687487578062860) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715085) (lf 16107233392) (lf 8191246185913173721150) (lf 10805715085)) (node (lf 11745452199) (lf 85766739247132) (lf 11745452199) (lf 11745452199)) (node (lf 1695943) (lf 9372026978707803340900) (lf 1695943) (lf 1695943)) (node (lf 16712130791) (lf 7305604288900155785236) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 126452897726518) (lf 120407194820755) (lf 120407194820755)) (node (lf 30239992635415) (lf 8412580087702768582708) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 909831586185822270) (lf 6510288969) (lf 6510288969)) (node (lf 3227925) (lf 7453277321781414592534) (lf 3227925) (lf 3227925))) (node (node (lf 123705863954589) (lf 1117018059967332363) (lf 123705863954589) (lf 123705863954589)) (node (lf 1144019871287689390) (lf 1117015860944044086) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1859683) (lf 8191093033839028895752) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 828753601639006240) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 8191246169420499304480) (lf 1204359)) (node (lf 12013838499) (lf 126454307012636) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118384) (lf 1080966172667084858) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134155788370084) (lf 882806691161735176) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 81000834017453136196747268) (lf 3441023) (lf 7231979454286396899370) (lf 81000834017453136196747268)) (node (lf 11611234467) (lf 15301640264) (lf 11611234467) (lf 11611234467)) (node (lf 48933166964805) (lf 1144040757645852744) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773452495) (lf 6493992581253686394892) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013723795) (lf 1116978477548142603) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 810742495758942252) (lf 12953460909) (lf 12953460909)) (node (lf 131956429406352) (lf 891789699885613068) (lf 131956429406352) (lf 131956429406352)) (node (lf 1720444884026638398) (lf 6494019607249497178132) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 86322065875085) (lf 105557948629003) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834533905444192282) (lf 8412724202890844700724) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558295504352788506) (lf 8190984947447971807240) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244321) (lf 6051252716781923729434) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 7969786163542802956324) (lf 2483134469)) (node (lf 11611185315) (lf 139649520484396) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 981890277923422272) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 7969885227341442498568) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385035) (lf 442379) (lf 7305793455477668479024) (lf 385035)) (node (lf 97318390292645) (lf 123159932829786) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175256455500754599946) (lf 8855446078252865290324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007219) (lf 909828289194442764) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283269) (lf 98959670804491) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 981879282807144492) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 1103490771094913056) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 7305793440084505690132) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 1117004865827602443) (lf 6375612447) (lf 6375612447)) (node (lf 12685107357) (lf 1080966172666970166) (lf 12685107357) (lf 12685107357)) (node (lf 6376087631) (lf 828744803935240200) (lf 6376087631) (lf 6376087631)) (node (lf 3375405) (lf 828753601236353050) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3309929) (lf 7305676356389798494246) (lf 1105927)) (node (lf 10847144907794593103878) (lf 13690830902) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 9371981922920320254016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621357445350457416) (lf 7231790286609372577804) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1433759) (lf 14630838362) (lf 972886383511928902) (lf 1433759)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (node (lf 13758980237) (lf 9371972930014716657754) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 5682272796012252938260) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 1144013269854748683) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517816152213) (lf 8855473077860397006892) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973270551) (lf 1103490771766001706) (lf 5973270551) (lf 5973270551)) (node (lf 3195149) (lf 6493974572352735019030) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 1026943867054456843) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 136347495497782) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 6051252706886319079432) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 8191210137324945391642) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 8781505954281794551846) (lf 79174032212100)) (node (lf 12416589961) (lf 136351925076026) (lf 12416589961) (lf 12416589961)) (node (lf 43435608825923) (lf 1008926169741606984) (lf 43435608825923) (lf 43435608825923)) (node (lf 13503521126143398363182) (lf 828747003226963980) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456905) (lf 16643981323) (lf 8191327250706466537534) (lf 11879456905)) (node (lf 16040452263) (lf 864776895194464284) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 1103463281693196296) (lf 14966972619) (lf 14966972619)) (node (lf 8121147481) (lf 6272613642368306118676) (lf 8121147481) (lf 8121147481))) (node (node (lf 8043492070650799079562) (lf 136348770959414) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 65424633159703) (lf 1008905279020531764) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 1103492972534120516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 891813891356016662) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454621) (lf 1080990363735162982) (lf 123708011454621) (lf 123708011454621)) (node (lf 1144019321196232862) (lf 1144039658134208566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504023779) (lf 7231871349203642138632) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 7305676353091263610912) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 8191147090228696973344) (lf 548869)) (node (lf 8265006124671624773776) (lf 1144046255204073483) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 175926222913568) (lf 1144050653250650166) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 8781397851398063046664) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 3219847) (lf 8191246172719034187814) (lf 614411)) (node (lf 101166882275464) (lf 119859653066816) (lf 101166882275464) (lf 101166882275464)) (node (lf 6912811079) (lf 1144034160575987784) (lf 6912811079) (lf 6912811079)) (node (lf 17114734831) (lf 7969687071156861091852) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 810733698323546123) (lf 8191327254005001420868) (lf 1204243)) (node (lf 62126769446957) (lf 1026906483658915868) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101190349) (lf 134702523547656) (lf 15101190349) (lf 15101190349)) (node (lf 1121531563521802424) (lf 7453205263087864905748) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888236565) (lf 102263641669690) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 1144013269854912564) (lf 12953526453) (lf 12953526453)) (node (lf 15034163412) (lf 5460866824533992112136) (lf 15034163412) (lf 15034163412)) (node (lf 3244315) (lf 7453340372176197894166) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3293515) (lf 7305658340891777351716) (lf 1597579)) (node (lf 12013887651) (lf 11543167020) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 8412697184591615311930) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 1071957875511640072) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 126452897726475) (lf 7453367404769078444074) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 116561923440716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4899528713) (lf 8486457149184428113996) (lf 4899528713) (lf 4899528713)) (node (lf 202317723713584) (lf 7305658327697637818380) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1220629) (lf 837764092583575563) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 837764092583657516) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933443) (lf 1103492969312894996) (lf 5704933443) (lf 5704933443)) (node (lf 140204243271902) (lf 7010555462912068419604) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 103914654638221) (lf 1026926274868150283) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276699) (lf 9371972909123995729972) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 828743704423596040) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 7231844337501482516506) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 7453340379872779288612) (lf 9463472261)) (node (lf 11611185285) (lf 116560312827956) (lf 11611185285) (lf 11611185285)) (node (lf 15235375299) (lf 8265096213702441074752) (lf 15235375299) (lf 15235375299)) (node (lf 7584145509) (lf 8191327221019652587528) (lf 7584145509) (lf 7584145509))) (node (node (lf 1187979) (lf 12886007872) (lf 8781560002974881234992) (lf 1187979)) (node (lf 97318390243469) (lf 139652607492186) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 9150611997831264501844) (lf 13893198019) (lf 13893198019)) (node (lf 1859763) (lf 7969849200743446724620) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 98965106786356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 837768498751226002) (lf 8412670155297269645356) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530437) (lf 1103490771363348516) (lf 119311307530437) (lf 119311307530437)) (node (lf 3482023) (lf 8191246162823429537812) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 1026937269984591883) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 1008911876090232886) (lf 12685058205) (lf 12685058205)) (node (lf 123710025195679) (lf 7969669054559328321544) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522861) (lf 7010528444612839030810) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3342703) (lf 8781442903887011250214) (lf 1122439)) (node (lf 15503581351) (lf 15435874358) (lf 15503581351) (lf 15503581351)) (node (lf 125908377247941) (lf 1026932871938015304) (lf 125908377247941) (lf 125908377247941)) (node (lf 15235375275) (lf 8781316788803793485836) (lf 15235375275) (lf 15235375275))) (node (node (lf 1140957193) (lf 15033524320) (lf 999917876880851032) (lf 1140957193)) (node (lf 4228243495) (lf 774704902646890524) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 8855464099248444571744) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 7453160227091591118868) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590957989897477251082) (lf 112159514787894) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857885867424759972) (lf 98960878780468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986733079) (lf 1103492971191943216) (lf 7986733079) (lf 7986733079)) (node (lf 3211535) (lf 7969732112650693017622) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 1117015860944044043) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405471) (lf 1080980466318344246) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315872) (lf 7453205256490795139080) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359035) (lf 8191264180520473935898) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 7305766425083811184672) (lf 548899)) (node (lf 2617548835) (lf 105563585773596) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 8412580091001303466042) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 7453250292487068925960) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3441021) (lf 8781559997477323096102) (lf 1663115)) (node (lf 32438613270563) (lf 131954281152576) (lf 32438613270563) (lf 32438613270563)) (node (lf 6912860231) (lf 1144037459110920264) (lf 6912860231) (lf 6912860231)) (node (lf 140203907735759) (lf 7010483400919983849484) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5570224147) (lf 864776894657298443) (lf 5570224147) (lf 5570224147)) (node (lf 11216124835161333678096) (lf 9371864809538799108124) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101173905) (lf 1103492968507588616) (lf 15101173905) (lf 15101173905)) (node (lf 1999036) (lf 828752501322055700) (lf 1999036) (lf 1999036))) (node (node (lf 1279039888305635348) (lf 1035930178205564986) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1531963) (lf 8412670159695316156468) (lf 1531963) (lf 1531963)) (node (lf 136354476007636) (lf 6051162634893771505672) (lf 136354476007636) (lf 136354476007636)) (node (lf 3375389) (lf 7453367393773962166294) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7010528450110397169700) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 116559775957036) (lf 29140078338083) (lf 29140078338083)) (node (lf 6644342851) (lf 9371972912422530613306) (lf 6644342851) (lf 6644342851)) (node (lf 131407143526599) (lf 7969849198544423469064) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046280383705464964) (lf 10470121500) (lf 7969903260431649685546) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 119860995244116) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286921) (lf 9371954907919625748556) (lf 5973286921) (lf 5973286921)) (node (lf 974899) (lf 7010528436916257636364) (lf 974899) (lf 974899))) (node (node (lf 10182836931262867980292) (lf 1026915279751708683) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132504104607889) (lf 1144008871808253996) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698586323) (lf 765696606900404250) (lf 14698586323) (lf 14698586323)) (node (lf 1148553160883421374) (lf 891813891221798932) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 846764701413228684) (lf 1116998270033264704) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 855787295844221082) (lf 9150666023434607001652) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410617757850) (lf 8191020976244990836744) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309863) (lf 6272631660065350516762) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 7453376408669798318116) (lf 10000375941)) (node (lf 15369281669) (lf 126455917625396) (lf 15369281669) (lf 15369281669)) (node (lf 55530505150531) (lf 9150566950839874437184) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584145481) (lf 5903624713299868942348) (lf 7584145481) (lf 7584145481))) (node (node (lf 1695889) (lf 1105992) (lf 972881985465417790) (lf 1695889)) (node (lf 792728653582860428) (lf 136354475212896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 9372026969911710318676) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 7453376395475658784780) (lf 958565) (lf 958565))) (node (node (lf 10256632915856606773254) (lf 1008905281906409524) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461703188) (lf 8855419034664868462636) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1098997070630109380) (lf 134702523793446) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178761) (lf 828747003898052630) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 1144030862913814612) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 112155286896694) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612319) (lf 6125012661583527231496) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260721) (lf 8781415875692177211418) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3424627) (lf 909828290939273254) (lf 1122313)) (node (lf 11208532105) (lf 105565599039546) (lf 11208532105) (lf 11208532105)) (node (lf 1026937276964839618) (lf 1144026463994478664) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15168258218) (lf 7305586270103599759372) (lf 15168258218) (lf 15168258218))) (node (node (lf 3288473609) (lf 15436144742) (lf 8191237178713918963774) (lf 3288473609)) (node (lf 11879702695) (lf 8412526031313100505116) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 8855473108646722584676) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 6493947549655459119124) (lf 7986798647) (lf 7986798647))) (node (node (lf 102814874558611) (lf 123151745204235) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002857885867424645268) (lf 9150422829054728552500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288981) (lf 134703731900490) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 7969741119849947774998) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919820304) (lf 1035953267949748324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200551866543) (lf 1026940568519524406) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321377) (lf 7305649318299359805448) (lf 15101321377) (lf 15101321377)) (node (lf 3506491) (lf 7453223284083444187168) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 8191237162221244547104) (lf 1204357)) (node (lf 6644129827) (lf 119857237147676) (lf 6644129827) (lf 6644129827)) (node (lf 106115557171361) (lf 981886979388538938) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134604253569890156580) (lf 7453277314084833198088) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 7453277332776530870314) (lf 80999653353768227677749252)) (node (lf 10994520702000933650442) (lf 14227767368) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 126457193447558) (lf 1144039658134208584) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 7969714092754625363980) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 1026906486007955484) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 8855473069064303984668) (lf 12953460911) (lf 12953460911)) (node (lf 123159128408208) (lf 720652914045222924) (lf 123159128408208) (lf 123159128408208)) (node (lf 1720444884563640414) (lf 828753600833699860) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88521223397525) (lf 1144016568389681163) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814629402) (lf 8486484157588052852788) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 7305541231908302716936) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522845) (lf 8191264178321450680342) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 7010555471708161441828) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 126455380754476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277955) (lf 9372062984415078187066) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 7969876220142187741192) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 12080701492) (lf 972878686393663536) (lf 253969)) (node (lf 1351106279510458380) (lf 131955623329876) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 50032947060803) (lf 8855419056655101018196) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 7010555458514021908492) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283283) (lf 1116987273641295883) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 864785691287486508) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1103492969715548186) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 7231979442191768993812) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 136348770959432) (lf 2214846491) (lf 2214846491)) (node (lf 12953559227) (lf 1008908577555300406) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701915) (lf 6124994647185017716744) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 7453223280784909303834) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3424613) (lf 8191264186018032074788) (lf 13221666949)) (node (lf 30239724199971) (lf 12482723894) (lf 30239724199971) (lf 30239724199971)) (node (lf 55531042086981) (lf 9371972915721065496640) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121000009) (lf 6493920523659648335884) (lf 8121000009) (lf 8121000009))) (node (node (lf 1302663) (lf 14228185172) (lf 972885284000301124) (lf 1302663)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (node (lf 1495237412451287052) (lf 8486529214475047567450) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 8191264172823892541452) (lf 2007269) (lf 2007269))) (node (node (lf 10604437638) (lf 1116991672695062580) (lf 10604437638) (lf 10604437638)) (node (lf 101716973740181) (lf 9371954890327439704108) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070629994644) (lf 1103492970520854566) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293449) (lf 7969687076654419230742) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 1117012563684425818) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956087) (lf 125351037042742) (lf 69823350956087) (lf 69823350956087)) (node (lf 9371954918371161129118) (lf 7453178234893030866952) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424565) (lf 891813891624452122) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188989884648439812) (lf 3252619) (lf 7305766428382346068006) (lf 1188989884648439812)) (node (lf 12416589989) (lf 125356808634426) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 1035944469373550664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897103) (lf 6125012663782550487052) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456909) (lf 16107044875) (lf 8781541996272953114686) (lf 11879456909)) (node (lf 12819226795) (lf 981870486713974812) (lf 12819226795) (lf 12819226795)) (node (lf 1827023) (lf 9150666050922397696102) (lf 1827023) (lf 1827023)) (node (lf 17114783975) (lf 7453178241490100633620) (lf 17114783975) (lf 17114783975))) (node (node (lf 120409073901723) (lf 126453166161974) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 918833285130944564) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967257) (lf 1103492972131467326) (lf 8120967257) (lf 8120967257)) (node (lf 3326229) (lf 7969786155846221561878) (lf 3326229) (lf 3326229))) (node (node (lf 123708011454623) (lf 1117018061242564708) (lf 123708011454623) (lf 123708011454623)) (node (lf 1144019871287689374) (lf 1144037459110920246) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6913040483) (lf 6272640657369000624136) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 7305658338692754096160) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 8191264183819008819232) (lf 1335431)) (node (lf 15235063971) (lf 131951865233436) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118368) (lf 1116994970222919738) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099004218327990436) (lf 891813890416492552) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293082253) (lf 3506559) (lf 7305766430581369323562) (lf 95118293082253)) (node (lf 12550774955) (lf 15435874376) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 1117024657037197384) (lf 4899528773) (lf 4899528773)) (node (lf 140203773452463) (lf 7010501415318493364236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 1116978478823964700) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 7822230229749414133804) (lf 11879686289) (lf 11879686289)) (node (lf 131956429389968) (lf 1103490769752735756) (lf 131956429389968) (lf 131956429389968)) (node (lf 140204310388959) (lf 828755799856988180) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103914386186389) (lf 918839882200645643) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559979) (lf 9150593965840568942644) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765570287405265141786) (lf 5534689829625983565832) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277089) (lf 6125039693076896153626) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 909828290805055524) (lf 4630618117)) (node (lf 12148056227) (lf 12080037940) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 1026926274868215872) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 8191246156226359771144) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647179) (lf 1138742) (lf 7453367408067613327408) (lf 647179)) (node (lf 103915728511147) (lf 125358956118106) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410416455883) (lf 9150593983432754987092) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 972878683977744396) (lf 2023651) (lf 2023651))) (node (node (lf 810733704834072708) (lf 98965375074356) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170915) (lf 1008900880974020652) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 909815093511405600) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293443) (lf 7453367392674450538516) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 981901276059746388) (lf 2080595991) (lf 2080595991)) (node (lf 12953559221) (lf 1116994970222805046) (lf 12953559221) (lf 12953559221)) (node (lf 8523604059) (lf 7010438362724686807048) (lf 8523604059) (lf 8523604059)) (node (lf 3391789) (lf 7305658335394219212826) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3342697) (lf 7453250308979743342630) (lf 73735)) (node (lf 10847144912193109417990) (lf 14227767350) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926681115943860034904068) (lf 9372026958916594040896) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1621361844068057160) (lf 7305577262904345001996) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 1695903) (lf 14630469643) (lf 999907981276201030) (lf 1695903)) (node (lf 7449485359) (lf 139653412798566) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 9150666044325327929434) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 5903633724897170210836) (lf 8523817079) (lf 8523817079))) (node (node (lf 32437673615379) (lf 102258474139659) (lf 32437673615379) (lf 32437673615379)) (node (lf 103916265447589) (lf 9150620983040286703660) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376022087) (lf 909820591069544490) (lf 6376022087) (lf 6376022087)) (node (lf 3244301) (lf 7305631311597431685142) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1026943869671735392) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 139646433034294) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 828750301493461000) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 7305793443383040573466) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3449251) (lf 7305793449980110340134) (lf 1138699)) (node (lf 828759099600830600) (lf 139650460008506) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4899528771) (lf 1026940568519524424) (lf 4899528771) (lf 4899528771)) (node (lf 13503584177088541343790) (lf 7010456379322219577356) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1187977) (lf 16644137080) (lf 7453376426261984362564) (lf 1187977)) (node (lf 16040583343) (lf 9150449837458353291292) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 675614718748180488) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583256) (lf 828750302298767380) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8043618172539944263818) (lf 139646432886795) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11437260579116744491030) (lf 1026919677798449204) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865737) (lf 1103500669115629636) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 909828289865531414) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454609) (lf 1117019160485757030) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 1080990361923141686) (lf 1581121) (lf 1581121)) (node (lf 1876195) (lf 7305658325498614562824) (lf 1876195) (lf 1876195)) (node (lf 3408193) (lf 7453250305681208459296) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p36923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b4314873aa5171444071476f8ede031259cc0cb01a24a2a598c3cf03d51cee253805f0e751d963b280c496532cc459c83dd16514a4e1958420a38b471412e529189c210dc2a68470a51f01548af528780be4a1a946d22f0f994a2e27080ac892710dc249528980be01e2943c03700e14a1607682db23a14a0e02f91e6a503017c93fc039095a01ca93ec401061d474602f91ff10961ebc12d800d000a47428ffc05f0eae1e048ff51f1a3e2097a3fbc8630fed49ee08681bf010a0e441bb816324ce47cc3c3527990961eea93bc11324e549d6070851ca4e701a40ed8152901b21dc4065271822648f240cc7fb103149be425878aa4db1d9c062526ba46207aa934d22f0ebd499e086814e85230e4414852658a5216cc2cc52638b6633a2930c1d505e20fe292fc085052149761e88402a4b7226c3f4c88d0fd149668f9879ca4af218c3dc5255812e494e3dd884b0ec5494604480f7058e486a445c70b10f6223444552298da648a2927c89b10872234421524da3e61eda43ec87f10f9492e3b680c4906722344195249866e0d3a8bac7b322ea0c2a90bc2130ffb485c8e147e788061ff43f35247866e0d36369834ca48b1ba42dd871aa48707541fe5117a22e1c2a920c33907ba0e5a8f6c0f523d91dce3b988870ea148fe27c80e2902b03cc40a51bb819603448dd523d80d207640a8523b882203ec1005229866e48a28edc293018a476c3da5239910a1eca91bc1dd01c548d6109862d04c148ce43b87aaa4631e74917c8770ea548b60c381eaa443018c910522b8bba07ba3e4c7c9061d48a61a6919f072d489e44c87e6a44b040c2f88208a3f31ed48fc830ca44701248a85221806a01c23aec8870eb946fe8df830ca2531ad4385912910d905863b287b3018a058414b521f8e9a1c6a8d9c6cd2365487607c921b80a202aa90cc08500c6084c9049217852648563d49213910e1ed28f8d1f10f5548460fe8424a3df018c9044ae9836e062406280990eca22143ad48158112011c055474195d22bc411a8b108e671e9c3d787330e821d3c40b91ee8ed31da4062473b818a1d943b487330e761d3c40a91efa3de01d2907c0c509221da4906c8771029482e3d3920984260972903c1d9240b01a40ab520383460802900c0e30046054a8ffc0710006053a8fec09723f70c2c3ae91f9910e1f2a8fbc08f23eb13cc07151f390ee1df28f8c8770ed11f463a087d0a3df001c24851ed8112068c8dd51eb910a1de239bc0610e6d47a6030803701da479e03891bd818a46f43a751e590c61e228e6d1cd0f4d478e0df814ea3c322143d351df910e1e12408c88510214776062878523b7221c3b351d98f12218c41251d78f3207b28eac0c5237a1e620bfc08b02fd1cde08680c50eca1d9c39987370f321e140f685b302c9474e08981508eff1dfc43187aca3a3053c03891cf8ef24736442874ea3971e6c8e4c8870ee5471e3a087aea38b1ebc06287410ed9060e0458182a387084c12d41838236060a8e0c30b237f03143e491bd910a1d928ddc04f015521a606580cd07f91d1e3a38868a3731d3438c43f78116060a1fac3f701ba0fd23f2c68d0e511d2e3a587e4a33f467c3f342238446089436551b7a35e17828dac6f30e0b1b541c58704a3671d3489a418f82ba063a89ac6df0e351d0e3a1888b22691f5644687d4911f223c89a51b18602100a8d1c6ed090e15aa44bc70b0bca468c445474d912e1d34444c8890e1546be8cb884ea35b1b5438251ab843e00ba3fec74d0ff946a62f186d10a4621448c885408e93214c3a488030809469e375871a906b1ff43efc8990fbd1d1641a8745234b223c38551a3911a213a8d0c897233f22643e95165869e1f5e38591650fad46760f3919b880a46663ff91978e86222c38551958d9a1bfa437c86f0d69464e3c9919190fe20d28c7c6f30e51463642388550fdd20c6418884191322102381c6d50e0520ee44c883aa31721fc3eb5189865e0c6c07151878d7244ba8c2c2f7054d147e35f86b90b061c0a28ac515019e147a8c1c6d70a9d460637583d7070145fe36885710a4614fa8bec017005611c210ec21d04360eca8bdc21b05860a9a8bcc3e9075d451e21f9146a2ef0c343d39175910a1f228b9c3bb076545c628081db0ba51fce44287f2a2df0f04387516d80da124a8b5c0fb00f945a6431877ea2cf1c2c42b916590fe223a10fc21d043e1b2a8b1c06d09f6124a8b0c6f30ba1457e1b1813ea2bb03ec8adc1cd0401456628280e2a2af046429c515589ee454e0e885d2a2a303ec105c06700f9081610580cb04091c2636a8708a29f1b543798706a29b13dc28e514b883245260808330a28f023c27d84cca28b1b6c1268620a277023c21c913aa28713d42eac06d086e12522e8c5d501be17428a0c1d10bde13dc2eb513f80ce13d424a513d80ce03fc03e513b89b613cc266513989ea124a89bc70b0806222c44687fea22f223c3a287d711161d0c43d9116a26b1b3438551338d7644c61e4870ea25f0f0c387512d8b2e44ae385884122532264444512784420a9a15ac2b5224b1c2c3e1886b1121448e31c9112a2431c6443cc879223f226444b511d824605f265ec5770ae632f288dc6cd0dca1bfa88cc5310a6600ba88bc6ff0d5e0d3288ac339079e0e52889c22105ea09a2888c5b30a52165a887c3070569) (ReplayFast.packedGroup 6 0x48643da8623110e1d9c062848f09ca164a3d7c7891d8a1ebc3fed04704f643323d7c2db0106084c15682930f6a221c3e587b710ee1e94075803d0ffa48623c4c04722a11db63b68fd520c6425c7ba877d81060e441738213052e1edc3bcc8770efa0dea3b6c2dd02c21de43c48fcd1ee63acc04181c1021a0ddc3b687af20653e5e0e0837b24b207aa3d7c27b21351db6075806300ce083c01e825b0f5e212c3b6873f018a00442138489227242a23c4c2dd010a084c3c48f551ce20e4414b87b70f6a21dc44387a50f561f2c7bf82ad01d6084c031827b1eca00f490487fd861a191c11c478986ee084c042806305ba1e2474282ad0ff91e261bb8213010a018c16e839125e11de616e905f1f823db4754808503820e4408682ad052a1eec425878b02c606240c58ff924463c6a23ec04704150dee0e0806306ee499a1b9c5ef22a90976814827b20dd0586023806701e601f203cc47d06e641e485c8fdb214238b47c3837b037e03bc109808305b6018c03c81611e76013c0df821301060b6c0318d75030a068c808867901f2097233cc1bf01de1d4c43b879d03da44ac888425d81de097414987b5110e1d9c3cd87cb018a07b418684e509371774351851c84bb03bc038803921d6022415484e1015d058608680ef0426020c16d8063006a48843a788850e621e9c0b0801104ba1394213848b21e201b4249437b837e03bc109808305b6018c1bd818500f3126c90c82930c461edc3da8877110e1d4c3b3807100f2031401c848525c9126e04482a905564874823449380c6124c24d874f0c462214905449380e200e424990ea8b271264878437b821a06fc041806302ca1e1c3c28877110e1d4c3d5876700e201e412e80c50072120c31192e486e711f433c906320be38047e08f6d05ba02141c8805f01de0704086877906f60dcc3c4816902c616440c2921b1ff210042c9908d1f2e1ed4443879b0fea07c41f085dd0e2217427cbc2dd01f2485a2c9c0851aaa164c7cb8297042f085c894521b830a1644077805f010a0b7407a92170f6a221c3b3921b018a4234272922b8bde454a90dc7b5110e1d9c9775217810a022414b829504220aa490d90289f2f1ed4443876725cd1e26077805f0722021416e87870f1221dc43187530f723e5a7ccc05f00e11de60e080ef00be0e4416e92670ef222143a7805f010a47fc42587bb1f2f4abc14b467988fa022403182e7242e4b741bb8f551eea37147b98083038203bc1c88213052e1edc3da87bb10ee221c42587530f4a1eac3b3879b0f961fd43c5825d018a188c27292e30b2249fc7cb92eb1ec2100493e83e106161a8c33c871105520aac7cc8f650d42014406680dd0156175c0c2922aa5d7070407a81d125d60ffc1008083030a068c0b1810b1dcd4bae07782e706160aa48f692211dcd49fe07780c509da3e448a1927f1f1d4b8e041816902ce041c001810b030a3b9c027813f06920d8c7b282ab046d485e17392171bae3f547aa80ef038a474290bc2e700c6020c97981c105ce4bac84b521583a217b4101447d88fa48542c8921725c6418c82f8e011f823aa416e8085072203bc0e08033055a0a543da87bb110e212c3b387f50ec6025c0c281891ff24bbc84692fb07fe4bf62f78204a5f70b741f0871122814bbe077805f05ba4b9a971c37725c63d5290bc47d242e11f404181c125de418c82f8e011eda3aa416e839100be0ab414a87b710ee1df493352f98bda0812977c1c10106018c17392ef1c2e425c7ba8eb90722084c08680e700660a5c3db87b510ee221c39c87ab0ece004413080c525ef109c245862309ca430497ac06d09354bbe173806301064bbc979c39104264bc614b87b710ee1eac8e152ef85ce0704975d2eb1ee54b9e2de80c488fb41e485c8fdb214238b47c38ec500c60b6c041821301de06fc0868033055a0a4c90c87b70f6a1eec3118877110e212c39c87530ece1d8c0088075018a026c225847d25cb43ac8a190f0a42b4b9c90a92179f823f547428fcd00c60b9c04082ad242d4856973808303824b940e0808305ce485484b8f750722084c086816925db495c14b526f8bda1c4e0e885d88dff1c4c37f521585ce070490a810d24de4bae70780ef23a149be17380630382020c1c8926ea42b0b9c03180831ee639c41c891c3055a485414a52e98d0e1cb2973d2e71f820ddc7aa52e78106070497192e5a0c6417c7b68ea905ba0e4408682ad02d20a5492bd2570f114b8e041806305ce0ddc7ba8dc51ee639c40778391042600cc14b87b710ee1d4c03852e1820614623fcc84b0ff149be8e1816924de1eba96fc6c10e554b7683792db86ee3dfa414c7fb10514b664428782a5af21dc44387a50f561f2c11c825d25ab191c18652d38212053a968c08b03ae4b02967c115005d4b3619b9128a59707340a852c9839a038a963c04d22794b16031825c8ed71dac062527b80c649ea961c10509ea038a960c105257f13dc0714317862e038a95ec31901c54aee20081eaa57303e40d952b790221d3a95ac18504014ace154830aa56310c425e52af800a01c28f8d1f101894ab617091c2a557041495352a9902620864438820a54f023417680e2a54b040410152a388360802950c06b05de038a94fc37723a14a7614b800d02c54a6e019809aa53348bc3db529781de139c39d529581de)) (q (ReplayFast.packedGroup 6 0x5920b4c08302d112460328490812f020404b44bb810e12ea0b3c08302cd0986031826084bf018c12f414f80c2053a25cc08709710266040809886a31b4c1a8434f8da60d3a1a9c6d306a5151636885448a871b442a145418da2150214bc085052d12f604384bc8a7f1b4429f4295810a0a5242bc87f10dd20f643f883c8fc721fc3f1485590fe215a3dfc88d0f7d1e4644687908e7321dc39c481f90ee216a3d2c8770f491dd643b87748ecb22143b24731910a1cc2403c885103d201640388048fe3201c3f847dd900e1f723e3c8070f8d1e5e403879690a72154429484790aa211a41fc855107d20de42a8836905f2154417479590aa1e5221ac86b086920b6435882c903b21ac40e473f91321cfa3fdc7fb10cd217e3fd885e901f1fec407484b9096219242ec84b10b91e7e431879e8e6b221c39a480b910e202a3d1c8870f451c2e44a870a90e7224c385487191221c2a35ac8750d6921b643986b4901321c435a473f90da1ad221ac8090869004639f80108e7b1cf400847398e72004239ac73500211cc6398801080e303b402f8070a2f70e440e082e307bd45d603192aca2d7043403091e28feb06dc3fa4b3980a62ce28b1c6d3249144e60e7923aa24f02348c25123811a45ea88ec06d2271133604784cc8167022405940af811202ba30ec6d70c390dae36d836a86db1b6c1b6511380d6448a134c06b04d10a9e04682a6a173023489345518db21542056c089015902ae04480aa81630224058415380d2054a30dc6d70c35188636b86208c3f1b5c30f45578db2155a2a9c6d90aa5153e36c854e8aab1b642aa43698db60da21b7c6db06dd0d9e36d83668e0f1b5438347bb811644720bec08b02f905ee045817a8303022c0c0449780da125a24cc06d09311e9e37a87028f1710fc8b14783809a45423b6c06b22251d4e023859383464b9a03cc2ff247d01d603c807520f242e47ed90a105b6020c1098157202203c42c98ec5055a062414987bb10961d8c04b8033007a1ff47164593a172055c8088fdb214235d48b58e2d00fa1ecc79d4155a2ea0a4a03ec0f1036e084c04182db00c6042c0c3803524421d3c44287310f061e9c00887f502ca48248e185fb0a5a0e4c377912880eb01e403e807502aa3f5483190971d72020c0e082e70722084c14b87bb10961e2c2c991fd2439055616e815702aa3f047428fcd1f5602041568213255d05560e0876d02aa1d4c7074071a4d601c20aac2dd00d2084c94e81548edb020c16e905f1c023fe4754839101de062401982ad0ed94b2e6d5818b1b3149560e691d380d2474a03ac07900ea3f548319097010607041c882e704260a5c3dd884b0f16054490ed0050fea1ecc79547f58106042c0c3816282a301a40e68151002e041c972407580fa01e403a8fcd20be383c0e081570ea73ffc20087530f871ecc79147b58c1600ba3d9c1130f5701a40aa476789c214623a9c0ef030e49ac9104677857212563ec80c590d61f0a03ac07d00f24b2c03492ed00ea375c7d580c525de3bda062c401037603bc109808505ba0224910874f0ea6221443b87b30f3a0a4c0f582a90556061490e8fb680eb01a403a92ef0ced01d616e808504260e4414b87b5110e1d9c3db88770f561d4c39c81c100c6042c3d781871bce03bc01a80c52412004403a84e50c46109c2408495203119de16e808504260e4414b87b5110e1fd43e587670f6e21dc3d581c100c601a46d58f0701de1004062920924fa0f8427286230d4619dc3888f490d42033406e925502a14bb616e80691c023f047fc80ef03820e4420092ed1e364bbe0898154a5db061c3c281eaa5d703bc91052e781ea0224055820125660f0416652e581ea02243d7818501560804971c3c10e1e1ae433752cb82ae01e2959c0f5011202ac92cc2cb0e1d495608380170722021416e8089052e1ebc3da8185110e02ac3e592b280fb01e403e8fd520c6425c04181c107220b9c10982970f76212c3c5916b1d72164c8fe900501d2062492c82af207609ec85a51fd80d24b2a2c9c083020e044c0b1818b1e5501f603c82dd0b2649547e6808302ae3ffc078840122d63acc0c491fd00fa426a8fec031009640cc15891fc80fb01a4971811302a2032c03e52e39d663c8c01d8fff1f9a0624078808323fa0ac413d9032a5af018c3db92d70f69495616e80850426055c8b592551d0a3eac15692af85261ed444387cb2415495610982dd24aa3af480680eb055a062492c529d820e044c3d7927fa4fe06240c38e60a4ff3a540c58f06a4ab084c92a82ad0556499e13d8ea0a4ab0b740428391052e1ed444387cb0f6e21dc3d2920b1d2a03ac92c818b24aa01247835259810a0e4414b87bb10961d8c3d78003012d482e16e920aa4ab061474a818b1e0e044c09f834906c63fbc01e8236a43740340c38f30a41703c4200830aa2d7011c079806900f9455614987b50f76221c42587cb0ec60c2c04b83ff2569055e03481cd02ad1ebe04281c107224bb40b14593a0be3f042c98ff9080203c41c882dd0f5e41ba3c2c0850f3e1e6c43188870f721e1494e47af810a09ec8148211055645d414b459380d207340a880170b251db692a82948b2701a48b5407980f21db483c90b921423e1c8668fdb0f5e40440df808322aa03c42c95155855609ec823459384260b6c03180670526) (q (ReplayFast.packedGroup 6 0x5549728d0f260e01d410b801102aa4b94687876705054c5e0db87b9242647943cf926d02ca07b427285910b6a177472181dd0ba5055607c8154a49349241f95313a40e37120aac21305b2055414982ab26254c563eb834ca6270aa40ef847d1be2014476bc0ab035a0f1c69fc66f0bfe1834129415581e206dc03182d9010a1edc3dc9213246647943cf926d23de11f46d5818702161fd40f6816503d60e3c2da83ff07ea390c39286271c89004610b8213010a01d41e6801101de34fc0aa81031dad4c467cc80331d794c3e109923926130a5c76cc38f07e53b5e69f8011042e01d49848213039e455407782d91d7a073c0318085082249c410482011ce206140df810d1daa4a243a792d923c21d940b2816323de16f41c786271dae0fd43928ed89dab12bc2f88ed4a3ff03bc10982d910b60a4c8fc87b70c9e47fa986c62325ea3b3a984c2170426004403a81cf22aa34fc9848ebca2ab03bc16c8085055a00cc8aa5309839e1044104820103620ef41e383f507e60e3417f86f30e4e17b438152b38b2206140b24d3fa56600449848d3ea617406431192f4a61347a47f78d410ece4c1e0d4870ea4af058c92b8296a60b0e3c0b14767a4b21d9a69fd2b3002247a47f780511a7e085c109806305b20214783810b25d600d43a7875123c248e439891c904b647bc14982970bf61bbc154839325f6061418652b38022085c9598074a607087c12952ff8a06175297dc12f25f604c2959c1cf26064c1402891e90426018c16c80851ada35bc2c992b31e62061497f5305a60647a481f530381ea073c2088201034e4c0638786db0daa0e32978c21300c60b6404292f105563c4c6a492ff82164bac01a874f0ea2478491c87312392096c8f782970bf604bc09886ef07264bee923852725e71cfc3e952f181de084c16c929705263c4c3db922f25d54b4e39283f8a4930bfc39347898c52436a008c075002203ac3c48e951b3203ac75e84112272488c9244789802203943c4847d1bcd1e263c492d305054b9e33f8e44a5a7343c94dd2d30e1d487607083f290db35bc3874789808e03941054011842e084c0428075079a1e2400881559a7e3a54156921c8023084c03182d9010a05546cc82ad10b60a4c31192790ec621b492a8dc5037e0434925848f09ca38ec97a8427086e004401f8e3490db3664965929b1b55055691183cd25ce09ec75e82ad042602144368154a5df0bfc976c50301c54b9e10992e707fe4bb4924c1cf03620ef4924866ca5db0f3489c821310da4b9e042922102aa0ab4750529b8076025a3c4c21700ea1e2494d8de725cb03cc957c04f04154a6e1098085039e03d48f681a3055205541ff82008f13085c3c4929b1bcd47e616c91f905254a6e783929b1fde09ec806529b84260b64155929b05251e2603a8789255e3882969c05101ea0b2c0d380aaa587343c38752af88224aba958c72505fe0fea957cd0f01ea073c10092ad834e1c3a94dc21305b2010496b5167a2ce185a942d1750efe45aa924c2ff07e521b62028d6d23311d4e41f886c84bb21042da8596842f1d4c7fc80f100ea097470082171d520ab40c480332491085e10b906ea3ff48bc9444d55836e061c01a8070842f0f349428f1b24e23db402780f11aaa085c1548767030a19e47cc80392102422e07c84e1015d1f2e21b84748cf304340db874f25b219e40b24767809e0c3607c80aa842f013c02f80f1036e0b64042908b042e001401c82932102484c3e5926d061a139435180f90ecd085e16c81b701e247fc0868d551f321d3c96c923902ca058c14986f10a520e4c10b508b85b203c494b902906c606140a4929b1f324a2401c90810a9a12bc845529b85b206dc07891ff1aaa1d3c91c82950de20e4c1c09299a32e1f8294bc211006e0a4c94ad2991f314a1602f80f1036e355416c8085030e042c01a8f990e9e1d443aa92d90eca47243cf8165026207b4292927d8b6a44b212ec7531ff203c416c81611d520ab40c4825d24d700f41089253812e494c1495221810a0aac10881548ea701d43a9906f079a3aa49109029039e104413d8e01020600cc07582ad04020614924c09724771d7c91ad22f1f31488607582ad03be35540428211243b466c0aa5219900a101221ec43d08761b2a8ffd1ff22d649e48b482930eaa00147cc51cf9f32473c8b54753a0de1d4c70080ef00ea073c6ab91e92432164c78d5219882203d40e783cd0402061490c92051ed9486601a810b037e3e643a7875123d647240a7812f066a1bc41a6838124131f7c3e951e981de0b6401b82ab04220a4c3db9213245e1e943e5807304721954186475380ea073c6ab87531e3647a483751f18f4a1eda8f4c2d904f640a4155821100820a4c3db87a5047218549639080a3c7062c44a51c590a617828e1c1030a2d46162698ae9905e21ca44cc113251d164e0278592912b042c3d7473783861cda0aac2d902a9224e03191c49123018c8f8488d81d22ba2443c087252d221616d92948e670194399487f837247a23d7c2e30f5d1bfe36686fe85230214148487785ba49f243ac087256121be032923490d706e4969486780da4b0a432c1b92509218e040929a90b70b8490c407780be01da039c05f00e5185e367861682c7020c0b1425b80c6096a04dc08101350276040809c8527021414941658106) (ReplayFast.packedGroup 6 0x4604e801121353cae21e84749d7300cc0c4807082ab14140aa4e178a024bd23b1c2db0c4e1a9433e4679886a20222cbc2ff22b1113e2808498842f17fc337407d8eea1d7a03ac6050c81004604e8fd9042e084c16d8075055a027400881890b2e1d8c01f8e21258e435203ac09d1fb2027475e8011042e027403a81611c4201f433c844e9afb48c40f6467981f235b403e804f036e03c46be82a9015602bc0c284e10cf24a0486a4d65886e34d6280916c8b27138486a407d9ada01f4798444fa4e23dfa0aac7252631027603a81550b26418c7ea90971d72020c04e9005036e03a46b28e170066113c79592711a6a3dd285fd2d902c942be07487550f3e44dc0f54d659d72418c1708fd5200a06240748d2104f640ea690c2af24d5027684b8fd51d72027470b80e70066113c79592711eea06fc860444f9aca113a3b1c03301ce494a227c18b021600cc073821301060b840318f990e9e1d448f092390e6247248ba91ef05260a5c37785fb055e0e4c97d409d8822073c84b821305c2018c75c80fb04f644e4104903b059e061401e82af05261edc93c8763013a4b1c2f89223218a42fc7ea80831e56155c085853d0e7219bc22785ff168d164e0aa8075042e0b6c2c980f11a423f347428213055a0a4c3db922f215e375c8ffc0331f3142be0788fcd04260b6c74282ad052609ec7db803d25ad34868578d211d6600cc0c48d5f036e03c41e680711f321d3c3a892d923921c2c3f891ff1e4649c47b9810d10ca44540b151ff82161fd409791e9866e0e52690c2db0426348401985969a43348403e8e6124e247a4750836305b603c404181b71ce2043424780391d96348403e8e6123d23a848ff82a92566061433c9289094e3b3c96ac4f526554ace02a813f0052094c30c866e891f084c0318f990e9e47843b2873123de1394213848f261942be07890af1d66383c0c4827b256600f481952b385b609ec819820f0562025c3af87630f4a48cc3e8823925aa4b12933d2711cc1431e06680cb07e542be86390af006244f46cc8dc5007649c46d550c784260b6c03190af006244f486351558c523b3a863c10d010603c46cc82ad03124c5c14950af842603c416d85971b32499c10982db05564b5c149459781e2062415692528b27085c16d815500ea164c7e68e851f56084c15680eb039e165c6eb810322a9165e13d91391f6e0614935459380ea00447ff81cf0b2648147b945938822073c08182090be217bc857855b2161085e7e0821720bd055603a816102aa418c7ea90971c2e164c2cb90049acf0d343ea87ff0805165e07c80ed036e020c170821300c602241e68d671f321d3c3a892d923c248e43b291c922ea47bc14b84e506721bbc8608f75070601a40ec92710fc2038c795884305fe042c0c38131218e1cc40b2852709e2165a860c0831a6b043469a4d6781f20b841098063006200e485f84e1015e0aa4149885b0f6e484c311922f24da450c9448485218134d6170821300c63e643a791e10eca1cc497b91ee8b27425c6b385931e5600d469a5291a2d21cf269ac41101ea073c17080891a6a01dc3a791e1261e47bc06c931a9a6b03d425684af094e42fc86290c109c217c4106c4f50a2d05560b0807502aa417c6b08fcd1c1e0b6c04180ef1a6a3c8c9388f73037e04342c98fff256640cc1b1804f01de0b6c0318d6125221d3c3a8876510164bc4106800f000a496407c80af04a6133c270860f214e12b422d52f189ca478403192c50c46123c85492f52286109c85380390e614a460279289250212bc25390a7215e4a4485452b380c6083c943803710fe1d3c3a8873509ca478421392c5091a188c97a90a89a9316bc2ed4593839e164a69ac0ef1f9a020c16d8063079a042c01a8d351ffe06dc0c392eb0e9e1d443aa92d90eca47243cf87f502ca04bc09881ed066e0e5429285b50fde211c2cb4d3581f23f3408580ef01060b6c0318089039e10443b38f73037e4bac3a792d90eca34d485984f1216217bc1b992b3040d34d627282ff01c60fec0368725215213b48584767839e48120aac0f9263a084c16c816100ea0f3498f80f102aa34d46eb93251dee013c9388f5510ca06e41ba8d7d055202bc2708fe100723e643a7923926620a5a0aac0f9263e4c7403a81551a921d9a6bec0f101f2084c03182d9010a0a4c42d91f90f6e484c31186a3245e49b47cc928909ca00e4242851909c2126487f4d49a3d249c402781b701e203e48ff82a9015602bc0c281a909c235247c78f6525020d8c9914d49a3fe013c15480ab030a06dc0d491e91a920d8c0789323250235f43874d4981e23524825867925011d9e978805103be03e43b391fea6630e5c997d22711114cb6987874ea65710dc8b65329886e11c2993c02d08e54c9610982d9006a4bac8f4874f0ea23edc8f092392392014412d91ef05260a5c37782a924520ce40558397030a1fac09787e302120e0a978d1e925e2061c789532381e21d543cf81eb07fe0e34990c6d50e1d4c7e98e821305b2058403a83cd002234dc6eb8fab039e10441008593030a3bdc90280351eaa04248f492eb0e9e1d4491c91c9052e48a4097517785b6189c352917725894c7610b8fc0a637189c31490c725de43028ebc76523ad4c6617f86a0a5cb00a41294ed78a7a04c23b3c2a91dad055603a82170022)))) (q (q (ReplayFast.packedGroup 6 0x4c42fd848b0a5a113433c4f8784263af492a8f65a3c63cc2244c2e1042612247c38391260a0a5c0c287b7245e4a1c7cc8f6500663fa2244c2e125ee47441bb90cd021a1224840c277208d122617091d106ee084c0428063006e4a1c3a791e10eca1cc48f784e5084e122431192f521e13fa69288e70885f0aa41639297208d044604e8011022210bc12e4e458d321c9a23ec4f10d523fa2217c2e1042610bc06580fd01ee04046cc8de7031206dc23e8dc51c4249c48fe8dab071e042c92b447d836e0bc41708213021a495c1c783f3081e3882217c47d26263884170842f1b32343c6f381891a4209dc6f84d0f881e073c39bd2b50b6910be207810d037e0bc41708213010a018c6878de7085e495c1c7931705260aa419883f303ba390c39b84f10d523912217c40f1a1e379c0868d0d05c2084c0428063030a3fe40c39251055236ac6f88293009e1edc05691f322d60df41ba84e11c6a011439c852b085e44a2687c1bf05e2073c2da81850f0a073c0448d0f05e2139407180130e1e0b24055447d88fa4204170827d24fe49ea94ec5ff0c3549fe0c4900ca1030b84209827d210245740c2927b9a4209e481f5081839e104c17092b51a4216d484051fd83b20bc420783f2a2e31a1c336447d88fa4c8a8adc1b7037e3d8276cc1cf07e647f408e83b28f0b0b84109808500c6492c93c93088b6b073c20982f105c2084c0df810d052b3b6492b411180220414008811104bb375c13e8fd8822302741708213010a018c00882950b6a40a43fe915b1a1a38b46f383910f5e1e1414b811103da1ee490991e524da222412e8166a2b70b84690827904fa40fa840c2791ec91ff604882e1042606140c4927f1bce40440248391052e1edc8f987a506f63d8494e8279027e3fbc1a4803d055e08da2dac2130fee16d471691e324f636ac92a8dc48b6b0b8469087fd05c2084c1c887af052e041c3db923323fa16d23fbc09105c2084c0c2818b211e38b49658391052e1edc3dc91f30fee0dec840915b1b89423e98f82e104260e4414b87b70f7248cc3fb85b522ba106c8408f308b6b09f496e9174852b02741708213010a018c008908f052a40a497d8e2d1b32379c1c8927b01121e1414b8dc503da1ee490980690bba4794936816709ca16442da8e4303b645c40718e3b05e613bc72252fb813a004498f82130f5e49ec08387ab04fa3dfa14ad08f013a0b841098011052a38b46cc83910f5e49ec14b810b1b8a1ee46d581cd0fee068c8408200852b423c04e8213052a3b143d7927b020e47f47384295a11e0274008827d052a4c9497d4295802209f4847809d052a4c960d190d5a19a084c3d7810b1e61423e008809d211e43546878d9924a63fe286ad0d5264709f475e531f84fa433286ac185102a0aa402380ad24a21384170827d207e435430a804523e14c7618e8814a11f423c0c2809d05c2084c042806325f638b46cc83910382022414b87b7242647cc936837b09ca3714964c06925914bee04e82e104260214031801100ce4bec762839103820a5c3db921323e649b41bd84e51ce207348ae80e3118a10641d852fb85c2084c40a82a905261edc8f9831d22ba09f4866837b1efd4bde0e081bf1f0d423e00882f30cd9417e024820aa05307040db90109ff3061440a80ab1bce013c0c38daa852b004414a8d5781ba080214ac31308363af440a8e20813b00447e0905f013a38046ab8ea9052a0bc47fc92fb20520414172908f01ce00cc97b5319899e026297dc40f20dd4bde7cc87510eba025c154908d8d520cc2814c01120be02746ab8ea9052a3f048148e00a0f3039c8ff50299ff2039c690902904ee41ba7fcc18503123fe408092f69edb0b943b44295813a38046ab8ea901ce417c7e09079052a4c1278dc0e10a2d0a567e0905f013a38046ab8ea901ce00cc0088f9903123fe4080818b1e36061483c81c107220b8c073805f01061d3c96c92390fe61d9414b8295001a0aa40b485911eda420419886a9211e13c484681d1245717bc103508187fe106c8bd925525b93db627282f3211e13c4915908c9aaf004407b8089013a38047e0905f1aae42047fc80ed25f64c1483c82f11eda00dc01a90291e364c1c9284f6d81da06dc02f808300e23e641ff874f0eaa48bc96c879f03da4c647b6810d02c605942d9838f211a4c6e0ee83f2a63301a40ec80e309ca1da41728079211d49f602f927d0ec94c16982874f1f32000c00287aea60b0e4417192d924724c340068296a5f703dc0c281871e36013c05582c91aae1c3a840d06f25f6022404e8e0120be3f04008908103463c6c0858035260a1d3c03b93190f5e41e417881cf10ce129c8415319842209dc81453059f82042c20d905f25b24c3483c82f1039e1d9c7b683f3037e4c12986c3910382058a97dc1852103004407b8fc120be0274840907925ef104c90bc1cf040142067009251205200dc07b82e30722485c3db922f00ee41bc07b841b095a420459c8200813b027483752f187ce038a96bc2f103ba4b02959c1dd0b2d47c6108829323e208e2935c185102a494e164870ea46305040a4811706cd456635091398c0a19ba85ac68901c5027613e8011813a004485a50c58ff61ec203cc1d900d201e2860c2e110b647bc15491c701561d5c0188076a0c700ac8b6500583da02647bac75d0f35) (ReplayFast.packedGroup 6 0x3c8c9388f73037e04341bc8eb300663e643a792d9089a058c1c790af07e6073c7ff444d881e06140c48fff0202485a1bccf2324e23dcc08681bf081e0bc40418d5f00c603dc13b804f2066083c01b9287239e1d3c3a8875506fa0dd496c87310f461e7c295834b02c605941c783f303ba073c8588fff0b6607b21a5c18501560aa411b8239069e17e4979412f881e0bc47e680351f321d3c96c812f1d66062c22f8f73239e0dd4226412f806a3e643a891c90e9e4b647e6810b081e0bc413b903306f204bc1a5844d1ee6117e3b391fd1ffe0e3c3fa444d806a3e643aa879f0e9e4b6408583cd037e058c0b2838f072a0fcc3f781cf108e3ffc88881ec86f303dc2078185030e485c7ff43718222426c088809d02be00447e690a1089a3acc0198f990ea247243ae81c100c6020c173874f0eca478494f8f731abe09dc819820f08be4b141b883790a5a1f0a226d0a1089a3f3222fc20f250e473412d444d81ee022417381c1253e3dcc034808300c609dc819820f006e4a1c3a7875123c21d943d192c509ca188c3138629216642a417980e3039a3ffc3549143214e185411c82a906620ffc0388d55030a46ec79143db8d7e46b20afc1110022383c0a5c27d2135044604e80110222052c0af83db1d0a00cc17082131f321d3c91c852687b7057c7ec80f705e20b8420782771f6e4a1c1ed874f036a4c3a1edc2f105c202140319297250e0aa43a783310eca4c3c23e81dd1fcd057e22681c3036e06d417882e104260214031845f07b63a5480f80331f321d3c8f0923923de0a5c311838f02be0ff43988725084e40843168e1720310f6e22f83db089a06d417882e10826121222fc3db089a06fc0e1808908be123c249806925ae415c6c2929a892740fc696929a891f02240e181b722b6407c03492d688bf06dc0da82f105c24a1c3a7930f082640321edc44d037e06d417882e1081e4c3c3a792871f324a240188039006600d41ed92671ce1113622f848f089a0f341808ebd201a3ae46b69136891f117c22682f105c2104c0e78485a61e1d3c988444d84260b842428297071e0bc420791fd092609dc10982e1090a0a4c247808500c6164c3a787550eca4c3c3cf81dd1fde11342dc9056891f0b840428037055e39c4086848e8b274a1c7cc80331d41124e20782f10913073c1f9445f89120b8403180850b261d3c3b2821324720a4c1548297071e1d543cf845f201a19e47988d6d092519e617880f7009e02ac0c281eb07fe0fcc0ee86788bab01a40ec80e288bf164c3a791e105c247bc109923905260aa414b838f0eaa1e7c3a8880b0f46472403180850eca4b6407b82f1081e0cc41f983f504ee077433c85d5006a1e140c2818708be3fba3c2c10b025e059436984930b7a407a22fc2a9015602c402984cf0216084c313845f025e1b4c24986872041117e0c3845f202919e68dd81a9030a1c3c6a08d850b7316e40f645d58c4e1aa47a44593a50e3e649448031007200d41ed80f7207e0b1c2c980ae87b709dc1ed904b1e2610dc25790550a9a1384238448985e20b8420981cf265a4a1c7cc8489006a40fc94d92510346349a244d287039e104c07b808905e21e1494484e501c601b41edc277094e413a0a5c111013a00440a58fdb0912175433c83db0e9d19e68ff8e848bf717bc10445d58222052c008809d09123a141708213090a149e14982af1f6e09dc7ec44899fb612240dd8fab07b61d3c9438f991f6e00d492881a31ded0f6e170821323c248e48ba83db052d12267ed84891f563f6417082130a4e17543a7875523c248e43cf917516620a5a2ead28704ee3eda293c0f705c2084c0c292511f6e4a5c94382a90ea202c405587a31016133c02780531dee117c7f0448b882a1c3a22fc0370c2a12b411d812d08bd12267ed82e1253e055c7aa414b82220274008814b01ee04042448ec5202206241708d21208e09dc8664489a0520b841098391090a0a5a226cea103123fba21acf651d7910be0e692a282b739c48f18ee68297044404e82e10426021403180110912052c24581c1205235d42178ec500663e643a7875123c248e43ae91c922ea47bc14b86ef0726056c0af925501321cc479d85fb0262149c22688090c5210d2217c1c11aea40a41708213010a018c21791ed1e76042c01a8f990e9e1d448f092390e6247248ba91ef052e17ec377839302b604c429386b50e960e0a245c011013a044424482e104260214031848b090a0a5c1c883931aea3b140198f990e9e1d443aa91e10eca1d748e4879f22ea47bc27286ef0a5a3cec92a9011031202640f684cf0bba146c354862721f514b696c8678890b0b8404280630f6e484c917923324da3e6494491ef09ca00e401984850c463b2c2ea8ece8917004404e811109123fa48668fe905c210bc24590111aea052c18084931e76013c05581850a5a42041708213250e1d3c8f0923922ea47bc14b86ef07260e0c8e8c835080514b60388277006e411a249c2e104260214031810b006a061c7cc874f0eaa4b64398879f02ca07b4296927c891701a41708213010a018c8f68f3b021600d47cc874f23c21d9439891ef09ca109c245849321e13fa61708213010a018c1c89305052e06143db921324a248bc919926d250e3e6494491ef09ca00e424286232096175482746798216062c39881650132)) (q (ReplayFast.packedGroup 6 0x7140e081c91eb1123e081922a891b070c0e08f8a890b10c425384348903074408192be88fb063404b445f807203bc2568072889b181433443df85ba100492587f907bd110e01c84a1086b124495b8072885f011c056442d8b461eea1bec0971eea07b2038c401037601c21a5c1c506ee053a14bc1150396065c0bd429582f605fc09185a884bb0aac10891f8834747b40d1804f05920b1c91882378db21c3a0d3c6b70e1d057e03a86a082b718343da41518b22174a088c4f70bb102d631786350d95027617883308083110c22086ca8023004404e811101ca02e40208d61016a383c07680e71ffe3acc0af8fcd02a240cc13b909a82a33c8c01a8089041e054417881cf10ce42a4253862900ee47349624151841e42840a58f73213635840a8414b86ee0dec3bf825a816b00440a58041822202dc05c80e5013a004402080ed01ce02d469b8fab1d0a056c77b815fa4a647b20adc089006a056c1788413039e219c9878fe30e9e129c03b415b9fb604bc7aa8fd91a6e0546956842e825f0ddc08491750efe053a05ac1110082039c07680b901ca027400880b51d2a04bc0a88ec5039e104c93887371ce105461098391052e1edc8f9837b24aa39c2097ce61021604bc76281cf08260bc401a930f0e9e01dc0e784131daa0822097c21307221ebc14b81850f6e47cc1bd815b085e10d205ac111008203b405a80b901ca0274008815102be04bc8068d4124e209dc7b08fef021a00dc98381a682bf0544088804101da027410980b901ca00440af90111a820e4414b87b723e61e941bd8f6102264c1c0279251015604fc7f782a9069200dc11b415f842647b415482c905261edc919917524aa057c96e90cc82bf106c98041518222010404e801102a203b405a80b7017203940af8f07201a00d408582f10426103c0d3818524ae0e3c1f980df04ba1d3c3b88077026212b4253853b202a406402984e126510976109806323c21cc48f78427091a4c2a0d3c2f1081e069c04484ad094e405480c8b3910cd069e109806300ee43043a786230e624c3c21380df091a4bd480c415f816e02e40728413039e1d9c0af92b505e2073c085841304260a520afc1cf08261cdc773415182220104076809d042602d405c806302a240447838391021600d414b87b7245e48cc39c842700ee47bc2408623092e40620a8c111008202d405c809d00220544798810b006a4334109806307220a5c3db922f24661ce403b91ef084e1204311849721b5054607280b902be10bc0d381511aee1c3a0a8c21302a1057e05c80b502be042c01a825d2102084c05a80b900c60d2c00d805321d612b403b874f23c21cc48f784290c46125c878434b9aee4ab405c80e5015602b415484e123e21854875425d8426018c1c882970f6e48bc8f992330e7201dc1bd91ef084e120431184971f21057e79d877d1dcd0106008804104b904be209847c80830444072809d002204bc020815f069636640748de71c4249c46878dc4869709f4226827d01ca104c0e78279040206142da91d301723af481f803d055e47c496386151f1d057e020815f1c42013c09380e5081e49c46e2847d021a0bc420782771be2084c05a80b701720394031928506fa0dd41a59257071e0fcc1fa80df03ba1c44721845f246647bc2b28623093238ea1a5cd0d030a3fe405682a909c20a4c71a87b7008a1e9439c842d069511f60e7920282bf49c405c80b702be09f423e806701124b5c17882131efe438c0869257071e0fcc06f84850f6e0a4c1548815035221b2242d23323de1594311849921b511f6205886c82bf09f46b7926a808301040af92cb1b3203a46f385b52625057e13e815f089b3af4074900c82bf09f41788413039e057c8ae81b106e30ef41f9415f839e104c07292b50b6a3dfa020c0e502be36ac22683711c4202e405b80b50216084c92b838f05e2018c207920704ee37146f8804107e60fd406f81dd0e22390c22f8739084e15948b68e3a88bf02ec05c80e50f6e218414982a906621a8c35492e6889b073c20987670e6e37120afc0e50172057c13e808905e2084c22681d90baa403403c886708fa0aa4149885b0f72479418e83f3071e1fd422f447d808e0bc440a80af0a1206b4205833088bf3d243168f42889b02d405d80b70172039413c903f24363dfc1788213021a495c798838f008211343db886105260aa440a81ad08160fd419887110d461aa433f90e4889b084c03192330e7247bc2138623227e1e220afc15f030a16d40d3841305e209f476c8f7e82bf09f440a82c910d904be226812f013a044405c801108be1ecc0af445f84fa433410980b907221ebc14b81070f6e48cc8ba87ab25b511360978127013a044405c80e5002211343fe845f2646366222fc011013a044407280b9025e049c226845f1c420394957445f81ca3fe4164827d258511360c2908f089a3882097c09d0022044407280b9025e435404e82130022044407280b9025e09f471688951b551136217827d02bf084c7168dc507220dec9268296825f057c90d815f1c4206143fb812f22ba4c747c38ec4825f084c0978ebd102a0aa414987b7219a1de47bf415f82be09f41b8cdab030e379a0afc185085e09f4097ce2d0efa3712088c09d002204440af8371025e426a1bcc68f0e4d04be20782f1079a3f346af8301025e) (q (ReplayFast.packedGroup 6 0x1a041ec8e09056239b41bb8ea29c133dc41bb905887b309a413a83d88d030224046909305623aba1ecc62303820f641ee8e091d6639b47568d9100c2221c0778eb10c723ad435286809c13188c158803d1ee2382484b806101ce121484a86392132149c340874f0cb201ca340c4eb0d023a6e425924a8f930e1c1e192850836104477483ff01a6023c044808d004a3bbc81790231ec63a6c819902d03820f64134827500c203ac3118ded110e40c431c90350d4a149c3e44efd8d9a1c2a777c08f011a0aa400a80251e953ba6154808f0112005404680251dfa0e4475b8f4b1d3d3b861c382a924a6023c00a808d004a3ba420d8411115e3b847778023002a04fc044815d07223c8472d82ad1e4d3b86208841b117e008c00a813f011202340458f0102ba4b0c7908e5505623b82790cedf1e2b3b8c4704ee19dc23c84785837704da3c52780ce791e9a3f0c7e3837705623eec1368fae9dfb0aa40478015011a0094777cefd1e963e7a774c387071623fc366808f011a3ba44848217123208d495b4ee9804600541c3813f0552023c044808d004a022c3a38f011dd23bbc45c821704a623b473ac2351ce93c061c38023002a04fc3a380d301a202241c88f0107fa103c2048fa31d1a40da7d1c15d11c13bbe15682af031a3e8c13b8f9c9dd302240458e4d055a0abc77782771dd13dfe7bf870a9a5f02240458d2f1f494b0e044808d1d5a062c78e4eb7855e0aac75b52b78fae491a81bc0d501a2023c046808b0b5e16b436285d90ce21c942104efd8112022c15782ab1cf53a7e74f82ad206d3a36047808b0b8a16b23a3c08d0e8e3a340c4818b1df93a363a38089011a39540c38e8ca56b07f40d74d418d9a15f443991a5106e3502811d02f1ec60ddc81152af8a4a1502951c0890116049c0d84ee3811e022c7754ee19dc23b742088ee29dbf22bc45c812d11b53b7676e8e4b03123b7a770cee107223b7294dc541069e4a5e3ee8838a50b022404581ae9f3f0224046808b1cea3ebc1568fb09e97085c1294eeb8a5e16ba697cd2f06ee3b747a5818d1cd134be044808b1f3e3bac0c68e7687370234045839b1a5e4cba776c08f011a4b8a3a3c089011a022c73c8fa1031a3bb2242c4e709091a9e43887470d4d4946047808d22e13e96044808b1cff39fc780d2511e02062c7474e7f9cfe3e9293fc525225744ac2cc527d8db63a8293dc46704a549c619b9164a4d716dc2cc52678b620f748d95257879e466a929c02301a2054a445c6d10afa222a778c7450a7d39fe778818d1cfd49460c381891cb53a5e0c58e96a49f014c057524d8da6465a921c889244e0e52918c22704521b2a915c843109e178a90dcf59079202b2901c08709d21d920e4c2e703921da28ffc0eb01e236328fec0f7058202ba8f8c1d5075205ea8f6c6e70e31478e08091cf839e038a8e6c10123770744071515d8a0612628adc2ed057a43ee10d82a68827073c178841307e543c6025820aa1d7195c3298c98992719343288649192543962928598a1c71db414150d580b23caa866d0a101c6022c1d950c18d9a222e445911aa1670c1c89b4385a49e16621bfc37f0d5e0e12858c595097142be16c82db1d4542a602a8144a14f18e41344163837e04340b1448f81ce00cc24785ef0a2e061498c4ed780863b5a850c08d05ee038a3b9c4ab0a7a1dcc039509b8212043472647738ee604c2847c12107ed4206156821324bd415e10882af24bd415619183c101460b42827c2d904220aac149504b89de1894248504783a6046c0a94f8789f63e1a81fc1d507520bdc1f950298752449a810c3cd05160eb280fd18b1001405605481b2a0234b5c212500d8a4615bc2a04fff8bee1cfa7fcc853113d3fbe1c5870886cf09141b34149822a05ea0a1c149002e050a7f4c6d311113f9e362861a9fc30f4438587f107313f76297854e9fb30be48914f918b063cea7c7c0f90a353e1e21f92f49eff1e5c0c94f758da23dce3a285409ecb1b443a2917e9ec31e942fc44798da621c2237c46f003611e27acc0f9015d3d5621c84709ea31c0c35f861c9e930cd43ee834c9e7714bc2a84f3195d2135a791c74310f6357a789c33d0765167e2df859e9e0f148c419853e9def14bc2aa4ee787a20e6276cc081010a0ada76ac17303613b2e19586aa9d7b0cd41eb83829d731b1430e861b00b210ec2384ea1877e1c3a74ac4670c3d39c63f5918b22c538b614f91729c1f17fc3344dab8d7a1c3a6c2c1fd083d35de0b985aa9adf180c0174d6d906e220c8ca4d618a4a21148c885409abf1b7c8ca4d55865610926a0c87d0a821ab48ca4d3795d21352696c52f0b51349e36085a89a430eec3874d0f8d22038a686c6870e4d2ce60fd81f501c52cc609d836c856f0c1c15b4895818a1fb2436c12d032520262b986788ffb13142d447f78a5216723e1c3cd08091ee635c86688f6b489c3c747af853e19aa3d2c7970e151e262ff861c8f0b1b4c3bf477d8efa22223bfc889066e1df6913839a8ef30a7c1d64767866e0e6a39bc08701021352398c6cd0cff1b7433cc88b232918d618e841c8c5f1c8c1d745f9810602042eac1e7032116e627b851301c516d6292859c8b270bdc1d492428a5b018c40b920d238e1da400492c48a4f021c27587648927014c056448d892606fc246449389263d440e38fdc8927) (ReplayFast.packedGroup 6 0x74009819f14020ee40a352dd806648ec04c407d831a01f296dd2db1f52062c74952db831a061c74152cb8dbe1c5a961c4c50cd14ade29785d2a56b22dc2c652a9841e3f12951c8b70b094a6e2a6858ea1271bdc84951c5a55212e289ac3d12269424636f867893e710c425c495781ae00740be8f1507ed24d649a8957046a27ca6d1c87b0faa0d326d0d0911b46361c0c48da0a12342446c6818b1b9942460c681871b1501f604c807d026110d6007800508693e6e1e0832508493e0e291853e9acf0cd46b344438852110a45bcf831f3622dc381508791c615d44674f9b81b6035c8e24f839f060e2c45b806b210e42440348f9b01b2035c45d8377253643f2843c8b7210e4a44034806d1f2a129446750879f060e2c2ae88b700da035c035908701b222ec1bb90f52537272c1fd529180da01a40338e471b92157471f4f83916e4a44034806d21ce437c2ae8f82a523036c06b8707238b1bcc2ec5099803a004c0a083c70289231e06b80c904120f0c10148c1913e1c6a45bd0990ada036c06b88e3120222dc45d88c7235a1b0c2ec88c1079a4712460c8e301ae032486883dd11820edc1d7841f02b2077c10185e702e6213c46e884324c9231e45d88e3213224042b688c707ae47168d3889fa38a227a45bd09912021c0445b526787ae469c900c4032273201445048b780d6019c1c48705116e231c45d833507ae1bac38d889b11421f54402834d212e100a84cc56d10120e2484c88e2a02b0f2480a5099916e1b4c8db5097845a42561808282a12701b4035868d0c8541667ec8474a06f23bc7ec88e8a06b0ee43875033878e1c3a818c3e9205f0edc210502da52e458a811c8ef090e233a7ecc06d00d617f432047538dda1d4c8d1483b8a46468c2f0883b10993f4633286670c753f1616d88928e671ccc9624fbb87760eba7d9c20f1f4b0ba49624fa38a9e05122a9c01b0042009c01691190aa53e7e28192f49ee3037c06782089ec71a547aac6050c75137e26f8f4f887213327a6c10b031605927a5c5a307ed3c9e0558f15877a1c3a774c59502d13a8622386ca9d370324063843900ae00ba73ec5a5228d098617082609cd3047c0a9419d833a0522704ce9b0cf934fe23680550c3d28060cf8148939f273c3f749eb82b20e5a4ecca4d143604b455949d180d248024e7c8470b31272e379870293870edc38749bb8d1a26de37b87268d5f1ab4357929a9303073c85049718bfe085c7ec866892db131427149698bfa186a42cc82f10b1259e30e861b00b23d52438c871105a13624a7c3c901520b4248cc3d70809244602980b29217023c046913892131b4c95b48d59bf241ac250906c914b09141b745e5811e023410b44b78dee1a4c39443bf8b621792094c1291189064644591ac825322fc0c88129116a0f644578387077e057425b888b0e0d12de04580891cfa02542c18d2f11a90efe1c384b707b2222c3838583077d222e047808d0d7e19ba1dfc023002a0504470925301a60344047808b1d1a16b41fe85ed0e8d04a6094808f011a085c4fb866f0c0a26dc3258a00832304a40c8888b1dc6275c49c80d5018e023c00a808d004a085c33689f7046e14741e183bf0d52247c4ad825302ba08d47cf488b8252064445f833913961b44445808f011a19bc2fa860522521bbc50047e58dee1f92445c08f0116148429285af13ad0a3e2fb86cf225106461c3828f0b6220fc4048190907f023c04585ac851f0e1c45f828f10131bcc8d6428f870e035406980d107fa176414744b781a60094134839b8dea46b2147d0d107ba24120c8c19113a216ec4ec41918b6616fc4f5412ba35e178a094c38724a6023c04586cd116a222c774839b121625c44048969025225b474685ad0b5e26042d885210d821b1437185731c12222441f911f0ad61c5c23d86250ce618ec4bb412992d22294366808900fe0234045815d0e1622243cb88410b6a34bc4b38095096e39e4734819303220a3c0958129252221aa404c6d91dc625b40ae808f01120054046808b1f8a39f41578fb31d4234fa1cdc8b51116494c1c38ee91012242419c86cd0112022c488815d0e160e6c73e8f4f0fe20ab415783971fa23ecc1bb826b1f79244678a880892131b6438783bf12120ce437286cd0e16465c3ee887b248e0d3c7a59195045a049c48c856d0aa21b1430e4809916a222c366808f011a202410b89df0e161f747a5927d129d202645a888b070e3ba4488808f0112022c4048d2f1376025473e815d13863a342d69267139d34be047808d042e022401380151a5d244640489109dd30f64473488b9dd23c9c4454f4b846a491a793c8af0d9a022404583c30362049c09d870b0fba458c45c488b917e222c46d4eef8d9a19e2774c6cd1dd23bbc4b488891dc621044b68f2182ba4992780c5d30e593bbe37286cd232e21ec2bb91949dd315f4770c6cd1d6b465c43d8eaf8dc64652756c6850d5539b68ca924d10f538263668872870f0e1c77688b490131b9436688089a5f11d427147478e8e3e941c88d2e927f0f04044808d064a0b423e4c335069d1a06044808b03610e1e1c388c487b30f0c044808b25690e1e1c588ff24a60224046808b070e3b841e1928508361044774868107b23c02340c6cd127e4a8c93843d9870e0f0c942841b08223ba4069808f011201fc04680250f92))))) (q (q (q (ReplayFast.packedGroup 6 0x3666253908701b6032428b84cf0a3a1a8c036806b00d2017400e80131e8a430c7c99085138a03bc0e382db09b613848848ed1010e13a49018033237e1d6c04c82b1030a457c82849fba5ee2796036806713ca00f46cc908700da01a403389fb1c79366601e80671b3234442d88dad0137026c3874d99807a16c46d6809b1b323d1c387409b813617ca6d6c06d00ce36b26c6c70f082e17ca451c06d00ce228c6c68dad9b52128c6d64d8d9146129c03684af1e89228e01e88a300da363497985b101b6032413b809b0be6147428b86a9094e01b40358069138a136c257905120363e4c842910d221213c417493189b1b01b403480671b1a38f42ad8dc29b1b01a4033855913f715946e349e59c3e128c71149c5895a12bc88048a380da1c3c7a388a312a7129c6c084ab1af524c600e8013078a36321bdc213112500f601e84a706f5190e170905686f727144f2803d06f6035c036806b00d217bc32190dd1f26421480d8d8101da06e4387893121860b6c94f90f308124ac4355863f221a189c35289fa926301b420a827720a200dc036806b210a03640648f990e9e1d448f087a312620cc4354910d0c4e3eca498c20f05520afc11c90ab0c96246e17091ee8c8712bc01e437b80da12bc88541e9838a4a7a04dc01d00260d840d2813e807b2794036806900ce00f470f8dbd0aba388a01ec9c50c86279470e81e901b60324036806b00ce00f428c809b0946342c6ff90951b2e0dec354863f1c82189c4774851877605ea1bdc06700da342c38783610bde379400e80130d5608bc428837b1baa067c09f437b81d2019c03680691b8606e40358dff01b2035c0c481ed0f3a1e6c8f991df06f6058c715838f25a508be035932c8137019c06480db0a32344484a8d9b215e0d8400e80131b1a01ac0338e0300da38f431490af0bde37a4074808100d2371c0dc891b01361aa431f8e4904ee24c44a982e909de37cc1178892923701ac0338e0300da38f431480e9010201a46e381b901b2007c18082db0d56440c1568e11054e0e941de86851bb2062448d51038d46017424191bea15f019c688870ea12b03240098ddda4361c3a01ec9e500da019c01e8ddd202f38f46f8c49f1c6d37b6064801325c5377601e8d9980da019c6c7c4a3095238ca49ac3f31c55228e03680671a22342c24e8d08807b190c7a3870f06c200f400e8013003e4ca449a813e807b07a432189c513ca387426784db09c23d1c01e870f06c2143406c80c9003a004c451809b066236361e4813e813701b4033809a914701ac0339094807b17bc4e188a3007a21461b1801d0026214438748a380da019c3878415013738542518e18807b0ffc180803d07820b5201ecd8f00ce47fc06c806d00d2017400f82a7114636346cc803d1bde36d46ee8df1037237b427391d4807b00f48fd809a9bdb06e40f84d9980d6019c16d82d91bed363603391ff00da01ac034805d1b2e36346cc8d89215e06e427391c09b1f0364033801f05520a9c6f68d8f055636426f6c2ad056237b27a3c02100261b6436b84749c3b01b40338e47094638fa4f2c9c50c8601b403389e50bd638fc24f8dfd1c71279625689c503d2190c2f589e51bfa17c480b4dfd8a9a4ca24f2c06d00d2007400980ed094e440c86f8f950a9a06e40a2814106c606148298d7d250d271695a89c493c30d8438749db893e38724e2c9c5094e07a445b89e513c2036c06b80c9261e4a424e2c1e9116e2794036806713b637f44e2857f254638f425691009bfb4ad44ed80db01ae01b46fe910b256e153a4edc1e9116e27944ed89c50afe161445b89e52622278632889e093b707a445b89e5114e119c32b89da9bfb07a445b857913c9369643d87d50f91229e06d80c90a2d190e45381e90c8527b60368ef51e0a06ac4f68e5e8c87019c0368da91e8e036c06b80c9095e3d142f588b713ca1474328864313c1229e25388a693ff062496e49ed831222aa453c0671b5e229c45b90870b1a36b2453c06700d2367c2ae85eb1b5907a606d80d70192019c2ee930b116e15d40f48daf1b5a147428b85850ba614bc2aa846700ce01ac6d2806d1b524c1431488a713fd07a62ba85dd116e4c2c036806703d2163471e4851878604fa0f4c575261607a442888b70b1a036c0648067003a004c00f8d111be6145c1b190a9093e04fc71b870f126b0f2493d4851916e4c2c033858d1c4507a698588b703d215d42f3885110fa127c49a862911f623bc32b919511d21b747ec41e9845a4c2c06d80c900d6019c28e81e90d520a0a4d4c5fd0c3924d603580671c064a6c6fe41e981b6032428e822d00d6019c998828500d601b431f822d116e07a494d86210b1e1b643878361064224d4453c6510cae27b20f4c06703d21c3c2518d1083d301ac036863f00d2019c20a93130b0219447248dc71c06229c4d484ef05d206e410781e911254cc6035822d265b019c1415329803a004c992c14502824c8e36d9032a63f020c446531d90421ea298cc08710fd4c5e173929ea627121c4ff530ba61622dc25784a70b1a4c4606d80d7019201b4885930f8c861472985c8b711f619444775309918e1c3a983c7d506a54c1606d80d70c87424c2ec463f8c861afc31f530181ae032410452fb894e3cba97bc06d25e712bc25390dca5cf12b425390d2a5c706a40554a0181ae) (ReplayFast.packedGroup 6 0xdd43af8099099e09dc7f69287041e1d4439a91c9089604c4809853b08e10dd60368e9301ce0dd2219c06d1d26039c0348f5f00d63fdc01a818525b610cc8078851838a4c5a219c01d01ae05ec1c7806d23e23ff421982af04ee3fb2219c06b00da3fdc10982e101ce4a5492f43f9807a01b4034807d1ebe04240358ff70136035c00e92eb05b61d3c91c91eb0696403c1fc818508663a4c96d91f102f63ff41c79080886700f404d807d00da0fe40c280691ebe04240358ff725d61d3c8f5834b0eae1f4416d80ef0192004c05582a90616101440284328ea712b42709012886701b469d870a87f301b40348f5f021201ac7fb92eb0ea247243ae80ef006a04c429d83f9095a404a1fcc06d0042004c23884cf09c2026474943938a76161a165c0d901ae0e841f9422f837203b4500412f81ae032400e801303422144055407d81b2035c0368069003a007c03e81b9036e06ec0de8f7d1ea63e147ca812f13fe10241d085a507f205ec39283c9054e19b2097c07d037201a40368d2b0e1d01f604d803d01da00d406d80c9025e145c267822f059601f43874375806a48d203ec12700da01a436b8f471a5635ec68f81b30212063403e8455122d0b2e06d80c90a2e01b4270870f0db21b546bd84ab0b0a3602117c09b095a08bc06d80c9025e145c267809b007a03b401a806d00d60b2c753923b10390b2e11780db019204bc28b84cf013600f4076803500da3e643a7875125b21d7440e83751d92136c165437580da0dd41c783a50fea3a0a1bac0d900d6019c00f82a722460afc14142cb81da00d4036806900ba3e643a7875123d647843ae881d1cde34747678eb1021221ac25782e1110247bc1ba92030a5610cc3a9422f8e1a036c064812f0a3a145c04d803d01da00d403680d900d601a402e8013003e138426e88d31f321d3c3a892d923c2472411782cb01563c9c1e381a1054e094c97389c50c3609dc2b685f5095a3e3483f8d791fbe42f487f90a502120b6c0b18393240647bc09885230ea508be38680ed00da0364064805d0026007c11783210d523c9c153887f11ae23bc29384ad21fd23be256910491af0ba417090ac90ff01b403580691ed6420c82e90272112021c17284eb10fd04be04d803d01da00d409792350f3904be2ee809b007a03b406b806d00d601a400e81ed030a063446b8ea725b639bc0bd88ef07420e94761812f1d6123be01e809b11ae06340368d1f0e1d235e0c3818500da035c064801d002602b427084dd11a6235c0be88ef1af61c3a477c0c9002602b426e806d09561c3c35d8d810bd616a246bc06d1a661c3a469c0c9030a004c055818701da00d406b806d00d601a402e801d058a0b2c1dd817b1fc63ed47e58fdf1f7e3d4c2159287021222043a8481d831a2072440c08504261cd240ec0e90131206e01d818b02611bfe3ba87868acf035c00e819b074205ea258c18d2009026e04d806700da01a46e1803d024e24c42f58e3f0ace019c03685eb1c7e15b470f84b111f61c042c186ff0a1a23d43278655206d1bfe46b806d00ce008400988d308e2114471944b180da01ac4df86510cb2112447788f5096218fc849881b103a19cc480911f11021bfc38c493180ce01b471e85790ae223ec46b870311bb1b042a848b1807603a403e488d8d8a15521b8c4671fce155204dc03d00da019c8438e3d0b1a22dc2d88587024e036c064851711c616cc46e852f0b52136c2aa403d81b60364064806d00d601a4033805d003a004c00f803d11620dc404d8517099e35f467e8d991c66370c6ff8da9038e4c246f2870f06c237b4498813f1b2e06141de819f010203a401f8099054e37543ad8e0d021a4b6417081650b7a22326bec371116201b40338d7c81370dc4458806d00ce026c6bec9db1c3d026e1b8809b00da019c67e8dad1afa36a26f6c9311bd935f66be870e99fb019c00e80130db61b640a28cfc9b5b00f445883711b3315940348067093e37026bec3611afa42641e1858307190dc625683709afb0074009813e90cb0ddc4324a019afa3e624f6c74f1f310dc603688b1094e434c04d8f3d00da01ac83f80691f1a35ec06c80d7003a004c4df88fb0e021c141c4813f11760ddc387837121d126fe328865711de25a447448b1813637f4458495780d2019c0de81c71b6522c603388b1007a01a42b284a71b3d252e33a83d723d922c64a5809b007a255c6fe806d1e8e1c3c2f880d70192008400e80131e0a26fc90d84711cbe160c4f688d3140222ac0bd8095077622c2500c3c3078e0e324ffc0d7003a0fdc4f2c3bd02f926fe033806d1b5201a477280ed038e17742d880d7099e136c270850d1e86397c04384e90066279477a89bf052a061480249bf80ce01b46d480ed00d23b940358f1901b2032402e838f076e0eec1d083311e723ca41bb83de92af026c01e85b101b6032428b8dfd09b6161c7a385470b5213843878957118e27b24a5cf470892026c2b6803d00da008400989ff08e211d426d8d991e5e252c500870e9297019c03690db0b6201ac7eb85ad0b2a26fc142822d049a15144a5883990721f741a94d9980ce00f403484a70aca36f24ffc067013601b42a692fb1b4d279607689fe8137279425389e500da01a404d89fb895e3e4a451c4af2185026e4f2803d114627ec6cc85b10ab601b47a28d810135)) (q (ReplayFast.packedGroup 6 0x35060968d409c6f1bb47ff4e33866e490a712c21b0c39388e2b98eb49c431b4c0968f729b4b369488d4e1d88d6094430f4dfd8d9a1b445c84df38cea47b26f8c1cb01c537b633986aa9bd31b440968dd69bbf092430f4ddd87a248a24a3c013128d375e3eb83529b9709243104dbd8af615f464a4dbb8492187241cc12d107215126dac6650e5936ce09681e71e1136b6379872a840f072c1034da9863e0b526cdc3dd2482366692d87189b271504359834e9b231b440968f7e9b1715f45294d7d83ce1cf21bec0e906f935e607484b09a7b3adc74f41c980c6072269dc0ed03d9052e173814a83d302240f4481b8216206a440c0631101271625389c49a67070c7744d2b8c9243aa694c2f123c511f601d847c8b3f14a42cf429185c60a4243bc0f110ed3476273887490df0b9443740d783ae035a247c1d7091d207601d881c9a0303bc8ff4cff85fa429a67ec3d7234d324e0ee92b0985703e490d486381ce218a500c3b722f108560eb821488ff0bdc23f442d83ae10b24ffc2f5217127ee89282b893b7014412949bf920226324abc62d086924c60b985ac922f16ac36483b29203020c042876691f7141417c80e288f311e40628ed891df1b0c1d648e9846a0ae2471d1ad0c7a18ec280932b04da187a46bc7c711a71b4c38548c78dea1c1245dc54f0d821c0a455c3e90e511cce19e83b9075d1ad607c80b08b2f0aac9054435886a1cca130c21304c115a6329864d18550b2e1658e971f59158e32a864f0cb233c22afc5fd0c75122e551864d153d10be5bf8c75025a2c1a19dc6470caa194c64d4257992a324c648421582463d2a0f4c06701e6165a0cdc0f3085d052629785aa825f075c0a440db8c1200ba06cc3fd07f60edc1d940d789fa16942eb409b8c16130c334407d843209a202ec29f059900f619a9128804318b47d2401380fa008400984a700d2019c2518dc68027004c010807d007a128402e870e807b0084009806700d23404387401380fa127c00988c700d2019c010807d007a036c06484a71b66370428b81e9099e136c6c48dc50076139c218881d0eb6201c25d401380fa129c009405d80d23d1c69440138bd617c40348067004201f401e8d011b6637244ab870f0026035c02e8d88802713b403480670192004c0f4921b025e370426784dd1b6210a46e2810b030e165425c91d902c901760348067004217c42f58dc912ae36cc2ee803d007603a40c6805d05520df202ec067004201a40358db700fa18a42768d0104ae0364064805d1b6a083c95488931b760ba424583310d52372a02ec067004201a40358db700fa18a42768cff04ae017413b8dbb05b63f142b1855f0ed6224419d82150d6a1e7c3a581ef08020e0a010c09b033601f401085690b190086010819b00fa019c2f585651147127c71c48798a4a14fa010c19b004217742c680210bba01f42b4c565116d00860cd825700fa008400988e30ad21c042c19059204515a6471819b11f6162c2b484670cae23a22b4c19b0ada01f4036806b0042004c23884730b06408c47d85650ad218fc7ec86730dee240438b8879232912c601d84b090ff1ea4962473da35e17a239ac5eb02a1159e342863e891f16940be447f873e448a06bc0830102021406c80d700ce007400f847f1b1636441d282a7079205ea23fc083010e03240338013025e486c26e8dd683d33d1c0f44433837203b401a8a008337026c0cd42cb831a061c743419b8336157403e419b80ce00f4093819b1bd234440358e0304ae01f445d83771c5e127c71b81e91b36063445581b303561024165419b80ce344412b819b07f3105c387419b80ce01f406b80c9007a0fe410384331b36020401d8d1100d6380c08480d900ba007c2478e4706e61644387819b07920ef46ec82a7037e3d3470891e5042611fc39e448f8aca01f2225c4070bd2214c401443380ce34440f48df087f3019c2f785651c8d095e033809b00fa276c033809b00fa10cc26784db1c42139c21883f90ef6095a1fcc8210975095e04d806700ba00f40358df900d236f468381e91b2610cc267807d09b63884273843104ae377c1fc81090696386c2ae85651c46389445b83730b0a14bc2d785670e1d095e01d8081021206e440e80e90ebe1d6c8f987390eca095c0a7443381b6032428b83f980ce01a404d8dbd00fa157471185650bd638920f4c0c9002613846ee409b894e01f6036809b00fa4b9c39a809b00da4bcc03ec07d013600f4036844b10fe228c43f83f91e8e01f401e809b03d201b40648013086637720f4c8d3024e01b44778917095e03bc06d80d7019201b4035805d210a07a488482db25d610443a787510eba123c46b910a922f008400988f589b644ec79d847091df12bc76848d7838e480a469c06d00d227ea43fc3f90e6b3d1c39a807c87f301f404d806d07f21cd44e2486b860e101a39ac5f1261107a6077806d00d601a47c9908521e60b6c0f4444b87f201b4093802100261cd422589c508e211cc2a886c50ea709dc30e47358836035c064870f04020f2420d80d901920cc4387850d118d112e20d85f1260110ce27089c487f301b47a38375895a35ea03ec09b007a01b403e900b07f2400c1ba8433059201b469e870e886701b406480130ea602ba1bac06d00d23d7c084806b1fee00d402e802100263a4c04080e70866) (q (ReplayFast.packedGroup 6 0x1b14303c5312689036e30380da8c1318249c753df88c215522ccc6b30b314a8e36792a290ab1b3c11a91a50c2f21548c58353069a049c35886170aa94e1619a9384a7bb08fc125802e96cb30149888b64a7b70fec17f82fb0c7d220e41b88831d5d4f662db8ac4a7af1b3c88653d58afa1b3c88b861525614f4e34689bb25ae1aaa9e8c8070eb54e460ac9390a79f1b8c3678678a69b4d340714c6588ae115463253cd89ee174a1c2c6e90a5216fc1c2871aa7971b3c85953b79b5a4edc2e953c9814e06ca9e3c5b1243d4f162b79088a49b49343ff53c3a32e1ffc43546178892185a9e0ccfd234246ba9c2c23527094efe0939164a77b1b3c8cb53bba32e04ac3ff87c2a773407c1a753b7a31e14146d653b58b9a12fc2d653b389fa174a976c06d25d94ec601685389dd705cc77547c38b621f0c6d6537382e64dca9d7c38910114eb60d681af009e05129d5c575152d4ea62b88a9aa3db20148f65121a24246529d3c0df0a2d238e2fe88e29c471b3471153a581c20be478053a1860e4e829d1c6f70e514e8635391370ce60f348c7539f8b7646da90dc84f24351a9e18386a6a73b00640148144a73716c41e68daca733161c4e55397845a49c23b5c6c323590c0e18283030ed54c561169314a72b033c2ec5393a32e226c38e5391824e06b29c7c2650c8145fe228917e90f31b9443c4d6d8b6226ea43ccd6d10f14e360d681b101ea02ba9c5c019005a11c29c4c04d050549ae292926aa70f093c31053858cee0d329c1c6eb0e312fd65fa857b17b9362e19a86e507012e7e6c58b85173e15ec5c84d8b971a362c2c08b78971b2df42bf8b8c97c72f8c2bf8bd4a7032b3c551857b15713f163168fc4a6ff031c06a851c919f004c467537ba6ca0eb265fccbf0ade15dc55c4cbf997e15cc9bd4cbf997e15e4639537da2da18fa9bdc57119194de627e84ff10b14dde2ba8a42a6eb107c13b8420a6e70ef49b083af039e06b29b8c3af076202349b2536f811602341d8536d8a0a454a9b5c0c701a2082494253698af22a6a9b3c33522c94d961a18345005d429e8539354a6c70fa420f5361835a06c407a8208a6bf138c07c851ca6bb0c1c201535b85f21ca29acc0e10ba54d5e33186caa39704c48e581eca6ab0fa4395535384da46b29a8c74d0e2d4d3e36b870ea69b07e4210534b8dc615e4736534986660d329a3c6c10a8e1c0a900d2010e314d16320863d2687140c8b653419f4a0f5c900533f82b2167299ec46712d14cee3728e6ca6731b5c78a50a58ade429292fc5fd0c3d46668cc84068ad715ac41e88449b6b0edc6da925ea66f0c1c11a8d66a66b013c05553338b6e487a998c1e70bc54cb611a910ca6531b4c3d253198b1a153a989c4670c3545963699164a62308d4938530f84160a22985c6d913854c2636383aca60f14bc2a78f3b0872015c23945d5812a1752982c60304821872980c6030486187297dc78b0c7d4bde0938f3aa5e714bc02c92eb80aa1552973c3d7226d4b8e8c591ae997715dc65d52dd846a4b4e1eb8d668a7f115c29f52cf8da2465a425c84b102d4af60a281b28c23184489452b780b211d295ac6e11cd94ac62928ef0a54708d488b529b8d6e1ae431d52958dae270a948c6c30d8e18ea93dc5651cc949c619a86d32629497e1f488ee90bb217440b50bd8da242f284cc12d0da24262921c5bb0e2d48ee0bb83f125be16aa91ac56d139535be310861d08d635ba8d8c3cd236148ae195841ca43716ec2f05219845a375a778c6d11de147fe1de9320a3f708d46d1cda32235464e1de8173232547be11a8de8a3db077c20351e38daa270a8ecc32d25792166379872689af135c42c8616a3ab014405951c98ce63e928dfc235235f0cd41a64ea1888a3a828d4c23506a5467e04a84d6a32716ac8bcc6bb0e1d457e04a82b8a21b3d243855105812a27ea798c0951e61440e02880aca1730cd485c51018ce643fe18086aaa1d70f5c8cd50db86020b3285ec8730fae0d3c41b85438d66150a85cc22d069942be144819b05a942b629b81790b55429e3618a00a14b16ec8d450998a463ca284ac6d30a463dca357c6d30d5e19e2844c4571f05421e2b9852308ae3bc2842d2191141377e21c8dde91df23bc39550838b6e0f5c8d95081a2e60eb40ea817c9b470cd46d147b590da1ed4480500d825a064c8c9900ca0ff079c564505d84160a0a71ec3c11c793b3e7679194a0b3023c88c854f0aa210e409a802ea0a3194c32b8b82a06f037c1fd5027811e153c2a88439259d408e0f3922aa01f16342a84fff87824c827fbc115027d2e9636686cf17490a5e14b85f29fbf15e48ca4cf98db234824dcc0131371266e009899a9943328467c864b19e93f6637691289faf05643b34fb586420b527d2c6eb07ae1c627cac02b003605127c6d19f23d13d2e36992708c8b1bdc3224447888e3d2a712c2291c493dae0e9811b02f93d7e081851c9e9710e430d4db587d236d27a3c5f700793d162fe8ee49e87079c0ca4f398f4a0652794c7450a853c9e37386750e2d3c6636a8d209dd3161c38442bd850e0af41424ee58dea18ea76cc12d14453b3e983887a9063455c365453f8a4a16d4418853e9d9304b45074eb78f92407c2034e9fa23e33f274bc32305a93a1e06e82089d071d9c8cf92469cdf15dc75a473f8dda1cfa71ec31d05a9) (ReplayFast.packedGroup 6 0x3c44948d38fba234a440ca9315a2079c511484b909619f243fc88110fd14ae2958738a95b17142d545c38b8613cc2d44f8385fa01f2441c8831f0552ae02c8252a9530e2412683db0c39529e1dc836ca94b13f426653fba7f628ea9d3c61b2116136c9d354a3a232153aa50c51d0982138aa4fc4f30d1219a291bc511246d527618e805ca9370edc1d88421039650aaa4cc3c1064a1082a4bc05928653e3e26e8f8ea777272c2b693baa8d715cca358d5ea4131bac90454958b2a3ef2a49c3bd075e1af478a51f58396022c08191f4a8b700d4085818701da0594a2d8072a923023417a80e2a91f042c0db816484530a9c11486689a77177c0de8d3aa91b046c2474773806a1dcaa45c40d0e1d401e07f85eb2839400e07c84f309ba02b400d84cc9ebb401c80185651eb952262ff866aa90f1a1c3555479a8f21ffaa42c6870cd5520e0938ef6a90318143d7547f82e61b241d7462f8d861b040b98d77077a18baa3ec3cf28ed27ae2d5833913d551ee1de83aea8f31fa4a3bc337072d51d609691648a8b04b42a25473a0da1594839547186720f3c1c0546f8d0e383aa36c3250d5551ae783887a8ef30eec3bc54698152138a0f4c1dd03d101761dd805c88fb03a423e436987720da25d2c6d3174900f6369803c87bf06ec1ef48e38dea238aa33c7ad0eaa3e6400292c486270c8c18980e2a8cb1bcc39382ff1b59518e12489a886cf0f141b3469f8dee1a7c3945461825a458aa2fc3c50e1d517602b8470a857040c91f4d0f83fe4ee2347c68f1a1d473617991cca7730fb41f580e2a6c70edc9b14fb5a772509274bc5b7234d1c7604f8e9686331b5c819871d06320f2405482491f694e06044808f09c50c6618c929ca61f022c04785aea02f271480b498783421c3a18cc71d1d7a416498293810bfa18641c68987019a0c649874987871a09a44c3832d050150a626285aea217442c2538e46a70f13a42ca89f2a7031c7499c861d09b6508a9b5c6c10d86049282cc46b270d3af636b912e8e3b1b5c898871c81e703cc057499b8c02119430d4947878607f46aa48a7818e505a38ed29d114e251c28586ab28ba4ce498285ff21161c7429794288e3b517423289b9114e251c75e85130a161aac36b912f26724c142ff908b0d161874a14945f045a1c72453d45d1372251c99c930513361aaca0b85ff211630ac45381030c3644ec82c94330a9a05c40d5499ba6721b5ca2e912f26d6266a4dcc46d270d266e2ff861b0c3a1194236822d048250ac297871d026a00bc2a69380930f0e341058284928f0c64196832b28ba4ce42ff861b0c3a1194236924f045a0904a1594230a5e1324a2f871d928e266c00989b90e3a261aa2fcee3026a50cc071854d287a05c40e881aaa8bb4ce49d3545ba3be1d42a2cc0d10bb1515e31b86caa8ab0f0c0fe81b2a8a716c42f9545187a2295a5fac0ff050d2f8e5f18bf4a89f14bc29983f69d0f0334743544d836606bc08a90a8a897015c0a24c07980e3182a24c1cf0355511e017816f26e15116345866aa85b0aac2014f8d88ca14c42aa4ddd8d0a19aa38ec3d11f1a3774923828b02b21f4c33585ab223e19cc2d8871ca857508ca159429043650b2a21c9ff25f55106045808d076550ce0479432a87f07741d74b2787ae0f44593543d82e2377aa1dc5d90b5950de17682f30cd54e9ea1b8788a16f0bb4153504181964e9a75fd0411d7e0ac485b543980b2186a1b4c33d06d150de2ff8967284550d60ea83f6a86710e40175431887250be27984cca85b0384153542b8bfe19ac33786892853111c2665427864a0b52222c4450999507e2df85bb19a92f8e5f18581283d37ce0658df29bfb1b4c6fe4ebd8a1a3d6261bc6eb1d79301e61b83cf180d50961e88404a84717fc707866f0436422a65cc5290a4632e2904d1af24123af2a10c16d0b55507e5e88bd50afa2f72a0bd41f0d552efe5df9416a71b0f445d953698aee4da29c0c1712719422e337868b054d2d5619f8341005d2d36029908a8af72d0c5aa857b16992d5e9fd938096a72d5c2d98b52a83f13e428b541d89ee145aa0dca970afa2a6a890c6df2241506617e8268a82f304c1ee8bcca82b0f4438d925b07311dfe368877e826b446401781350aa136661e88d9907312fd65fa8be894ff0f3c53f54138b7616fc55e53ab8ade4eaa605c5b3158d2f0e60583dd17852efe1eb83d1177d50461e8839524b61c72a07c7e31139503608b81190d953e3692383d11f19502e2ff8dbaa813027c0d74ddf8a6e16aa48bc3c90bfe0a7c33594051bbe05cc48b8c930761377e6ef829f079202a412482d2a80f1c8436554058dae45ba6efc29f0bfe19bc33584ff1bbe1332978c3e525e1500e1e4809f06460b42a00cabb0ae22a929ffca850ae22a029fec57315094fee2b9857916754fe62b98579152d4fde55c857115452ea632486531751439e0b985ae9f033e04873856521b94fd6176827ea7e7033406583faa0bb0cc482e53f1850e43c41404cf78c9633da9f7c3d708054fa622b93e8a7db44e438c508587ae42147d24df3819e176a3a6c3d70e9a37ca9f5c3bd07e205ac1d753e988aa31b2631c45718c54f9e1f786910e51318e22a8c62a6b70fbc9ad83ac8a1f143c28380e2a1231b348488ba6a7cb1b3473753e3824e4d9a810d02108054f86367812aa71f)))) (q (q (ReplayFast.packedGroup 6 0x23c046871108ee12346fb8e011c0e139c218862505ca1a0c4f7886122e248344fe8655092111de23b848d8c5223ca23bc02301a2034c012826908ee054c6db447781a60094134808f1c0210c4273808b1b9e02346fb80d501a204340df85651c0a1c946fd83910aba380c2f585d30b2205a43c688290979059e047808d0cdd024e06980d1011a022c346809302ce1b0c06c416781261a3406980d1011a022c0b384770c75059e346816701aa034c047808d22b111de36380d882cf11dc246816701261a3432180d301a2005401293db07fa24fc45a88c70f9e094c2b28df488ef1a3404980d301a2023c046808b0b5e1b2406c41678c46190c0478089004e00540b392531b12371424685911dc6209c6e08d2f08ed209e21884e7093e13448e28490891b1a344eb4291831207b20b3d2530c46190c0478089004e00540458db11b1237246e2859509da070c21881670972208c412920d23ca12447a68559093e367c6e38dc10a9a11d20b3c08f1b8a02246c48027002a133c26884731b81024e346864300ca023c044807f011a022c47f9253140a26bc2468d9d1b6236246dc8dc91b8a16542768431097a0b8c2ca8391104e2094414927923ca1dbc6998167012600341484d9d8dea0e6c9298a050c460224011808d011615946ce8ddb1c260e441718dbf1026484c8ef905702c637d40c2818b251e36ba6dfc08f1c8610c4273808b1bb602246ce806501aa03440638027002a12442ae849f221638e42398475099e3a442a6851d1b5e24e401d8209263e37aa502c9af1b7e159471849af8dea26bc2f58702935f0354a2c4939926a552a31ac9350c6a04a249ac08d011624d231ac3c10c690e1e046808b070e24d61db83b0916b023404583b91e251a3637b86052a35190ea718643011637540468e0d1a16034c0638935116a1bdc7aa87250d1a38ac5028391132a270c69089af066224e41838e14916b24d445a930f13af035406885da916b034c068808d01161b043648f55116a1c9406c48b5811637540468e0d1c560ed445a49358116375404789d6916b0e444ca46438dea46b437a808d1c1a022446383890c8609c41368e15059e37bc15588b48c87188c0458dd5011a383406980d1002a00946ff86410426246c36387a92426190c6f78253055245cc14889348c8702347068213011637540448d9701a60344157864305220e3c49a54e391e623b432588d093af16b4a7189d6aaaf00b40158346aaab0064105488d88ce223474a54cb8b5e532c2d4534d87924d329b8c02f02f24dc2aa9c5ff00560a7c1a287af042e45cc27f817909994fb614f83bb00ba0b4c07b80aca4d30f449f6942490c749a4431555181f643c2aa7ca3f14be04b4506554d898219a2aa5c93f02512ea636a86d90b152e8e5d48ba10c9a2e8aaa4c5a522a51ac6358834ca69b0c4c9a6554789ba03e42798518aa8b07f42f955438eba2072aa0c4e1092554fe134827ea88b1ae4a22553d825a2c2aa9dc6d50db232fa3e5c6d70db21f2aa9ccaa12a6f194c54e52938e1a4a4aa9acd2b15a6193456a553394a608d456b55318afa2b2a665ccc7199a191c665552f8c9a194c6615413998a19246644c0ba826302c568552d8dd60f748dc552b8c0a19aaa94c6872a1a1aaa853c1d10396429aa93c6050d2619aa86dc3cf222a100c14590daaa4b0f3c89b55238db244c2a90c5a10ba5547634986052a39547e1808280aa3b1bdc31e412f8b5e04bc2d4551b8d2618ea993c019264d238e4718858aa33119c2a751cd8a0a4732a8bc69310b154562628930aa270e34140543f83ae50fa6e1c05f1b85419e17282e105b2419a6e1c06100ca370a946d28d250d54462979428aa1f194c588550d90b24b5c8c752cb8b6e4b2a8e5c1090372472a079c04701e5542e0288f5890f315f443c550980ae153aa83c3dd06720e52a82c29f07620eb43638121091e19baa81c6d10da6291a6eec6051bb9540626e804f1eb153fe08a81190b5553f6342844ca9f7023417c942aa9f31c340d654f794be283429e8e8098230b9c12f4bcb98ba30441ee8bca92af13bc4ab54f581ce01ca89cc4f509311f9e88a83cf0fcd3ec69dc872a923344e448c4fa78716108a784c1030be53a462c187029d033a040c581871d213a06740818d1f4d3bd677a8e5e9df3398c77c81891e113bd678281891de927de3528b6292b7127429e8b008f9f27dc49c823512b512c60748f0d1f6206dc25841ef83de1e7c3e74e119c22128c70654f3805204faa78c02708e5025e0198096a9df1b6489754eb8bfe53aaa76d40d027d53aea1b92c0a9d30f0c0d754e7a4620a9aa72c1d507520a52a71ce3f0b2a38eaa70c4fd1e9d537e2c8817ca9bb128c6e154dba462449a946d28d061553666ec8dd4a9af102c3874f5788e600ac09f4dd98946129c6ec4f539b623d5c2528f52a9ab10c42738490a9a7032c06f8518a9a3025451d54cf968a025463754c5802e5312a66c339072d532e0eb817aa993076c90254c78fa221da73cc085010639e243fc2e110fd488672b8e5124423952a62c02b08e5530e114866ca9830b6418754bf809a082aa5ec3c9264152ee5848655162d52e652585bb14a952de0248144a96b03ec10454b3a40a1eac06594b1802e082aa57cce5198615f4678452d8c4e3ecc3d8885f0cb9002e29684910016) (q (ReplayFast.packedGroup 6 0x3ec0e885ed242a52d41e193210b19071e0e381c31792392a6dbd2b324f5367e006825a8837106c72c4d9d9cae365613e8e5890bb189472e8477093e412c42e865c86f702141bd4d839caa40fc726485b8556216a6acc06701fe354e00892b29a0309ec72c4c4ba40a392a619c78b1cc130be94f8e4a984b0ef40d94c0f82a6392a606d0c52589301e1368e58979706d49024bc9a08e39325e3ce7128ed07be20081bb03dd2efe1cf83c9224d2eee1e4809f03650cb619680ff05112ee6a0d8bb78ae616045584b35979630cc1e78c02965f2ff462b83cf185d2ca65948bc907ba303a594c3d707a22ee2593cbcb07ae0f445dd4a9396522c9c59783cf166929fe4198a7f152528fe03e8288906720cc5364a2f977e301a512cbc707ba3032509c0ed03d5222e1dd888a8fb31f6455d4a0b945e28240968a24940710a482549778b920de24adc04f028d23e647c82d291db23b431386291b0523b66ac86251aa51f2e02987ca8e6705dc399488ba2e607541d64833a8a22962161c6d505861c3a3ecced914a91e86116805c8f230f441eb8bb68baf175c4c280e285870b0c38185eb0fb2161a104c5eb0206105c0e88208896304840bd441581fe417a161c7d909ee233c45b86c10d861afc37a888b1b3e36c422785130a1a17bc2f585b90e1207740eb85c7058619bc1da94e1099a00ac00d8c2b082a0d847d144158356082c25887cf059650042518d9c858722dc6cf85eb0e12222c46786bf1b6216e42e381d703ba17bc28686f5089e1b043ec84f70b621e8416183010d52105415f866929c213341c4827d005a00ac00d90b71f460ef425882cb1cfe50049ff83d71b2a15c452f44b18f22405c50842c38d7e36c445b8d9f0a1a1e8437a888b119e16e40eb81db0bd617bc22787d9140606ac161822d0f1212c450d8a110c9628723c8ca110ae22852258c46f05961f3c2588e810a7a127454b47178c2a31d2258c55d1db90b0e44588cf116e367c35f8db10b72075c50185ef0a1a1e840d586ab0cca19cc37a876d051607740ed81b50bd61c242ee844f0dba1f642d886d50d4612c41af91230586270c38b82cb141e288c50693c114151c5ea8181ab28024ffc38b889b0f2220cc4bb8e7f07ae256c52f8a3f14ba23b451349779422284c8bf8a1492b70f5c20082b5144d12c63c4846f1b7212c23d0cc2b058a006415383bd0d6912c66128db712b612c46258d0103e2531c3d0495b83563fac7f68efb12ee256a6dcc161035630947d3940127fe36dc1eb8c4b29ee3bea6dbc1ab1cfe3c44821895b2089312e20084b1a07640e474e84d1096130967b382cb207a3fc4824902b1f7203c42008f96955b0f5c9c64a4197d630941e78c4a940722dc6cf85eb0e121f641b08a030792050a501c7d9116e367c2f587090d561bd43b686bf1b62144c36a83610cca050c78a91232116555414147d9916e280c3ec9320940713dc3818e911406174482081d72a211f6645b8d9f0b0622dc6cf888b119e1afc6d885b90b8e077428686f5089e1b7436085b10a9e44ec334866f0ce61aa47f7854f0aa2015c38483610fb2548c16187891ead1f663b6828b0a9e154402b8c2b06c2049c9638283045a448c1de8a4114860d4c3ec87d3018a447c38b8b0d168a533c15c4a4194822ab41a98a3e948336dc52a8a45144a29045278a0b07ae121c04a8ec29b6f0d4c556c7d90fa6031488f8717147a2ab48af8a229b6350dc6d7c68b0d55367e36084f722c2176482081d72851367673f8a7107ba296a6cacaa51502499c52d4d89a4fa0f0c0a14a0581fa52fa501c5830bb127f64b3846e916f272c92886872a5221642d885eb116d150e096854322c927be1348282935f04ec4d749d78d9a44da4d7c3c70d0123ce366812a91db025409681948f4b023c046808b076a1b242d742cb85963be2008c7a5002202342f288ed1bba192447949ab88ce4e024c7c6df2371232e46586c702cd23e600a8025131d1e9600885e511da194c47c418f8f4a063a48cc91919f9263e1908252930b0354068808f011650ea008c01101aa009c8b64961855e0ab478648cb876e51022cec3210d5506468c6859c802300440c888fe8cbf0e241cd44d98066197ca7a885f0eb104a604a84d881b3022404682d081a70f041db81288023004447f80d901a603440448023002a022c4c2898f250a06ac1de8127028a0fcc77189611196241446288b911c222fc8b185bf1d3e1f4a4b0c9cb12c236b24c7c0d9131e222c3814999866e3ed24c7c0d12449261606c80d1018e08044c240d981a60344046808b0e0a0e1c36186f301b1261600a8023027e022404588af0f9e129c46849779d163e740c58efa92c303540688ee30b06174a49cc1e72331209e3148e408023179400847cfa5b63bd2341c5fd0dea19049a989a88c6b15948654387870e18d2008c48d0021190e06980d102520fca0c8c3890321123600a80c7041511de72886151cb9024e047808b0d8216ba008c0930c8611dc3418629091a280c4bb86eb01a6009413480d501a2023c044807f011a022c33986a102ce004436384e701b224e41da89ab131e0f5c9348d951ba2382c0db80e905c20dea341c0d3004a09a406a80d1011a022c6fb8dcf091a1a840b386c701b237ec49c83b5072226144b083d713311236047808d0cd911de069802504d2) (ReplayFast.packedGroup 6 0x1ec627285030a0a13fc72f8e651cc2165443a47a3803a008c00580e5247d1d5e0059204823b00a468a82d70eae1e8c73382690f62392c08e811f0c611ec616b87a31cce00a43ab82690d2a1a4c3d88e5f10bf002c2b28e650aba17642f58e62903303fc6c384a725111ec63ab87b10f46399a3d8c02b1b911e8e3ab82df0c6518c631894568f031c946a485370bb51d5e729801d0cb70ba4733800b09f2370224dc72126ad11de39386bf0cd10c3e179923e85cb03b403940078f62478440c874f0922001c03b423b85ca0a4a11ccd9d047613dc07f82391cc617ac87f851c8477019c27b80ff0016004411c8e630bd6147434785d8847303fc27b82391cbe14b472780670016004425180e31b2a395c078823b1ab20bf417c8e5b1ca639540dd84010c52246c3d692330f3e1f340f8849b298108ee72f8e670c4a395c03380ff00160044071823b292209bc1338e55059e39441558b408477397c73386250c7e2a7a11ccd35003644f2022c78b1cbd007e00d820a8017007c72b800b1b2a361a00fc0df01960114a69801f1ca60b6c0058d87258e082c87884770c42006c0188e51041e08ec96287a90f4608e41558e5509c61994733937d0d4a33ba11dc6230c5208ea022c00b1b0e340402292c708ee188454e423ba27e397a0a5c4991cbd0116351800b1b0e4b1c23b801f1ca6394410783010502002c6c3852d1c9e03c416d80cb1cba011424f8e5f0416006c89f8623258a1ea43d892330f46217c3e6823b0cb60c3c1a486fb07fe0e32005c01f1ca6002c0768e4f039a072c0e78e4b1c9a396c1bb8e4302961e048b48005238e1d5474f8623182116f6354851c801716f400f8e53036a1d5c72f8629094e002c1738ed91cb51d5e3c58e61010e007c7298cff1cca16f40da80df1bde399c3ab92811bed1d5e043801f1ca6018c0da80df01961d3c3aa922f23d64b64901879f03920b8416d8e5b1cae073c0ec81d51d3a1aa47278e4b1c9a147484d85950bba05a43f381f08b7b037c06580bb0eae399c67f8e6509da13a472f8e610b7a12b47c38e5d09b61a1428c45bd8eae399c05d8cff1cca13b472f85bd1c071d3c9444cff803e394c0da81db03ba392c98b8e5a8eaf02ec061801f1ca606d42788e6503b607746178e5a8b7b4784061801f1ca616f4311891b04be39543ab8e4b06ee396c0ee8e6509d230ca3abc1db1cca13a430fc6651cc116f605d801f1ca606d430f8e5b0b7a39940ed93171c95187e0ee8e650b7b13a47c38e60803f18cc00f830b81e203bc727852d1b0d007e74581b51cb209d41368d871ca2017c7618e7f0eae39943e8801f1cb60b749018e610616392c0e68e4f0802165c7018e550cca399a185ce5904ea007c72d82dd1b0e3b0c3ab87d11cfe3994917805f04da394474592d923d6187c7098e671c9e16f418585650556397c8898e54803f076476c8e4b1cbe187c733801f19fd16f60da81cd0396073c7218e4b1c9a426c72d83d3079e020c0b485bd0ed13b660ec81dd24f6392a745c74f1d863a2a701c2df1c053b0e31980df01de117c9448e5d094e4cac72f4e9f80ee12b42538e5d2286397a721c1cd0396390a74ec1d903aa390e7218e4a9cff07740e88e7e979313bc2758c331cbd187e5e481cf0c3e393a745c8171b0d2f2640b8bc9010639340e58e7f9c26393a5e4cd871cb60bac7098e4f039607447268e6509e239fc01b8e5104d62f240778e569cff074473284f105d601840da91e701de18ce7068e568c3f205c0ee8e6509e2075472681b501be361c076861f0c65384e7068e129c8745ac7264e139c26399c720ce571c73361c72d840105ba03b46038e51006e4a341558e5522261db472f86230cca12147304e139b0e03b472d8e0d1cae1a9443b87cd180e48bc9438e509c1b09c472c4e038d4a0c3a5e4c083036a2f2494146338aca380c72f461f81be03746c382e505d60b7c72a8e5b1cae08840ec81dd1c96399413582690aca397c319932b1cba187c23b84ad1539380e0419283007237de9958e5c9bdf017c17486271b6f224c4f6c765000a27b23fdc06d0022038c85082d705f60bc472a8e531cae084c6fb92c50f621fec3b1401f8442395410c8e51004a007c70186391bde36dc72f4e03805a3e7c6fdce5f0aca15747328e631b7f07746df4dc98c723e7a625c2d700d6004462586230eda09a472a802905b2395c91e8e4b0aca04149598e64989702e42428bc9806e372242ece5d08522172296c52d102f09d472c452d8a5a37ec6258e63179239943c18e5d0a5a394c00880670c52127c21484ed0922205c8e3891b1caa0be47018e4b039a50aa701cc4b1cc62f2493d4c4b9c06397c296801101f6019c70680dd0aba312a706c4f909024b247064dfb9bf6397a706ce4b0ab63992701cdfb0a5b1e0c7298e671cba380c7068e63095234042964e0d9cce380c72986272aa2394423b8fb30f62217c2f8865b1c171bec2c64e038d4a3672296ce5108ee14b2700c4ad25ea10dc72e4dfba2a2006c9a14df7802218a43138e5f25de399a6f7cdef01fe361a6f7c6391cbe039401b84a700e61d3c91c8105209e395a6edc5dd03e137462078c92981f15946074dcfa512361a6a4c1dd0e4a19946a44dc99cb209b47284dc59a0239426e0c2db05c2395c9558e549b7f13e439285eb0bb136e6020911c9793))) (q (ReplayFast.packedGroup 6 0x246c91987cd0b2e37120dfce5f0d4a3404963885c82e303fc0088067001618a43128e531cce0bf491f402188821552007d1e110220084007904a8177392c0e28c2e800f392c008830b1cae002c037800310ce397c0768e4f01ca001c2fd927a800f0c2c72b80ed0836393a001cd870616395c05d82f305de0bb47338e531caa189c48d80031cbe129c00340039b0e1d5c725830b1cae0bbc72982f11cb60ddc1798e670c4e0bb472a891b23c21d3c3d69169016e053c0018077095a4b5472e4123837a480a08ec1c51796392a06bc105061d030e7278d870186035c72b8e5907c602ec060806b020f4c5c72940c38022002c06182f32581035e05d80c1001601ac72988650026396c9448c930eaa0ffc3cf81f10bba041a061ce4f1b0e395c0618e531c72393c6c380c31ca6139400580d70e4a176400585eb0b72398c0aa86390aba397a061c0d701760304061800b10ca396c64983ff020e17742dc81f102aa1e7c3119466820f1c9427285d881af0bf417f8e5310ca396a00ec00b1a2a008c00e802b0eae392c6a48e5f020e39340908123023a139427784ed09ce399c7328e610b4a133433086cb0e3e450406b8e4f0a1e0bf417982ff1ca6395c72d823910ca361a08ec61f1ca606fc7328d491cbe1d5c725800b0aba398c08e830b0812395c07085eb1ab20bcc17685d31cce39543168261263a1e0208ecd491cbe1d5c725855d1cc606fc73281071c9a0074011811d037207147278e5b090217b406680e124de454c1f58171040d047630f8e531a92397c12f8e5b023a0bc417b82ff1cae3954733808504263f1208ec11d07be1cec733411d8c3e394c12f8e5b1a92397c314861f1ca6041c72687571c96018408e802906f6224c72a820f075240a481f8e5122b60aa41ff91c11cad097e6a48e5f0eae392c30f8e5306ee097c73383df0c52047430f88911ca5097e12f861f1ca6352472f811d0c5a224439dcd491cbe187c729862d0ce606fc73281071c9a0074011800b010a021c4788e551cc213f42d280e31be6199c322425f8c3e394c0df8e65020e39346a48e5f0016038412f8085010e395473082f90b4a399c2ed86670c5a1914478425f8c3e394c3ab8e4b00c204743b4923304be399c17c91751ca9097e6a48e5f023a18b412f461f837e399430f82f51caa021408e82ef1cae0c2c3ab8e4b00c20bec72d81c50ede20a43c087650f320384005873b1c9e10040e28ddb0ba51e060838e4d1a92397c2c885a51a3a398239dc61f05ea3954042811d05de395c18587571c96018417d8e5b038a1dbc41480e1037e39940838e4d1a92397c2ae8e630bda1cd48a98e610b22347239ac4fd2a91187e0df8e650812041c7268d491cbe1d5c7258061023a0074011800b090213dc72780e30372157473185eb0ba6169473080870eca1d3c40c4409803a008c00580e5257d0f7e04280870c3e3952083c1070e6a399c00e802300160bcc1ef810501c50f8e6e88e5a87bf1cd473387571c9635241ef8e5e820f1cd473387571c96352472f810707bf141493d41bf9a92397c3ab85651c9505a6204870e820f352472f87571c96002c0ac87351cce395c08381690e76394c1bb8e5b1cb249ec011801d0056005c3928c9307fa10249b28781076505a672b81691cb61cd473387571c9635246fd4169820e0c2c39a8e670e76394c3ab8e4b037e020c6a48e5f00c2047400e8023001605a4936924b07be20843fc85650aba39547328e630f62038c3328e61086212f42c88df30ba61c442f683e30802393a0b4c7571c960074011800b09ca038c07f81031b0e2194727410786161cd4733873b1ca61d5c72581bf1a92397c08e81070016038417f82f91cb639541bb839119fe0f7c0b484ed0b22399434d85da8e6b1cec72987571c9606fc6a48e5f023a18b427787a30e6a395c1858dc106ee365472d47358f4603846a48e5f0e76394c3ab8e4b037e041c00582ed05e2395472d839106ee15942ae886f1cca398c3d491df0e6a05a23d1c7a31a92397c277873b1ca61d5c72581bf0106018408e924b238e37bc72b8875004227b46c34def8eae392c39d8e531cb2352472f84ef037e047404180612496471c31682771f6639426e0cd491cbe13bc3ab8e4b037e0474041873b1ca618b444847a39a92397c3ab8e4b003a008c00580e501c613dc93d473b80521e8c39d830b1cae217e17782688e771e8c42f87571c9606fc0418d491cbe04746e08e671cb209d46c386250e75372627b85eb0ba537063d180292831217e6a48e5f005213bca0c8e668f4705643ab8d491b8205646e482fb0f461d5c72581bf0106352472f8061023a0074011800b09f2038c40c874f0eca13b442f87251cc91e8e6a487570f4637021efcd491cbe1d5c7258083037e041c08e855d1cc61594732806124961fe493691df261a0e448bd818507be0ffc97c8e4e9b9305646a48757003a008c0058dc105fa372427280e30206041407f8e411c9d37263ab8d4902b2370417e87a30c461d5c72581bf0106352472f811d1cb209d439d8d869b834dac948863b0d8a04926cac2f105ee395c72a830b06f5205e40b8e529ab31d5c725801d0046002c96b81051cb64a841bb8e529a9313d48314d339c1a394a67fc7872466084c12dc37704b5304669984e923b921d6185862d255237123fdc00b0ff5) (q (ReplayFast.packedGroup 6 0x1caa242c3cf07ba311222fc10b0ee510d627490b0883706bc02781ac8823015402881b088130eec14f9553122e42021f1c3c1046d0f8608a817c87bf04540e5817c86f7013c056433b8cde0b4c27f84de8617507c67640138026158c18586570ca233ba185c563061633ca187c5c728410c2e307856319ed0bd601682a705f2026a177c4c522e10b6e14f83bb05a50ace3c4805925390aae343872884c346bc8d08fa484bf1a14a40425d8d1642d212dc4690aa9095e4f283ac847300ac00d813e844354c465d420f811e13f48dd420999a616ec670420783ae4eca0f8c3c31b090726192841c838f345c79c41c5856612541a641bf8db6517a0b8c3c71661052e19a93150f1104761c1855b234d041e14f866e819300bc30682a50185031e09e92f30009030e262866e81770ef411b40718da249fa036c2ff239d01ae078817080cf20cc53f83d707ba29ba022c3c3084100c60ea9448803b0bcc846401384ae34ac19d8c9e801f1a8427f866e801732fc799400389821132000c0010006394c0058e5b05ba18ca005c0031ca638340018e5300ce361c0008e5705be0b640058e671caa397c3b68c4b0c6e3f4473040038002000c064865a8017000416c8e5505be399c16d91131ca5000600181030002002c730800f0089002e3ab8e4b00ce13ac274800a801f1d5c725800300ce13bc27681030017399c0618e64800b0cf4a5340018176003c0008e53000a01ac72b800301ca019c6c3805f23ce00c401c803700e23972002c003019a00740058d15010a020c72a8e4d04420ea48f890291776522c1f94001801e1d5c725800301ca019c6c3805f1a26004c1ff80010e9e1d54036879f1c9e06e4509876501063dfa000c00301ca019c6c38f9901760004002406d88223962009c00f0eae392c001806d0026001205dc0030eae392c009c1b90025001600180e5019e019c6c3805f0eca1da48f3874f2466001494492c5090e188c0a5406d810a020c6c1406b820a000a007c7571c96000c07280671b0e396c0e281070c66000c07280671b0e1d5c7258e5b038a041c3ab8e4b1cb607140338d8700be000c072800f0eca1d3c0358e5d00da00c401b80719ca2086400180cd0192031c0338d87003a09a4311802f286610dc73088871cbd01b63ab8e4b1cb607140338d8700be000c072800f23cd01ae0338d87007201aa007ce5b0eae392c0008009001e3944035874f23c2096c6038e5280d7000c07280671f32361a007c0031cb6003c009c1031c9d003e0338d87010639340438e6100021d5c72581c50006039400e800b080201c494381850e9e1d540bd848f0fe61e7c1c78e6503e216ec1f0400380d6004c72f806d0006003c72982db00ce361c185805f001613d405d801101c60be472a8085023a1da41bd922f0c46117c8a18e5c823b02ec0098e5f00da13d4005801101c60bfc08e8e5a8177003c00580031cce06fc72d8e5305b6019c6c3830b003a054c05d41bf8026397c27a87fb00d7004c72f806b1cce13ac619406b80d63994001800f1ca60b6c18580671b0e1d5c05d8e5b0026397c0368d5280d7000c0078e5305b60c2c0338d870eae02ec72d80131cbe01b400584f109d2399c73082ff23ed004e00e800b00d603040a9801280d7019c6c380030616003c729806985b618a411c40138006003c72982db00ce361c1858e4b1cb201a431180131cce08e444384ed1cc2399406185ef0aba1cd4731820903624852009c0690c46019c6c38003001e394c72582db0616002c4ab84ef094a004c1bd85651cc6395473285eb09ee45342ec90a10fc901a6001800f1ca60b6c0338d870616017c0348e670c5a13bc4788db680d3000c0078e5305b6019c6c3830b0c52129c4438e610cca395448d91e11c05003e00782f51caa0bf4733800306161a94603825d1ca1003e035800b23ee3984034800f1cbd01a6035800b09ea01a2007c06b0016003c73284f700d30044071400f80d6000c0338d870016004407184f91cce189416f81c7110d000e0018e56800f136c28c40039a66000c008800b0c4e18a47338e5f05e64bb2001c0671b0e000c034806b00da392c0038e531cbe129c0df897506ee396c72c82771ca200dc039874f001e072473341bf9cb2000c0df806d00d618fc72f80691c9607266e8927a837f019c6c3806b1ca601a40038e5b05ce02ea001c2071cce00440338d87001606fc12f8e530c7e083c95380e31caa000c17880851236396c91991e10e9e4a240338d87095a39746b28bc90392399212fc01100ce361c00e800b2542098472f826b1ca2097c0a9800684c30bbc008800b10cd06fe0df8d3284bf019c6c38037003a002c2428e6109fa303c73241bf840e399c00880671b0e002c174820f254e038c72a8003123647843a781bf1cbe13bc11c41bf80ce361c70081be841f0ba400880671b0e002c07084e5041e08e44338e5e8473129c21a420f80ce361c3ab8006840f004400580d6837f019c6e7417185be1da2033cd9d1a0206fc733801100ce03fc005817109ea038c72888170d4a0b5c185852d1c9e189c10792c522ee48cc15587cd1caa21dc17b8e5a837f004403380ff001605c427a80e306160c042968e4f05f20bfc72d84011a0248820b8c0ff002214b472780670016397c0b881bf1cce13e407182fd05f20bfc7298e551cb6) (ReplayFast.packedGroup 6 0x34fe2368d3f0aa924460598911009e15528a0c0b312220144310513f877a51fc873513da86e03dc198415582aa0ea4a144155898a030c336860502a944d63fe95150d8a44ae26280c329ca16b2892cc7b27d2325288bc5c50d8a1afc2d4866121513b561de8ed4a227290c11a8a9c8193233c239942902f2032287fd2a3167d43de3798583218943960f38a9a82b7233c0ad50c5919e17147468ef9215142d6a9e8c7aa1631a4ca4050a98b8a1c9a84dc4c912e9424e1038668a11b0fbc34d8728a1031a4c346878b089941f630594a49b6b4d543608db50b51418e3438ecaa0af17142f950458ae630523a4c58d1e7517a63a485e8936f1a4c4db503d8396065c100432788c2153a18ac8cf01523ee418a8327202a06c42848df0a07710a422c503987864842816cfed06d940ae364855091bb3a442c188dca04708b43c450118b2205927f8c5230ada3dd27f6c6c90aa93fae36991a49fa309343c44fc5a0fa18a487b4f8b879e50b488a41ad835a30ac0d54efda35e1f7477e4f139e263e2a7dcc3c901520b52441c57311053ed60de81ec8c8b181434986449f133c4c7c44fb383f250227d6c6c91e123e9e15283b29b5736ac7164fa38a5e1eea7cec32b00253e5e334866f05f2539a2ebc5090a22175a471c69311c53e3ea6492071b593e163c58e0e99df1b64a06854b19dd3dfe30182190c3939a60ae87849be3022c6f84af395d62bcc32a8aee8af739a42bd45458e4e0ff21a8c545025a0d42742c081010e3a122d0c5a109fa111212bc25707ed0e160ae83849ecf0eec1d64f558d9e1b446634f4da232155279cc45710e13c4e78985650ab643ca789d0f50aba43f2788c06509de483a22ec53d00861172786c6cb1e1314dc29a802e8bb71ca42ed4efb9bde21fa77cc72b166217ca77ac10709fe1eba76ecc2d18a644d467a4ed9890e1f3a761c58d260d3ac65d88d41199d3abe2a681429d3f1db43354e9d87763a2e14f82d0914b0f14452425784ae0ed2658c573156d04960bc8537024923ee04688fa896307541d384b0994f31a46538455196139fe06580df0a3939e62df8ce89cd315fc2be8b3e9ccf08d44844e65a7f63cca731ca1f025a29424b0c9610001398639491cd0e55397e01a80ed1f313976082851c9cb74da45514e59810a02047584e57853e52220b8c6c90a6214cc9ee81709cab15642ad8f849ca71b3c3854e51819e037c1004e4faa321b1474a4e0182b23802726c3c91441392e11689088f631ec42024e43a52e4aba720c15d195538e67d48dcd094a3eb2709c1d702fd063e292815d00e23dcc2ef818e98432ab46104e0da0464392701c01529e13806a3c84049bf744ec3344caf82ba32ba6fbc089059d008e011813e9be717cc0e68dd09bdf1a5c22649cf939e53326edc33528e908f611e8247005d2926557812d1491374678482010be5373e0ef94529b8b40b49574dc1957228840968a52995f4cbc9204cab879e5332587ccaf161e35046554db7973a2bbc0f38b7485c70b9c171905a9b3f2b3454781e7143d36763b6826905fa5222597c18728490d4694b835096532ca45974d9587a251da6c3c3dd248936161ee91a699c7507c6714291836e0a42598c1031661360e0db945a9adf1ba49214d15877654122fdc1d10bf51c761e1871c9a2734543f24c9f81ba344a4f9c4e713e5102e2058c9e8b7b04142de401d820a00726acc03329e9355e2798f8e9aa7061ca4743df832e0f7a6a4c0811cf1060e0e981829a6703e4aa04d2b877a511a68ec6d3222d345e37a863c9a2b424c9e94d1387d64e92680c3c1284d33fe9fc93f699ef173c91d4021886e0082643cc870b7631f2679ca3f050d2e6e36686d31735081e2d2820699df01548d5429181d20a42676c13f0286015c7ee434ba3e648cc6cf834a812f0ab404b4ce1877a0f2485b4cbb80aa00bc854825308ca528a003c4f3000d280e24f8a02993f0e84930444b83ce112a460c5bb1181312e3f18380985f16ec61745a38d921b049aa85a3140131161e1832903f210921bcc5cd06f130ce2db88c0985f079c48c4c0f8226047c2a84c079cd2474c2a84bcb878640440f84bc982ba44aa5ddc6f50bfa26a49a99344966313e40364ab58b063fba53fc2fd050d29be22b946a83df03c40f741c987820722509cf090a3127b63fd876d075916f627c85bc93cb173c2d685a903aa1b04397497581c6173434c85ad0b520a5436086c526aa1cbc81f867092db25b407185cf1f6125b62e68e4492af025489282ba92371a4c22648938d9e1b4463a489180364472443c4c5025e14dc0a08057009e25b243fc66f0cd20be43504877a7564ea45584875810a476a437c5f12385217612a951e908709548c04835854a08aa419c0570a9a45f40a24819866e0d4240bd05b072241a23fdc2fb04d11fe6109887e8fe71b5436089e10e0d1f362c187088f6320d41c047ad81861b14a1447a98aee3aba3d1c3d124891e060d981ab077a513a3b9d18900891dbe0ad866e83df07bc43b47578652109239dc1b903d91cd6463861f0c7d196e37b85c90d3a1c9a2ccc89b0fd2210c2cc8396830305ec0c081d70b5118ce020916c8c5b006401481408c3f0bec98d4597819a355a2b1c029005a4e2c6b784748a5b04e409980da89bf015c7954495943a2ad40968a4e81eb03d4058448fa492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc449818f00e231c460a8c75167614346398873108e0c547908b00862b4c8c7338b7880e333fc4498071190a469443e911b17a501c62bd8071031e0c5493e881911262bcc038818f062a15ec93e8525085e2b9c57e852506721b9430892b095cf2b9c7338aea960f1b0c363833f0556449ca424afd979216c43248b3c903332545a18b85216a08d440c442f96fe10bc6e2457b853a2bcc0c78893062a4c8c2bd8c17192915ee54e850d10e6214c3248b0726762f542f085b116790c565d98c1e831f01c4579829d0257320c8b7407180e233fc7708c7a80e32bcc6338e43062a32fc449807118fe321461e8c7d02562c0a038c8930a4a15ec0388c4315fa31045e4407196123234585818f216a01c45c24b098a4a4694439887d10a6192488d8b09167a16c499893d500e22baa59ec9bb17b12c265828c8b1ada2f222bdcc3f1c1a322218ac3151c864c8c2bd8c7f190a2dec59e8c7d046a15f468e457b95e64c8c63383151c86224c5848b9f0af6399c5becdbd19112c26584932316fa305e5c28e6716852df643988530c922c1c9ea90fe960f4c8c5be8b0717012c269918c95136b2dfc4da92b51a26324218ace4318ce2bcc14e83151612036460b8c8516f631f46a08b02982f32fc4498c169907233c92886870d6e1ae41558727290a527c0ee82f72515036646783c922620c8406c894f0d721adc34382ab293e0a6c91b8726982f149495888891ee611244208127182e320c19b94751931305e1e480a928d206c4259933e96130c54154889306922c246428c3d18fa305c2be812b83ce04ac2d8864913763202584c893197e01c6991807118862c2c6be8c8c80e34c8c5848afd02ba01c4620c5b1137619246204b098a4a4c8c43988530c922c245e48d7d0b6226ec6454b09960a2c24583cd6d0bc10c5663f8c95187e32242be8e7516fe35043578b07024e0f240548315064206c4168822d02b20a2c7414e758afa4c8c706cb0702ba16cc7064e4395e6143414e4e379c46325264ccb0b1a3a18547784c838a4a2e145758bc90b6219244dd8b8098cf307c2b98bb3a1822eca61dc3c326412066721881895e7318c8da8af297a30a2c3354af398c61b544498af318e2305463c8c7518764ebc5bc8c67160244c459d8307046a31ac5e84c6782ba2224913947d17a12bce6318a711542224c9d78a9d15321b544e5856d15e644c454092b10c2a242458e90b3079e2d9a579c525139615b4958861512122bcc6338b6698d70f3c6b34c6782ba22245e4922727365332631d539154530663298aa0982f2cf45bd8b030db644c25ebc0a905a51cfe36d870e8b73233c2dc46b385ee08a460d94da853b1acc45b829c8e6b45c483e94848d671acc60e91688d670a7483188930d6631fc6358c708d671cfc39a829d11262f5c63d870b0fe2192463b89bb29fa1f946ee85b109660f34145912d0d660e525ebc73f08ae0a744498bbf096646125dfc8cf0d0e521c92884770cd24b5c35f82aa8e7f1cd414e88930e7e30fa57cc321290d1cfea4383012a4a2f5a39acc19183e305c60a8457208a4ac214ec29d0e7e320c633873f0de62be439a870518751cd657c829d0e6a05644498889244e2efa57cc29d0e7e320c54e8af9153a115c631873e8e6b0a7439f873519071bcc36a95170c0a08540eb908f0d951cfe14e873f002531ae8438c848e7f1a4c30286f70e4e1ca4a1a802b09375294334429d853a306c48d8c6718d61cd414e8c1b0d76224c794849b18e231e463a8c770bee1cfc59d93a1187639d459d869b21f60a9c387927d00320f0c5bc80b31c6e2c0224dcc6b153a126c54e8c6b1932320a24dcc99093539d68c791271c8b00a49d847358e6a3062635c013183b1a348a3891a98371b0422285a11c892efe6558bd08e6b306c60e429d853a451c6358735177e319a39ad5170d261cd48c74bbf977e31e47348c749c6f02540ae8e748e7f1b540df870f07921cfa5dfcbbf19322a72635c29d228e1a34009429d853a38cc71b8f2918cf31ac634864718cd3f66339866c9e5338cc5df8e33153a326463c8e698c8e31da64cc45718c748d49584b838d32216239fc8930e7e31fc6388c8318c6148c794473f91263f645c18c1518ee2de444483370a521cfa5c1c52508ae3ca460e8c991cd22e0a794c64717022c240968f289837191c60d4fd99126306463a8c9116fe1494734c3371fb138de14e80131c6718143498670853b0a2c14e84b71c661b54379918f1b5a48c434d86630b620a9c38786cb037e0f241998bbf1126457c71b8e690a4a45cc5e48c1ca2e7191c5e48c1a9c6f2c0458488890a4638da8afd15f160d45a66368c670c9231a2719c29d096e004a14ec28b079a0a7471986d50de6536c0df891b112645cc63f9169190545ce449917322bd39a660a8e6916f145ce8b48c1d1cd22e0a8b4c8890c8e489c60d91e91701457e60c8e6916fd38ce48d8012977f31fc57ccc830937191c640429d85ee0a741538229044e1a4c24d86d500250a761e6828b11260a748af86d50e1e06fc5df8af91c662baa8afd15f0d7219a48b0c6930025457e14e870f177e39347118b008baf233c2ff84c50cde0a942eb90591e1136ae1dd8daa8baf233ca1481770ffa131428685110bae0974151866c8753233ca1487fd098a0ea433685112565454e14f9309020d) (ReplayFast.packedGroup 6 0x90401746038c02180c7d650cd99fe3bba344c6891e9d308e2bb8c22a18328740f38aca9fcf151c365440f879a103c6f691209663119c7f39518839351b459881c8a16b144428480e2a1430c8402e509b959215f45594e79802e02ba668ce7919a1424e20d80af29d1423e01682a6a10f1834335507d8a2e470c0828422a0c70364365504581964e52819c6d90a5e1b2a783cf0711352d0e8138b429f5b04f47d645d98bb2075c2d75027aa12154280fc05927113ece0ee80e29f6315dc5664fad826e00ba7b9c57315653d36923901f24b931d62828c749e5308b468e4f218d4a100a14ec1e705391d5e0ff87569e1b04540a04f098ce608b4130459987ba3a5c2db815d0b312f2e55181718d9a296c77c8f0902e22f2c5384c098dca1b349994bcb98122f2c54c417182e22842784cef914b63c24822833907ba1b9436691970fc2226c08e4f09a182296a5a2d31116893bc63428eca939f057429489ce9843466c0ef8ef082e305c4a778c20935f16fc643417194b6308477c8a81153a43042b681712a46290c51582352412156c9e04171827626bc0b84ef980e22a92610cc2114b53bc69e385f2984333fc8604c0991120f7488f9227234e16c4a66815902912f2e3668cae82e305c42a8404583fa0112556c1fd07b22f2caa246978d2a1a5c0714485955a2f045568485181113ee34a8f6309f61132556cc21079e2ab45ef41c783ce02540e34eeba98a326a359c6870d660aaa766c1d5029101c603888b71ccd3ad63798687055621640ee850d24a20aac39a82f70b710ebe34382ab25d21b0c35f9093075d39d65c08e69a6222d02733ce6715450a762bb829c9ccf234454e80710c92344c54f46b38d661cd2038caa100e2318c54e88c70c8e2a7a038c0711396318a730c0d90aa132366468726852f14bc79d94ad0b8a0a5a573d4ff19d901c65408071153a318c2c1856d15ce2a6c0f386cf27c24e6c8cd4ae795ce2842188c311063e038a721d4bf05051226244872c9a571a643944ae795ce0f0c6954e378c8630f2706c72b26da1ca26f8c3f729d137169838eea9b5705cc6d54d278b1a155a573cae7017601c2573cd27153a2b9c5b88dc5166e08d44848c0895cf2a846938a711b8a2b9c5214dc5aa4601c26dec4c512352f5e1e48bd69b6b123c018872a9afb0a1407e8280940b0a14502828081fb03f41054d6daaae18ca53fc2f314fd34ae11b80709a532a5495c80e29a4f01c436c90328f5f1ebc508431786520c5a687c1ff01c533be2e28db481ef03dc05848cf919e3eb265dc8cf19dd326e4678f4c91f7233c47d4c99919e37c264ac8cf1e1932464678f08991b233c77c4171919e05c2642c8cf1cc108f6467823c9663233c5984bcb919e2f2a4b6c8cf12d9320e4678cba98ff233c8ec476f919e1dba107c8cf041d158e467856281b7233c06d452d919e14b23b9c8cf0ee50976467825c98fb233c8fb4c7b919e525a06bc8cf01ad01b6467806c98eb233c9a64c71919e4dc218bc8cf062d31b64678fb098cf233ca864c43919e53aa620c8cf29f530fe467937a8627233c1894c3d919e4ee260fc8cf1a1d305e467942a982b233c8fa468f919e1a3a5eec8cf29352f264678d2a9767233ca194b7d919e4bc209ac8cf02692d564678b548a1f233c2874b7b919e4f725bcc8cf26c92d0e46790269303233c4c04b3b919e4a9a59cc8cf21412c2e46790cc9613233c6944a95919e2ce2240c8cf0901279646792b2936b233c96b4975919e4b4249cc8cf258123ce467918881c7233c071402f919e00ba06cc8cf223101c654b8071112603648d2918b1422290c09687c914b51ebe0968a4281b34ebc06c407181b247fc03846b588ae2a521bcc15b0f5d0a762d988f281b30364551418f8b8a1ff206cc5730dc6224c33c4071831e22dc0c7829d00e214341bc407180e2063c14e80d905df233c3439251098a0bbc35689e5053614444ba40d994e20a740c7889301b24c8c28686b5182e32fc75a46b5992a2df44da46ad8d0e131417792c304521afc18ac2f705550a760c78071053a0c541bc850b0d590c5618a8c7a86f331cc9f28c7a862b15ec9f28c72853b0de418a846f031e01c4449925116f61ab465f8585053a24e435a8b0918da44945a18b0b012a3b32584d1a50c9246446898b7892731a1ca3646ad919e49442e292e90a264ee21bcc071031e0c5446783c30d0e494438786b70d720de415587270cd24ee42d281f929f23ecca8094e8862b224c5848b3b197e24e48d28ef123221ab4777831496f7233c07080cf01be426a5bccc69278a322a59ec68725d21c9c36086bf0b5640fca424b3b992a2df47704b09831e15ec0384b019a4e42a257ed3e5191124e689293e518c915ee34385c52152445c97486c1290a40fca56418f831e31d42bd807118f2131448d8e6890330c1c49c418f90324e640c74af3898a16b240cc18f1012063c0388a7110322a72573ca2b060e444c6358a5a90331bcc862856d0a463bc430a89090712290a14ac2950b5918468d29191278915ee54b818f246a2a7444991a52322422454a418f94e201c4449818f2a7215ec2d885c5191a32fc8db457b97ba0ce463d85230de20a3c4db8c9a8a4b100c1458301129d10be36085c2862b31b49e28c8c853b32249f28c94831f38dc63a407180e222dc5794071853a)) (q (ReplayFast.packedGroup 6 0x13e4306887e801f003c1ed866b13fe41dc13f400f8cc2003c66847f38b061fcc2a74887917e08ae3c48886801f199400782630455221e53f830b0e7e0f141dc846f110e0dac5aacc29127d29fe185873f078a49f4443836b027a10546be885f14fe1db484348bf8616451400948878e7e0f141dc927d0d8e0cfc65980cd286e3c0c74f82808cbf3fb41b5430b9fa20c2a186c6051bde3e6a185c73f0772197c4828bca8413145439f888706b2092c12683c5078e0ee436d820906160c3479582f588ea1afc17a430d861a5284066810501fe33ca185c73f07720f14443823f0a2a0824125824d06ca2d5400991ad0d7e136c65a4209849a08fc93e83b907ea0f1432f8605179632d42628d8f117e08241854d8fa6fe092c11f836509b6326a5aad1f70aa9221e443836b067e1b1c39f851526fe0f141e383b924fa2d546ff8d8f19a232cc33594371de5363e39f851526fe221c1b591c507721e2493e83f50cbe2f2c45f8d8e9bff2054026807b2941363e2c79202910f363c39f851524fa0ee41e3858710ee221c1fa8dfe9b1f396c09e81371b1e35f283bd43720ed363e3b68d8f23c20bf48f24e5b8cbe26a493e873f07722f2c1fa858d1cb622fc8675077820a0cc23b5c76b06d5410e32a864b15b53b0684e9043055e3b021b7c33f06dd3c0e6549419050133466668ca91e060bf413f436f90be35f4668836ea0cb05cc29a84cb0b5d40de070903698a3189c31290769853182c17ac2f509852fde6148c51079e2fda666c0cd019e1a82661c60b20c932a6179833094ff29fc350915f19e5312e375871918962272651cc9d1946192464b4c738ca2195c6614485a3ce1212185c585197e174418590fc978731cc6548cc6976b504c6664a4194822f0c1e883d717693eb619f885f8512217c1424edd8d7e419265ac66f05f219a2654c45108aa32d2639c45308aa32a2624cee318e63eb2104c6cd232e195c104865911363b725a4ccc91692443c6245203997e433a8fbc6c502ce0362876c64915bd438656781e7152116667718598920b231487048e7a1da12b471748c58cb2195c56a48bf9652195c51748afa79628ea2ccc8bf11ce241446288af0b3223828fac6f50b1943968728a8099a303341344b55867a2d5417a8cd0a3cf2c9c3258b28a1834bd47cf8f8701c2530a845cddd29fa1a14a215065a11619a2639c02b18e537fe0338dfea02f037406583309e0b43045464dff8ba2302c87e4893912637fa781c3312a7d3bce4ff827e99c71a643964cdd95ae2b743238ae099a31b1c2618b5484130824668865324c63372668c2090ca63342659c2a723c931ce26594ca8987130c337430b861616cc671436fa1e2082c024836e98cb31946394b63996633125adcb5b0caa2d8a6c7d37f02b5214685d8f7710a241924e2d017138a363a740c7cf1b42128474080011e0606247794f039e06128478251d3805611d27cdd0fb0cdd07260e48f9aa1c32b8432a8ad69cb7396c9b491d29c0f381c313862921c1381e836862520e937fe5508a9f154a19d48f34827904e37fc3128e06a3d72ecc33751e794e2296ca968aa4a3cb003c33542f985f20a9a8f0c66b0cda023c0ad493f80ae11d20e4c93f0391209e3138826a3bb00ac00d8140991f033406e8202990f1b6c45a833d192926be4d78c870b66323a8edc7fb0839476627b85f2a3a715d456751cf88ce1452104d1cf04114576227915d10b1082667585bf0411473e2d98208a2a7438431490749b2b01c45c34b2f9b2a2cbc8b14ca5845a0ae247cc2fd0e510f56046808911f20b421c1c577194905361ea814d07053b262be8a749d2b0a2ca834e639d922a124d5ce63156d180e74a89ab0c062232896c3c5046d41fe50d907f151505c637d81709c6f0fa471b409781ce025a2b1c0250ac512c636184b09eab0eec8a945fb820617ea64bc071192d3a16300912c98e3020c7424bdd8d9a3d52295c53127bd0476374811c821f043c295433b867619aa49ac93517b9158e00c85628f4b1e946384c438bca310a61fd36f187d36a60518da889631b2425894aca39b11542298aa68c0f1b0430340db8dee036a831c6c90a6614c45bd836a81b7036c83150c58dee43142e2858b067a22d40639033215a036a8e2c6c927be47127d6cfad16f60dba8e3c33d0db63cac26f824b0009471619f8fad04b62d52585c3ef161530c60fe9455022a53a2616cc310c9230b28e0c0db2065303e60787aa962f2c5c326950ea18b1bdc86250e38336438a58bcb170c922c4a5c6c577171946ee5fd864917fd46de27b84f90a8946ae56c8a6507ae2a2a8d0c577159132c67b98653196146665f3865317c946364da872699a316ec6684b9d973a15f45c746e18dca1b845fc518982ee2cd42d686c9287d2cd60bb85ae964f2c9c59a4c03871a33ca5fecbfd0c92300a8c2c2210c92426a092c345024945f6195877385120a1c03e82fd0d550ff606680cb019e07e41fe8772994f4f946744c7988a2329a5edcbd90c9a2f6a63bcc770c9a31e2258c5c509621caa8bdc4a31c5530861eb8c20a2ef15e4770517582860002448c891041532ce2288cb2a2e703749ac4fe78dae18647f3516987924d3a245c48b1541457e06783309c2f3e7c70b8726a25b118c30d5119a912085c34c84cca227014402a81b2992332442d450ff849e) (q (ReplayFast.packedGroup 6 0x2ce8ea80f7102a02c40598283019a308e00c82689827172c1f94bf995222fde5678a21145e46725e6c6cf15ad2f2e232914496ab0a9c89380dd01c21a6c5aa4b5b945e42ca5aac5db0e5d2bfe335866d0c16133253fc17f03aa075c3954a2f94fa0f3c53544c7898e1a643344a25a7da013c16d4a13a6361c9a3b7cfd10edd27ae4b08f0a93c3284c06f8dd089371c7c24d49d7899a5384671463d84ba19aa0b3c63d02cd26e6343925111cf0aac39389b5290d1e46303823f016a1b6c35988cf0d7e330c3c89484919f1acca178edc918b42dca43463d8d8a4c3a30fc6f70d26181431e86930dee26dc30f8728917f2fec3268bf891273b2461145698ad230b2443c52f027604ba1b0c0b50d0e49f436d857b0e1e14341dc83610d661b0435f8555286219a243fc607016a4944343927d0db620c411b83610b1a155c2a884690d8214cc06c91e105561c9c150931a90631a1c35987f38d7e52143348791a90e42dc016942e8c0f02d4928927d167a173c2e686068edf02d4770857900e11ad62bc8bca8d671a1c35987268ce31bec32b8bca8c773dcc770418f8b8a445c0c7912b25bd18de30288308c6309dca43460798fe521a290c60b0dee1a4c020863a889b18bc0b988cf0d950a3e136951c816b3f440df927d001e08241478389145e2ca405a908b0c922c9a147c1bf051d11162228a6a851f1484147800f07122b92147c00f07121484104828f016a29f45358ad72116113456e4521837e02d4104908b0a4216668768ad88a4302d414786e30d9a275c88091b8851f06fc991859924fa003c1c48aff18aa08246098c61179a02d48458c5b0d9e32bc62783390dd61b3c385921f051e1fc42d8852113d5166610480b524fa166462b81bf2116192462e4599a4fa1b3436f8599225a4ff433c4599a4fa02d4104908b1516152e3248a8c890b1f8c450811c88e72fdc3c88a24889b1b3c375919723721f84313947087c32b5c3258adc86cb0ecc1b283e0816b3f4405a4445a32e1c2c3ff87f121b50d7e371835f1ddd0c3e18780e287f71b042aa436d875a0fec1b2c3ad03aa0eca1afcfb10ca6468205ac00f071202d400943579f0e4bfc33443558db60d7a114c3610e7d02d600780b504ea09ec13e838924fa058411483c505a908a620a800502c24b1c30282290c0e1552114cbcb07ea162c0338cff21763b1c82488c505622d6a05ac6db28be003c36d80b506aa1c3a05ac44506da003c10480b525aa1b6c114854706ae0d7e1af870e86af49f436d847306c902d6302927d0db60d8c1ab813d026e152c05a844d0d9511ce30289ff0c6219aa222c36d001e1b6c10489e108890db610486db06da11bc26d945f0c0a32d4186856286db49f410483f5001e0e242398c6284534b5430285511e7608a4360913b04da099c31d8f6306da0f144ff9158888b181477b85550d8214c49a2826504da099c81683c5121613ec4ff8c9b0cd6456402d84dd088911ce033858b19fe239a226c44d06cb0d94141444d8c0a09944ff8637176619c21b2c01d0c7d02d63c580b508990bd657090b31521092e56b8455157108ae8708a2084531544360938e844b163481542098db640d202bcf87218200b4661400f8412015c17a800f0452089477492c704560d92112c00f0496143493e873f07720894114c00f00ae092c10482f50e7e0ee411491ad258e1dcc1b2915b0d7e136c3374229801e092c286873f0772015c1e3822886cb3eb41b5424b84120bd4963824b08de4e2c126885e84971cfc00782f504124b1c3b983c507720d947019327298a217c85b824b18f61dba1b2c24d13721c1a114c59904510826007914500ae0bd439f83b924fa08248d686c10d8615541b58ee9227212141ed850d07ea0d921edc51321e10d961ed836521910f6e1ed8e29094e43a21edc4ad093e38aa1b2ca970d6a2a72104c20905ea003c93e873f077208942868bcb00ce0fd4864830b978631cc3288c78844b0fd42c380672405082610480578616015c39f836505ea003c1e3870707b61534384873f001e0bd41b2830b00ae1c1c112835b00ae1b6c37c843d0a1a11ca383d305065a082c42f422586164b1c185873f06ca0bd442f8289140a1db411285bd0cd5165e82f885e86171cfc1b2800f06160124196820a86171cfc1b283c7061618b417a885e86171cfc1b2800f0c420bd41dc86db027a0c2c3f98bcb0df20cb46be820b10be00b411184970a922712185c73f027a003c1b2832d026e0bd46be820b0eda0a242de91e085eb1cfc00783b9078a422a115c24d0a1a11ba114d063201d082632f8555047e092c8fb400f8e7e0824185887f001e52a41e283b90db608a411587070d821b0c2a882f4845708a4a5483c507721b6c2c1846f04560bd61b5824b05e908ae1e283b90db61b2436186c70b2d08a61b28228801f21fc39f83b9001e2f2c126822a90ff21fc384820910fe160ca54800f06161cfc1dc889290ff1cfc1dc800f228a2f2a007c00f061609348218ad30c9e2b5217acf2b05ea11ba3b5c0ff21e1003e443800f0ed5165e26d8f9687b7477449f4229a9520f141dc822916aa11ba114d4a9078a0f1c1dc927d0b06105438386bf0452165c8f2914b1de508a62f984f710fe44ec26d9306801f221c185927d0e7e0ee41e2835b082a003c1ed866d13fe4fd411443db99a2) (ReplayFast.packedGroup 6 0x1bec733859886bf195c00780b30f121b341af8ddd29fa3ab40b8828b053e12cc180844d09a74694439918b105e134c30a91af056a2caa226cb6725ce2dc21afc6570c921e2433890a1059a195c3248e6917b10b360078b80816702cc226878906360d7a059c44d0f1202cc6538f23089a1e248d080b38c92194c059860b059a1e243448ef116c91a263248bfd26222d82059c0b3059b11343448653059a3ec2059c44d0d12194c059869f1de23ec234fc6cd234a462c3248653001e1e2434f8ba317fe46fc5ae469f8d9a222488f86fd0ada003c2268ecb0ce64d442d8832f15964b2c56042cd9de20b32344c6530c923c8c5718ef115bd182e0078bb11de22eb2285c6cd0e7902ce226800f0f1202cc30586890ca6426c4ec850a8d1332f44d5850a8c171134059800f0f12182c3298b9d2121182e65e86888167003c22687890c163b2c34282cd0166461434f89d91b4a1abc5f2469f8286192424a8f2300022c3c51e80951631182e007844d0f123b2c3429185149a19247918bac889b003c22687890c161a7c35a86592a711ad63c48ad48d3f0f8c828865314d24c4451c46899e462ec2305c44d0f1232c430589d90a162932305c44d0f1232c432989ab20a2142e6d286af23310b3618e83c11c7a438c166444d8f123b841c3c56d0a163b2c34580110a26038c0fb838713ca17ca1c3c32b0a163b2c34586fb070e0edc35a4387870e113421045d78aa2409c7ab854e8a6317942eb43778c1a20d2173c37705cd131e30584c68987182c26143278a620c9a32fc00f2a25043e030810e87db003c98143a98da23ce20aac3a902aa44d21a5c6e911810b9e173834a865f2b9c79d431b977e521c343832506360cbc63e83ed0e524ba436186b712ea173c50088308b870a7c68a88ee861f0f642e1830e82770a7c9f68355144a005c00d8ef70cb61b1c09d8e2c8cb7041c77a84cc8c87555c7504637876e23cc5be841c8c5b2ecc64846078bfe19bc34494888c07306c334452d9cf214b22bbc1fd0786424a29cc32d282d14b60fe8c311be11486366898e889b07dc687417ba9a605ea1f0c65b0d261bdc48d90a91e9d0e26343948886df0edc1f483ae86d707fc12e43698af22a821b3c3e9076e17fc9b1875308410cee1dd829f06750d96431907886ab4fb402982da85ab075c071424d9c8a088a122c693291108a62f28138838f13e427b872c800b2894002413d8982038a09dc88b02f904e634d869901c504de1f5869e82670a2c259821681b715dc53a40c78d0e45c433486bf062902d61f6817a809f327c87d400f816a4ebc00780b504520cf41dc88b50db60934027852d0272113436d8229001e02d437b833d049a22d4027852d0d9604cc09d853904520cf400786db0a41013e05a8229116a003c68980b5049a036c00786f7018e04dc0e3813d04520d5419e8245077218b48ee851505aa36a40278f0d0f4a4ed4585413d801e518c37b80c702790d561f8873285ab145427182d5097e39720e3d27d0ede003c05a86f7049a036c06381370c5a049c11486050d26321c961804f038d04de00790c50451031e114833d116a003c0638137238104f6114800f0dee471a06dc229067a093406d800f0db602d437b91dd0c6d036e36d800f045222d41dc833d016a093409e813701b60a941b2424d801e02d41148369051e001211fc6932a5626dc9d1829b182508a605a800f24fa187a007c00f0712202405a422594363b64569400f8db640d499180b5037e003a0a0c5cf02ea377a007c355001e0504114824d0ede49f41b5400f86aa003c2c68225047e221c26d8fdc847f08a40a0824d24fa1dbc56b86cf152229f438587f1144229ac7208ac4844b0d542c6927d040a05043b782250aa208fc36090630c621d1a1aac2290a1a003a126c00f049a416438342298db6517c3b78cdd001e0934301814124fa1dbc2c58cff1ae208a20a0c6db28be0d540a04315862a0d020a0c789028249f4007876f06ce0dae5ee8bf886cf14345ee822984522b821b0d2c7050505063c4927d0ede05045488361179a2fda114ca3b16b62a4204ec09d0e59050693e876f0f122a444578ae0801f4c8c36d903504520504007435d978644921acc6cf22cd0d063438a1305550cfe33786690d3643ea112c22506d505061b3822906de0d7419f834106b205021b7c36706821b24114876f114a2c1c1b794cb011e132c5bd878907c10dbe11488a506ce0cfc3618b5506de2c1c3b783e1a75e33721b7d14506b7446421c821686b30d9c1a0833f0d861b24114836f18920d641ad865f0c6228121b7c22910120f841b3835d06b604f4114836e87c31dbc1b3833f0d8608a44528b0716aa33745e5911882830504024885e86cf4ebc1b386070ede31521b3c79107c247747e886db0c5a08a41b388cf0ede202466e43e18f2204f409b822906ce1b6c1f0914f0de615242c186cb02b6034432193b687c33f443b783e100e11e46114836b06ce2024126876f0f2233723a3d2530c86247c4ca874712f91fee2c5905684534c8c114463184d21fec47c4229837e08a461680b510fe18c4002487f8ede0e247e88c2d24fa02d436d887f17ba20c42bd8bf890ff0e24616887f06c230b23e7c7cf094e368262acfd119b9071e1028a9114762aac51081c7159d22be56b8a2f115d30b67e883890025)))) (q (q (ReplayFast.packedGroup 6 0x1f7c0888db10b71276e5838b8515d62ddc58e86cd1e61171e279929d1e9e171c82047dfa5d21a1c27e929d0d563d3c2e78c428ce3019404384e70ed112060d981af022a52da1d7c60f0db23c5433841fba85e2efa0fac00f0719012e02582a7077a4d3c58c801b00aa01448898ed50a1a07ec0fa808d0e1e50bc12e87b880970a9c1de934f0436003c4ed87df1daa2c64025801b16360a8c59583bd011a444c20881cb20520ebc0ef800f174a52aca1791c3182e120433484f50d8a23cc2c289c5197e26bc39e8a1b220d2cae1de8b1b0436023485a8b2b02d6104458c4b2b86324d3c670948696371b5478a82a784360a9c8ad8dae95cf2b9c24f84ad1bc92c6610d800f04a52c3e3439251177e521c08284f3161e2c64a4286bf231a0aaa58ccb3b0b9e2cf2587cbbf09e6521c082800f0d0e50bc57f802d0036111c1768b3b054e094c1f880b3077a0eba586ce2d0d8e041a3ddc8a10f45150e22b854289870eec36b865b0bfe395c14f8e1d098630fc5bc82ff1c5a222c17787bb280d2c2e6b6916c960f1b4c6eb4b0598561c3a034c0ef00d10e9e1d383469607391410f4afd839e07446d64a8995a2298c1eb8a888083010470b4af59caa3c4a322ce330f161912573d013094e378a512c6a918cd005e00b91d2943731946444a139ee23d7a502caa514b642145404995819a3c6a4c7c2f1231d007e24c8497019e007a4c2c8af092d25f627c86a090eb54cc51d42e18052005c129421384260b8443a450b8afa142a4baca1f1d022a824b0c449045a18824a3d30520b23a14017463da1f618f23d2c12d1ac21e924a2c575273d24fe2ff93a6927317fc989491f8bfe4b0a47cc5bb0bc317847fc8f2691e7094ca5592ea91df12cc33748cf91424912460d4a10a2922d6000896105623c72457c2390041229611c852a910f2ebc3238baa91073c1c6b748638f164b5427148358112022c1e181b0870715cc1c147df80aa094a013c015004e11d49c0476f8d0e0aac39381dd21690d7e0468df682e307840b880a906be183c1908e9d0ce105c61af851103c2183c00780110cae19240b883bd0ede1814a7e886309ba05ac0d781cf29251dbe73a8bd8862b1b043628314881f11d449f93c887fb03a48024387877a45e441a4221801e078411081fd0ede195c1e186fb0c1e0d7c18d89470e1e0e1c3ef840f252508863b786490022078444388830636548ca3683fd0ce61a1412e81f329320f34110912115bd1dbe3b7850d06bd1dbe32b80110c1e1dbc443409b815238f41e1809b2899221e441865703c20f0c11b86491de22ee45a08bd923f62e02441c6531f624f3a210ceed0786069c8b786bd110e461c89980a9202a53a408a88a511061082452d43525861c943fe488787860fa49f5935b26aa31d43944883834e1cac39481d705e624e204dc1f903e602a418e8e3d129e0a6c07184c128d2305c04d92b690ff026c33582a5005d218e34b813c906b1314873413d8cd619a4151813c8f2313140b685ac8aef458c9c894768a5b1e445e443f78aee14b41fb43fd87fa20c614f9402862b0c54a4247b1827255323d2c15d24d5078600781e08a971bf46c5435f8cae30620f0c6570c1e54e432b860f00e21e94166854b0d0a53f412f850d06be0b3430292c30c92195c32992fb04aa20c441a86e503c2218c5a2833507ae46043d887e103ce1f548df8b3e90c72c345819083160907865758b87128a25240f048358d9e2f7c57a8bd317aa079c2db889690632dc45e09311166d152e1af87a50a96192432b8011059a2e0464e8bd907ae20c46408c090a1a322a418c65b1cd11e9632b860f02e11a26145952686db0ccc116868885df0a7c1b64155a4a21a1c17792c30d8a1afc0aa82aa8f230a9461f435f801e0b3432b835f0c1e00443b7d539064a51b428485110d1605c45be829f12690d7e1af860f0ea7195c038435f8ea6183c32b876f0c92195c32986fb0c1e1e941af87910fbf3bc465147a58df63c8c5cf8b5726222f8a3c8ceb119d51d4e32b860f0ea61dbe36c89c302e11d4e3248653059a1d4c1af850d176230146ed8cce8ea71d4c30793bd10f632c46af47538a1a0b323a3c9850cb5134e697916f0d7a1ae42694733898a1c3c35d86b90b5216bc96181d70e0f1a2c85a46fd879a12da368c3b70e1e1adc35e8a0126b64d540eb850e8cb713140838f550d8a0552269c29f0ef23bd482a8b7c859b183c00782cc86d707dc1b5433d867a0a7c716865b111600ac0be42cd859a195c32484d301661ad4059822d24e22f62166c6570c92414405982cd0d6b3ab4a7e868504d64bea305c05525ca04fa1afcb191de22c6a059c00f0166182c3c4835f26962bf21bbc34306ed02ce305878906be02cc9a58c968c171e241af86e31dde15e45bf40b38f120d7c059860b14c9180e3628602816702cc3c4835f15151abe259828b0cdd1a7e88f87df02391a263bc91b100b908fe858823e8c171b94777856d0d9a30822ccd29923010d7e1af878909a7195ca9c41e18d9a43ac1eb913703c2078c29091b305be13c4704444d88ae220a1afc0b30f120044324865706be11346348d1318dd113632b8649001e31a46ee8ead02e230e45e78b77053e0c0496e8a2c86bf195c00787890d9a0d7c2268ddd29fa3ab40b88d9505160a7c259830109a511361af86570f12) (q (ReplayFast.packedGroup 6 0xcc78b8fbd036e061c2798b8503da177428b41ad9f7a13cc0198b85200e145c839828d1d4a011c0d680ac897700cc78b8187021641c425d8ed71bf214ec83544ef80663c5c26784dd087f207475242f1970a31f427980331e2e1e1c3fa843f20c22cec1788816887f06dc5c28c7d0ab241d4162906905ee13bc836843f0cd6181424b44ef836e020c03284ef00d5156617982ff20c20b14834453b8872013447a44bb80663c5c0768d3b08be41cc8358d65227641b42c884a51b050f1e2c8913a86fb3da42ae837b8f1641b2162c0f125750a462ee82911fea17c45bf4291810213b403280331e2e2e140de80e9031a475c16b8c7d03a62f02146c0331e2e00ec04084ed00ca177408581c30316156483885f11fea03a4148837d23ae1e6c15482d723be05943fa8591071e0a34a17908f20b5058e2b28b8682272ec47b440ef82c23a92019c11320da13d48b6811320da058c07780330882153c8ee41a5895241c20d1c03905c9065e0ea906882c74b548368113834603be089816301de41ac2a6843710c65172077cb8501de417c6fc81631d4a17ac839819720de13a421584d1058a069441142c5897641ba0d2d22f20f1065e3c5811282c72e14077803320be37e46a7933506f6058c81280370be217ac26e870f1fea41cc83782c9058a03b40de84e9010e418482d82d92505058e5c28033266a353c92c411381de17ac839906d0aca14ea019c0331d4a06a404b4099a58e37e2019c0331f7a067c04bcd4f0e1d00fe82d809720c100ce0b18ff5022637e401980e7007e41ac04880ef030a17740ac8291035e1e743cd83c7245e1d746ac8099099e20cc257907082c703bc5e785ef0be22ecc8394113807e41ac5c28bae807f00fc07384151bf100fe0778b85007e41c40898f6920be06142ee8df90be23fd40b1873a822700fc83880ef030a17745c2811324e641cc82f8df90be23fd40de81ed02c71d643ce403f8ada00fc7b48163032e37e46078a10832f3ef407785dd095635643aa879f052249547fa4163970e00fe2b6803f030a03bc2ee855d0ab641b48398163032e3fd439d879b0eba026426784d11cfa41ba0b1c03f030a03bc2ee8d4f02c6133c04c87610f3e1cec7fa81a50e1d058e7de80ef155a00fc0c285dd1a9a2e7c04c875f0eb61d848f992d90f3e45ac0b1873b24ae2a0a5cfc4d1173d2f3e92a8f689423044c0249324935f43945084759a45e4a02077c75901de21dc838475981de161a0d1c1a320e10b365648acf075e0b3229dc7b31ed103be5c280ef0a761d641068517283a13e48398d2d179e105446a89af10b216325e7d07320da2dfe2ac90708eb303bc5c284f30a2d14ee0778b850a9a0834838906d034715742ac8f6924ee41ca077c0ef034641b496a8d4f0a9e1b043648db8834703bc193907103463f745e841a381de41c423381a3258e37e425280710ab22dfc83941a381de41c42ae8f6881df133c29d84150a9a37e48358039179e2f4c83688d52076203c3ac8d5900e63a9407781a320c12f4e27a8237034a081493e88a522d92f3e83584151bf22f3c7fa4bd1a23a41b42ae85591ed241cc0ed93cc979f12b4076803900e61d44405903b08b241b4213911c87f70fec693858e87f717c41fd4bcd9a5a161a1fdc58707f646b25e5c55920d92f0e2ac90728233050c09f81190a9d2f062b28f689767156c8384bb1970a52c43d54baf809a35f413c93f0975b003c0a14bab9b063ef25d2d22f1ab12e7e3c5906e973b06dc0dc8fbd170f411c7b44b8581fe04141434b81837a06ec8398dbf20d11bbe37783d70cea4802210d0231b4507e6210916f1dda07e40f986b902724b0a0d8c1b105163f5a5bfc1db02212dee1168b77860e4b4a3b3c6f50b15176e59c88fb0bb508a611486a0826751843e98841244e16d4099876692c342f44b08de88aef0f24369888923361c2c91381df0aed14965bb812722c61f4c3ea92270ffe14948f44b7781520f2480a81b103be38022bbc7dd0aed2dc62e3870a96bf0c941e0946d09f22df407c8e8a906320c45be4b5d96be003c5d586d318022d740078bab0da6052c6004b67a04646ba5b2c1df0e792d863398bd12a0d2d769968cf0847b38f47ca823c96b7136c89d80070a2a4c9c23794c51d363e425a2c0ed23ad1ebe3d78a9695eb2bd47c4489f8b76227c6b74b438b4a52925a0c4f71f652cde2a6944a93d715bc52544758a8e11d2443c887166d22d645a89ea967f0064a794b37801e2932597c6fb04420e32595c0851ed92c7623d8b1d04e6381a58ec6251c4d2c6e2c885d095d7012c30e485da7b22b921aac22d10b90cee2358620818717fc48b829f0c420cec061835487031bac1c0940f234d286e70785ff253a0b0c35584f309b644ec63f896702ee052250cc38b0391265630294fd0f163b92441cf851e890a5e2e2852f1e760a5c8568d7719d9171e40287dd0fe22cba10cca191446220c50a4175811e13cc2ff929d0f12171c7a784390432144c4fe8db1029231f40ba90fe910b456c3554567a0f638bc87990fd110a42ea10cd29d0f1213cc7a785c70bfe1b5c4fe852f0292286c2b38219168647d46ce4567a53a10e427986d70bfe1e247a789fd0a5e171c0a48a1b22da159c28b810501fe26543ef86f9048233cc3808b4294371b2c10f812118f5171e04785ff0b8e) (ReplayFast.packedGroup 6 0x41b40578d6520d502be83980af007e41bc00684e720da13ac83a80b720e200cc78b81531bf200d417287550f3e1d44405874f247203042728b850a7a10ac22c84cf09a212d47528d8301123ef40eb88fb01c6035c82d855920c2061482791032049054e83980af007e41bc00684e720da3594835814f03b644740158152829f00cc78b90710a7a00fc8378f690212058408d8ea4816f41c46b284a920d500360579071001a41cc05b816520d502de0579071095200360069075016e41a40dd80af20e241cc01f906f010e00cc78b8b85030637e401a80ed05ca058c3a8875505ba0b8c3ae879f20c223ec0a781d71d4a3ef4160818708be2d348354183801a41d405b9069015e41c4839803f20de00cc78b8b850316065c0c182dd05c6418447d827903ae40947de810b030e4b1c835861508563b5c22e880f0eed065e057907300ca41b483880331e2e359488e906b0aa614f44d9418b81d203ba0c1d073001a41d428280b720d206ec01f906f010e00cc78b8b8524da492c3b2875d0fa21e640a78ea50112011c0c18185030e02ac7de82a903ae038c179920b20c1060e0dd803f20de021c3b2879923ae0b142ee85bd20c1053e0dd80331e2e063423e82c503d60aa483083ff0039003605b9069037641cc01f906f010e00cc78b867305d60034835814f1d4a00ec074818d0306058c6b2906d00ca10c47888527163a1e64162906082c7017c0b14183801a41ac057907120e605966b284a320d9058e8de82e4829f00348358d4f169a44c4699400d815e41c40198f17089214f4006814f0aae26ca0a7c0af0349046e26888b0801b02bc83884a90019044eaa1926c801b00fc8378087015e41c405b906903760bac0738df900663c5c29e8449001a03c48308279204a18842ab8716801b00fc837808703760bac0738df9085600cc78b853d00861da493685270eea2034909879908b2133c2688ea5008e066c079818505520b1476b9061001a47f411d905a81cf017c25580ed237a068a05bc0af20e241cc01f906f00663c5c5c281dd09ee2ce482d80b720d6010c29e842b01ce37e402f84ab01da068c3a8922f101611642688ea50112279483a8b2b036e06e47de811b1ed1039e0198f17015e41c405b906b0a7a41cc01f906f170a039c83a81e913ca3a9404584d11162042c7de40e7a0e607745c284f7167200fc7ec40b7a0e607745c284f71672416c0579071007e41bc6b2906d0862004425189e5136a41d48338e0720c2412c352884a815f02dc83980af20da039c24f906a81cf41cc5c280b7015e41b45d784a71bf102de83980331e2e2e1405b80e71bf200d407680730ea21d7427b85eb0a2e133c270843e81cf2e145d780b7807e41bc057906d0862139c83580e7092217ac05b80ed01e241842de8b1c816f13dc01f906f015e41b4273843120d617ac05b879b0ef600cc78b8065010e2e145ce926d05ae044c7b48109029e058c04480e31682075c8348fbd07a648b20b1cb8509ee00fc2f584e30a2d044e0ed89d081cf00fc83780af20da10c427388130bd602de405882100663c5c021803f20de2e1427b8517099e12e422d85910c1e01c42e840af80660082028c5d90ba1008628085eb22da113c010839b0b0900fe3c580511fea00fc0b18196815b15940894051806600fc02880978be20fea028c03f0f1613cc0b2403f830600fc75284dd09fa00cc78b80e71f7a042c01f8ea520e22e140c5906b00a202c405780f3030a006c6fc8ed708be13343b880b70b2242fa028c0331e2e062c835804309fa039c7de810b010600fc7529071170a0aa404b801b008e01442668df9204a164402f84ab1b063fd410782d70536416c10882930f6e1ce4214837a812f00fc7528b85015a0f2404b418b807e3a945c28d4f249e44c4249411b823649ca073cd4f007e3a940738183852241ca073c5a5130e400a01fd07100663c5c048803b007e3fd4074818d052241cc0738fbd0b4a44ec835853d03063da48e585dd040d060e2d281832919039e01f8ff5052241cc0198f17031a41c408581b706fa076c07387751dae12ec835879b2276477c80840e78f3a0bc201fd071011e00cc78b84391bf2039c3c5906d094a35641c98fbd0316117c01f83c720d50e4e259839320e616941b944398f1641b483880331e2e14ec835853d178617ec38485571572088494e8ab2872741bc148d0710f162f2a0e6c0331e2e07340e98bab1fe90a36253820da5aa41b20e0c5f10eb63fd20b2c4db032e21bc7fa403f80663c5c0c5810b0e9e1d4496c875d02ca00cc78b818b170a070c0e0907320d213f44c08b09007d060e6128182835b2e14106941d28e5058e26e84ef1d4a1d7c3b087750f3e06b47de878b02c506b607480331e2e06343ad83931035058e0b181d70b4a37220b1c16320d9065e83684f3170a353c0d681971bf2401c28b907305223a9402380af2262066a0cbc1ad20da00cc78b80ed051a1d3c3aa88110f3e065c0c2818d1d4a400c2d2816382c641ca0cbc4f3170a10e4835875b0a36280c83a86a9170215648308c7d058a065a3adc5dd0bd607b40de9072887313cc5c284391686145c83985dd1f690a360198e5f1e2d06b683681df00663c5c7de810b030e06dc0d68df9006a03b4146879d0f3648bc8ef807302ca0f1c46a428d83be41b40d68df901da))) (q (ReplayFast.packedGroup 6 0x4ce40aa853080a7014c26281670f5a19b40bb870681471c3435e83b280a713140918f150e1e270c1d183a50b5a16bc360852f00a6138c286851125fa112426f81310ce623ec2e782c3197e1614165821880a7028c0918f150e1e0e942d685af0a6a34d429783b91386205428880ab00a6143409888fb0b9e0b0c2c289c515362a5c3d78aa5135e4292098c5af0d8a4b0a091c6bb0b522cd435b86bd0e1a023428690b526b60442051c14f07761c3c9a781bf07aa4624091813106421af41dd83d505a23d9c05189e50d55053e09183bb0b4a12fc38783bb0d7a50fc7dd83b30a222ce2098c2992169048e41f865a8237003c5b541139b8245d2084c54507ee03be360830e81d305842404099826e0262073c249018503062ff810704860944aa984cb005d02e61f0929c815f294405780b7916e294a057c171149a1a1c48f8bbf22764a72056c8b714a102662fe824521f6187204bc8b91a26295430286b50c3a29340f083af02e2291c5378a4480f3292c9cf8a5480ef0f2405481b117ad01ce047866e805b00b400d825280cb2e8c44340619c961e2202fd3970f11010e1eb9200807f171485482ff0e5500ce1e192bc804301843139152801b010c0068ff5006601cc8b6844100ca00fc83985ef0042017a032c06520d601842568df8807f00cc78b80611bf200d403b803f20de13a403c806520d610ac0198f1700c237e401a874f0ea2201c405845b0972183c2df8ef880f3010c039916d00360194835803f20de353c26784d1160a3a92039c4f50085019696a804280c300347fa803300c21e0c04b406180864b5401985571e2e41c4835853d09522a5a02fd0710066154443b4043801a3fd40ab906d1ed2010c2ae9071001a3fd43c18033012d010e0308df900863da483685650aba41cc83884a720da00347fa803f20de0dcc02f859109c227cc7528ba5104501860198f171bf200d40218f69007e41bc836800d1fea23542b2907306e616444f98823245e01da02fc00d1fea17b40e8906d007e41bc5c284f706e6044428d859113e60044411868f241a381ca6a40439ed2133c8368043001a3fd42f881ac80871574838400d813241ac00681bd007e41bc0198f1700be010c75285b301dd010e04c806120da010c0b088d480c302bc030404380f200cc78b809920d6010c00681bd007e41bc0608671245e01ca02fc06100be01e401f906f013241ac21580331e2e010c00684e9037a02dc75280af20da03043388065245e208425c845100e701cc0568df8815f00fc5c28d4f015d02de21584d1103a4f4425c40afa23a110400d802b0e1e0684073406580f200fc837800d09d206f40438065018249b2030c05f007e41bc04c906b085600340198f171f7a16546a9878d105210d426884511d4a360c05b405f80663c5c04c906b0086003401f906f00be3ef408581870b2a02bc098405f813241ac00681bd007e41bc0198f171a9e01842ee80ef1d4a017c07680f11bf2418438782c90171017e0198f17007e41bc00681bd013241ac03085dd01de3a940748f6902c2017a077c4d11af1017e2ee807900663c5c04c906b008600fc837800d09d206f42d880871bf2017c5a28769030a48bc7b580730b52235429a911c81d301842ee80331e2e02648358043007e41bc0068b851a9e04248e5811b030a3a942b2906d223a00ac00d844101cf060469080aa80c301e401f906f013241ac21580331e2e010c00684e9037a021c5c280610a2a147426784f520da0194060876924da20343ae8459103a03bc46a40c181d203b475280b782c237e2030c09920d600fc83780331e2e353c05b80df03a641047b4810902363a9403080ed01e237e4830870f064202e60d0881480c300cc03084cf00f200fc837809920d610ac00684e9037a16c4043926d0aca208483684b9223a12642d985bf0a5626ec66040b780f20264835803f20de003427481bd010e02dc05c80e7022603046fc805f0eb21da2060c0c101dd044e07881e303ca41841958c4681cf02dc04c80b91429030603c809920d600fc837800d09d206f404380331e2e03a40c684d11152044a05cc0331f46155205bc09903be00cc05c80b70aaa05843c040b980f200cc78b809920d6010c01f906f001a13a40de80871bf203b494140b7813241ac01f906f016e14240b08ea509a22a9a05bc0b7013200fc5c2851709c606849908584816f01e401f906f013241ac00684e9037a021c0198f1720e2039c6fc80b71f7a411c0a740b78216061c2ca8ed7015f1bfc6a9407980f237e45c280ad112241b2056c0ad001901e604c906b095a026403780af017200cc78b906b008600345c280730eaa1e7c03c906d09ea447422080b7038215540c2800f0f5d02de28b852b0b0d01e605c82d7007e41bc2748b8508f6110c2b286231ed201e483080b71c0e13e4354897d045201c205bc03f20de074ca4a81cc815f37e483580331e2e41c429e84ab0aae2a5a03ccb8505ba0b6416f906920b641d4046807881330264963828d1bf1026605780b71f7a022c06081d3013200fc837800d09d206f40198f17170a017c01a80ed00e61d3c3aa880702461e7c16b81ed01c613d483684310b6612f2060c00d1ed2159410640b7801a00fc83780331e2e16546c18098815f00cc78b8185031a34cc752400d807e41bc839800d09ce) (q (ReplayFast.packedGroup 6 0x82019cdd3093e3752010c06d0b8a02746d686f300660404010803f2642027201fc3a1091d008604e85c5004202d42d6803f1d1a51946d6810101c603e4a5680ff0a1e445c8ae90f702ce27f4077807082130424a5d8b108213192c3278b1281df06ac4ba82250c8e03ba080c1d515e6534a04ec033001e027401f802120ae3a342e2838d02020bf42c581091dee035c9638a3e8203008401f90570b8a0404084c0cb0b1605246968ef703aa4ba40034101801e00cc1c6809d016a3a3406b810117ea038a080c69b013902d62e284f309f22c0201fc5c529fe00fc0198b3d031e02d45d6817b029102d601f80b50a5e2eb205ad117007e12c405a86d50de61b2a05ac09d0b8a082401f80211d1a33dc06b869b20ae1054a7f8b370ff604fc0db801913dd02762e28033222e42a439686c1295a40fc335403f807e1b04a56819f034d00fe2e2872b006600fc0ea8173091d00fe2e2872b0066464c863803e80db00cc2bd403f807e17142d68c7d006615ec85484f90b8a1e4428c4021806615ec74685c500421cac39686c1295a072c081813880cb37040f089d88043040c0e780331d1a1714010806d05fe13fc08483f28043073c1e6809d016a040417d83ef0b8a00cc42c800f071a0a1c2e28859001e00cc1c690a90d8252b40ac85a91f0e0a04010822d15ba019491485688203171485486c1295a00cc746816d01c502d60198e8d020202d420981cf1612066c854862f0401066e0e780330b8a13fc084c931040102d608085c50e561cb436082f30b5213fc05a409d806617140868109020202749a783bb08261cb417991691ca202d204ecca90139042601985c5021216b42d486c10e5640fc10b41098b8a0424019872d21521b04a56903f291105b60708e5102e61222084ce8d09fe1a6c54a818f0bfe02d407d810921ee259a084c00f0066300a05ace8d0b8a326403692df295900ce74685c5021200cc0fb8c1f03fe038c34d872c806717144db80330a2602d48da816c832f19343288aa082db122c0b68b5d0c9e2b820b6c6590ca22b6a077ca1d1d022a7a019c033031e171405a81091c6e4ba428c40338b8a00cc022872b0e5a0bcc08280ee80670f0c01981a7215100ce390803329de1fea019c3c3016a042471b80f9035e05b42d3927d0b8a445ca1e86d521ee00cc3658019074d05b605a81091c6e415c2e28105207234b41c5858a821302d42e28cef01c2033c06f84f30a0e071c27c8109052902d62e28cef033605b405a85a91d1a0f0438786b7007e42a44b68665064603e4168416d8b8a3a340cd816d032e0fac1e08cef034234a40ce927d287a45bc36c823c834310bc8db40b58d8214dc05a872a833752b435d916e832f01140e3831283171e841a640b782720de2057c6d310e502b6007809780f2025c05781b1148602b45268079012e065c05740ad80f2025c32a80ae812f02b4526819b00f202b45268097016d02b60568a5300f2062c528810d0636502c58740ad80f202b40c5c1a10316068c52941a18342293a0dbc52f0b563bdc9798ff6835b1bd474841978c9e06b203cc07914a2065c0d8c18b14a5065e03c8a511486065c32a8a4c832f290c0d18a4f00f2193c528407994aa065c03c850d0361065e0cb807980f229120cbc19714a6025c0db4197832e06de49c8a4c832f065c0d2c6851329065e0cb8a4280f3133c03c8a4b021a293404b81a514a501e652a93771486133c03c8a4d113e0d2c33983cd02ea383a0d8c1b1148e27ac38894b91496290c2c381b714a6025c3288a4d149e1ad43c441b78f4e20ec52741b1948e27ac38894b9149629440cd8a4d148619642f08a53035b068c527419b94a2195452140798c1e065c526809714a6066c526809714a61e9c2b687110d9e01e20d2c19b149e29343258a428337293437a8a43033629142298f648347290c37a81a3148a06947489503148e1d148bf41a594964ddc0d288e314a9069644f86731105068e7428bba8343193c521419b9d22291a04bd0510c92025a0cbc64b149d025e04b8a4e8317196452141838de6162a0bbd2c721e21882034d0f9217638bc879907b09ce01a20b3c52f1d7105963d784870929058e74c8e930aca39aa0a7ca47150a2aec1308a5e826350e430e412390a23862086c50d056604c42f286ab0a260974086836b02461e2436b870f029e25c20a9c4af22f5043609886ab0bca144c12e81b5290e17fc3c48ead293e126436b870f1856053c33789711c4a11fc1c78f1507460e940a986cb02c605dc3b6810d0e024fc2086c6fb18e21aac339860f0d461c246f985f304f6077c0868165140a12bc6e18167030645eca6e80eb05ba1da42ad82e71c09060e2518e1482cf128c71f84e91c75059650284a3095e365a086cc710ace043473981651db5043608681671c8d04366e1810d09da15947b78dc700d23dda086d0c31f2644247f282dd01d604346084177a90e1be20b3d10b09b105962b28ed082c71b5c2ff870f029e19bc3c48971074604c475694871c4a054c36582c30df1055655594d11441054e8fb8eb8829f04c435585e50a2609742ff8db10c3605d44fe943116823b32098c14f02621b5ca6b8174829f04c42ff87890c3605d44fe823708fe5214a4486070816324c0a4413382ba04ca098c6a91c1d048e1f3902e81572214a44405380a6) (ReplayFast.packedGroup 6 0x1fbc062882d0f2a07e448e886d032627240938ef705021b648b78936850311240438081010a23a44fa919f08ce26f20fcc00f12b209bc4c989010fda20b40628081010a3af44fa88e9126e07e439b89bc84df003c1db83e90b4609bc48e817321ce18bc1d886650e5109be4ac8083010208dc80689c884cf46d44f34265934626c401089a484074f940f981710c1e1bec16641f382e207cc1c18ee083e71b342268e6f156107265bc83b28017002c0e483b724560f9c1f28d550206080c46580bb252a18dc85a858708de13d47f78cbf21ae43741ae8221093e2a72005c00b03933bc419586ab22fa0f6c289868b0416308c140400b83e6002a032c8690845002e1328ef1065607248be92c7102a4a742c6800b052a0a9c0a180651e4a3c7c0008f33055a2d5a132cef1235a1b04774917d048b1054963855483e70f0c6228d5503e60cacaa581cf84ba1aaa011c0150045046604b9163041d044e14b81b080d3054c03440fb8e161f7412291af174503a66e08efe80170a0414482750576002c14c8273084a03ec20e82fb039e31f4a7e400b85760a6408c8275001e09bc7f7811304ce0a6c92f855700162ab40328f331e1e3cb430a84a91539002e2ab925f1fde099400580e900c9002e2ab800a84cb155c92f8fef04ca03ec41a81f30006038a14dc04d22a20a64139827508490996032800a82270aec14c811904e609d41378265058a044c14d8aad01e626a4158822121363afc51a429b8d020a6a158caad1fde03cc65f8ebf1475044e13782bb135202cc1398275001e046414c8265058a03cc7f782cb0226242c14d411380ca044c7928f331e1e0ac45ab42cb84de0aec4d48265053204641398275001e3fbc3ab8425083a073c139826f00220a6c34b806502263cd47928f0f056227da162d0af06be0a6c5568fef197e35cc8b742bb85960b1400c827504de3fbc15d42cb84de1e22162c29904e609d48ed429984de3fbc14c82c504d20bf476582cb009a188400942cb819a082a162c29904ea09bc7f780191efe0aee105832d00250a66132811901a60a6c1e083b713fe09cc13a800f04de0a6214dc557009a398214cc9a907820f0c40a8fef00ca22d41e08fef1cc90466024800f05320f0c6c492c702310a6613982752446109214ac55700920462149c42d204e3fdc2a8415782ae53242f94291819a49d2146c8af22d90a1e5848c84850b488c2aa425183ea0a12122d1bb0ca622fa121cbb52a5e332a11ec2f3131d08ee57e92248463282451481e7146508a60b18f5d055a3ff480085651eb50896367870b06b21f7435842138aea059a108c57511f1083e1078a77042229ec0b380db0c96069453c4211841e076c53b420f801e025c02f8a5681b729f406d8a7b041b19640b340db94fa036c53b82098cae059a06dc10d14fa1e2411680db14ae368c05641e394fa003c04b81e314ee1b340a58a5684031b340a541e98f12462c85c41e394fa1b8c007809703c6036c73641e38dc600845398529012e1b3452b83352252469430992e2823304642ab41db8caa059a0e9c6551471069e0b381a7034a192c51b41a783a6076c1e481a71d21076e307850d0b060d242eb86c11d21074e36a913106922864286859d0c1e11bc0b391cd02861b54690868700ce0fd479b864b034a12520b3ca5b001e059c54e8789045a025c0e98efd1545074e0b38a9d03d22a840e9929d0bfe36c4778832b07164b1c67941d383d22a840b38a9d116e2a944688a81001e025c52d81e30ce6286c055416783b6059c54081d304422a8a0e9c167150207a450c8aa082cf003c04b81d307fe183c0388aa503d22a84466822d001e025c11a8231145642842ce8a7100ce19cc52d83370dd649a40b3920101e247e4a0841e9815a07a4551953703d22a8c3668789045a46948c591af14b507ae4cd813483d3296c0f488c7153e49f404b86d30c8e052c54e41e99502296c0f48aa5001e025c36981eb0e9a2a7a0f5ca81001e025c52d81e9154a0f5c0f58a9d266e28ac100830104125204784805c8413188c540800f012e296c0f48aa507ae07ac54e9337145608043758335119a29c4104826102ce504442d838084131bd427d86050daa19cc5858ee484030f5c37586ef0086100c54f86730ffe1814a40866b0fd23a5453841eba81628ac5bd878883d3296c00780970da6052c03841e58b6e4e4a0f1c6eb066a09847d28043045a227418086210fc6210c1b041db801e025c515823503a749c452d41d187ba4e0a0bdd19711361ffc8d287e307ae4b9c202830902f507362248878813b179404e41cb887611d20e3c3e309a5070e0108eb48383014c35640038d2a000a0ddc01723d506de2e585b883631afc24d41a3907e18b20a6c6f10299068636993ba833b1efca44828b221d066e81192d283230ef41d64177a60205da0c7cb5f0ef1040614f86bd288a04020bdc3351f4a33f4938918109e206f495440ab81561e220bbc5ff0bca041c48b8c7b0986554a0b6c15d03223b9a0b3cfa511361fa465581c3222a22743f1804328e249a407885c1042504061dd82ee81df03fc0bb40998d261bdc4558098818744143578f30818317fca118447099a038406780df0c7902d646b8235060e0aec36987d706a606349e1409d8182030a036c5f1142500fe97a91430c02186a010c5c5136e))))) (q (q (q (ReplayFast.packedGroup 6 0x270409687c912d501160078041115a011446c40b1920603dc46f80b111fa1b543878083010e167c42487f10a52001404283c5077607740b6820e83bb250c48089828163077442380b083bb03dc02081dd122502c647e87ef1e3202c20eec083010e167a07bc8fd01ee1b54690820e837f010445640f7808203dc0078297120d03de07b88fd0daa06fc0ee81f913d23e44093807d28be25720fcc02111c907760df8083010207740078021012e1ed455841dd81ee020c04089cd03ba1fbc3ca886d0325077607b8901032506fe0bc85f90f1e489c48080ac8327003c4ae40f791fa1b5407b870f00820eec0bc8193121a02c43f887ba8327020c04285f90f1e489c77388c282f3001446440f791fa1b5402080050106020407b890f134a34840df8983128624043f7879510da05e44d040f791fa3c6447e804101ee243453a81bf12821b4c041808110e636443ca898b02f3064c0938f9081ef020c0428ee7244e3fa405640c5845a3a0a058c041000a020c042890d1dce243a051c56f2435010647e8005014647fc05880410106021c04083f5018a03dc4cb895f07ae3f6c1088ec481ef010405880c507ea1b540418087010203dc4bf83cf1fb6261c76240f7808202c406283f5010e0f446ba8083010a3f82062c083130626c44d2896324821fc44508d868163020c06285b102f202c44c189632482496c6c240b1801e05e406285b10106021407b8941016224f207bd4bd018a16c40bc80f71186020c04294151d061b9c375822d046a23c44d4897281ef020c04280f7124d05e60208902818b010448188c300820314042817901061ba4a0a808507ea258c1ee90a2818b089c4788179008252f40628ddd040d0316a5e804102f2089c47881dd0b76020c0408085136224ec4cb83990fda031415b8ddd140d077602094bd03f216ec38a81dc844f0104a5e822703ba16ec48142278c463e1c0bc804104de089c0428625213d09be02083f4844f1c540fcc9b1132e0f3c4bf4179a97a05e4333866513fe345c4ff8f8700c905e610881f90cca07e4a5e89ff0106020411390b705da041400c8331034a23c40bc826789ba3d62113c2270d56355a113c009017e02f404180811cee3a2473d82158ec6189c60642078106020404289a513d229d449689e31dce225415b41f99a9252f4041808509ba3d64a858b4d05663ebc7e4861511d507760418081010a26944f48a75125a366477386e70fda23c406281a5056e278a020c04103f2077442c86651a921a1c6ab41dd83f20104a5e86f30daa0774103918f010a020c7e38d49001e0aac33092ad227a3e847e1840113061e144a14207808252f40fc81dd0e4a02140418fcf0cd6020c042860511e23e1c3128fca83bb4de437986d50cca463c0ee952129b507e602082071b5a51940ea83f2808352f436a81f9130e0854a5e8083010e02147e682f72986021c04180851f9a52f410a9127044e27fc7e0869311e21bcc36a8083010e01043148fe2842b52f40fc86f3001e1b540418087010a463c10a8fcd1fb60be433182ab04364ab489e8fb71f563f542008929128608d471289a6842b52f40fc82118daa261a0fcc6f30daa021c04080851d6631c40fc8dad231e08543318f9683f3020404380851d6640fc63841c79c5a0a7c1a283b107e202da0e2c00f1285028ea5e8005001e028a0bcce770c4e3a22051c09701464c8207bc92501631baca0a40a3877a020404288c91166230c48087ed018a23a415b805791d6043447b400580ae00147f7858311b23fbc2b6927d014630ec45640a3808a1e4c8c59191012e04b46c94045810602044368096800b0a54022891d000a24dc0418081010a028c1db899312021fb43f780c5105a1e54474886d13ea27241408ca50c41028e00289370e1e020404286db0db21c3436b8959139227d407b87c511d10016022891d010202141e083e3139203dc3f780b11326071c14f80050e1e1b6c0518d1912b205e44ad812d1a4500164de891d0106021c04089d50b6a21243cb886d12b20cf400285f50bfe08b44fa845709ad03de022891d010602043ca886d0e7e2562022c07f0106021402280f7001e25648b786b904ce3bd441840f7926e02040428ebd13ea003c4ac938512f5011614a897b00ae01141808081010a0cd418e8937038a08d475e89f48163240414a405780ae239447e8fef0ada020c46f81670a5216cc9328845107a468c058407d9ce2240202bc1f904de239402b800f0daa01f489788ac80fb0edc11b809711b2020c040900c80af003c02b807d14ea265c4c482110163231c478407d852e025a02bc057140e278c4c889790106021419c83dd073a1fc4467406591e2020404280f71d463a9c33286251d55015e36a912f14320b0c058838b073646b403288f100ae1afc6d8807d01ea132414c407d80fa0cac29c429991e2020c040808501ee39dc751859320f903de04086270c523b4c3328e5881eb021c04091551d5102c67f784c51799019607a80f700ca02c2137c26f123a003c4ac86d3010e020414b8993070e34dc4de4297810602143c2426f84de0a56007895884df020c04086d304de24dc38588731b221e5c3e3882f1392064c140948284df1b4c57481f9010e020426a89bd010602143a382678f0a264a0fcc0830102003c13391b512b209bc4c989010fda) (ReplayFast.packedGroup 6 0x20c51d83bb1b5628848d291910a86021611b8ab881072b5c040c00f012e015611a805500cb46bc5354055801e234c04b40458e22003c04b804500aa0194570831900ff21d448440659476003c04b83071e9a08b43c4887480ab011451d83d1001e025c1ff86d305ea011451d800f012e0154297806510aa2b5a032c00f012e28842e388a1021a1e8c56740559442003c04b83ff157237048f7899915ae0434115404587a2003c04b833700ca2ae402a804480cb1b64898800f012e1b4c5b88a2080af394c56b4055801e15dc04b4045a8ea2882011c143040a08ac074400d952208ac202400986c6008c02a800902862cfc06c918280130d8c0a1861908ce002402a813f0db2503428a824904ee521c36c800d138607d2006d08b0df10026006836302862cfc011805501b200242a7400d86c6050c08686d90a9a119c0068d8d13c1003602a8363027e18640a186d90472119ca06854d001a044c37c400d86c6050c13d810d00aa04fc08a8b3f0046036436c8899047208b4093933d0bfa503436e81f5280a09dc1368911253a11242a689c302d200346c6830d1a6a12cc97d866513b6015c022865914a20da4767404595560114032815302aa3b1a032c3911ea638e46ec8fd31f7e2194a6c40579c2212bc25390aa808b2ccc5b78afb0da63cc2006c3f903e900261b18eaf2539001600280830012193432c88f1008a0034858892a801b003403f8045281624ea006c065001a03dc03f8789045a0114004808311360f5c7d286730d4a395c6b3805680ff0114004800500ca003407b864d11e2194c041889b125e42c4a4091c913f10116004800500ca003407b864d11e2194c3ff830727de100c1e68045096e27e2022c00500ca03dc3ff800d00120c1c20183cd27de020404282b70f82193447881e9096e064a006c00901060194007893d001a25cc0738479124900360048653000900260028009001a25cc32b8964801b00244bc80f710f6001408687a912dd002607b889b000a01941ff86fb008a0f5c7d28cfd0ce60024311862700fe52243b681f50019002607b887b000a446c3f08009017e02f433e886124664b14043c55b06fd01fe00280f70fc219243138d8b01310116002807f11e219243288a9d00ca020c1ff8789253a05dc04380451255021e0078948808b1e24116804480ff001407b87e100fe281c007951d14a209542a5407f8c0a0194041807f04be3774689893b032602c44fc810d15d607a44f489210f2617e2041c00500ca021c04180f7132e1ffc0628403079a03d44c886870fca02ac4788649131903d60028065010e020c4cb83ff0c9a187c47840c580ca0014180948713220c1c329892728162632041c0f70fc20014032808501061b94a3887e704aa0c0414b8193001e521ca8e89550c9a23c2041c00f127a240404280831d0608b43f887891ca625ca043c087018a020c0428065000a1b7c6cc867301ee1ffc92e83010d4a1aac4bc40c58106021403280050dbe366407b87e1001202fc05e9471042a1f9a043c0050df6036a03ec4c109f219a2032c087000a0884475807d00ca003c4aa878912f208b412480451265019603280871d96502c3c4929d1de244ec8a18b4d11e23e0c07a4099801e254203ec005010e088403e88ea808b0204042804480fb021c00282210cb21934478800f00fa02040428789045a518c52d81ad125501f603e895080cb0014043822111d6021c94a8005001e1b34041808500ca24f44a083390ef901f63c4822d049205b44914065800a021c1108065001e04040628021013226344b989dd00fa1b948ca857d024e15b479d89c68133003c0328005010e088408080c5281605c404c8991120207a43f54099810e0014326809911e105c604180850f0a257a062c005010602140b888f10c9a27c4062899082e300140bc8d5f037e05c44c689730fd61fc419c83dd090906fe0418081010a518c3c4822d1d06257c49381ad83d21f0415c4179810602144fc80c5132d019604381791d96502c3c4929d0bfe3bc47c18357169a23c403280f482f300140438221153a194477888f082e326fc4a8410190fa223c0024087838a258c00280870402269a062c0c50f11021e00280870ca626b2043c0050106021c0bc890f035a177408689a7001e250c4b18171133e02c449495230202268413293fd0a7d0406388800f128605e44878083010a44c4a91810113421dfc4c141ad800a06b481181be835b00140d681bf8406269a0d6c1c502f2243c04180851d064ce44c14179801e250c0c2800503c2258c4d3810d134a26742c0842082db00143668081010a27ea07bc743000b00140bc4057801e248a002c057000a22ca02bc057001e06fc04b88e50da63d8202bc8bd11fa020404180ad037e021402b82b70f8a1e5443688d9035a23c42c187bd223e252c4e5890280af22f402b80b1810202149c240458cee46ba020c5b3222214a437684870aea15aa002c041010e03dc007816d008a00144898915120e444442487f1120233e4486400581ee237c00288c9016205b447e88e50106021c2fc81e70f1e1e5442088030f86166a0b6c8fd01621bcc07b807f0106021c0228583191a16c40b688490b36237a0b6c00f11fa1b5469087f1041e240404b40458106021c02287930f1e462c42087f7001e03dc0208913129a)) (q (ReplayFast.packedGroup 6 0x29ac02a8a2100ae2b9404e8693136e1bdc39483cd0b62003c04b805d159e00844e78ac480bb1b4c44b8f4b1ca6061c3f894cc80ab183c02a801300ba0034548805715ca23fc34989b70dee1ca46228c3d09fa246a02ec00f00ae2b940068a910c1e015457088ff010228eca91809b00ba191c56e405d826e1bdc1478c1d0e3a25b202bca6b00aa183c02b86050025015e9de889b1ca61fc402b820f16c2074202bc00f0c1e00345488057045a527443a4057801e4f5c04b4055801e025c02e8a3b00ae015456b405d80ba0034548800f012e23fc03286c71212063c06d4065801a2a44192805d001e025c47f8db128da242406d829f16be24d202bc5ff00ae2aac0068a91001e025c3698dbb0c363af4224815510e101761168789045a0034548800f15ae21d41e08d010122021402b83a91555015e0328acf001a2a44007809711fe015c116807710ea0f041928733025601747dc8237158a2b941078a21157232fc3d24077a046015e03b805712722b5a03bc00f012e01dc1078337001a2a440b380651572163c65f807f1852020c1a88a2107864d3c3878d4b256e35fa041c449253a092a03fc065001a2a4465f8ab900ee083c567800f012e23fc1e087330256502c04d8ac515ca1e945104077801a2a440328acf06560dbc572805310ba2b14535930b197e01dc00791af012d01de3e987db223e214c74b85e3079a077c8174065821a2b5c02bc00d15223bc404e400d801a003c04b83ff0da6015c55580af01b6019457091a50e16462c3e3807700fe1e24116834d0666102451d830705ea443c4ab83cd051606445104077801a015c05780db00ca2b8400780970da61c2c3e3808315ae01dc30291470f12085c083822d0516443c51d40838c0a003c04b86d3001a015c0328ae10e161f1c8d2918b015e036c1ff860f00ee451c0838a3b10ea0bd488780b5069a0f341458a210666064203bc0050c46003c04b86d30d1a2b940bd8a6a80cb02bc06d800d001e025c369806529fa097c51d91a5231601dc0418ad680ef44ec4b4406595ba02bc06d800f012e1b4c8d2918b00ee4284116806480ef003402b80b100ee2b5a058ca3b1556003c04b86d30bfe1e2430d822d0892181c061804b144102be057800f012e02c44848875045a1b4c05e8e4d088902f600780b1001a025c56b8ac51ca605742e387850d122b92057c0b100ff027456b40778c962a8a02bc00f012e01dc107890900ee083c03f822d145e00345628a2102ba003c04b8337178e0e5c0938dc10fe2223402b407f80ee01fc517820f001e025c1ff86d30a4a0bd451d407f80ee083c0068ac5001e025c03f80af0632288449c8133157102be03f807701531a1c055407f91fe2b5c03f8ae51a26027656e80998c96059a03fc077041e003456283d100fe0e14510407f80ee083c1e8800f012e149403f4077801e0ffc03b83bd013a2b849a78099053e012c43a870f03ea350a04cc077013a2b84057866b290a02a404c8ae4815f1ae478a40a9801a2b1400780970da619cc3438ae503ca1434567409d80ee0ef40068ac5001e025c04e8ab9017a02bc51d940b0152253c5eb8ad7060251348f68e52815f1b4c85980af079a211c1d883ad02b21b1c47785b4817b01dc1de800f012e1b4c47f828b053e28ec18382b5216608b443a83cd0c420cec231852c813b02ec03bc07715721b6400780970da6348451d893915ae1c2c3ee8083a37e29aa03bca21001e025c03b8ad723de4b3c51d87ff28ea0db46f44077801e025c011c12d12c100361ff800f012e00345728021159e02f40f1802300ee2ae405f83870b12020a03bc00d15ca008c03b8ad7004214bc2c69518804700345728021159e02f40f1800f012e0ffc369809d01920d140fa8023077a05cc05f8b652759032655c800d15ca008456783ff001e025c65f85890106003457280bd03c60084007809707fe4dcc9f18a6a813b003457280bd03c601dc56b809d147617fc010800f11fe14bc69f80c515c20c1c0748b792066163497b80c881d33e3483282388193003457280bd03c600841ff800f012e18bc535822b1d6d031636b870f071251bc1cf87de817f008465f40bd80ee2b5c058c00f00c2025a03bc00d15ca0084567800f012e1b4c03b8aab0162184455c40b180ee00345728021001e025c307852f016216342a881271e9637140f140b1801a2b94010858d144201dc0068ae500422b3c00780971e760cbc149812719da4ca47a1811702aa38b47a5820e80ef00345728021001e025c03b80b1041e0cdc9df8748816300842c6852f0c1e23fc7ee8327204e032203bc00d15ca0084567800f012e0ffc55c8dbd197e162456e85230bee1bb403b81e3070e020e5108205028636ca03bc6d3259901160938076801b003c04b808315ae003457080b1144202d451d804501b61b4c47f865b155646948c88543157214bc30b822d027502c6041800d15c2011406d800f012e36ac51d887516ee29aa041c6d7008a036c690800d15c228ec1838083080602661eb8a6a8107003c9268096801b011406d800f012e0ffc36988ff00a62aac041810d159e026451d870b100a1e5c0588a2102aa08ac00685d5032a0f340ac8dc10a5e05d42d740b1877a05cc83285ff02622bac0e44099808a036c029809d0107011406d80531556003c04b86d315ae) (q (ReplayFast.packedGroup 6 0x1c2061c6e101863bba05bc1f30cb22fec66c8ce7198a2d8c43c40a5817203bc3c4808b02de056c37d916110fd027e134801d01fe0a0a047c29f077a027c1698e9d063e091c0528b0d011e071a052c29f077a027c16982471d3a0c7c04580b6813f0ef4044809f014a071c05bc16f02d602da077c02503e603bc049c6e3012503be3c48ee1045a0094007889312122e32061c6fb018652bc3268ce681871bec2be8242817301fc4dc405b83320f7ca5a805a80cb34745284025804a02e40328009047e45a4a9a406580ca388c00480b90c3e04aa032c0252672388c05c8009001e2a140618be5168e33145c783070df602e40328242818702e400791990ca629449888b4a817301fc4bb80210d0e14343938aff0b96144c2ed402583c218ec012934f001203bc00783cb00fe423469780b90e56172c28740b9804a4d3c00480ef001e0f2c03f908d1a5e0fc4287402581de009408b800f021a29442ff80b3045a1b3494e864d017211245928b8b01862bc208bc1e1016608b400780090d9a2c8c5ba8aef1712255c1808307290e2942012c0250ae6045a012c1e1016608b43668025221a2f92012c009016608b407780210d9a043494e80b906b60a2c38591a50f8e07a45a4864d17cd005601280150bca094a08bcf29016503be010807f01de0aac4bb92510d0e1c9c2e581b70a1a1cd40668b3881df502c00486fb047e004a03fc07f01de15cc08b807e81df0494379812f17d2003c0778b90825f014c092810d0dee04ae63b81970cb23322092c0530042003c3798dfd0dee1b740928add19722e445f48f47198d049600786f31bfa1b7433c87531ee5014e03f8053022f003c3798dfd0cfd03be6fe814a81a70c1c225407f8de60032029c6f3197d013e12686308013014ca0580d300fe014c2f286d107d2013c0048e0d06cd034e029878900a617fc19f861b09b601fe02780530dae0024007878901de17fc19f8c1b0c86087c5aa9118809f013c75e8052809f014c36e86fb001e013c11c8f8d2199013e027805301a61e2400481172232014c0698789001243ec10d82f907d601fa08bc3b707d24dd2027c04f03ee07f402980d30d7e1b0c004800f022e00ac11c817d1f1a280430d878913fa0cfa08bc05301a61e240048117046e0edc206929d13ae25c208bc05301a61e2412786bf08e2186a069c053009e00240078ebd269e0edc069811703ee07fc20c841702fe481494e846708c611ac0a1820b26d600bc092824104c609fa092c1f70a1d045e02986bf0c36014c027934f01a6118c08b8467076e3af4004800f21fe060c0a185f302ae384c9b541178f12014a07ac0df0f61013e07786bf01ea014c004804f0f1103d637d858d00a61bec3609519197e1cc2077d29500a5013e19f804f088e4462049d09b1ddd01fe0d8872c80d30fa449a903100fe3102029d08100a61bec7ce4053a1021beca43801280130084004822123423b82004c0091dc200845dc40098f121b5c4e192f31dc614bc36b80210df6003c0298f3b1fba119430c8cbb29de1c3c097813f065e00240a084c90e3e1c8c18b94890846323c89140538042382a01fc2c3007d012e6288fc4807f00fc195800f28161b5c025878904ee46b4049806900a61c3c4a3943d079501a601f878904ee46b435f861b0096093c9828117007e1e2407b832b0249012e01f940b06561e2413b91ad0d7e186c00e8dfa807f03bc02586ab09f24b544b4803e80971aac34187730716012c034868701e901a6034810d1272161a07ac10d282e4fcc0ba404b8d064a74034800f2816043436b87730e0217fc3c482b3042e508c02594ed0b0e0dc407a40698f4e1c0c35f861b2286502c38489cb0d5617947a8827b1fde4c14007810d02ce01a43d98c83022a04ac5988149282e4fcc0998af480d3059c38186bf0f4e186c8a189cb0d563d44384826d04f63fbc27c810d02622cc479d94171e9e4fcc034813398162a242ba910a8263059c38186bf0f4e186c8a184490e12272c3558f5104f608b47f79305001e19cca05810d10ee24fc8858131282e259c9f98097029e302c89f8839043104c60b387091ea209ec3d387030d7e186c8a1810d10ee442c36089cb0ffa302a095d40b0dae24fc78a8142824b502c1fa81752845045e85681a28227548c055410f88924262083cfa519fa13c41eb8335100a1f743a58403080a46bc8c080f1037a02f2080c3bd0a5903dea0580aa81eb11b44cd810d1fce09dc4538b78818b129c45140ab8d0e3b2c055946f088e4a7423381fb071251bc3ef903f05ee0524062931a8157003c1c480ab0f12012c0a140aba8de111c343946f0bfe17943c4861b01ea02aca4390ff09b613cc0928c7f03b205d207ad13b0c3503a606e80e107d61a447804005800a05ea06dc00523ad01ae002806a8193001408740bf800a0c0a05ec0052551001e666897d09f2001c77d40b58b92176a058c8b7010102be54381e7157902760ea81d71b59026e37987030bd626ea042c0d718cd020e8da8ac681032a6432a8ac280ff429c818407784422afa032d51d04aa1bf48e88d8a80c331b40af405d89ee0b5202bc6eb1b3501563699218801b015456b800f012e0034030820e801b015456b800d252a2a4202ac00d1522003c04b86d30c1e015c572805514d6017406d83b707d2170c43a910c80bb) (ReplayFast.packedGroup 6 0x2af438885d11fde161c2dd8167001e231c1c58ac1090e261486f404d87ba0ce43f587f110fa1f8c450811d1abd00de01b81e1151500de02680370ca201c201bc1e1006e2b62026c03703c2013402d8b1500c201941068cf480cb53f428684c519d20a74563406183c200dc02d86cd016608b4007910d174d016e840804d83c22b4a01bc02d0df6013402d830100c2019412a86ab0ce600dc1304065866a0c041eb8ded189501860f0802d001e013402d83011d5a2e8202dc6a307ae0784372926700864fbc400887d0fc6446c02d82e9010d016e278867d10c2207c2bc865c809b1b3497383d7009a078456a4037845a197a016c65102cd00ae3e987d5223e1ffc7908718802700b403086d5001a004c01586d900121b5c36d8b2f15b100ae79180130dae1b6436d803680271b5436c80130b1254ec6b9401380b6004c9638d6880271b5403286d70026016c07f81670056127c6b5863927e1019636b86d50db214340b3846f1ad21a14185406180561aaa02dc02d0dae1b5436c805b02ce2ea4030895308de143465f84a71b0101865d4816700b64b54257807280b71b5436c808f0daa1b6467f404d8d4a1482023c4a702cd00de5978f72805b059c36b86d5120900ae36a86d90056011c0b38037005a140c99580931a11011e01680372686006c07e4037806e00b436b86b90d6e1b5432086a9002500de0158036805b00ac016803784e609c4683402d806e44e401b802d02ce1b5c36a801311da0c8456e865716b100de02d929a8057059c25680470f16013443187cb223a00ac35d807d28d2019427a83110d7a0b044458181058e00dc36c801b0db6051c21391390c4601846ad8d251a6218e408587f91aa101f6023804d10c602440464061808e016e3c587b8809b1b5c36c846f00f9011e36c81670daa12bc253858b1b0100b60b386d70d721adc36c86db0552011c0168279256e09ac9a2849700c1011e154804d008e016c96a808d1a12059c36a86d9012712a4047c58b1a21023602d92d500fb059c36a86d919fe162c039c4ad1afd00de01c80371a89016e023816700b62d34030c06106ea342a030c49f094e342202dcd1f094e33ea023c27304fa016c0308d1b008e099a030c6b70d72190436b86d500261aa4334405b820a2242026c04d01220aa403081670dae1ae435b86d50db201cc02d8d7b095a12a46858d8104e6161432080130a1a0c2a039c2ed00ca218c3c58867227253f4a69406182ce129c0b384a3093e11ec04886d70d721adc38686d50db21b6c082805b1a1235146bf82730b0a417c2f886411aa234940d98d390c5206343a0405b820a0bb403286d70d721adc35e870d0db211bc2b184db216e19a402d80d70d5200742de8b7d03ee50fc20f827100c1013604881670dae1ae436c807308de218c03e84a70ac6023402681ba811b34141578d0280e701cc35c808d00fa1e2c337408d82ce127436a86d9011a0abc2c58d4a811b1b5436c858b1ac501f66a382af1ab901ce6a282af1ab5019604686b900e5016e06f80cf01c21ae406b8c7d0cd101661eb83350a460d3c3e987db0d3e20dc2a0404987ae1f843ff889b230205342018cfd1f4a0ba407885c101b500f68cb870b1136041a012c6cf232e226c3f086e70bee00f461b856119f900562ff861d0dae090476589c3127d0016369874d000900260018049002a009403f81e10012277c02d868711cd002600780090092000c00a802500fe26e40f08059171e36dc28540598df6016202dc1e119ce19346724059962e350412140498f1208b400780250df632fc68e8096802b01fc02c86931c1e1e2c2af4003802a012407780b9004a016c00183bd0126147202dc05b01de0ef40248015004a02e4047800900ca284c20d4065877a024c9bf807d00ca00ac1a2810113da0fbc82e40938142040c0d74065a6fe056c43f869b00c901f61a18fa680cb4dfc0ad807d013e147202dc0150092009405c80ef011e0ef4007821d0822094c02d8065098e3d7a032c0ef00920ef410e80250172023c007841104a617fc36b937f001201fc5e490ff07e250349b0405b8bfe4dfc0d780a101ea147200ac049004a02e4077808f077a01fc007805b045a005410e80590dae17fc1278093014a029c21b868d022e2edc32c8064814f4a7402c40a580fe0094077800f011e016c00a8049077a087402c86d70bfe093c04980090df62f2487f8b790d96047c60d860312363e7c39281f50b1232fc7c04093a0ca2de464a405b8f12016601281f30125012605282b3009203bc0b98025017202da024c0a500360064077816b02de05cc01280b9011e0ef400486fb00fe016419d8049009a103c02d80a705460fbc06140a78036103c026914903ea0a2202dc0090d361a4c8a489ee809305cc02c80a7003205ac1de80090df6016c9e4804903ea049407d869310bd0496814952710bd03ee27184c102d605cc2e9872e8187030c3354059814e05ac0b7817301160ef402c911309c6040c60a813905460fbc09e80c38d8e095a052c0ef02de022c05c86cd001e056c052822d018621fc3498f150dae03ea061c0a5011603bc0b7817300fe030c87f929d0dae10f41d5835a822f009405c8a991542193494e812b17b6073464540c3804a07cc05c80ef011e2c64a9380c2814b03bc0b9802501721e2405280b7816e)))) (q (q (ReplayFast.packedGroup 6 0x160c0079503101217ac42c86730ada000437987db106e4abc46d8017156e1a9c3828a84809b003c00989cb0b06282c026822d004215b400085290129005e4e585eb10b213e4a3286f30e56004c00785132642024400b80e2812b2c1c7ba8b1e809b004c0268789146901364e585830026009c37985eb0e56216400e81670136074a013c9cb00261bcc2f5872b10b213e4a32800f091a03fc38280e307e20f2c01b401d89f2041471b801c802f0fc41e540139396004c00b827b1011005e00982490b06003c00985f1009a029401086f30142009c0078017012a01c41a340a587925132013c1c30de617ac01080130be2009c026807114fe02ca013d51722b9004e009831f1396004c0528027059200da052c0d501be0212013c583014a009c2f585190d522162013d40b004d029611e86f301c60a1c04e8037144a14641e48863015e502c0078583028602940b3880904e21f3c32280b08167003c2c1814302ce3a04a8b80b18212059a057c27d1011029615f803680271bcc05282cf015e02c45c1835f014a1bcc16780af016232342c188590042199468695170a32004c72184e2816300842e580b4815f02944e586f30bd61cac06580cd05b63ffc1f940a7890602f2052c9cb0b060584052809b80421bcc04d80a6814b272c052804e814f004c14140a5939614340388fb92816003c04b820f1e96160c4ec81db1355013e2f580f917061462022c22d0089004e009804e8143004c581409f80262c2a04ac01321a9024e00986b28123004c0b4408f802644ba046c01307d9021e00994d68107004c31940818026137a03ec01329b501de00994e680e7004ca0640658026088a026c01324b100f600986ca806f004c387402389ea0a32001d17702cd0006011800318760002011ca87004602b2016c6d30079009632781668047000c00080651462008c56380b1157e298401f8ac3060e020c1168c6b2672083a011c02d00ca28c411a802300060694560802514c100b60328a3100062afc0418a61007e08b45bb8ac280472b0c5bb8a608007008c000800d005a2b1c001811324a200dc0268d1319ad0136039800c806f00343288a98805b008c00680010e2201dc18c8037005a335a01bc00d00ee00dc00080230e220c6403e8bef184e0ce462683d71bba0a2c026839480fb004c78a800080ef0824006404380263c52011c00d0046010c66c80738cae2a62032c01322620002030c0132261010e00686591531008e0078037001a1b34021802316e5010e0218bf1041a0032021c00d05661794000800f00862b1c54c80030f12090432c8001001a1e241168b991b4615b40f54043801a0004a05800f030a0f5c02189d317322d3c0f4819b1002227418284051f4a33f40de84f1017e1e7c81192091b46177c39d404387ae0034372940b001e01840cd8b2126ba010c3c487ff0ce608b40ce4061a816003c1838b2103d222743528fa4806f003403b8ebd0001005611a822480130f5c3e987d5223e1ffc67e8dcf080900060078015012e2a1c0008a31001200dc0068061157e00fc5618a1714c2001456389cb0b062abc0878dca8003002401b800d00c22afc01f8ac30002160c3d381670c9e2b02000ca1700ca2aa404a8061157e0aa40078143149245040004065801200dc0068061157e0aa44708a17001e01945578a491fe2285c0078037001200344708061157e0aa40328a49012e01547a840658b06119ca8c8e4f0aae14cc59f8c8280c3003c04b8a6126220184561800f012e002401b81a7001901860078015012e2a1c5308009001a02c403e405b88aa059a004c073002a1b3403280090047052c5e2400980ca01cc02d806100122bdc0118be0801301cc02d800900fb00145634061806e019408680730d9a0182039c05b00122b1c01b800f002a1b345b981e1172a04345cc8b6907ae19348598b9728c62c8202dc1e1001e00dc02d8b95021a08345cc405b80ca24e4059822d006e0434106927117e100de01b805b007e01cc0588abe80e7285c5308015015e2b1c0398c0b123100f6012803c80b701f466a81670dc6016c7ef407d801a019401b80f7158e003c5cd894502cd00de01b8073802a2a1a01bcabd006e003c0398aed16da079c54c85750bd20f3c5b44073957a285c54c81e70da615d439e4037957a285c039803700fa020400a800f185e2dca040c00f173200545b98ac701022e544e580e70ada034c590407d942e01cc01b801501022a1c0f3807d0faa46bc11680838f122afa03ec7ff109e10141e683d7158e0efc6d64073942e2fb40078b69002a2f145f881e70da601cc5f7919d234a20649de83cd23162cb43ff8779080e0ccc180818a80e71b4c0738819165900de00a800f142e01cc5f88cdf19a6294401b8d4101ce07a465b8b4f10564a7449c8449025232b2039c01500e608346274073953201cc32c8bf280e72a6400a80ad00e600dc32a8cda80e72a6432c80730ffe1f545b3407399aa079c073886b16a101c60098d2080b721ec0078b9b232d005602d81670cb2016c00a806583c22afa00ac01500b7016c0064015815a003c02d8b9b002a018400994050166270caa580c080c3052c5f84015815a00545f8929d0f12119c1168cb702ce15fc6d140158bfe5014989801480b73fbc02d8583155e148c7f7856d015a388450b405b8106) (q (ReplayFast.packedGroup 6 0x231c1c5800f0006002e0a18007800e3cb48a18f2f008e4b1c6d34007811244e47974003800e023c00780030716002c047800f000e000c4638495004a26aa003cab500190006003800d0dea3a44000803f239d000696a80070c0a003400080170056001c37a8e910022190403288c7034a0072017ce31008e43d200ec02f003a00f2017c4610a2900760178135024201cc036801d09c206aa015c007001a1bd400880d925aa1822000c00d000e0694006807f0a8e00ac27b80070dea3a4473f8b5b02a20134000407f801a1e9c003402ba5aa003400386f51d2200ac102839b082e4c82015c07f001a001c37a8705001a001c37a8e91005600ca03fc04d258e00e41e3807f010a011c80c85951f5102166e685951bcd013600680070dea3a440158e7f1f460134a6f81210103181401e407f9bd6011c80e404d801a001c37a8e91005639fc7d18b5b009a42040884033a0fe076c6cf402b801a06940034017801a001c37a8e9108d2069428a4007800e0032004c02d012d001e003803f00a60204004800f258e022c00b8ad9235601e45458ac9066a16ec1c093c124ce095484b40178132014c56f8acb042616ec00b8f050bce213488f8cfd1519005e029952301762c9c922889b0faa293c8df8a36800f00248e78b5b002e1c1435f86f3000e19a200bc0091cfe450c04d8017012a00cc088802a806702040198009239e32843758b5b1cfe15b42a38111009a30cc5664017813600248e7851509c2133c73f803300221bcc4e580850476151c963807f002e0aa4a5e80711b3e123c8a690c71bc20d94747409b806600248e7809b010239fc00883d7079e328437989cb010a151c963807f002e01c4107409b98b202646294095a7e640dc28e408180660204534408b871645f2040c03f009500ce3518009004a076c28a846715a500ae6038af48013450c00688dd082a1ecc6e18127268e160c0098ab5001e1774015810d0a1a175c0c28079009600cc04c81a7151a2b7c00491a8806701e419a8ad915161f243ea80328097299404c8a668057003455a800f11ba3a4436e801300962a3456f812700f2299c56d87c907ae00aa025c00d156a1f3446e8e910f66049c36185830026147c8a180250132022ca69804b03be17bc081903d25c202046e8903728f6026c04a8a8e8137317c61a8c05079e2bd204ac095023626645de40958b7e2462045c46715a9012e8ec8099004a10540098519199a2b54025808b0c4a011c724404b9b76012a040c5ef020640f401c404b969a1ecc20a8013001e17748a191d90a3203940828ccd27e600940088f51260a09b46418827009604540408fe520363b44091818903dd024e2c587672359024627b8150809301a402640418d3201240208476811b12840b3408b8946059a044c49f02cd02062578166800316bc0004077898a0002024c4c9000101062e680008017003c005403387ae1ffc0248404803f03fc963801f04fa46b43608031a0be155200fd2c7007e03fc029808120be160c0b3801f091a058487894b31dee00042aa86c10d8a46b438282750116138c35584b30cca09740da8077008600c401980411d8234f424f909e808311cc0208b26806717440198a9321de127c87a40778ba2081404482291eba058c019807701d63fcc7fd8487014d022ea4f851681034b1c45d4077840a174411880332039014e029807680bb2b9c0b34053810201c4a43808b07e21aa439680d111ce1b0c06580dd00ba28041da807d00a602ac3608a25011a003c15288f304a1023604583f101a201f4a4386a911ce1cb436080530b9e2efc89d84150aa9022e04593e70d7e36c2045d487177e041463e4089a0fe192c782407f80ca18c203bc8b715f201fc03b86bf137101dea4288c50d0e19a40e080a900fa01dc1558ec300a501dea4282a100521a1c33481c101121c8c2d08076811301f4686805302922cf404791f080ff2be4343807f0fe6024a03fcaf924a21a1c03e807f01d2530c3b7913b0d824c64029407f818e44ec18a807d263201fc1a091731a190206040876d290a1afc306863081034944689407d80260032001c0031b810036001800c80d314bc000404f9dee0002026c5a9000100e60a48000806700042df8b52804f11440b340218ae2059a00ec0291dd500668cb870b12121ffc3f88f8a802f407c14181cb0119004e00980171396160c00791ff0285004e0e18021002e272c2c1800f1f2a455c2f588590de61cac009807d00321b1c00e80812276085a00ec00f028613e42f5872b0cc200dc04781a9218e138c28c401980e600f40a28019068d005e01986f3139617ac42c84f9002e009c009872b003a17c42c1804d009e03cca85809a8067003c4e586f30bd6216427c8017030a1cac1e694650be2059c009802100021774286806901122d340b095470a1e47fc0da809d041e027c267800f012e2b9c01980ed03da1e7c3aa88251f32397c01c8f3f178e3cf49c38f408067022c0488595006502460628e3e811738d424f8e3a80d306ac018808b0a1d01360d983bd1b69009e1ec8c6d01f2515200bc027009a20244e586f30bd621643398583001e025ca8180691dbe005c4d586a70e0a398a034c9cb0b06003c0099503012e1bcc2f5872b10b20074339946501221f2408c835300d208b452c809b0d4e29a2048c0211396) (ReplayFast.packedGroup 6 0x15344b480d5001a017400f801d811e000200dc001017202fc2a6803700060eec0078011047203540679335223a13e427988c10c7e138c01d941680030144000800b0489000689c801b000602ec031800d0002153402e80f9004a0382000c00b0002155200dc00301760074000801a803b003c4c2401b800602ec01f800d00ba03e404c80e6801b000c05d800b00aa0274058400b80061b0406a800b017602c2005c6c1017e152400780d500d2032c001801d16360034008802300360174073809900e2019407c80f1271e00d40058235012d004605d8002801b1b040088007271e000c06a8e7f00e20032008c6c10082058400880d5019603fc0e788c0803b1b0406a8069005200ac017801d0122009a017c6c100a6035473f401d8d82001c3b5801100d2000c00e83ef01c60ddc03d80d880531b0436480eb0052020a015c6c1017e014c2a480d50196000c02e801b0176007a005d04d1bea023482940038002002c029807d016e39fc001401b86e2011a005c00b007a1774066871301ea019c01880b50932006c2d98039182a012200dc02f21ea1e0c04490ee801700f42ee80b50056002c20a92c701fe082c027801b223a019c03290ef011243d2005c0010056018c02680b500d6019c005806f005d002e01e85dd00ca01b4005406b809a003c035805c80df003c035406d8072013c0cf8036805700f42ee8b1b09ee4114015941c807b019c0288a75016a003c568809700c60134000803d024e013c58d806521de022487a806b89ea027a01ecbc7007a458a031c0bf0d820156000854e80a3000404e80510a9d005e9a480168097015433a8a6900aa00fc311804a80ab0154007871100f1015604c8055015e015433a803f0155015619a86d30dce01b4315806f186e3fac42b80550ac2499a02ac0550dce19ec0368feb231646bc11980630c5609640378c37066a1b4c42b83d7233606e4064806a80df1b4c94c406d866a1b4c2cc40558cea19cc02a803f0b3a28d202acad5281628e2028c6c1017d001e13a8006809b02f4003404184fa001a01dc271000d00d61368006806702e403a40318136023c03640298d3a1404063401d80fa0074062402789f2031a003c027011600fc003800f296648143d5808701ba0c846794003800600c2013c007240a037c3d580a50172039406e86a1005209a435f802719e603b415e866a804f52cc003c08b006600d4124803f000e00ec148802680771dac01ac7890065009e0138cf28067003c04b8035000e00ec53280af159216ec019403b801e025c01a87110116001c0258099015201cc0194035808200d404c8ad8806b01040458ade8063014c28a8077006100ce19a83d72782499c1aa8380804f0414059400b8b76034a003c0932272013404e800f0066002c03e87d9000e1774013803b00f2059470f90cb006a034407b900b045e04b4042403b801600cc026809d001e05947be4027809a027400780330016001c0b28033009a027403e85dd1efa058403790cb1d76034401d80f700a2402c0c681b9142a009c1fe400b801e013404e80330015001e007804d013a00cc0a1807d000e1f64aa783d701d2025a019c0db012601340198055000e17c40c2807d0bba035c021806681b701f402180b481af386c7bc843320110156026800f00fa01e4049809d024e4e7402a885e806701340b0809d001e4b1c01983bd0be21202049c04d013a024a019c07d016a0134037809d0bd603fc105801b223a035c94e80331ef643642b2805081af3de431a90d080a3434ca5f8e1e8067035c02d80da8007000c028401f800600ca006c01f001903e60018f04807f00fc00640f78006485a07ac0031d0d01b6001806c81e7069c00640f1800608c2077c003235503b6001901681d7457400640e98006398a073c00320fd03967c7800c81c3000c6cf40db80062ca2033c00300cd035e0018a4081ab3a4400640d380062202068c00327e503360018f7081974d1c00640c790b20032062cdad0019030e4e5800c81833d4400640bf8e06003205ec701001902e637a800c816f1bcc00640b580060fd2059c003066102c60018204815f000c54540ad8006283a055c003151d02a60018a8c814f000c52c40a5a35a0032050c003145102762c1800c81371e9c00640138026285204ac05b2179004e009809500062a145588c2f14bd02560078097000600340098abb150a2ac40f381a080270034009808517d6003c5c983350fb24592042c003001a2a14042803f015a297c0168ab2811f06940064085801e025c55b8a5f00060014542404190120032018c0410109000e00680311fde000c2c3408b87360032018c0010061021e01482e110bd00c6006808f24fa0e2c463870510121b0435f83e3010e00c421191e30c361554434860b167e165a018c00d0e0a1b041948031001a0f8c38286bf0d82231c1c5808f24fa155430d8b3f0c16217a043c00d011e2ad404392a5065639fa043c00d011e2ad464787050d82231c1c5828519e502169af851480ff289c11a8a6480e72b2c2dd8ade80cb16fc2d98ad080a3123c00e921d02a10136384800c808f003401f8514807b05643e9911f0dd21c6c2d885bf007100ae034807700a201dc02440198da6006200ec1511a562c6a00bc307100a1f1c810910e800700341c580032072021c0f84003956a))) (q (ReplayFast.packedGroup 4 0x1601f8003801e000c00580110002004c006800f012e0014003822d24e2289c52f83071bd23d345068043041d001e3c4800a800b002c009800d001e001c000809722d20014aa740078016003c04b8249018245a42b69095000d004e005800f012e017c5344011812e017c536400d8002003c0059503012e052c053400b8002003ca818097001a02bc00580a10e1608d47a480a68017000400680110016003ca818097014e004c107888926ce24249138044801b0034008800b0006003c04b8013041e019c29240138086002a006c001001a002c001800f2a06025c009820f077a006400b8ad9262229b200bc005234a1c2c8c5807f002d006651a8a3d005a289a009c097121201fc002801914790046000800d0016000c0079503012e0044009801b000a299200dc01b14ba0f5c99b80611459006e0008005234a297c8c880212111004e5368ad900c24c4451e401183b602ba006c003001e025c5718a6915aa00b4055400b801e002c0018007012e04b40068ad9015e0164532400d800e04b404a400b943e000c51180ad001e025c0028a0c800f000400940038002030c03e858680030074003800101720354008800f0016000c28a88a504b64dfc5bc8080800f0004007801100360a3400680070065003600080b9017e003c008801b051a) (q (ReplayFast.packedGroup 2 0x404b800b066a000c029800515b202bc077804b04c24d047d28c4b045a0c0444d88a104aa1f5440282830f9210140b0812713b2077c0d5815900ae3094107400b800a2994005800114bd002e02d8003012e003415480f30006025c369800b232e028c531400d812e0054513400b80a629b2003c08f0005) (ReplayFast.packedGroup 1 0x78005000e00040018ad300a600040ed8ada80070004569800114ce002c00480028017000456f40038002001c05440018132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36923 : (runProg 6 (evenMask 217) (s36923,get4 s36923 0) p36923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h52 h54 h61 h64 h76 h84 h91 h100 h104 h107 h110 h116 h117 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36923 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7431,(R u1 Z4 1)⟩,⟨(R Z805 u76 76),Z4704,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1614,(R Z5501 u91 91),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,Z7606,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z4826 u12 12) u76 76) u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1768,(R Z5682 u100 100),Z1768,Z1768⟩,⟨Z2850,Z6924,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4046 u12 12) u76 76),Z7799,(R u71 Z368 71)⟩,⟨Z1182,(R Z4992 u100 100),Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z5962,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3107,Z7073,Z3107,Z3107⟩⟩,⟨⟨Z650,(R Z4368 u91 91),Z650,Z650⟩,⟨(R Z1363 u28 28),(R Z5358 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6638,Z2259,Z2259⟩,⟨Z3428,(R Z7253 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,Z7478,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R Z4749 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1656 u128 128),(R Z5531 u100 100),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6842 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z288,Z3886,Z7654,Z288⟩,⟨(R u117 Z1062 117),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1822,(R Z5706 u100 100),Z1822,Z1822⟩,⟨Z2876,Z6953,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z430 65),Z4119,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),Z5200,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2083,Z6077,Z2083,Z2083⟩,⟨Z3255,Z7109,Z3255,Z3255⟩⟩,⟨⟨Z686,Z4431,Z686,Z686⟩,⟨Z1476,Z5403,Z1476,Z1476⟩,⟨Z2332,Z6732,Z2332,Z2332⟩,⟨Z3473,Z7295,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7527 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R (R Z4786 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1700 65),(R Z5593 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u116 116),Z6868,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3994 u12 12) u76 76),Z7712,(R u7 Z315 7)⟩,⟨Z1105,(R (R Z4878 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u117 Z1900 117),Z5773,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2956 121),Z7001,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4259,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1271 121),(R Z5253 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),Z6326,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3326,Z7149,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),Z4559,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1541 126),(R (R Z5431 u91 91) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2418 43),Z6756,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3530,Z7326,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,(R Z7578 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R (R Z4805 u12 12) u76 76) u91 91),Z943,Z943⟩,⟨Z1743,Z5652,Z1743,Z1743⟩,⟨(R u117 Z2757 117),Z6895,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4020 u12 12) u76 76),(R Z7753 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R (R Z4901 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1963 104),Z5836,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3020 57),Z7041,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,(R Z4316 u91 91),Z615,Z615⟩,⟨Z1326,Z5306,Z1326,Z1326⟩,⟨(R u43 Z2202 43),Z6470,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3376,Z7196,Z3376,Z3376⟩⟩,⟨⟨Z761,Z4654,Z761,Z761⟩,⟨Z1577,(R Z5465 u91 91),Z1577,Z1577⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6784,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3574,Z7371,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3627,(R Z7444 u28 28),(R u1 Z13 1)⟩,⟨(R Z809 u76 76),(R (R Z4734 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1633,(R Z5509 u100 100),Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z6818,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3873,Z7617,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4831 u12 12) u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u43 Z1776 43),(R Z5687 u100 100),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u117 Z2854 117),Z6931,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4060,Z7819,(R u1 Z389 1)⟩,⟨Z1202,(R Z4997 u100 100),Z1202,Z1202⟩,⟨(R u104 Z2059 104),Z5998,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7078,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z654,(R Z4375 u100 100),Z654,Z654⟩,⟨(R u84 Z1435 84),Z5367,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6714,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3446,Z7261,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,Z7495,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z4771 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z5571,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2623 52),Z6848,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z293,(R (R Z3973 u12 12) u76 76),Z7667,Z293⟩,⟨Z1076,(R (R Z4851 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u52 Z1832 52),Z5715,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u104 Z2914 104),Z6965,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z447,Z4203,Z447,Z447⟩,⟨(R u84 Z1225 84),(R Z5209 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6202,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7121,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z695,Z4450,Z695,Z695⟩,⟨Z1487,Z5409,Z1487,Z1487⟩,⟨(R (R Z2342 u110 110) u125 125),Z6741,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3500,Z7300,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,Z7535,(R u65 Z63 65)⟩,⟨(R u84 Z903 84),(R (R Z4791 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,Z5612,Z1712,Z1712⟩,⟨(R u52 Z2668 52),Z6880,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3999 u12 12) u76 76),(R Z7733 u28 28),(R u71 Z319 71)⟩,⟨Z1116,(R (R Z4883 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u117 Z1911 117),Z5780,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2963 121),Z7009,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4267 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1288,Z5272,Z1288,Z1288⟩,⟨Z2166,Z6377,Z2166,Z2166⟩,⟨Z3337,Z7162,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),Z4583,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1546 126),(R Z5437 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2435,Z6761,Z2435,Z2435⟩,⟨Z3545,Z7335,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R Z7588 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u91 91),(R (R (R Z4810 u12 12) u76 76) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1756,(R Z5658 u100 100),Z1756,Z1756⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6901,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4026 u12 12) u76 76),Z7769,(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z4932,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z5842,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7054,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z625,(R Z4332 u91 91),Z625,Z625⟩,⟨Z1337,(R Z5319 u91 91),Z1337,Z1337⟩,⟨(R u43 Z2209 43),(R Z6538 u28 28),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z778,Z4671,Z778,Z778⟩,⟨Z1583,(R Z5471 u91 91),Z1583,Z1583⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6789,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3591,Z7387,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7455,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,Z5516,Z1638,Z1638⟩,⟨(R u52 Z2563 52),Z6825,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z247,Z3877,Z7627,Z247⟩,⟨Z1044,(R (R Z4836 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1788,(R Z5693 u100 100),Z1788,Z1788⟩,⟨Z2860,Z6938,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z405 1),Z4084,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1209 84),Z5042,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2072 104),Z6014,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3211,Z7086,Z3211,Z3211⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4411,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,Z5380,Z1461,Z1461⟩,⟨Z2295,Z6719,Z2295,Z2295⟩,⟨Z3452,Z7272,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7505,Z35⟩,⟨Z873,(R (R Z4776 u12 12) u76 76),Z873,Z873⟩,⟨(R u1 Z1672 1),Z5578,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z6853,Z2652,Z2652⟩⟩,⟨⟨Z297,(R (R Z3982 u12 12) u76 76),Z7675,Z297⟩,⟨Z1088,(R (R Z4861 u12 12) u76 76),Z1088,Z1088⟩,⟨(R Z1840 u40 40),Z5738,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u57 Z2946 57),Z6975,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4234,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1232,Z5222,Z1232,Z1232⟩,⟨(R u121 Z2117 121),Z6262,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z7131 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z703 u110 110),Z4467,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1497 u125 125),Z5416,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2401,Z6748,Z2401,Z2401⟩,⟨Z3506,Z7309,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7548,(R u65 Z67 65)⟩,⟨Z909,(R (R Z4796 u12 12) u76 76),Z909,Z909⟩,⟨Z1723,Z5637,Z1723,Z1723⟩,⟨(R u52 Z2674 52),Z6887,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7738 u28 28),(R u71 Z324 71)⟩,⟨(R Z1126 u118 118),(R (R Z4888 u12 12) u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1931,Z5817,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7018,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4291,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1312 u28 28),Z5290,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2185 u110 110),Z6418,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z740 71),Z4624,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1557,(R (R Z5444 u91 91) u100 100),Z1557,Z1557⟩,⟨(R Z2448 u107 107),Z6770,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3550,(R Z7343 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3839,(R Z7593 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1001 84),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1760 u100 100),(R Z5664 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6911,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4031 u12 12) u76 76),Z7776,(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z4947,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7059,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z632,(R Z4344 u91 91),Z632,Z632⟩,⟨Z1352,(R Z5340 u100 100),Z1352,Z1352⟩,⟨(R u43 Z2244 43),(R Z6553 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3412,Z7227,Z3412,Z3412⟩⟩,⟨⟨(R Z783 u12 12),Z4683,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1595,(R Z5485 u91 91),Z1595,Z1595⟩,⟨(R u104 Z2498 104),Z6800,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3596,Z7407,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7468,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z4744 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1646,(R Z5526 u100 100),Z1646,Z1646⟩,⟨Z2596,Z6835,Z2596,Z2596⟩⟩,⟨⟨Z269,Z3881,Z7642,Z269⟩,⟨Z1051,(R (R (R Z4841 u12 12) u76 76) u100 100),Z1051,Z1051⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5699 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u117 Z2865 117),Z6943,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4100,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1215 84),Z5050,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6054,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7100,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z680,Z4420,Z680,Z680⟩,⟨(R (R Z1471 u30 30) u61 61),Z5394,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6725,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3469,Z7282,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z7514,(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R (R Z4781 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5587 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6860,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3988 u12 12) u76 76),Z7699,(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4866 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1893,Z5766,Z1893,Z1893⟩,⟨(R u121 Z2951 121),Z6986,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z483,Z4248,Z483,Z483⟩,⟨(R u57 Z1248 57),Z5246,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u107 107),Z6318,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3321,Z7138,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R Z4510 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1533 126),(R Z5425 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u43 Z2406 43),Z6752,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3522,Z7316,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,Z7567,(R u65 Z71 65)⟩,⟨Z932,(R (R (R Z4800 u12 12) u76 76) u91 91),Z932,Z932⟩,⟨Z1734,Z5644,Z1734,Z1734⟩,⟨(R u52 Z2683 52),(R Z6891 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4011 u12 12) u76 76),(R Z7745 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R (R Z4893 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5825,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7026,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z599,Z4307,Z599,Z599⟩,⟨Z1319,Z5298,Z1319,Z1319⟩,⟨(R u43 Z2194 43),Z6446,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3359,Z7185,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),Z4648,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1564,(R (R Z5449 u91 91) u100 100),Z1564,Z1564⟩,⟨(R Z2452 u107 107),Z6775,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3568,(R Z7356 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3858,Z7599,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),(R (R Z4821 u12 12) u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1764 u100 100),(R Z5669 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2833,Z6920,Z2833,Z2833⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4040 u12 12) u76 76),Z7783,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1171 71),(R Z4967 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5867,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7064,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z644,(R Z4359 u91 91),Z644,Z644⟩,⟨Z1359,(R Z5353 u100 100),Z1359,Z1359⟩,⟨(R u43 Z2250 43),Z6601,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3422,(R Z7248 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z798,Z4691,Z798,Z798⟩,⟨Z1603,(R Z5494 u91 91),Z1603,Z1603⟩,⟨(R u57 Z2515 57),(R Z6808 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,Z7417,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7437,(R u1 Z5 1)⟩,⟨(R Z806 u76 76),Z4708,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5502 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6814,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,Z7612,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4827 u12 12) u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u43 Z1770 43),(R Z5684 u100 100),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R Z2851 u53 53),Z6925,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4047 u12 12) u76 76),Z7800,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1184,(R Z4994 u100 100),Z1184,Z1184⟩,⟨(R u71 Z2022 71),Z5974,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7074,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z651,Z4371,Z651,Z651⟩,⟨(R Z1364 u28 28),(R Z5360 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,Z6650,Z2280,Z2280⟩,⟨Z3441,(R Z7254 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,Z7489,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z4750 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1657 u128 128),Z5544,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2613,(R Z6844 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z289,Z3907,Z7657,Z289⟩,⟨(R u117 Z1064 117),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u52 Z1826 52),(R Z5707 u100 100),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2878,Z6959,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),Z4191,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,Z5202,Z1222,Z1222⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6122,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3256,Z7112,Z3256,Z3256⟩⟩,⟨⟨Z689,Z4439,Z689,Z689⟩,⟨Z1478,Z5405,Z1478,Z1478⟩,⟨Z2334,Z6733,Z2334,Z2334⟩,⟨Z3489,Z7296,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7531,(R u1 Z44 1)⟩,⟨Z897,(R (R (R Z4787 u12 12) u76 76) u100 100),Z897,Z897⟩,⟨(R u65 Z1701 65),(R Z5596 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u116 116),Z6871,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3995 u12 12) u76 76),Z7714,(R u7 Z316 7)⟩,⟨Z1107,(R (R Z4880 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u117 Z1903 117),Z5774,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2957 121),Z7002,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4263,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5256 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),(R Z6362 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3331,Z7152,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z720 7),Z4560,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1542 126),(R Z5433 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,Z6757,Z2429,Z2429⟩,⟨Z3531,Z7332,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,Z7582,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1744,(R Z5655 u100 100),Z1744,Z1744⟩,⟨(R u117 Z2758 117),Z6897,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4022 u12 12) u76 76),(R Z7756 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R (R Z4902 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5837,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7044,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z620,(R Z4319 u91 91),Z620,Z620⟩,⟨Z1328,Z5310,Z1328,Z1328⟩,⟨(R u43 Z2206 43),Z6478,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3378,Z7203,Z3378,Z3378⟩⟩,⟨⟨Z772,Z4663,Z772,Z772⟩,⟨Z1578,(R Z5466 u91 91),Z1578,Z1578⟩,⟨(R (R Z2477 u46 46) u64 64),Z6785,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3575,Z7377,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z7446 u28 28),(R u1 Z14 1)⟩,⟨(R Z810 u76 76),(R (R Z4735 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1634,Z5511,Z1634,Z1634⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6820,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,Z7619,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R (R Z4832 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1777,(R Z5688 u100 100),Z1777,Z1777⟩,⟨(R u117 Z2855 117),Z6932,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4064 u91 91),Z7827,(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R Z5000 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2064 104),Z6002,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7083,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z657,Z4383,Z657,Z657⟩,⟨(R u84 Z1438 84),Z5368,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6715,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3447,Z7262,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7497,(R u65 Z32 65)⟩,⟨Z859,(R (R (R Z4772 u12 12) u76 76) u100 100),Z859,Z859⟩,⟨(R u1 Z1666 1),Z5572,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,Z6849,Z2626,Z2626⟩⟩,⟨⟨Z294,(R (R Z3974 u12 12) u76 76),Z7669,Z294⟩,⟨Z1077,(R (R Z4857 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1833,Z5716,Z1833,Z1833⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6970,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z458,(R Z4207 u100 100),Z458,Z458⟩,⟨(R u84 Z1226 84),(R (R Z5210 u91 91) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6206,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7122,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z700 u110 110),Z4452,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1490,Z5410,Z1490,Z1490⟩,⟨(R (R Z2344 u110 110) u125 125),Z6742,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3501,Z7301,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7540,(R u65 Z64 65)⟩,⟨(R u84 Z904 84),(R (R Z4792 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1713,Z5616,Z1713,Z1713⟩,⟨(R u52 Z2669 52),Z6884,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4000 u12 12) u76 76),(R Z7734 u28 28),(R u71 Z320 71)⟩,⟨Z1119,(R (R Z4884 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u117 Z1914 117),Z5781,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7010,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z493,Z4282,Z493,Z493⟩,⟨Z1296,Z5274,Z1296,Z1296⟩,⟨Z2171,Z6386,Z2171,Z2171⟩,⟨Z3339,Z7173,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z733 71),Z4584,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1547,(R Z5438 u91 91),Z1547,Z1547⟩,⟨Z2437,Z6763,Z2437,Z2437⟩,⟨Z3546,Z7336,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R Z7589 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1757,(R Z5660 u100 100),Z1757,Z1757⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6902,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4027 u12 12) u76 76),Z7770,(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z4940 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z5851,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z7055,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z628,(R Z4339 u91 91),Z628,Z628⟩,⟨Z1338,(R Z5324 u91 91),Z1338,Z1338⟩,⟨(R u43 Z2210 43),(R Z6542 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3386,Z7220,Z3386,Z3386⟩⟩,⟨⟨(R Z779 u12 12),Z4672,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1588,(R Z5472 u91 91),Z1588,Z1588⟩,⟨(R u104 Z2485 104),Z6790,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3593,Z7403,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7461,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R Z4740 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,Z5519,Z1640,Z1640⟩,⟨(R u52 Z2564 52),Z6826,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨Z261,Z3878,Z7634,Z261⟩,⟨(R Z1046 u53 53),(R (R Z4837 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5695 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2862 117),Z6939,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4091,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,Z5044,Z1210,Z1210⟩,⟨(R u104 Z2076 104),Z6029,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3230,Z7089,Z3230,Z3230⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4415,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1464,Z5381,Z1464,Z1464⟩,⟨Z2308,(R Z6721 u28 28),Z2308,Z2308⟩,⟨Z3454,Z7274,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7506,(R u1 Z36 1)⟩,⟨Z881,(R (R Z4777 u12 12) u76 76),Z881,Z881⟩,⟨(R u1 Z1678 1),Z5580,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2655,Z6856,Z2655,Z2655⟩⟩,⟨⟨Z298,(R (R Z3983 u12 12) u76 76),Z7677,Z298⟩,⟨(R Z1097 u30 30),(R (R Z4862 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1871,Z5740,Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z472,Z4243,Z472,Z472⟩,⟨Z1235,Z5233,Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6266,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7133 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z704 u110 110),(R Z4473 u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1498 u125 125),(R (R Z5419 u91 91) u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u43 Z2402 43),Z6749,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3517,(R Z7310 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z7549,(R u65 Z68 65)⟩,⟨Z915,(R (R Z4797 u12 12) u76 76),Z915,Z915⟩,⟨Z1724,Z5640,Z1724,Z1724⟩,⟨(R u52 Z2677 52),Z6888,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4006 u12 12) u76 76),(R Z7741 u28 28),(R u71 Z325 71)⟩,⟨(R Z1127 u118 118),(R (R Z4889 u12 12) u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5820,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7021,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4294,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5291,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2186,Z6422,Z2186,Z2186⟩,⟨Z3353,Z7181,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z4637,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1558,(R (R Z5446 u91 91) u100 100),Z1558,Z1558⟩,⟨(R Z2449 u107 107),Z6771,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3563,Z7346,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3840,(R Z7594 u28 28),(R Z163 u12 12)⟩,⟨(R u84 Z1002 84),(R (R Z4818 u12 12) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1761 u100 100),(R Z5665 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2825,Z6913,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4032 u12 12) u76 76),Z7778,(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z4949,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5860,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3045 121),Z7060,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z635,(R Z4347 u91 91),Z635,Z635⟩,⟨Z1353,Z5344,Z1353,Z1353⟩,⟨(R u43 Z2245 43),(R Z6554 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3413,Z7232,Z3413,Z3413⟩⟩,⟨⟨Z787,Z4686,Z787,Z787⟩,⟨(R Z1600 u91 91),(R Z5486 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6802,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3606,Z7408,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,Z7470,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z4745 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,(R Z5527 u100 100),Z1649,Z1649⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6839 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z270,Z3882,(R Z7646 u28 28),Z270⟩,⟨(R u117 Z1053 117),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1817 u107 107),(R Z5700 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2866 117),Z6947,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4102,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1217,Z5055,Z1217,Z1217⟩,⟨(R u104 Z2080 104),(R Z6062 u28 28),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7101,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z681,(R Z4422 u100 100),Z681,Z681⟩,⟨(R (R Z1472 u30 30) u61 61),Z5395,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6727,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3470,Z7287,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7516,(R u1 Z40 1)⟩,⟨(R Z888 u20 20),(R (R Z4782 u12 12) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5588 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),Z6863,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z3990 u12 12) u76 76) u91 91),Z7701,(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4867 u12 12) u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1894 u53 53),Z5769,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2952 121),(R Z6994 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z485,Z4251,Z485,Z485⟩,⟨(R u57 Z1250 57),(R Z5248 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2136,Z6321,Z2136,Z2136⟩,⟨Z3322,Z7139,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),Z4516,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1535 126),(R Z5426 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 Z2407 43),Z6753,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3524,Z7320,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3795,(R Z7568 u28 28),Z87⟩,⟨(R Z938 u20 20),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1735,Z5645,Z1735,Z1735⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6892,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4012 u12 12) u76 76),(R Z7748 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R (R Z4895 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1951 104),Z5826,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7031,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z602,Z4308,Z602,Z602⟩,⟨Z1320,Z5301,Z1320,Z1320⟩,⟨(R u43 Z2196 43),Z6462,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3372,Z7190,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),Z4650,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1565,(R (R Z5451 u91 91) u100 100),Z1565,Z1565⟩,⟨(R Z2453 u107 107),Z6776,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3569,Z7364,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3859,Z7601,(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),(R (R Z4823 u12 12) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1765,(R Z5670 u100 100),Z1765,Z1765⟩,⟨Z2842,Z6921,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4042 u12 12) u76 76),Z7786,(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z4977,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z5954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z7068,Z3071,Z3071⟩⟩,⟨⟨Z646,(R Z4363 u91 91),Z646,Z646⟩,⟨Z1360,(R Z5355 u100 100),Z1360,Z1360⟩,⟨Z2253,Z6602,Z2253,Z2253⟩,⟨Z3424,(R Z7249 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z799,Z4698,Z799,Z799⟩,⟨(R Z1604 u91 91),(R Z5496 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2521 57),Z6809,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,Z7420,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,Z7438,(R u1 Z6 1)⟩,⟨(R Z807 u76 76),Z4724,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5507 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6815,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,Z7614,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4828 u12 12) u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1771,(R Z5685 u100 100),Z1771,Z1771⟩,⟨(R u117 Z2852 117),Z6926,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4048 u12 12) u76 76),Z7802,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1196,(R Z4995 u100 100),Z1196,Z1196⟩,⟨(R u71 Z2023 71),Z5982,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7075,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z652,Z4372,Z652,Z652⟩,⟨(R Z1366 u28 28),(R Z5361 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6662,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3443,Z7258,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,(R Z7491 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R (R Z4768 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1658 u128 128),Z5550,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u52 Z2619 52),(R Z6845 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z290,(R Z3914 u91 91),Z7660,Z290⟩,⟨(R u117 Z1067 117),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1827,Z5710,Z1827,Z1827⟩,⟨(R u52 Z2885 52),(R Z6961 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z436,(R Z4195 u91 91),Z436,Z436⟩,⟨Z1223,Z5203,Z1223,Z1223⟩,⟨(R u57 Z2089 57),Z6138,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3257,(R Z7118 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z690,Z4443,Z690,Z690⟩,⟨Z1481,Z5406,Z1481,Z1481⟩,⟨Z2336,Z6735,Z2336,Z2336⟩,⟨Z3491,Z7298,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,Z7532,(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R (R Z4788 u12 12) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),(R Z5597 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6873,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3996 u12 12) u76 76),Z7719,(R u7 Z317 7)⟩,⟨Z1110,(R (R Z4881 u12 12) u76 76),Z1110,Z1110⟩,⟨(R u117 Z1905 117),Z5776,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2961 121),Z7003,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4265 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1280 121),(R Z5257 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),Z6370,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3333,Z7154,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),Z4562,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),(R Z5435 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2430,Z6758,Z2430,Z2430⟩,⟨Z3533,(R Z7333 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,Z7584,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1746,(R Z5656 u100 100),Z1746,Z1746⟩,⟨(R u117 Z2761 117),Z6898,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z334,(R (R Z4023 u12 12) u76 76),(R Z7758 u28 28),Z334⟩,⟨(R u7 Z1145 7),(R (R Z4903 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z5838,Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z7046,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,(R (R Z4323 u91 91) u100 100),Z621,Z621⟩,⟨Z1331,Z5311,Z1331,Z1331⟩,⟨(R u43 Z2207 43),Z6509,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3382,Z7209,Z3382,Z3382⟩⟩,⟨⟨Z773,Z4666,Z773,Z773⟩,⟨Z1581,(R Z5467 u91 91),Z1581,Z1581⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6786,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3579,Z7379,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7447 u28 28),(R u1 Z15 1)⟩,⟨Z811,(R (R (R Z4736 u12 12) u76 76) u91 91),Z811,Z811⟩,⟨Z1635,Z5514,Z1635,Z1635⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6822,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,Z7620,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,(R (R Z4833 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u43 Z1779 43),(R Z5691 u100 100),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2856,Z6934,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z398 1),Z4067,Z7829,(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R Z5001 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2070 104),Z6005,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3206 126),Z7084,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,Z4399,Z663,Z663⟩,⟨(R (R Z1443 u76 76) u91 91),Z5375,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6716,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3449,Z7265,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7501,(R u65 Z33 65)⟩,⟨Z864,(R (R Z4773 u12 12) u76 76),Z864,Z864⟩,⟨(R u1 Z1668 1),Z5574,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,Z6850,Z2632,Z2632⟩⟩,⟨⟨Z295,(R (R Z3975 u12 12) u76 76),Z7672,Z295⟩,⟨Z1079,(R (R Z4858 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u52 Z1834 52),Z5729,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2940 57),Z6971,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,Z4227,Z459,Z459⟩,⟨(R u84 Z1227 84),(R Z5214 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2100 57),Z6210,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7129 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z701 u110 110),Z4459,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1495 u125 125),Z5411,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6744,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3503,Z7303,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7543,(R u65 Z65 65)⟩,⟨(R u84 Z905 84),(R (R Z4793 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1717,Z5626,Z1717,Z1717⟩,⟨(R u52 Z2671 52),Z6885,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4001 u12 12) u76 76) u100 100),(R Z7735 u28 28),(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),(R (R Z4886 u12 12) u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1919,Z5786,Z1919,Z1919⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7012,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u43 Z512 43),Z4283,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5275,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2177,(R Z6409 u28 28),Z2177,Z2177⟩,⟨Z3341,Z7176,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z736 71),Z4587,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,(R Z5441 u91 91),Z1553,Z1553⟩,⟨Z2441,Z6764,Z2441,Z2441⟩,⟨Z3547,Z7337,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1758,(R Z5661 u100 100),Z1758,Z1758⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6905,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4028 u12 12) u76 76),Z7772,(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z4944,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z5852,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7056,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z629,(R Z4340 u91 91),Z629,Z629⟩,⟨Z1339,Z5332,Z1339,Z1339⟩,⟨Z2242,(R Z6545 u28 28),Z2242,Z2242⟩,⟨Z3388,Z7221,Z3388,Z3388⟩⟩,⟨⟨(R Z780 u12 12),Z4674,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1589,(R Z5481 u91 91),Z1589,Z1589⟩,⟨Z2487,Z6794,Z2487,Z2487⟩,⟨Z3594,Z7404,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7462,(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R (R Z4741 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1643,(R Z5522 u100 100),Z1643,Z1643⟩,⟨(R u52 Z2576 52),Z6832,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z267,Z3879,Z7636,Z267⟩,⟨(R Z1047 u53 53),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1814 u100 100),(R Z5696 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2863 117),Z6940,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4095,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1212,Z5046,Z1212,Z1212⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6030,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3231,Z7095,Z3231,Z3231⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4416,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5391,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z6722,Z2310,Z2310⟩,⟨Z3456,Z7275,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z7511,(R u1 Z37 1)⟩,⟨Z882,(R (R Z4778 u12 12) u76 76),Z882,Z882⟩,⟨Z1680,Z5585,Z1680,Z1680⟩,⟨Z2656,Z6857,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3984 u12 12) u76 76),(R Z7691 u28 28),(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4863 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1873,Z5741,Z1873,Z1873⟩,⟨(R (R u57 Z2948 57) u61 61),Z6981,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z473,Z4246,Z473,Z473⟩,⟨(R u57 Z1239 57),Z5234,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6269,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7136 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4492 u100 100),Z705,Z705⟩,⟨(R Z1499 u125 125),(R Z5421 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2403,Z6750,Z2403,Z2403⟩,⟨Z3519,Z7313,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7553,(R u65 Z69 65)⟩,⟨Z917,(R (R Z4798 u12 12) u76 76),Z917,Z917⟩,⟨Z1726,Z5641,Z1726,Z1726⟩,⟨(R u52 Z2678 52),Z6889,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4008 u12 12) u76 76),(R Z7742 u28 28),(R u71 Z326 71)⟩,⟨(R Z1128 u118 118),(R (R Z4891 u12 12) u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5821,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7023,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4303,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1315,Z5296,Z1315,Z1315⟩,⟨(R Z2187 u110 110),Z6425,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3355,Z7182,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4643,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1559,(R (R Z5447 u91 91) u100 100),Z1559,Z1559⟩,⟨(R Z2450 u107 107),Z6772,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3564,Z7347,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3841,(R Z7596 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R (R Z4819 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1762 u100 100),(R Z5666 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2830,Z6918,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4038 u12 12) u76 76),Z7779,(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z4954 u91 91) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5861,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3046 121),Z7061,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,(R Z4350 u91 91),Z638,Z638⟩,⟨Z1355,Z5346,Z1355,Z1355⟩,⟨(R u43 Z2247 43),Z6577,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3415,Z7242,Z3415,Z3415⟩⟩,⟨⟨Z788,Z4687,Z788,Z788⟩,⟨(R Z1601 u91 91),(R Z5492 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2507,Z6803,Z2507,Z2507⟩,⟨Z3608,(R Z7413 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7471,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z4746 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1654 u128 128),(R Z5529 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6840 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z272,Z3883,Z7652,Z272⟩,⟨(R u117 Z1056 117),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1820,(R Z5701 u100 100),Z1820,Z1820⟩,⟨Z2868,Z6948,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z427 65),Z4115,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R Z5196 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6073,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7107,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z683,(R Z4423 u100 100),Z683,Z683⟩,⟨(R Z1473 u61 61),Z5397,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6728,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3471,Z7293,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7518,(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R (R Z4783 u12 12) u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),(R Z5590 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2661 u116 116),Z6865,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z3991 u12 12) u76 76) u91 91),Z7705,(R u7 Z309 7)⟩,⟨Z1103,(R (R Z4876 u12 12) u76 76),Z1103,Z1103⟩,⟨(R Z1897 u53 53),Z5771,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2953 121),(R Z6995 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z486,(R Z4255 u91 91),Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5250 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z6322,Z2151,Z2151⟩,⟨Z3323,Z7145,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4547,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1536 126),(R Z5428 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u43 Z2412 43),(R Z6754 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3527,(R Z7322 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z7571,Z88⟩,⟨(R Z940 u20 20),(R (R (R Z4802 u12 12) u76 76) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1736,Z5646,Z1736,Z1736⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6893,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4018 u12 12) u76 76),(R Z7750 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R (R Z4896 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1954 104),Z5827,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3018,Z7037,Z3018,Z3018⟩⟩,⟨⟨Z609,Z4311,Z609,Z609⟩,⟨Z1322,Z5304,Z1322,Z1322⟩,⟨(R u43 Z2198 43),Z6466,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),Z4651,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,(R (R Z5452 u91 91) u100 100),Z1566,Z1566⟩,⟨Z2454,Z6779,Z2454,Z2454⟩,⟨Z3570,Z7367,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3860,Z7604,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1013 84),(R (R Z4824 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1766,(R Z5680 u100 100),Z1766,Z1766⟩,⟨(R Z2848 u53 53),(R Z6922 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4043 u12 12) u76 76),Z7791,(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z4979 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),Z5958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u52 Z3079 52),Z7070,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z647,(R Z4364 u91 91),Z647,Z647⟩,⟨Z1361,(R Z5356 u100 100),Z1361,Z1361⟩,⟨Z2254,Z6606,Z2254,Z2254⟩,⟨Z3425,(R Z7250 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z800,Z4700,Z800,Z800⟩,⟨(R Z1605 u91 91),(R Z5498 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2535 121),Z6810,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,Z7427,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7441,(R u1 Z7 1)⟩,⟨Z808,Z4727,Z808,Z808⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5508 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6817,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,Z7615,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4830 u12 12) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u43 Z1773 43),(R Z5686 u100 100),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u117 Z2853 117),Z6928,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z387,Z4059,Z7812,Z387⟩,⟨Z1197,(R Z4996 u100 100),Z1197,Z1197⟩,⟨(R u104 Z2058 104),(R Z5990 u28 28),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z3120 u128 128),Z7076,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z653,(R Z4374 u100 100),Z653,Z653⟩,⟨(R u84 Z1431 84),(R Z5362 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6713,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3445,Z7259,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,Z7494,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5560,Z1659,Z1659⟩,⟨(R u52 Z2620 52),(R Z6847 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z291,Z3955,Z7661,Z291⟩,⟨Z1070,(R (R Z4849 u12 12) u76 76),Z1070,Z1070⟩,⟨(R u52 Z1828 52),Z5712,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6964,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z440,Z4199,Z440,Z440⟩,⟨Z1224,(R Z5208 u91 91),Z1224,Z1224⟩,⟨(R u57 Z2091 57),Z6146,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7119,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z692,Z4447,Z692,Z692⟩,⟨Z1485,Z5407,Z1485,Z1485⟩,⟨Z2339,(R Z6738 u28 28),Z2339,Z2339⟩,⟨Z3498,Z7299,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z7533,(R u65 Z62 65)⟩,⟨(R u84 Z902 84),(R (R Z4789 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1704 65),Z5610,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2667 52),Z6878,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3998 u12 12) u76 76),Z7722,(R u71 Z318 71)⟩,⟨Z1114,(R (R Z4882 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u117 Z1909 117),Z5777,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2962 121),Z7005,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z491,(R Z4266 u100 100),Z491,Z491⟩,⟨(R Z1282 u91 91),Z5271,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2164,Z6374,Z2164,Z2164⟩,⟨Z3335,Z7155,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),Z4567,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1545 126),(R Z5436 u91 91),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2431,Z6760,Z2431,Z2431⟩,⟨Z3534,Z7334,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,Z7587,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1755,(R Z5657 u100 100),Z1755,Z1755⟩,⟨(R u117 Z2764 117),Z6900,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4024 u12 12) u76 76),(R Z7763 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z4925 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z5840,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z7047,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z623,(R Z4328 u91 91),Z623,Z623⟩,⟨Z1336,(R (R Z5315 u91 91) u100 100),Z1336,Z1336⟩,⟨(R u43 Z2208 43),Z6510,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3384,Z7211,Z3384,Z3384⟩⟩,⟨⟨Z774,Z4667,Z774,Z774⟩,⟨Z1582,(R Z5470 u91 91),Z1582,Z1582⟩,⟨(R (R Z2479 u40 40) u64 64),Z6787,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3589,Z7385,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,Z7454,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z4738 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,Z5515,Z1637,Z1637⟩,⟨Z2560,Z6823,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3876,Z7622,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1028,(R (R Z4835 u12 12) u76 76),Z1028,Z1028⟩,⟨(R u43 Z1782 43),(R Z5692 u100 100),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2859,Z6937,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z402 1),Z4071,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1207 u20 20),Z5011,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2071 104),Z6006,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z7085 u28 28),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4404,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1447,Z5376,Z1447,Z1447⟩,⟨(R (R Z2294 u76 76) u100 100),Z6717,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3451,Z7266,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7503,(R u65 Z34 65)⟩,⟨Z869,(R (R Z4774 u12 12) u76 76),Z869,Z869⟩,⟨(R u1 Z1669 1),Z5576,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2651,Z6852,Z2651,Z2651⟩⟩,⟨⟨Z296,(R (R Z3976 u12 12) u76 76),Z7674,Z296⟩,⟨Z1082,(R (R Z4860 u12 12) u76 76),Z1082,Z1082⟩,⟨(R u52 Z1838 52),Z5737,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2941 57),Z6973,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4231,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1228,(R Z5221 u91 91),Z1228,Z1228⟩,⟨(R u121 Z2115 121),Z6245,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3263 u125 125),(R Z7130 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z702 u110 110),Z4464,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1496 u125 125),Z5415,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6745,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3505,Z7308,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7546,(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R (R Z4794 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1718,Z5630,Z1718,Z1718⟩,⟨(R u52 Z2672 52),Z6886,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7737 u28 28),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),(R (R Z4887 u12 12) u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1924,Z5787,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7016,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),Z4288,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5289,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2183 u110 110),(R Z6410 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3351,(R Z7178 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),Z4588,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,(R (R Z5443 u91 91) u100 100),Z1554,Z1554⟩,⟨Z2443,Z6766,Z2443,Z2443⟩,⟨Z3548,Z7342,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3837,(R Z7591 u28 28),Z141⟩,⟨(R u84 Z999 84),(R (R Z4813 u12 12) u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1759 u100 100),(R Z5662 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6910,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4030 u12 12) u76 76),Z7773,(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z4946,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z5854,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z7057,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z631,(R Z4343 u91 91),Z631,Z631⟩,⟨Z1340,Z5338,Z1340,Z1340⟩,⟨(R u43 Z2243 43),(R Z6546 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3390,Z7223,Z3390,Z3390⟩⟩,⟨⟨Z782,Z4676,Z782,Z782⟩,⟨Z1594,(R Z5482 u91 91),Z1594,Z1594⟩,⟨(R u104 Z2489 104),Z6799,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3595,Z7405,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7465,(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R (R Z4743 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1644,(R Z5524 u100 100),Z1644,Z1644⟩,⟨(R Z2585 u54 54),Z6833,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z268,Z3880,Z7637,Z268⟩,⟨(R Z1049 u53 53),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5697 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u117 Z2864 117),Z6942,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4098,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1213 84),Z5048,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6041,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7097 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z679,Z4419,Z679,Z679⟩,⟨(R (R Z1470 u30 30) u61 61),Z5392,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6724,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3458,Z7280,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,Z7513,(R u1 Z38 1)⟩,⟨(R Z885 u20 20),(R (R Z4779 u12 12) u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1689 65),Z5586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,Z6859,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3986 u12 12) u76 76),(R Z7693 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4865 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1876,Z5765,Z1876,Z1876⟩,⟨(R u121 Z2949 121),Z6983,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z476,Z4247,Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5235 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6270,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z7137,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),(R Z4508 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1530 126),(R Z5424 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2404,Z6751,Z2404,Z2404⟩,⟨Z3521,Z7314,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,Z7554,(R u65 Z70 65)⟩,⟨Z928,(R (R (R Z4799 u12 12) u76 76) u91 91),Z928,Z928⟩,⟨Z1729,Z5642,Z1729,Z1729⟩,⟨(R u52 Z2680 52),Z6890,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4010 u12 12) u76 76),(R Z7744 u28 28),(R u71 Z327 71)⟩,⟨Z1129,(R (R Z4892 u12 12) u76 76),Z1129,Z1129⟩,⟨(R (R Z1949 u46 46) u54 54),Z5823,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7024,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4306,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1317,Z5297,Z1317,Z1317⟩,⟨(R Z2188 u110 110),Z6426,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3357,Z7184,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4644,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1560,(R (R Z5448 u91 91) u100 100),Z1560,Z1560⟩,⟨Z2451,Z6773,Z2451,Z2451⟩,⟨Z3566,(R Z7355 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3854,Z7598,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z4820 u12 12) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1763,(R Z5667 u100 100),Z1763,Z1763⟩,⟨Z2831,Z6919,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4039 u12 12) u76 76),Z7781,(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z4958 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5866,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3055 121),Z7062,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z641,(R Z4352 u91 91),Z641,Z641⟩,⟨Z1358,(R Z5352 u100 100),Z1358,Z1358⟩,⟨(R u43 Z2248 43),Z6578,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3420,Z7244,Z3420,Z3420⟩⟩,⟨⟨Z794,Z4688,Z794,Z794⟩,⟨(R Z1602 u91 91),(R Z5493 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u57 Z2509 57),Z6806,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7416,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,Z7476,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R (R Z4748 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1655 u128 128),(R Z5530 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2611 u118 118),(R Z6841 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z287,Z3885,Z7653,Z287⟩,⟨(R u117 Z1058 117),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u52 Z1821 52),(R Z5705 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2869,Z6950,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z428 65),Z4116,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),Z5198,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6074,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3254,(R Z7108 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z684,Z4427,Z684,Z684⟩,⟨Z1475,Z5401,Z1475,Z1475⟩,⟨(R Z2321 u61 61),Z6731,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3472,Z7294,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R Z7525 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1698 65),(R Z5592 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2662 u116 116),Z6866,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z3992 u12 12) u76 76) u91 91),Z7706,(R u7 Z310 7)⟩,⟨Z1104,(R (R Z4877 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1899,Z5772,Z1899,Z1899⟩,⟨(R u121 Z2955 121),(R Z6997 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4256 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1270 121),(R Z5251 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),Z6325,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),Z4558,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1539 126),(R Z5429 u91 91),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u43 Z2413 43),Z6755,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3528,Z7325,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3800,Z7572,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R (R (R Z4803 u12 12) u76 76) u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1738,Z5651,Z1738,Z1738⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6894,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4019 u12 12) u76 76),(R Z7751 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R (R Z4897 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z5835,Z1957,Z1957⟩,⟨(R u57 Z3019 57),Z7038,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z611,(R Z4315 u91 91),Z611,Z611⟩,⟨Z1325,Z5305,Z1325,Z1325⟩,⟨(R u43 Z2200 43),Z6469,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3375,Z7195,Z3375,Z3375⟩⟩,⟨⟨Z758,Z4652,Z758,Z758⟩,⟨Z1574,(R (R Z5453 u91 91) u100 100),Z1574,Z1574⟩,⟨Z2461,(R Z6783 u28 28),Z2461,Z2461⟩,⟨Z3572,Z7370,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3861,Z7605,Z194⟩,⟨(R u84 Z1017 84),(R (R Z4825 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u43 Z1767 43),(R Z5681 u100 100),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R Z2849 u53 53),Z6923,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4044 u12 12) u76 76),Z7797,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1175 71),Z4989,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z5961,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7072 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z649,(R Z4367 u91 91),Z649,Z649⟩,⟨(R Z1362 u28 28),(R Z5357 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2256,Z6614,Z2256,Z2256⟩,⟨Z3427,(R Z7251 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z804,Z4702,Z804,Z804⟩,⟨Z1606,(R Z5500 u91 91),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6811,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3615,Z7428,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36923 ok36923)
