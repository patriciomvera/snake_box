import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150395794262824747036) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 1117012562409111610) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979607107) (lf 137998776467478) (lf 58829979607107) (lf 58829979607107)) (lf 2007251)) (node (node (lf 94568470126724) (lf 981894681473007660) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416605713) (lf 116561655185492) (lf 35737416605713) (lf 35737416605713)) (node (lf 48384216547396) (lf 138001058758704) (lf 48384216547396) (lf 48384216547396)) (lf 17249018049)) (node (node (lf 1237015) (lf 9150503893848021368884) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 1080980466318524500) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 8781505937789120135176) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 2214846487) (lf 7822338321638029361206) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 1103478674856214536) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 8781505954281794551846) (lf 135805726941383) (lf 135805726941383)) (lf 94565113888779))) (node (node (node (lf 1597573) (lf 109961632628764) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 123158725656640) (lf 12416491657) (lf 12416491657)) (node (lf 43985633099844) (lf 1130534358689366042) (lf 43985633099844) (lf 43985633099844)) (lf 2023543)) (node (node (lf 2214731785) (lf 1116987273641639980) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 126458871218278) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 16443179088) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 10805747849) (lf 9150566944242804670516) (lf 10805747849) (lf 10805747849)) (node (lf 2039993) (lf 131948912394326) (lf 2039993) (lf 2039993)) (node (lf 141302345490593) (lf 8191020978444014092300) (lf 141302345490593) (lf 141302345490593)) (lf 3342661)) (node (node (lf 12953329821) (lf 1008926175512969270) (lf 12953329821) (lf 12953329821)) (node (lf 125907571876035) (lf 1103463281961631756) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 999910180299456586) (lf 61030076604459) (lf 61030076604459)) (lf 7114014731))) (node (node (node (lf 9463472261) (lf 1026943870812586012) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 1026926274868330560) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 138001058660388) (lf 6376005711) (lf 6376005711)) (lf 66528373178456)) (node (node (lf 10403111059) (lf 819754093999734836) (lf 10403111059) (lf 10403111059)) (node (lf 3557179428) (lf 1080976068271849548) (lf 3557179428) (lf 3557179428)) (node (lf 14564368585) (lf 138001997496390) (lf 14564368585) (lf 14564368585)) (lf 3293455)) (node (node (lf 50031738724379) (lf 109963377066038) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211743) (lf 1035953273654001764) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 828753601236353050) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 8338730055520019054755) (lf 9150666024534118629430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 1130485979774369812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929871) (lf 1071961172301447230) (lf 62129856929871) (lf 62129856929871)) (lf 112157300195339))) (node (node (node (lf 1188959098322862084) (lf 8412535047308448284716) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707655931444491223180) (lf 8855473088855513284672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 137999850012710) (lf 1728595) (lf 1728595)) (lf 2105533)) (node (node (lf 12147925139) (lf 8486367063997741006900) (lf 12147925139) (lf 12147925139)) (node (lf 531458844581576742) (lf 1080980466318360660) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 122610379350219) (lf 138003608305758) (lf 122610379350219) (lf 122610379350219)) (lf 3293467)) (node (node (lf 18143888187405) (lf 1008911881861595190) (lf 18143888187405) (lf 18143888187405)) (node (lf 7121298999747529801888) (lf 9150666050922397696102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099008066820260004) (lf 855774096133701668) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244399)) (node (node (lf 125906229436579) (lf 131954818023482) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502125765) (lf 1130534358286712852) (lf 119310502125765) (lf 119310502125765)) (lf 140753663541484) (lf 15033253899)))) (node (node (node (node (lf 548869) (lf 1008906382558543900) (lf 548869) (lf 548869)) (node (lf 1892519) (lf 136354475212858) (lf 1892519) (lf 1892519)) (node (lf 99740291233317385788735498) (lf 1130494776270176282) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023635)) (node (node (lf 918828892453707908) (lf 109962706370604) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369129474381414416) (lf 15034024022) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 119311307530437) (lf 134701986218032) (lf 119311307530437) (lf 119311307530437)) (lf 1157561459784024256)) (node (node (lf 12282159251) (lf 8486457135990288580660) (lf 12282159251) (lf 12282159251)) (node (lf 1515703) (lf 1035947767908483158) (lf 1515703) (lf 1515703)) (node (lf 6376054863) (lf 5903624713299868942348) (lf 6376054863) (lf 6376054863)) (lf 3178801)) (node (node (lf 4228112411) (lf 954863182332723254) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1103486371437723656) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071983720075411622) (lf 7231979454286396899370) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1035926877187244043))) (node (node (node (lf 106663500726404) (lf 1008922875233206300) (lf 106663500726404) (lf 106663500726404)) (node (lf 96768164659336) (lf 1080973874617516096) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 1103478676466827296) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447)) (node (node (lf 5436088337) (lf 1117015864433901612) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 1035953272043389028) (lf 3557187603) (lf 3557187603)) (node (lf 4353854988144777773126) (lf 134706147819630) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3293449)) (node (node (lf 14564139157) (lf 1080987067951743028) (lf 14564139157) (lf 14564139157)) (node (lf 34088820293658) (lf 1035951074228093018) (lf 34088820293658) (lf 34088820293658)) (node (lf 9445746397716005191840) (lf 972878683977744396) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260743)) (node (node (lf 123158188531868) (lf 1035951071812173878) (lf 123158188531868) (lf 123158188531868)) (node (lf 117111747322053) (lf 1130491476795719692) (lf 117111747322053) (lf 117111747322053)) (node (lf 60480320782378) (lf 130854232637544) (lf 60480320782378) (lf 60480320782378)) (lf 1035933474257109003))) (node (node (node (lf 11074117765) (lf 8855464061865049227292) (lf 11074117765) (lf 11074117765)) (node (lf 26391299309604) (lf 8412697187890150195264) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731147) (lf 134701181108260) (lf 7449731147) (lf 7449731147)) (lf 1153058410315284664)) (node (node (lf 14161240211) (lf 819754095341912116) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740197) (lf 1117015866581385292) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711950553) (lf 138002265931850) (lf 16711950553) (lf 16711950553)) (lf 3227925)) (node (node (lf 85232590957989897477251082) (lf 981884780365168694) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341791) (lf 126458870448230) (lf 4228341791) (lf 4228341791)) (node (lf 1035953273856082082) (lf 1071941381092343834) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277145)) (node (node (lf 55528894275619) (lf 981890277923356730) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687883331) (lf 1130494775867523092) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503521126143666995278) (lf 8781650082664010203198) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1035944469373550603))) (node (node (node (lf 1646729) (lf 918828887084318764) (lf 1646729) (lf 1646729)) (node (lf 1450155) (lf 9150666030031676768320) (lf 1450155) (lf 1450155)) (node (lf 6107619411) (lf 1130500274902138922) (lf 6107619411) (lf 6107619411)) (lf 1941725)) (node (node (lf 117110136283283) (lf 954873084245606452) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841239) (lf 9150566961834990714964) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675162) (lf 5460866824533992112136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277089)) (node (node (lf 88521223397525) (lf 8855301946572114755638) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933327044768) (lf 1103463281693196296) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 828759099599880230) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 12148056197) (lf 123159530078266) (lf 12148056197) (lf 12148056197)) (node (lf 118760746303684) (lf 1130494776001740822) (lf 118760746303684) (lf 118760746303684)) (lf 140753663541424) (lf 1117018059967332363)))) (node (node (node (node (lf 286731) (lf 981870486714007580) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 126450951569466) (lf 11879637157) (lf 11879637157)) (node (lf 14631403723) (lf 1130507970409906202) (lf 14631403723) (lf 14631403723)) (lf 1859795)) (node (node (lf 647185) (lf 9150503889449974857772) (lf 647185) (lf 647185)) (node (lf 12953460909) (lf 131954818023510) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 134701986414640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3219847)) (node (node (lf 12416376981) (lf 123157382610996) (lf 12416376981) (lf 12416376981)) (node (lf 12953526453) (lf 126458870415446) (lf 12953526453) (lf 12953526453)) (node (lf 15034212570) (lf 6493920523659648335884) (lf 15034212570) (lf 15034212570)) (lf 3309873)) (node (node (lf 6375858207) (lf 954863183674900534) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1130514566271811592) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 1071950177185366058) (lf 62129454243941) (lf 62129454243941)) (lf 1116991671687872523))) (node (node (node (lf 2483101701) (lf 1026906483659030556) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 9150503900445091135552) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1130514567882424352) (lf 130305886822541) (lf 130305886822541)) (lf 7986798679)) (node (node (lf 1812111379) (lf 1035922479409578028) (lf 1812111379) (lf 1812111379)) (node (lf 92484965266054652776169490) (lf 126457259835494) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777753) (lf 138001460625470) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 828750302433935496) (lf 8855464075059188760628) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559213) (lf 8486529214475047567450) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 7305766414088694906892) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 2886000675) (lf 8486529194683838267446) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 1130500272888872972) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177901) (lf 8781532989073698357310) (lf 16175177901) (lf 16175177901)) (lf 116561655005195))) (node (node (node (lf 13221798021) (lf 1080949679992946716) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1035951072483262528) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 1103478676869480486) (lf 62127843434573) (lf 62127843434573)) (lf 2056411)) (node (node (lf 46732801122323) (lf 123157382381620) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 1035940071595622476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909905947) (lf 134704670638160) (lf 52232909905947) (lf 52232909905947)) (lf 3162391)) (node (node (lf 119857237680274) (lf 100062672142390) (lf 119857237680274) (lf 119857237680274)) (node (lf 35738356162593) (lf 1117024664016584816) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531981545509) (lf 1071957877122252832) (lf 55531981545509) (lf 55531981545509)) (lf 3244383)) (node (node (lf 55528894275589) (lf 105560230330426) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736550504854511622) (lf 138001058529300) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129856913489) (lf 1071978764487688286) (lf 62129856913489) (lf 62129856913489)) (lf 15033090059))) (node (node (node (lf 614411) (lf 900825490133614636) (lf 614411) (lf 614411)) (node (lf 1400999) (lf 1035940077903855692) (lf 1400999) (lf 1400999)) (node (lf 14698586323) (lf 1130514568553513002) (lf 14698586323) (lf 14698586323)) (lf 7986864191)) (node (node (lf 12147925125) (lf 1026930678283665460) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 1080987070099226708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 828739306377019400) (lf 15101305051) (lf 15101305051)) (lf 3227941)) (node (node (lf 103914654638221) (lf 109963377295414) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 1130488177992351752) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 909828290939273254) (lf 57731273252903) (lf 57731273252903)) (lf 85767678558219)) (node (node (lf 125906229502117) (lf 15033090106) (lf 125906229502117) (lf 125906229502117)) (node (lf 118760746303624) (lf 138001058545686) (lf 118760746303624) (lf 118760746303624)) (lf 974899) (lf 131948912394247)))) (node (node (node (node (lf 548899) (lf 109961632464924) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 136347495776314) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 137999044706330) (lf 44535388921925) (lf 44535388921925)) (lf 2040053)) (node (node (lf 1140957193) (lf 8855392013067104190508) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 1035947774485250138) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834291348) (lf 138001461477438) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3285391)) (node (node (lf 14563942551) (lf 1080962874132316212) (lf 14563942551) (lf 14563942551)) (node (lf 16711622837) (lf 1035953265466703958) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212121) (lf 7305577262904345001996) (lf 123710025212121) (lf 123710025212121)) (lf 3178821)) (node (node (lf 10625612834976808796176) (lf 1026920777310191670) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953940561512599404548) (lf 1130525561388253192) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621357445551800420) (lf 1071961177267748926) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 954863182198259723))) (node (node (node (lf 4630618117) (lf 1116978477548617756) (lf 4630618117) (lf 4630618117)) (node (lf 10994736873683535806474) (lf 954868681233039424) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062970472097464460) (lf 137999447556128) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16712130743)) (node (node (lf 10134659219) (lf 1116987273641803820) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 136352864600170) (lf 12282388643) (lf 12282388643)) (node (lf 189124053770324) (lf 1130534361105285182) (lf 189124053770324) (lf 189124053770324)) (lf 3162383)) (node (node (lf 972878685320429704) (lf 1080962874132480052) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12684992669) (lf 9150621008329054142554) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 8191210134026410508308) (lf 7181492323) (lf 7181492323)) (lf 3211601)) (node (node (lf 11476967587) (lf 8855473083357955145782) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1130525561656688652) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080994217999302828) (lf 8191264200311683235902) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 13422641163))) (node (node (node (lf 581639) (lf 1008905284120641580) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 1026926275271098432) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540220432) (lf 1130507971215212582) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2056381)) (node (node (lf 10182836931262867980292) (lf 7822284277342989189172) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 9150666036628746534988) (lf 1499191) (lf 1499191)) (node (lf 51683154083866) (lf 138004682096720) (lf 51683154083866) (lf 51683154083866)) (lf 3326231)) (node (node (lf 1286173) (lf 7527136373262611120182) (lf 1286173) (lf 1286173)) (node (lf 4362469408) (lf 1117018059967381604) (lf 4362469408) (lf 4362469408)) (node (lf 55531914428452) (lf 972878685588357156) (lf 55531914428452) (lf 55531914428452)) (lf 3211625)) (node (node (lf 12148056227) (lf 15034023994) (lf 12148056227) (lf 12148056227)) (node (lf 126457260597442) (lf 134700107169812) (lf 126457260597442) (lf 126457260597442)) (lf 62129789796432) (lf 1035947767908483083))) (node (node (node (lf 81000833945388945089052676) (lf 9150449846254446313516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1958055) (lf 981901280421822548) (lf 1958055) (lf 1958055)) (node (lf 14698569875) (lf 134701583761450) (lf 14698569875) (lf 14698569875)) (lf 7919616062)) (node (node (lf 117108525670533) (lf 1117002670831239220) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 9150611997831264501844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 828753600028393480) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 8117414157133615939724) (lf 1035937877672640566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624713411) (lf 1130493675550572552) (lf 13624713411) (lf 13624713411)) (node (lf 4353927054535982596166) (lf 101166210678822) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 109962705862663)) (node (node (lf 1368103) (lf 123159932780602) (lf 1368103) (lf 1368103)) (node (lf 58829040083011) (lf 134700241387542) (lf 58829040083011) (lf 58829040083011)) (lf 64877763379250) (lf 900814493943431196))))) (node (node (node (node (node (lf 90117) (lf 900819991501651996) (lf 90117) (lf 90117)) (node (lf 12282290339) (lf 125359358771258) (lf 12282290339) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 1130534358420930582) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007219)) (node (node (lf 112160656171140) (lf 123158725492780) (lf 112160656171140) (lf 112160656171140)) (node (lf 62126769446957) (lf 1080980472224153684) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547348) (lf 1130507971886301232) (lf 48384216547348) (lf 48384216547348)) (lf 17248952545)) (node (node (lf 10256632915856606773254) (lf 954862082821095476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 1117009263874359380) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 8781650052977196253192) (lf 14832738461) (lf 14832738461)) (lf 3244331)) (node (node (lf 4228128799) (lf 8043699250522946633782) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1130500272620437512) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 972878685991010346) (lf 131407143297191) (lf 131407143297191)) (lf 1080958476085461003))) (node (node (node (lf 1335443) (lf 1080973872201596956) (lf 1335443) (lf 1335443)) (node (lf 12416589961) (lf 1026930679088971840) (lf 12416589961) (lf 12416589961)) (node (lf 42336164282380) (lf 1130493677161185312) (lf 42336164282380) (lf 42336164282380)) (lf 991351)) (node (node (lf 3288473609) (lf 8486484153190006341676) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 15034024042) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 16845832272) (lf 52232641470487) (lf 52232641470487)) (lf 3211529)) (node (node (lf 12416458901) (lf 1026943872423198772) (lf 12416458901) (lf 12416458901)) (node (lf 34638576115755) (lf 136347495776342) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345441441) (lf 666609717644263436) (lf 141302345441441) (lf 141302345441441)) (lf 3162439)) (node (node (lf 15100813469) (lf 8412697182392592056374) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289283) (lf 1130484879725854732) (lf 117111747289283) (lf 117111747289283)) (node (lf 58830516477995) (lf 118759604682840) (lf 58830516477995) (lf 58830516477995)) (lf 136347495383047))) (node (node (node (lf 10000343173) (lf 1035951070067343388) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 1080969471202082880) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1130507971080994852) (lf 7449747535) (lf 7449747535)) (lf 8121139304)) (node (node (lf 12013723795) (lf 8043600170231632674868) (lf 12013723795) (lf 12013723795)) (node (lf 3557179412) (lf 1117004865827684428) (lf 3557179412) (lf 3557179412)) (node (lf 16711885013) (lf 1130525565549002822) (lf 16711885013) (lf 16711885013)) (lf 3326223)) (node (node (lf 50031738740763) (lf 918834384642457654) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592311) (lf 125359358820452) (lf 4362592311) (lf 4362592311)) (node (lf 15369789603) (lf 8191120065332397817882) (lf 15369789603) (lf 15369789603)) (lf 3178841)) (node (node (lf 1351717) (lf 109964048203834) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1130488178797658132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584211047) (lf 8191327250706466537534) (lf 7584211047) (lf 7584211047)) (lf 1080976068271767563))) (node (node (node (lf 145136138895364) (lf 819749697295401004) (lf 145136138895364) (lf 145136138895364)) (node (lf 8707709976289488486540) (lf 9150620994035402981440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 1130525563401519142) (lf 5839167571) (lf 5839167571)) (lf 2007277)) (node (node (lf 14295408787) (lf 864790091615698996) (lf 14295408787) (lf 14295408787)) (node (lf 531458844581576726) (lf 1117009263874195540) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 122610245066907) (lf 1130534363252768862) (lf 122610245066907) (lf 122610245066907)) (lf 3178785)) (node (node (lf 17594132414476) (lf 8412580088802280210486) (lf 17594132414476) (lf 17594132414476)) (node (lf 9445602264933595545776) (lf 1117024657037197418) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099004218327990436) (lf 8781505953182282924068) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3285391)) (node (node (lf 12148121765) (lf 136352864600122) (lf 12148121765) (lf 12148121765)) (node (lf 110514274869385) (lf 1130488178931875862) (lf 110514274869385) (lf 110514274869385)) (lf 1153054011731837104) (lf 125351439925259)))) (node (node (node (node (lf 155655) (lf 8855256896282189807644) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 125351439925306) (lf 15503646887) (lf 15503646887)) (node (lf 120410282221763) (lf 1130496975293464602) (lf 120410282221763) (lf 120410282221763)) (lf 2023603)) (node (node (lf 139275) (lf 1080973873275338796) (lf 139275) (lf 139275)) (node (lf 1369155862660481040) (lf 125357748158550) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 117112149942421) (lf 138000521101360) (lf 117112149942421) (lf 117112149942421)) (lf 3162371)) (node (node (lf 12215050386) (lf 954862084163272756) (lf 12215050386) (lf 12215050386)) (node (lf 16711622839) (lf 1080983764853276758) (lf 16711622839) (lf 16711622839)) (node (lf 6376054815) (lf 6051198665889813790732) (lf 6376054815) (lf 6376054815)) (lf 3211569)) (node (node (lf 6375596059) (lf 1008922876978036790) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 1130507969201946632) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 7305766430581369323562) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 98963160465419))) (node (node (node (lf 1089541) (lf 8855392004271011168284) (lf 1089541) (lf 1089541)) (node (lf 101166211170440) (lf 1117002671636545600) (lf 101166211170440) (lf 101166211170440)) (node (lf 121509793849485) (lf 1130500274231050272) (lf 121509793849485) (lf 121509793849485)) (lf 974951)) (node (node (lf 5436219409) (lf 1026915280154820652) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 125357748207716) (lf 3959873587) (lf 3959873587)) (node (lf 4353854988144777773078) (lf 138004682702958) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3326217)) (node (node (lf 12416458889) (lf 1117015864970772532) (lf 12416458889) (lf 12416458889)) (node (lf 34088820228122) (lf 123159932911706) (lf 34088820228122) (lf 34088820228122)) (node (lf 1153045214564941984) (lf 101164465848332) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293511)) (node (node (lf 1335331) (lf 123157516992566) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 1130493675819008012) (lf 125907840344261) (lf 125907840344261)) (node (lf 58830449360938) (lf 7305793463174249873470) (lf 58830449360938) (lf 58830449360938)) (lf 105560230330375))) (node (node (node (lf 13221601413) (lf 9150611967044938924060) (lf 13221601413) (lf 13221601413)) (node (lf 26391299309580) (lf 981890278997311552) (lf 26391299309580) (lf 26391299309580)) (node (lf 6375989319) (lf 137999715991588) (lf 6375989319) (lf 6375989319)) (lf 9445854497302812229816)) (node (node (lf 7748434236364146507923) (lf 8855256909476329340980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8486529206778466173004) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885001) (lf 1130525565817438282) (lf 16711885001) (lf 16711885001)) (lf 3277077)) (node (node (lf 85232590957989897410068490) (lf 123157516599350) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575607) (lf 1080990369439416422) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 828753601639006240) (lf 1876069) (lf 1876069)) (lf 3342681)) (node (node (lf 29140078338053) (lf 123158187737146) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687948871) (lf 1130496974890811412) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 1071961172301643838) (lf 16175194343) (lf 16175194343)) (lf 116555346771979))) (node (node (node (lf 106507) (lf 981879282807029804) (lf 106507) (lf 106507)) (node (lf 1450151) (lf 954875284611039308) (lf 1450151) (lf 1450151)) (node (lf 5839151123) (lf 138001058709546) (lf 5839151123) (lf 5839151123)) (lf 1941693)) (node (node (lf 10537312389) (lf 109963243077684) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 1026943874570682452) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 6051162634893771505672) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326241)) (node (node (lf 88521223397517) (lf 9150449851752004452406) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602263833815416992) (lf 1130484879457419272) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616135) (lf 855785095410728998) (lf 61029942616135) (lf 61029942616135)) (lf 3187075)) (node (node (lf 15369412773) (lf 1026937269984591930) (lf 15369412773) (lf 15369412773)) (node (lf 972888033719779464) (lf 1130496975025029142) (lf 972888033719779464) (lf 972888033719779464)) (lf 140753663525040) (lf 126450951569419)))) (node (node (node (node (lf 548875) (lf 1116978477548388380) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 1080990361923141690) (lf 12416508069) (lf 12416508069)) (node (lf 119860459299010) (lf 1130511268944838682) (lf 119860459299010) (lf 119860459299010)) (lf 1859763)) (node (node (lf 647179) (lf 954857684774584364) (lf 647179) (lf 647179)) (node (lf 16174686381) (lf 136352864600150) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 138000521297968) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227907)) (node (node (lf 14563860629) (lf 1026919677798563892) (lf 14563860629) (lf 14563860629)) (node (lf 136902151184565) (lf 15033253974) (lf 136902151184565) (lf 136902151184565)) (node (lf 15034212570) (lf 828743704692031500) (lf 15034212570) (lf 15034212570)) (lf 3326257)) (node (node (lf 1318945) (lf 8855392018564662329398) (lf 1318945) (lf 1318945)) (node (lf 46734412128261) (lf 134699301863432) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500755045) (lf 972878686393663536) (lf 66527500755045) (lf 66527500755045)) (lf 109963377033223))) (node (node (node (lf 4630585349) (lf 1035913683047989276) (lf 4630585349) (lf 4630585349)) (node (lf 58826892337187) (lf 1008922877649125440) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062970472097464516) (lf 137999447359520) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7986798647)) (node (node (lf 3422724115) (lf 8855473077860397006892) (lf 3422724115) (lf 3422724115)) (node (lf 12282405043) (lf 1080990367828803686) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 1130525565012131902) (lf 66526426882133) (lf 66526426882133)) (lf 3260685)) (node (node (lf 972865490509791368) (lf 9150611980239078457396) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559197) (lf 9150612001129799385178) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 8191210129628363997196) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 3422871587) (lf 1026920777712959542) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 138001058463756) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 7453376422963449479230) (lf 15906676941) (lf 15906676941)) (lf 15034023943))) (node (node (node (lf 73735) (lf 1116978477548781596) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 1080987068757049408) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418129) (lf 1130500274633703462) (lf 62127843418129) (lf 62127843418129)) (lf 2105595)) (node (node (lf 29139004465157) (lf 98963160514612) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 8855473095452583051340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909840411) (lf 138003608223824) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 14631010459) (lf 1080963973643714614) (lf 14631010459) (lf 14631010459)) (node (lf 4362584112) (lf 1035953265735155812) (lf 4362584112) (lf 4362584112)) (node (lf 57731139018789) (lf 8191327234213792120864) (lf 57731139018789) (lf 57731139018789)) (lf 3277151)) (node (node (lf 10773132750418740527108) (lf 1116998268757737530) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 1103486372243030036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856913457) (lf 126450683002891))) (node (node (node (lf 1155085) (lf 7822284272944942678060) (lf 1155085) (lf 1155085)) (node (lf 1564843) (lf 112163608674380) (lf 1564843) (lf 1564843)) (node (lf 14295916739) (lf 134701583564842) (lf 14295916739) (lf 14295916739)) (lf 7449862207)) (node (node (lf 14295408773) (lf 1035937877538422836) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 1117015867118256212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 8781280757807751200776) (lf 14832853205) (lf 14832853205)) (lf 3162407)) (node (node (lf 6936696433977169445004) (lf 981894682144096310) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5570601027) (lf 1103469878763061256) (lf 5570601027) (lf 5570601027)) (node (lf 61029808365607) (lf 101166210482214) (lf 61029808365607) (lf 61029808365607)) (lf 123155771523083)) (node (node (lf 125905692565637) (lf 125351037157434) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760746287240) (lf 1130507970141470742) (lf 118760746287240) (lf 118760746287240)) (lf 811091) (lf 131948912394251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158725361692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 1117024657037197370) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 1130525562596212762) (lf 44535388921869) (lf 44535388921869)) (lf 2007269)) (node (node (lf 2214731789) (lf 9150539918246993887276) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 1080983770759037018) (lf 16174686381) (lf 16174686381)) (node (lf 48934106587207) (lf 138001864130628) (lf 48934106587207) (lf 48934106587207)) (lf 3293443)) (node (node (lf 12416376969) (lf 1116991671688151092) (lf 12416376969) (lf 12416376969)) (node (lf 1581241) (lf 1080989262411497558) (lf 1581241) (lf 1581241)) (node (lf 123710025212065) (lf 7453151215494289850380) (lf 123710025212065) (lf 123710025212065)) (lf 3195205)) (node (node (lf 1297054836638056464) (lf 1035927976699150390) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11953940565911115702276) (lf 134699302060040) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1621361843598311524) (lf 972886383511928902) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1035927976698888203))) (node (node (node (lf 2483200005) (lf 1008926173768138780) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 8855392024062220468288) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062970472097415308) (lf 1130534359092019232) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577781943)) (node (node (lf 10403094675) (lf 9150666019036560490540) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1117024662405972080) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 138001863278660) (lf 123709622493385) (lf 123709622493385)) (lf 3211535)) (node (node (lf 972878685320413320) (lf 1116991671688314932) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1564735) (lf 1080983764853407834) (lf 1564735) (lf 1564735)) (node (lf 7181459523) (lf 909808493958610964) (lf 7181459523) (lf 7181459523)) (lf 3244369)) (node (node (lf 12013838499) (lf 9150620988537844842550) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 137998105378828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 909831585313407038) (lf 1957999) (lf 1957999)) (lf 136352864600071))) (node (node (node (lf 1122313) (lf 9150395803058917769260) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 8855464081656258527296) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540220432) (lf 1130512369261789222) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2105589)) (node (node (lf 10182981046450943836164) (lf 864790090273521716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307680295) (lf 123159530094676) (lf 34638307680295) (lf 34638307680295)) (node (lf 51683154018330) (lf 1103503968992739416) (lf 51683154018330) (lf 51683154018330)) (lf 3162395)) (node (node (lf 18143888236565) (lf 7822284278442500816950) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 9150666049822886068324) (lf 106115691389089) (lf 106115691389089)) (node (lf 57181383196708) (lf 1071957877390688292) (lf 57181383196708) (lf 57181383196708)) (lf 3228009)) (node (node (lf 15369281699) (lf 125357748158522) (lf 15369281699) (lf 15369281699)) (node (lf 126457260597442) (lf 137998642053140) (lf 126457260597442) (lf 126457260597442)) (lf 62129789796400) (lf 119853881704455))) (node (node (node (lf 81000834017446539126980612) (lf 918844286689706028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1958079) (lf 123159531028564) (lf 1958079) (lf 1958079)) (node (lf 1744981) (lf 138000118644778) (lf 1744981) (lf 1744981)) (lf 7382745150)) (node (node (lf 117110136348821) (lf 1008918478797242420) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1035944469642133588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 972878683709308936) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 8117414155484147122316) (lf 109963377459254) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 1103473177297993736) (lf 14161584323) (lf 14161584323)) (node (lf 4353927054535982596134) (lf 1071957877524906022) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 954857684640038923)) (node (node (lf 1324087979878400006) (lf 1035947767908483130) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 58829979623499) (lf 137998776270870) (lf 58829979623499) (lf 58829979623499)) (lf 2023669) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 155653) (lf 7822239228152575868956) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 15033253946) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 1130491477735243802) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056439)) (node (node (lf 112161729912964) (lf 1026930677746794540) (lf 112161729912964) (lf 112161729912964)) (node (lf 62125695672337) (lf 1117009269243183188) (lf 62125695672337) (lf 62125695672337)) (node (lf 46734747664404) (lf 1130512369932877872) (lf 46734747664404) (lf 46734747664404)) (lf 17248952513)) (node (node (lf 10256777031044682629126) (lf 1008922876843819060) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 9150666041026793046100) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 5534689831825006821388) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 6375612447) (lf 8412634131997808754742) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 134702523547656) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846534) (lf 999900283755282474) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1116987273641295879))) (node (node (node (lf 1597587) (lf 1117002669220626460) (lf 1597587) (lf 1597587)) (node (lf 828759099600830600) (lf 1035937878343729216) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 43985633050636) (lf 1130494776672829472) (lf 43985633050636) (lf 43985633050636)) (lf 8121147495)) (node (node (lf 5435957257) (lf 9150566939844758159404) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 131956429357168) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 138003608961118) (lf 47834326425623) (lf 47834326425623)) (lf 3227913)) (node (node (lf 14563942549) (lf 1035951071677956148) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 1117024657037197398) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564942040) (lf 8781316788803793485836) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211591)) (node (node (lf 123708011454621) (lf 9150566945342316298294) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 1130485979237498892) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320979018) (lf 1071975470918910040) (lf 60480320979018) (lf 60480320979018)) (lf 136347495383051))) (node (node (node (lf 13221568645) (lf 1117015863360159772) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1116998268757917760) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1130514568150859812) (lf 5302214727) (lf 5302214727)) (lf 8121139288)) (node (node (lf 14161207443) (lf 1008906384169156660) (lf 14161207443) (lf 14161207443)) (node (lf 29140413874196) (lf 9150566957436944203852) (lf 29140413874196) (lf 29140413874196)) (node (lf 136904298930377) (lf 138001997692998) (lf 136904298930377) (lf 136904298930377)) (lf 3178773)) (node (node (lf 85231410240267290920763402) (lf 954863182198292534) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592287) (lf 1080989269927788644) (lf 4362592287) (lf 4362592287)) (node (lf 15504007363) (lf 8191210137324945391642) (lf 15504007363) (lf 15504007363)) (lf 3211609)) (node (node (lf 29140078338083) (lf 954868679756480570) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172896167501956) (lf 1130491477332590612) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7449960551) (lf 8781623061066245931070) (lf 7449960551) (lf 7449960551)) (lf 123159530078215))) (node (node (node (lf 145136608681990) (lf 9150404810258172526636) (lf 145136608681990) (lf 145136608681990)) (node (lf 8707709974640019669132) (lf 1080969471202246720) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 137999850209318) (lf 6107603027) (lf 6107603027)) (lf 2007261)) (node (node (lf 99516339626131) (lf 8855301945472603127860) (lf 99516339626131) (lf 99516339626131)) (node (lf 531454995955236886) (lf 1008926177526235220) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 122610245001371) (lf 134706147213416) (lf 122610245001371) (lf 122610245001371)) (lf 3211553)) (node (node (lf 15944663597068) (lf 8486367065097252634678) (lf 15944663597068) (lf 15944663597068)) (node (lf 9445602264933595545760) (lf 1103458883646619656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003074083391570215076) (lf 8781650068370359042084) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309935)) (node (node (lf 11611185285) (lf 981896874993221690) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125705) (lf 1130491477466808342) (lf 119310502125705) (lf 119310502125705)) (lf 132507124990128) (lf 1080989262411497483)))) (node (node (node (node (lf 286727) (lf 9150404801462079504412) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 1080989262411497530) (lf 127005875298467) (lf 127005875298467)) (node (lf 119860459299010) (lf 1130500273828397082) (lf 119860459299010) (lf 119860459299010)) (lf 2056419)) (node (node (lf 139271) (lf 1117002670294368300) (lf 139271) (lf 139271)) (node (lf 1369155863667154960) (lf 126457259802710) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 119311307415701) (lf 1103500667773452336) (lf 119311307415701) (lf 119311307415701)) (lf 3187075)) (node (node (lf 10805764245) (lf 8855392017465150701620) (lf 10805764245) (lf 10805764245)) (node (lf 16711622839) (lf 1117012562409111638) (lf 16711622839) (lf 16711622839)) (node (lf 12913148743045081579550) (lf 6124985642184786214924) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244337)) (node (node (lf 4228112407) (lf 8412670160794827784246) (lf 4228112407) (lf 4228112407)) (node (lf 46734412128323) (lf 1103489669972656136) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108016365720617126) (lf 855777394668585002) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1080962874132037639))) (node (node (node (lf 872488965) (lf 9150539909450900865052) (lf 872488965) (lf 872488965)) (node (lf 101166882275464) (lf 1008918479602548800) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886871693) (lf 138001058627616) (lf 130305886871693) (lf 130305886871693)) (lf 974935)) (node (node (lf 1204243) (lf 8855464070661142249516) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 1080989268317175908) (lf 3959840803) (lf 3959840803)) (node (lf 4353827965996922093590) (lf 1130512370872401982) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3178765)) (node (node (lf 14563942537) (lf 8486529193584326639668) (lf 14563942537) (lf 14563942537)) (node (lf 32438948806682) (lf 1080987070501879898) (lf 32438948806682) (lf 32438948806682)) (node (lf 1153045214564909216) (lf 1071957875780075532) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342663)) (node (node (lf 2617548835) (lf 1080987068085960758) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1130494775330652172) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177957) (lf 8191237178713918963774) (lf 16175177957) (lf 16175177957)) (lf 105560230330379))) (node (node (node (lf 11074183301) (lf 8855473069064303984668) (lf 11074183301) (lf 11074183301)) (node (lf 24741830492172) (lf 8855419045659984740416) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449731143) (lf 1130534359360454692) (lf 7449731143) (lf 7449731143)) (lf 1121531563521802424)) (node (node (lf 1220629) (lf 9150404814656219037748) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 8855464088253328293964) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454554312) (lf 138002266128458) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293461)) (node (node (lf 120407060603027) (lf 1026920777309962294) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886466742) (lf 1117019166458445926) (lf 12886466742) (lf 12886466742)) (node (lf 57731139264581) (lf 747685504442744864) (lf 57731139264581) (lf 57731139264581)) (lf 3162463)) (node (node (lf 55528894341157) (lf 1026926274868150330) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 1103478675661520916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16108085478) (lf 1071964470836527172) (lf 16108085478) (lf 16108085478)) (lf 1080980466318344199))) (node (node (node (lf 221195) (lf 94565114003500) (lf 221195) (lf 221195)) (node (lf 1564849) (lf 123158994157644) (lf 1564849) (lf 1564849)) (node (lf 6107586627) (lf 1130507971483648042) (lf 6107586627) (lf 6107586627)) (lf 1810621)) (node (node (lf 12147990677) (lf 981894682009878580) (lf 12147990677) (lf 12147990677)) (node (lf 135802505322663) (lf 1035951073825439828) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224362949183415074970) (lf 6124949611188743929864) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178789)) (node (node (lf 86322065875085) (lf 918844287360794678) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1103464381204840456) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 882806693175001126) (lf 61029942616103) (lf 61029942616103)) (lf 3219847)) (node (node (lf 15369281669) (lf 1080980466318344250) (lf 15369281669) (lf 15369281669)) (node (lf 110514207752328) (lf 1103478675795738646) (lf 110514207752328) (lf 110514207752328)) (lf 974947) (lf 1080990361923141643)))) (node (node (node (node (lf 286739) (lf 9150449837458353291292) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 1117019159478976570) (lf 11208532105) (lf 11208532105)) (node (lf 14631395522) (lf 1130512368456482842) (lf 14631395522) (lf 14631395522)) (lf 1728691)) (node (node (lf 647199) (lf 1008922876306948140) (lf 647199) (lf 647199)) (node (lf 1581233) (lf 123159933681754) (lf 1581233) (lf 1581233)) (node (lf 9002984002601856041108) (lf 1103512762401538096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3252619)) (node (node (lf 10805764233) (lf 1035926877187522612) (lf 10805764233) (lf 10805764233)) (node (lf 1515701) (lf 131956428636246) (lf 1515701) (lf 1515701)) (node (lf 1835231) (lf 7010429357724455305228) (lf 1835231) (lf 1835231)) (lf 3277107)) (node (node (lf 35736342749213) (lf 9150539923744552026166) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042021381) (lf 137997836746760) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642343) (lf 8191327243009885143088) (lf 66528037642343) (lf 66528037642343)) (lf 109963377033227))) (node (node (node (lf 1409392645) (lf 85769021210652) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 8412670166292385923136) (lf 58827831877675) (lf 58827831877675)) (node (lf 990904631520952460) (lf 1130525562998865952) (lf 990904631520952460) (lf 990904631520952460)) (lf 7986667575)) (node (node (lf 5570207763) (lf 9150620983040286703660) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 1117019164847833190) (lf 12148170915) (lf 12148170915)) (node (lf 189121973370964) (lf 138001460822078) (lf 189121973370964) (lf 189121973370964)) (lf 3293453)) (node (node (lf 972878685320429716) (lf 8855473082258443518004) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12685058221) (lf 1035947768177016922) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 8781505939988143390732) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 3422904355) (lf 8855464076158700388406) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289221) (lf 1130507969470382092) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 891817186803892286) (lf 15906676909) (lf 15906676909)) (lf 125357748158471))) (node (node (node (lf 188423) (lf 9150666010240467468316) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 1117015865776078912) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513271052884099148) (lf 134702523793446) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 2056429)) (node (node (lf 46732801187861) (lf 1116991671687921716) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 9150621000632472748108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 50033349713947) (lf 16442523728) (lf 50033349713947) (lf 50033349713947)) (lf 3277079)) (node (node (lf 119857237680274) (lf 1116992771199549494) (lf 119857237680274) (lf 119857237680274)) (node (lf 4362584096) (lf 9150621013826612281444) (lf 4362584096) (lf 4362584096)) (node (lf 57181383442500) (lf 828753601907441700) (lf 57181383442500) (lf 57181383442500)) (lf 3318163)) (node (node (lf 10773348923200854310916) (lf 116561655005242) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007083520195) (lf 1130507970007253012) (lf 127007083520195) (lf 127007083520195)) (lf 62129856716849) (lf 131948912230411))) (node (node (node (lf 42334217805837) (lf 1008911881190506540) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958059) (lf 1117004871196672076) (lf 1958059) (lf 1958059)) (node (lf 14295916691) (lf 138000118448170) (lf 14295916691) (lf 14295916691)) (lf 7919747166)) (node (node (lf 14295670933) (lf 109963243241524) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651925142) (lf 8486529211176512684116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 720650712538939400) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 8117288054694580748428) (lf 123158725574710) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 1130491476527284232) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780391) (lf 972878685722574886) (lf 65428391780391) (lf 65428391780391)) (lf 1035913683047514123)) (node (node (lf 125906229436549) (lf 131948912230458) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1130512368188047382) (lf 1663051) (lf 1663051)) (lf 811059) (lf 136347495776267)))) (node (node (node (node (lf 1204357) (lf 1026930676673052700) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 954873085050912832) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 134700510019610) (lf 42336231399437) (lf 42336231399437)) (lf 2007253)) (node (node (lf 3288473613) (lf 123156845740076) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 1117012567778066522) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721031) (lf 138001998348358) (lf 52232775721031) (lf 52232775721031)) (lf 3318163)) (node (node (lf 14563860617) (lf 981883681927544884) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 1117018059967332438) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490649) (lf 666609716033650700) (lf 141302345490649) (lf 141302345490649)) (lf 3227973)) (node (node (lf 10625612834976808796176) (lf 1080963973643943990) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 112713432342723) (lf 1103512759717183496) (lf 112713432342723) (lf 112713432342723)) (node (lf 1621361844068098148) (lf 1071965575314260038) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 126450682773515))) (node (node (node (lf 4630683653) (lf 981870487788011548) (lf 4630683653) (lf 4630683653)) (node (lf 11544125602) (lf 9150539929242110165056) (lf 11544125602) (lf 11544125602)) (node (lf 5436465227) (lf 1130496975964553252) (lf 5436465227) (lf 5436465227)) (lf 2039929)) (node (node (lf 12013707411) (lf 900819993112264756) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 1008922878454431820) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 1130525565414785092) (lf 136904298930389) (lf 136904298930389)) (lf 3244303)) (node (node (lf 1269787) (lf 9150666023434607001652) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1117012562409242714) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459491) (lf 828753600967917590) (lf 7181459491) (lf 7181459491)) (lf 3260753)) (node (node (lf 15235063971) (lf 1080963973644107830) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 1130534357749841932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929895) (lf 999903577189777470) (lf 62129856929895) (lf 62129856929895)) (lf 136352864600075))) (node (node (node (lf 1188959098322862084) (lf 900819992575393836) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6936768500368374268044) (lf 9150611986836148224064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513271052884099088) (lf 1130514568285077542) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2105581)) (node (node (lf 10182981059645083369476) (lf 1008911881727377460) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 1026937269984608340) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033282596890) (lf 134704670769240) (lf 50033282596890) (lf 50033282596890)) (lf 3195163)) (node (node (lf 18143888236557) (lf 864791189785149494) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 1080990361923174502) (lf 106115691323553) (lf 106115691323553)) (node (lf 125909316706469) (lf 7231979450987862016036) (lf 125909316706469) (lf 125909316706469)) (lf 3309929)) (node (node (lf 99517413499043) (lf 126457259802682) (lf 99517413499043) (lf 99517413499043)) (node (lf 15436677319) (lf 1130525562193559572) (lf 15436677319) (lf 15436677319)) (lf 62129789599792) (lf 119853881704459))) (node (node (node (lf 95118293049477) (lf 954873083708735532) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176731369638) (lf 1026937276695609428) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 48933972369429) (lf 1130534359763107882) (lf 48933972369429) (lf 48933972369429)) (lf 17249018097)) (node (node (lf 117110136283269) (lf 918833287144243252) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719541) (lf 8855473099850629562452) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 1071957875511640072) (lf 15101304989) (lf 15101304989)) (lf 3326247)) (node (node (lf 8117414157133615890572) (lf 1080973873946427446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235326147) (lf 1130494775062216712) (lf 15235326147) (lf 15235326147)) (node (lf 4353927053985891008550) (lf 7231979452087373643814) (lf 4353927053985891008550) (lf 4353927053985891008550)) (lf 981879282806915079)) (node (node (lf 1324114368157466630) (lf 119853881704506) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 58829174300739) (lf 1103500666028621846) (lf 58829174300739) (lf 58829174300739)) (lf 2056437) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 286725) (lf 819740899860201500) (lf 286725) (lf 286725)) (node (lf 1499303) (lf 131956428636218) (lf 1499303) (lf 1499303)) (node (lf 99740291233317385855918090) (lf 1130493676758532122) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023651)) (node (node (lf 112161730035853) (lf 1035937877001551916) (lf 112161730035853) (lf 112161730035853)) (node (lf 62126769446929) (lf 119860189937750) (lf 62126769446929) (lf 62126769446929)) (node (lf 48384216432660) (lf 1130514568956166192) (lf 48384216432660) (lf 48384216432660)) (lf 17248821441)) (node (node (lf 84023517546408279781031942) (lf 8412670159695316156468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 1026940568519524438) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087639) (lf 5682263784414951669772) (lf 6376087639) (lf 6376087639)) (lf 3309867)) (node (node (lf 2080595991) (lf 9150503894947532996662) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 138001058430984) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 1071957877793341482) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1026919677798285323))) (node (node (node (lf 1597603) (lf 9150503880653881835548) (lf 1597603) (lf 1597603)) (node (lf 101166882275492) (lf 109964048547904) (lf 101166882275492) (lf 101166882275492)) (node (lf 121509793849541) (lf 1130496975696117792) (lf 121509793849541) (lf 121509793849541)) (lf 8121147479)) (node (node (lf 3288604689) (lf 1026943871886327852) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 136354475868280) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 16443179112) (lf 52232641372183) (lf 52232641372183)) (lf 3260681)) (node (node (lf 14563844233) (lf 123157382774836) (lf 14563844233) (lf 14563844233)) (node (lf 34088820293674) (lf 1026943874973335642) (lf 34088820293674) (lf 34088820293674)) (node (lf 1013431976714764448) (lf 828753600296828940) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227975)) (node (node (lf 15101075617) (lf 1026943872557416502) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 1130488178260787212) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320978986) (lf 1071978769453793374) (lf 60480320978986) (lf 60480320978986)) (lf 123158187737099))) (node (node (node (lf 10000375941) (lf 8486529180390187106332) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1008926176184057920) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 134701180911652) (lf 6375989323) (lf 6375989323)) (lf 1153058410315284696)) (node (node (lf 12013756563) (lf 8412535051706494795828) (lf 12013756563) (lf 12013756563)) (node (lf 3557064724) (lf 1026943874033811532) (lf 3557064724) (lf 3557064724)) (node (lf 15101272265) (lf 1130534361642156102) (lf 15101272265) (lf 15101272265)) (lf 3195157)) (node (node (lf 85232590831888008332066826) (lf 100061329965110) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 1117018066946818148) (lf 4228341815) (lf 4228341815)) (node (lf 15504007331) (lf 8781650062872800903194) (lf 15504007331) (lf 15504007331)) (lf 3227993)) (node (node (lf 55528357404707) (lf 105558888153146) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 1103473178103300116) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 999903577860980798) (lf 7449927759) (lf 7449927759)) (lf 123159530078219))) (node (node (node (lf 1122437) (lf 109962705977388) (lf 1122437) (lf 1122437)) (node (lf 8707709976289488437388) (lf 1116998268758081600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933395) (lf 1130534359494672422) (lf 5704933395) (lf 5704933395)) (lf 2007229)) (node (node (lf 117108525670547) (lf 9150449850652492824628) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 8855419056655101018196) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675210) (lf 138004682096744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244321)) (node (node (lf 17594132365324) (lf 864791191127326774) (lf 17594132365324) (lf 17594132365324)) (node (lf 9445602264933595480224) (lf 1130480481410842632) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099008066820014244) (lf 828755801064947750) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342703)) (node (node (lf 15369347237) (lf 1117004865827602490) (lf 15369347237) (lf 15369347237)) (node (lf 119310502109321) (lf 1130493676490096662) (lf 119310502109321) (lf 119310502109321)) (lf 1153054011731837104) (lf 1117018059967332359)))) (node (node (node (node (lf 155659) (lf 918820090991296540) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 1117018059967332410) (lf 15503646887) (lf 15503646887)) (node (lf 13691871426) (lf 138001058578458) (lf 13691871426) (lf 13691871426)) (lf 2056371)) (node (node (lf 253969) (lf 8043699245025388494892) (lf 253969) (lf 253969)) (node (lf 1450157) (lf 13422641238) (lf 1450157) (lf 1450157)) (node (lf 121510330671253) (lf 1130525564072607792) (lf 121510330671253) (lf 121510330671253)) (lf 3195139)) (node (node (lf 10134659209) (lf 9150539922645040398388) (lf 10134659209) (lf 10134659209)) (node (lf 12953526453) (lf 125359358771286) (lf 12953526453) (lf 12953526453)) (node (lf 15034212570) (lf 6272559594774731063308) (lf 15034212570) (lf 15034212570)) (lf 3260721)) (node (node (lf 6375596055) (lf 8486457137089800208438) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 1103492968507588616) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 8781505956480817807402) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1080962874132037643))) (node (node (node (lf 1409359877) (lf 123155771998236) (lf 1409359877) (lf 1409359877)) (node (lf 101166882259080) (lf 8412634137495366893632) (lf 101166882259080) (lf 101166882259080)) (node (lf 121509793800333) (lf 1130507970812559392) (lf 121509793800333) (lf 121509793800333)) (lf 974903)) (node (node (lf 1543675923) (lf 9150611975841031946284) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 1117018065336205412) (lf 3959840787) (lf 3959840787)) (node (lf 4353854987594686316566) (lf 1130514569895690302) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3195149)) (node (node (lf 14564139169) (lf 1026919678201331764) (lf 14564139169) (lf 14564139169)) (node (lf 12953559221) (lf 1117015867520909402) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214430691488) (lf 7231979437793722482700) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3162443)) (node (node (lf 2885984291) (lf 1117015865104990262) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1130496974353940492) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177933) (lf 882809987549134910) (lf 16175177933) (lf 16175177933)) (lf 116561655005191))) (node (node (node (lf 13221666949) (lf 9150620974244193681436) (lf 13221666949) (lf 13221666949)) (node (lf 26391299260428) (lf 9150566950839874437184) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449862223) (lf 1130496976098770982) (lf 7449862223) (lf 7449862223)) (lf 1153058410180837560)) (node (node (lf 29139004465171) (lf 109963242848308) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 9150611993433217990732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 1130534361910591562) (lf 1794139) (lf 1794139)) (lf 3326229)) (node (node (lf 10470252690) (lf 1035927976698921014) (lf 10470252690) (lf 10470252690)) (node (lf 1581121) (lf 136354475212906) (lf 1581121) (lf 1581121)) (node (lf 57731139264549) (lf 972878685319921696) (lf 57731139264549) (lf 57731139264549)) (lf 3211615)) (node (node (lf 55528357404677) (lf 1035933474257109050) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736546106338197510) (lf 1130500273425743892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974385) (lf 8781650096957661364312) (lf 1974385) (lf 1974385)) (lf 1080980466318344203))) (node (node (node (lf 352267) (lf 1116987273641410604) (lf 352267) (lf 352267)) (node (lf 1958065) (lf 1026932878649098316) (lf 1958065) (lf 1958065)) (node (lf 6107586579) (lf 1130512369530224682) (lf 6107586579) (lf 6107586579)) (lf 9445858999802391134396)) (node (node (lf 14295474325) (lf 123158725558324) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322647) (lf 123159530258516) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956382669815962) (lf 6493884492663606050824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195173)) (node (node (lf 88521223348365) (lf 954873084379824182) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1130485978969063432) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127239) (lf 891813892429758502) (lf 65427989127239) (lf 65427989127239)) (lf 85767678558215)) (node (node (lf 99517413499013) (lf 1117009263874179130) (lf 99517413499013) (lf 99517413499013)) (node (lf 972888033719779464) (lf 1130500273559961622) (lf 972888033719779464) (lf 972888033719779464)) (lf 974931) (lf 1117019159478976523)))) (node (node (node (node (lf 548883) (lf 954873082634993692) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 131948912394298) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 1130514567479771162) (lf 1679437) (lf 1679437)) (lf 9224480056518695862450)) (node (node (lf 9961593097067841011718) (lf 8412670155297269645356) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1974449) (lf 1026940575230492762) (lf 1974449) (lf 1974449)) (node (lf 9003002017000365523092) (lf 1130534360165761072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675)) (node (node (lf 12416458903) (lf 98963160743988) (lf 12416458903) (lf 12416458903)) (node (lf 16711622837) (lf 136354475212886) (lf 16711622837) (lf 16711622837)) (node (lf 1827034) (lf 7231790286609372577804) (lf 1827034) (lf 1827034)) (lf 3350935)) (node (node (lf 35736342732817) (lf 123157516828726) (lf 35736342732817) (lf 35736342732817)) (node (lf 11953868503918561476612) (lf 1103503963624030216) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66528037642341) (lf 972881985465417790) (lf 66528037642341) (lf 66528037642341)) (lf 954863182198259719))) (node (node (node (lf 2483134469) (lf 1080949679992782876) (lf 2483134469) (lf 2483134469)) (node (lf 10994520700901422022666) (lf 8486457142587358347328) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062962225558880396) (lf 134700912672800) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712130791)) (node (node (lf 1812127763) (lf 1080958476085968940) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 131954818023530) (lf 12148170899) (lf 12148170899)) (node (lf 189124053770326) (lf 1103512763341062206) (lf 189124053770326) (lf 189124053770326)) (lf 3326221)) (node (node (lf 972878684649324680) (lf 9150620987438333214772) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685058205) (lf 8855473103149164445786) (lf 12685058205) (lf 12685058205)) (node (lf 6778806307) (lf 828753600833699860) (lf 6778806307) (lf 6778806307)) (lf 3178833)) (node (node (lf 6644129827) (lf 9150611981338590085174) (lf 6644129827) (lf 6644129827)) (node (lf 125907840311429) (lf 1130514566540247052) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 8781541996272953114686) (lf 15906480301) (lf 15906480301)) (lf 125357748158475))) (node (node (node (lf 319495) (lf 900818893063749676) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 8486529200181396406336) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252525584) (lf 138001058676774) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2056413)) (node (node (lf 46732801122309) (lf 900825490670485556) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424645268) (lf 1117004865827848268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51683154083914) (lf 16845176912) (lf 51683154083914) (lf 51683154083914)) (lf 3293463)) (node (node (lf 14631002258) (lf 900825490804703286) (lf 14631002258) (lf 14631002258)) (node (lf 35738289045536) (lf 1080989262411546724) (lf 35738289045536) (lf 35738289045536)) (node (lf 57181383442468) (lf 7010510435711887654948) (lf 57181383442468) (lf 57181383442468)) (lf 3342687)) (node (node (lf 11611185315) (lf 13422477370) (lf 11611185315) (lf 11611185315)) (node (lf 13423403202) (lf 1130514567077117972) (lf 13423403202) (lf 13423403202)) (lf 62129454063665) (lf 123159932780555))) (node (node (node (lf 80999653353768227677749252) (lf 864785693569187884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564839) (lf 116561655021652) (lf 1564839) (lf 1564839)) (node (lf 14698569923) (lf 1130525563669954602) (lf 14698569923) (lf 14698569923)) (lf 7919747134)) (node (node (lf 99516339626117) (lf 1080973873812209716) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 8855464092651374805076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 6493992579054663139336) (lf 14832853149) (lf 14832853149)) (lf 3227943)) (node (node (lf 8117414157133615939732) (lf 1026930678417883190) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13356277955) (lf 1103472077786349576) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 999900283486847014) (lf 61029808136231) (lf 61029808136231)) (lf 85769020735499)) (node (node (lf 8412526040113556504708) (lf 136347495612474) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829174317131) (lf 1130514567211335702) (lf 58829174317131) (lf 58829174317131)) (lf 679987) (lf 1117024657037197323)))) (node (node (node (node (lf 1335429) (lf 1035937875927810076) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 109964048384064) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 137999044902938) (lf 44535388872717) (lf 44535388872717)) (lf 2007221)) (node (node (lf 5435957261) (lf 94565114232876) (lf 5435957261) (lf 5435957261)) (node (lf 16174817457) (lf 125359359590500) (lf 16174817457) (lf 16174817457)) (node (lf 52232775720983) (lf 138002266783818) (lf 52232775720983) (lf 52232775720983)) (lf 3350935)) (node (node (lf 14564139159) (lf 8855419039062914973748) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 1117019159478976598) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179297) (lf 7969660049559096819724) (lf 123710025179297) (lf 123710025179297)) (lf 3260741)) (node (node (lf 1297071879269629968) (lf 1116992771199778870) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 117111478853827) (lf 1130534357481406472) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076801099) (lf 972888582535184458) (lf 61030076801099) (lf 61030076801099)) (lf 7114014727))) (node (node (node (lf 4630814725) (lf 9150566931048665137180) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 123158187917376) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1130500274499485732) (lf 5436465223) (lf 5436465223)) (lf 66528440295513)) (node (node (lf 14161191059) (lf 7822239241346715402292) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 8855392030659290234956) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272277) (lf 1130514570432561222) (lf 15101272277) (lf 15101272277)) (lf 3260687)) (node (node (lf 32437673631771) (lf 864791188308705334) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 9150666044325327929434) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 1071957876451164182) (lf 15504023779) (lf 15504023779)) (lf 3293521)) (node (node (lf 11476983971) (lf 1116992771199942710) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1103464382010146836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584211051) (lf 104460584615998) (lf 7584211051) (lf 7584211051)) (lf 1026932871938015243))) (node (node (node (lf 1188959098322862084) (lf 7822239236948668891180) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707709976289488486564) (lf 1035933474525855808) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513271052884082704) (lf 134701315129382) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 2105565)) (node (node (lf 10537312403) (lf 8412580087702768582708) (lf 10537312403) (lf 10537312403)) (node (lf 65425170161703) (lf 116555346788436) (lf 65425170161703) (lf 65425170161703)) (node (lf 423388398255423514) (lf 1130534362850115672) (lf 423388398255423514) (lf 423388398255423514)) (lf 3277083)) (node (node (lf 15944730714125) (lf 8043645207327418089526) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 1117019159479009382) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260036) (lf 7305766427282834440228) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342697)) (node (node (lf 125905692565667) (lf 13422641210) (lf 125905692565667) (lf 125905692565667)) (node (lf 15436669122) (lf 1103512760522489876) (lf 15436669122) (lf 15436669122)) (lf 62129386946608) (lf 126458870415371))) (node (node (node (lf 112711552966797) (lf 109962706206764) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1035944475950366804) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 134702523875376) (lf 48933972254741) (lf 48933972254741)) (lf 17249018081)) (node (node (lf 7822230220957683957892) (lf 8855355988668131672116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 9150621005030519259220) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 8191210127429340741640) (lf 14832804045) (lf 14832804045)) (lf 3162411)) (node (node (lf 2214846491) (lf 1117002670965456950) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1130496974085505032) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 855775195645329446) (lf 131407143526599) (lf 131407143526599)) (lf 981879282806915083)) (node (node (lf 1324114369164140550) (lf 1080983764853276730) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 58829979639883) (lf 1130525562327777302) (lf 58829979639883) (lf 58829979639883)) (lf 2007267) (lf 900818891990007836))))))
set_option maxRecDepth 524288 in
private def p31382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec4139806b18d23a641a68ea11d4a025c7548c2b1d362fbc738818f1cbe323c755c1a50a253aa60bf8181181a39345f74ea78a2e323a752c1b100ae1af434a86f71d4707f42b68c929d433a641a68bb1013630ac74fc35b19013a6613b813f1d32322a74ec65108921134642cc871bfe321274ccc5304e631a40d8805705b207ec37b86950d7a2ec4035809f0886025c74c8e9b9c9a303474bc18b1d2d3a665f7818f1d2f39b46474cd78baa174c66b4e9580de090c04e800c9d2737fc6614e9180ba00140814e8f8eda1c2a742ce85012d3a363b486d294c329942e28a609d17195432985e29d131b4c743c7690d793a1635f8e83837a040a388c69d0e213a060c3818b17fd39fe00483ce801b19441448e3f0e12003402a80590d1a2fac5fa86ff1bfe08e42d08bf69cfb01b40378c0a9cef02ac0518b949ce330340c38bee9cab302c0c38bea9c8b39146204e4f82de38e2722c24118d539063b586d09c77028471ac05d1c37025c66fce3b0d4132ae2e98c7a833b1d8c36f413f827e09b464b413f833a04fc32c865504fe09cc12f4be180ae025c71f86bd069e1a541a686f705b207ea3fdce49069e0b641a6419d84ee06740ac8e5f184239c409f825518fa194465587fb18760d6c7258c03025e061c71a8cdf093e38a23fdce71027e095c64b8e77173e095463e8c6700ae01bc11f8e450ff639041a642eb9c361bca0cece711c9e30ec73d8c211caa0b6473b8b9f00a604fc12a8c7d17c21a3436886f31c92319c1758c03033a39e60c3810297c33954738813f04ae325c73b8b9f0146014c7278c3b0c1e1814350805d1cf200bc5f0812304ee0bda73dc16b1cbd39567278c3b1caa0d3273cc053021a396e02e802f17c1393e7278e77173d393e738813f04ee319c12b8c970ff60d341a78e4e8ff739c409f8257192e095463e81b105b2396c3fd4e77844232aa73ac76b0de539ce3b686dc9ce304fc1368e6f8cb2195413982629cdb194428b4e6b8ed61c8a734c43f00b2062c04b86b90d1a399e39b84569ccb1db435d413f827e32aa731c199012e398671d86e29cbf19440a942e7812e1ae434686e3033504fe09f827318fa09dc1368c67192e09041218c4d177a0124040815905ce0d341a7835b1876393c1108b9e9c9f029c722805703321b9c34a86a500c90b9e1398c7d027e09b464b8241189a090c5de8049010209dc63381b105b20b9c6018221173e396c61d816b02de393a72dc05703f61bcc34686a10146391472d8e5d800a017272dc057020639660fd8e578daa1d8c37c4e4f984202dc0c3805717c208845cf802f0146391e081805d0da2386e3b586a08efb1b9434cc76d0d8d04fe09f834d1c36393c09fc34f04e631f4328813f0efa391c037826d0d32325a09fc273027e31f272ac35b1955393e13b834d0c1e181418482f6827f04fc1a78e4700de09dc1368c67192e015c34c413f9c9e194409f8e289c6b39540cec0ad016e38d209fcc0300aa391c3288e370a0e04fc03884d31842055c13980ad18fa39541a7865102a6391c1368c97033a38fc61d809d02d62ef272ac055069a0b6413b810718ce227e36b81b103f6218634e86fa827f141c09f8861113e394e29a85a49ca31bec04b869d0d81393e70d834c9c9b19447214e4b85ce0d6c1a64e458ca205fc0c08e449c9306c40fd4e478ca2391c714c51719c51fee70d8c02827f1944714834d069e09dc136827318ce325c63e8057036201bc720808f05121c2434686ff046e391c67185131c9230840a1817f027e30ec0d287fa9c9319440a98157034a030461d81811805391e328818f031639166018c211c8703040ab4e41869e1a6634c8cd89c7f0a2471ec0970e1238ee3b586b88d33194405582890e121a3435c8097087a10fc718419d8ca2029c144870f0d321ba40ce81591c76054c6104e3b82b2056c0ae8be1177a38e602380809c6f194422584471c63331c6ff8cce9c5338a432986050bfa0c2c3244e29867638a430685fd0caa157c4468651114a22e41d583a11c6138d67168c209c6718ac33b4e319122104c1fd8cce9c5f07ac5694e2d8ca2055a715c6230c85218619d8861115e38a631186769c370b9c6554861914e132443086530c0a17f470d486190c20cec713c62f0ced389614f85ea9c47188c33c4e1d8c3e3872710c27f06a5387e23184829c3b0acc1684e1b861a192a70cc6190cfa1922323c6190cfa191a70bc619061a193270ac62f0cf1384e03483f09c230324707c0c70c2d383630c86469c170694297446f88ca11bc1cb801b0e321dac3454e098c36157c33484909c0f18bc1a182e09c0b118c2404e03803a00941de4e0186fe10326ffc37f08292b4e30f830f065e0b3a566cacd15a616442cb8ad495a72b642c98ad2959b2b3c56685951595193e33f864e800300240028001087e12841e681051bfb1ca40dec7630da906ee0dd81bd0c2d37ee2f0826f0bd537e6340864e9bef18dc326445b887a116a3a6c76b0e9937d627d843a9be713143274df18c32193a6f7c76b0e6d37b607081dd005137ae5c884d3173107d630f81eb0acd07860fa81e1005137a6281866e9bcf0fec26b4de587f616a26f1c4fb0cdd37861fd84dc9bbf03240a84ddd95e212cc58a4ddb8c5219126ecc47308ea00a26ebc6450be20b026eac4c111ed374e155833d064d) (ReplayFast.packedGroup 6 0x1740038c7b0ada07f2766c14306b63a72765c273014e028c613812b16fd3b1e758813f0fb6324c13b8ec71d9309cc5f54ec78b423002755ce8f0515300632a86530c1a18142f1858718023a562e9856d16b9050e3ed8bf104ee1f6c74b86050c1e0bdc1a68143030e063c3288c0f1d5632920a1c2770fb63a5c13986050c1e0bdc1a6834f027e11246498c6b1d2a2ecc73d8c0f027e09cc63585a11d6211240388c930caa194c2f38ca3015617540a14bab84822eaa758c2771d62315a762c02f00b93b0e3288187031e30246318eab9d56397a758c13f04ee324c19d8eb1184a0d6c32a86530c1a18142f1858718ca174c1aa8a609d6304fc13b8c930fb62fa402a844900e2029c0c080970d721a343848c650ba60a341a78e9d86120d323edc2730fb522ce62e8577197d1f6e3ed827711663a747588c5c9d831db43574e3d9c7a0a2a758c277027e19446ff8c5b0ad6319274ec13f0fb622cc328856d1d3a37fc6664e9d827e15dc2b68cc4828706c402b86511676285c75881430d1a025c38486bd051a1a541a786f7069a0b647244be18ca2302460b85771bfe3052459ce4d0fb609dc09f88b3181215b460f48b3827e22cc3ed82771d3a2f8275cc0ab18c12f862d08be11cda318a74ec13f0fb60cec2ba8e9d0cf13ac635c86ff012e050c11d4ea19cda334a74ec7db027e22cc2d08be18caa194c32884d30b86178c59d48b39c9a39f43ed813f192609dc3288c4f1816015c2bb8c6f1bfe39b45f08c7118ee11240c584d3012e1ae435d86bd0d1a1a4434a87090e621bdc45981fb1d330b641a6834f0b860a32459c6510aee31bc6ff8c71089200642e284088fe3012404047db9c9a04fc64982770ca222cc6ff8e6d0fb609cc6278c77181631c4227807117c2015c7368c7703161fc404b8e3f0d7a0d3c34a834d0dee0b640ff4be1814e028c613811516fd1fc67368c7709a6062c03880571c9a08fc3f88097014602745bf8baf1d6e3af23f8c23f00e2015c35d86bd0d221a5436e87310dee07f400a8019028e100c0ac841700ea021c5d747db916639b4726813f192609dc3ed87f10b423a1c6048be118c53a1e0378057036239c411c86f519571db43804be1827e09dc64988b30fb61fc42d086510c1a1814269858716691fc60378e6d0ca237fc7268c1718ba332c0c581b1089e2f8405380a3186204545c847db80de39b43288dff1c9a1fc42ea85d3050a1f6c60b8c5d1996062c02b8e71089e39425d4ce870ded1f6e32885a119a62ea402b8cab0fb52ea62248cd300de2ea434a86f71ce23192741c1a506d52ea635e8097031630623f8ce6d1c9a2ea422485a10b921d8434a86f70fe2318c73bc0571ce11fc632a86530bc619443f88b3b1ce232ae2698c08975301bc73686511bfe393460b8c5d1996015c738844f03161bdc34a86bd012e02ac66448b39c9a04fc64982770caa194c30686050b1e32ac4598cd70bc62ea266bc6510baa3aec1428235166a01bc7418c6119823064738844d1d621bda5d4cea116b922ce65582771d061814306858f1c9a04fc64986550ca622cc6048e710de61a3438485e7183202ac2ea8e9c9167195465588b3175239dc13b86050c1a163c09f8c930ca6179c74c8ec119ae194475c807f08213b06037865119923acc62e80ab0baa06c45f08b370286284a74cc5a1156122ce13b86050c1a163c09f86550ca622ca5d4ccab04ee3a0c302860d0b1e393409f8c930caa194c7378e991d862ea412188b38bce22ca5d4c06f175a2e9c5d48e71014e05fc7284e9999263b0474c4ec3888611346604ec18146027408a8b669d3332ac13b8e4d19263a6409f4ebf82fe057404b80791d5b1ae43b586ac99573ab413982770c0a18342c78e4d027e324c32a865318163adc65585e31d713af602080809d7716fc5084eb98ca22cdc509814110993ade32c8657022a3ad60878176916722c42df88b29cef09dc7268c93027e01a47568e771d313ace224844d197d3ac634a81431d5d1a7e39680970d3e1b0a73fc6f30df61a3434e86a10e5639fa756c27704e63a0c302860d0b1e393409f8ead19253abe35e80969d5b195432985e71cee194473e8c0b18de31d45bf844d0baa2cdc50981431d53025c35c86bd0d1a1a5435087271cff39fc0304ea58ed21c9a751c27318d53a7e37d87550e553a660378e830c0a18342c786550ca6179c7368e991ce21bcc37b868d0d2a1c2435e8e9d0baa330460c8cd3089a062c04b4e9d96ba284c11a828a9d3301bc6308c0918c6110c2ea818b16ba284c04b82350d821c441454e8380ae016462d4e4b986a392c6524e71836207f2649c2771ce2324c7418c8b015204546154e83970602846158e4b0459324e738808f1d3209dc629805717de09cc63481b119262e0c0508c2b1cf63a7c60681fb016e3a0c37c4c9384ee04fc1398c8118a631a40d88e9d00ae196432a86530c1a181411085e30b0e324c12f856d03fa1bdc34a87611916174445985c91d4308d45094e978cb2194c307860505ee0dac1a64e719d3209dc629813f1d4209cc6348e971ce23a9274bc1b100ae3a8c7268c0d1d3a015c37b86950d7a3a5c04b4ea180de3a82752ce9d00ae025c35e86950dee09cc63481b11d453a861398c689d3f0b6474f834c9ce33aa47388e9b9cf630aa74cc13f1d3a09dc62980570ca2)) (q (ReplayFast.packedGroup 6 0x254462587a113a1312e32886590ca60d940a981a514092e9e726827f0bfa183c30686050caa085c10e82fb0ac225445058a5f13a20c74187829f1432234c6258a1694bf0d0c1a9427d837e17f4307860d0c0a19546f5827d1c9a2e9c7588c8314be27441a1895105f60bfc10988d3187e15840e68a0a94bf08fc1578c691c9a2fbc6418ba70cb2194c181836712a2297c16e821318a53ac65d38eb106362742758c6530caa0a0c2f58a16974f393432c860f0c0a194c1b182f513a225443d0c343193109f66078c0d037e37ac608823f0cb21944329827d180e09041238c0b174e08f413a801f184202043398c1b0a263a2c50b828313a206941b3427d837e37ac606823f042608845b880a30df230246088c0d0f421e7c605827d036208ec38187010ed21db437b870b1c9239c41a185691d3b0a342e785cc9cab32bc2248cb88df306e411e46d186360d8a157c23d004638b2156c1ab047906fe3078605055e0cec368832d055a0aac15281bf1c9a0cfc37c8e9d0426395417d89669d3b393432c85fd0ca2183c30282f511920b4405d81568df3183c30286f91caa2b4c17a88c88df319642fe860f11c6259c17f82ce837f08fc3288c0b047a009c0df826904ea10546048c0d1842305c02b81fb00e2112437d87550d8230640558349012d1b463688347067e3a7460786f9042608745b88c09183e303402980a31c921bcc3b58709051a175c60c4ea38066018274ecc07181e17f430686550ac23a744b389b3039a395274ec30305fe238c0e68a588da30d1c3684c4b839a165c6254a5f84620d7c73d87611762091461f46d19c9a0cec3078605067e1b4474e821305f6297a74ece4d0cb2194430786050ca63a72368ce4d0cb2194430786050ca61b4474ec2f512ce0d940a981a513551b4672686d114bf0c6c4b346d18bfa183c30686050caa0bec181830b0416299c2b08a5f0c462964363c5930c850abe194832b055e0aac15286c71bd61b4237cc223044230341208c068da308fc6088b8b1d462ed47268bf31d7a05ac61781811d2e2f5402a81030da21b543b587630d8a1be474e8e490076316410a8c429d4709141218c43043e320a363cdeb18223a8c6178e7b176a02643634ea381421b1e74c805300ba1a84351876b0eda1bcc3638e4918b23a745da82450486310c1088c829d3b194474b8bd501b205640a94e978ca23a5a74cc651005a00bc5da8bd51d2f02ec0b681549777112c22384411776305a72ac303061e23226f5c27b19af09b40064ccd85560d1c1944cc58d8e1db43514c9d854a0ca2649cc0b0b42305a637cdeb16e1319613f827b00191a3622584470d1930f615282c09873025c732870097571dac37f47618ec22eac5d74c018ca231c46ff8c6e96bb1da437b47db814602745b34761848e090c61e469d8dce1a563b486a48d23015c762468d98ba37fc62d410780aa025c744810682871944346400d84ee04fc3288c930fb6050c34e8c5d17d23ae46ff805518b611341398c4f00de00341a682d9082a00947168c09030e02dc04b86bd0d2a1b4c083868d894e0d6e28b8c62801b1a7413b814318ba04fc64987db0d1a09cc627806f0ca237fc62d844d0c0a18342c78eb917d21a4432a8653069e0d6c6128181001a178c63282350ba615ac509468d8ca237fc62d844d17d2015475c860f0c0a0bdc74b834d069e09cc7618c4f00de025c35c8c610d1a1754384828c8d3b1f6c09f8c930ca2015c74e82730ec237fc20a802506da38b45ae8bf517d611342bb8e710df61a7439583ce96bb39f43288dff00ae31ac64e8c0f036211342bb818703fa1bdc34a86bd1946299605580968ec33a740a18c9e8d231f6c09f8c9304ee1a446008be88d2309dc64981430c0a04fc328860d199a37fc2c786910caa194c2f18a648d2309dc302860d0ca204fc649814318720d3416c87db0ec201546668dff0b1e01bc0d88e490dea1a4438082390caa194c2f18ecd1d2a0a0c662857716b9333632a86530c1a181462e85e30b0e3a5466647619d92335c02a834d05b204fc328860d0c0a37fc2c78273082a313c6378025089a15dc7168a5f0fd607fc72a86f70d2a1af43b08097050e172261ccc391d3a3a8a66bc27318e130e60a18c39193e09dc61c813f1926194420a80251c5a315c302860d0ca237fc2c786550ca6179c64e857716ba335c7434c3980de050c3ed8c9304ee04fc32a86530ca21834302835b0bc6161c5328c011d2a30e40c08ccd014e3a646ff844d19892eee3288dff198129963288c5d18ca37fc2e98c5b0ad62d723fdc0a701462dd20a1cc9304ee04fc75881431d9616843fd80a714ca0d6c61c4a658ff63ac476581b1027e168402b807119261954329834d05b2392437a86910e0208e414082850bc629923fdc13f1d96168476381431d6211240388c9304ee3a640c081870ff6090c61c835b0caa194c30686050bc6161c766828316ba15b45dd8e7b183d3b3652f85c314c11fee0d8805704721bfc380868d0d221c2437a87fb05113a7618d8e9c98731954329860d0c0a178c2c38e9518713a6602b80970d721af434686950e121bdc7388e991c913b2e76381431d62015c09f844900e2324c1398ecb1d9a309c0c080970d7a1a5437b8ecf16fe088463d8c3d0ada06b40fe4ecf80ae060404b86bd0d2a1bdc35c868d0d42) (ReplayFast.packedGroup 6 0x335a2bac2df09a2338c224806d00a6062404b86bb0eda1c042ba82711df631da2bac2df09a2338c224806d0312014c04b86bb0eda1c04631857518ee168419281b1047515d62688c6305be338c224806d0312014c26a8269191e0b6e16d85d319c115ce31a85f885b7025c35e87690dee38f411f823d035639440fd85750ae60b6a268c2df09a23b5c7788ee7014a09dc6584ee785be134476b8ef11c6e062c0368053012e1ae435e876b0ed21cdc39382771de63b9c6584ed789a20b7c7788f0705be13447788651082a0db471b818b00da014c04b86bd0ed21c9c66b82df1972014c7798ed718b13c1e05180a5196209b46454ef1831601b43398ef1014a3362778ce3700a6025c35c86bd0ed61da439b87270ca237fc6638e3719b23b9e0298ee699cf15c46734ee78ca2141c1e6845706da105c2094cbd81463aa265cc13f1971168e016807a89a3134c26884d305be3b9a268cdeb195d0b7e32884d105be37fc20a8cc306f232f40198cd300da014c052843f04f632cc0c48e3485bf134466584d51de201b40298cd3014a10f413c827b04ea318c6598c770362062404b86bb0d7a1db43b487010dee08ec72485a305bd3b9602983ce9cd3028c04c8bb09803028c22585711d51134613d84d30ca213447798caf1962104420b8e6889a309e413784d109a6062c778806d00a619446008f071bfe104420a841706f23c2c2b485cd0b9e3c446458cc11976028c2258ee49e23062c0368053014a1104787c0970d721dac39b84589e17062c0368f0b19163304051844b1d513c2e0c5806d00a602942208e691db6316a783c0531992317405284410362025c72886bb0d7a1db43b487010dee08ec0fd853905bd300613a84d31e0e3002778cef11e1609ec6594f0b864a09d463b4ef19de23c2c13d8ef29e17134c77886511e16104420b827b1cd232c2785c27b195d3bc61928f0b04ea3bc2786c5691ca13c2e1928f0789a619447838411082e39a4784c27518e939a603680a51cd13c1e13a8c709e0b338c2538c029e0733643398cd29dfb3bf46674f0180a63bfe00480609d6319cc75846c38d86025a77ec67319953bee19281b78b4206da77ccbff09a62fda77bcce309a638c277ac43d19b138c63288e309de719446568cb31bfe134c6574ef19802134c63b470b9cfa3bc40a580b70e153bc662583251dc13bbe7708c7c9ddb105c2084eeb80a60412649c15319263082774c5a108113b9e3398cce9dcb025c35c876b0d423ab2751cea318251c8e3918ee38ed61cdc22e46718d2a1cea0dbc23b0ce213540db4ea980a63aa2770c67318ed06de0db81b50bf13ace7598cc7088a333a76fc24118d93b7635c80969db706c47284ed9864a27e2749ce9319953b5e2bb83ce85bf0b7c16dc2db0bf13b562d089fc9ca339440fe4e4785ba391a4a3c343128d3a1e1a18e8692bf19444af834713913b4e28389c68d4b1a943b486e7033d3b1e0298ec68e1b1a543864ed19c360192767c19b0dce3b363b486a51d970284764c05300c93b1e018805c9d8731f41288c4c9d73014c71a405f80a6017a758c5a119952f26016802f175a3a5c5e44ead80a63a8a346c6510d193aae1a8828c9c8f014c74887550df607ec00a80071c8d3a4602986a90dae3a4271bc44f1c6d2ea65d481fe9d0f194419f89489cc3025c730819e9ccb111c04b4def99060b745f74cdf8036025c732868e8e0f1d543834c4b98963082128c1b904a1312e1928c7c8e3b1da438e472d8e2e1cb2370c7550dc12fce7568096974f1aec04b4acb812e11746f786b8942f31a41928c8284a3094411e49b9868e26e2505c6950d612746192823692cf2cc41fd8aca916f01bc11b48b1867e0d4a455ce8d0dcd1c163b1870490ef1d0438b86b68fe3095c3f8486d834e14ba3d0c7550d351c2e5ff86731805017e66f805e8dff1b0404b427d982239345f941bf854a0b0a0a9c1bf04fa37ac4368e4d0f422fcc37f8c2f0302015464186590cae19440ab8153004a02ec0be8877190631b403780a70ca21054657870b04f2316474381b10ad208e42e687010b9e3aaa385cc8318da01bc053870b197121de7268bf30302029c02a8651055e01fc13a8411197232bc038870b889222ac71e46ff8f42320c328815702a639ec05d8159176a2f54035809d006a01dc35786ad0eda1dac38586ff10ee09d41458cb9115717546584877976a01ac6368239036206bc62c8c43042632623d0ce4d0cb2194c45587a10c1e181443b48ab8c1e18144558877840e0bea436cdeb182221b443b88ab869e259c5d348778ca6196413e8deb182221b43d0c6d10f4121b66f5860f0c0a081c2fe48638baa285a3d0c96713a117f618482f284fb06fc6f5828f0f42304413e85fd0c1e18343028655067e0d1c43b8863053e0c0c45b82f30422082c60f85611162164445547a184fa183c3028e4d0f42085c17d886d12ce0a641a3886292cf0d1c19f896690db1e8413f8cb506a618342fe821d0caa1584436828f10ed21b614c831d053e22dc455859711711e86726827d0c1e181417a87a1053221b443147a18c1e181417a827d0f42259c436c34719311e8613e833f193109f6147886c837f37ac13e81bf0bfa183c30686550f423044607821d180e158450581cd11a62b4c17f89d1174f0d0c4a847a18c1e18147268ba705ea))) (q (q (ReplayFast.packedGroup 6 0x2b4726800d05be300c7828c6705ba041c5fdc0a101322fea66cc00d19252cd63398b349993014c72d4cc380a6300c6258c66998306346018bf7190b16845f54c4b85ba040a5fdcc3b1cf62ef25d4c00d0e1730843398c1a8d4b15c460f44099cd61a8216fc18d03222ffc7268c1a801b003405180a5191609b416f800d0146029420486510c1a18146458cb119b22fec19289fd0b42171466489fb1bfe09ac2c74409801a0294051826f191500360068408855b145c659400d8e16003415686510d4a33046ff8cc9088e3a82352c00d04f20ab422286a51991257e743895e8e171c2c2044b3b86a2257a59ac6511d25102600682ad1cb900362048ed11df6003250bc05300b927fe11e823f1c791cc602980970d7a1da437b86b90ed61c24724857506863a72385cf09055b2ea415644078ca23212156c409080e003420486530caa101c2f38a1705be194459a82ad04e22cec385867319851c2e20382ad04e201b402982df142e102432986550bce2cd459d8189012e1aec3b686dd0d721dac350813d0e150ab63288ed5080e2cd420486530caa179c50b82df00da014c3988cb918b22cec2ea8f030ad238f4728823f05591cc6203806d00a6025c35c876b0e122cd420486530caa179c16f86510e6217544ff833f05191cc6203806d00a6025c35c876b0d42285c59a8e3118ce01840368053012e1aec3b687310dba0b7c0158009000a001c0168403028e312c5de841702b208fc0444b3b8ca232e46568c6d0baa37fc59d4c978ce6318a625c06d00a6025c35e87690dee0b7c71f81fb05b23a1a385cc4b0e152cd620484071906325c7368efe880f09ec13c86511daa285c59a82df00da014c3288eed195a31646ff8275195e31b404b81b10d7615d43b685cd0dba1cc42e78e3d047e090c1208bb5188601240428081082e0564203823502913bb60368053012e1aec3b686dd0d721dac3508f111de12cd6204806d0ca61954641818904ea09e46348c53036215d42f585cc942f102416f86510c1a18143298655078e3bec2f38a1704ee04fc2c78f03166e314c2bb85bf1669285e3288ed51df63c2c13882df0812194c32a85e7142e01b40298651012e1ae435d876b0eda1cdc3988f0d197231b42ea8ee508b23bb46574f0d9df63c2c138806d00a6025c35d876d0dba1ae43b587370d420b7c20486530caa179c50b8f0d1e230c943854f0d997631f2785c4090ca6195477d85e7078e0b7c03680530c1a18142c78f0b012e062465c8f0319053c2e35c876b1e0f1a847644f038baa2cda780cc971dff19cc6474efb84f63b463288ed500da014c7684ef19de209d40368053012e1af43b486f70d761db436e86b90ed61c2435082df189e31b476c80610ad2001400385cd029607ec2e7833d05193bc6204827518d12cee65785a116751c2e16f806d00a61c2a50bc651142e325c4fe85bf13fd3ba664784a717dd2cde3288b3b0b8a2cda204c26b08113b5628b8ed69987145c3288cc318ee338c6ff83251daa332a773c39d07d93b961ba8ee89dc719444fc4edb894e041276bc189031632ca72ece371d412ea621f8e6d1cb91026136840891472ea404b440988123b5c658429399723164328860d0c0a0f1c2bb858f166a27ec2df8269166e31b4149823511453b5e736840904de3c0a209c76d0e61102673682df00da014c32884091cba104c6598cad031637fc657826f1972025c35c86bb0ed61db435087311e023b5a72ec651088210f4749441384de01b40c48053012e1aec3b686dd0d721dac350818905be01b40298413064a1c2e72e814a88271c2c2094ed980a6025c35c876b0d4201840038e509daf3ba4761470b8ce609a463b440985be01b402986510c1a18141e3843f04de163c2048cb318b232e40c58ed6881309bc21f82df00da04f402986510c1e18140c480970d761db436e84091db2105401282690e16042c08b82f29db31af43b487270d761db439883c7087e0b7c0368ed91dca3b6c45985771dd209a46274edb8d7a1da4393843f1db23b94673cce718cd3b661ba8efc881310fc13786bd0ed21c9c35d876d0e621ae43b587370d42194476c84090822105420b836d08b2170c7724409887e0f1c16f806d1e023b9445984090b7a117276cc6530cae14ac16f86511db2104a76bc577012e2cd435c85bf1dc53b0e1348c6c9c97014c7254e81812e3a240824e4b9dfe0f3266bc651082932ee2ea845c94273aec5094ca38d5e1db439c845697f709a463a41b78e0206da352c651082a0de41b6806d00a6318465d81b100660184350876b0d16006c05880b717b62fec0888ca280cb1a94032457580a63c320dbc32500da06da268c8b31db50b7e73682de88271ae43b586a11d8e3b0a16fc65105be13442ba8dff19863b9c66b841319663b5c740817f1c953b5e6718ed7089a01b402981b10aee3942209ccd700da062419286511bfe338c661844d00a6025c35c876b0d7a1da439386bb0eda1c0439b8cd308263b942b58ce0882719441b68019082608ec20b85bf08b13b9e16f84d119c619442ba8dff198611340368c7704e2318c2bb8ef104e632cc0c48ee69de3134463b80a304d2323a773c6511bfe3aa4661457589a215d466bc0a519a528466318ce30c1a1814661858f0aee28422bac4d1199615d466b8cb29daf09dc6314cd785be) (ReplayFast.packedGroup 6 0x343288c6f13f10a4e328895112920fec4a141b788d2379a0a1c00d173e19cc5cc405d84d2017203dcbf300f5017602e826f192639b476b405d801a01741378c930286018432881b7020f333c3398106836f0c94307860505f619440db829313fa0d242d082dd18cd0a4e0db86510a2e134c77c82dd18c506de19286511292254426985a11c5101860308b8a828709bc3288c6d18fa145c77040618446326202ec06104de324c0a1811500c209bc64982931cda0f1c0a18651036e32bc6178ef31972168475b805d107a05745da41b79cda0f1c6498e7d055a2cd41928e6d0ca211242d0879f13fa134c0db8c350eda1aec04b809b00ba2ee2156c3251cda0f1c3288c3b1dee3adc02e881102ba2ef2149c65105be32bc656829309a60ab216fc6050c1a163c19282df18ba32fc6678577052e284a16fc6510a2e0c9416f85a10ce6284216fc6050c1a163c6638ce309a61944192867319ce27ea0a1c00d0ca22e2c5c88b9f064a16844fe8e6d18dd01860068b7f044631aa02eceb7051e3af2015c7630d9500366f5800d0ca200ac6088157004a3974006802b02a6017462c827118da168413c8cb880bb01c4006802b04fa3044328815701762f5472f81590e162f2c74c86910d461db4357805d030230bc6588e7b176a106c03c405d8e1600ac0068c110ca2055c05d8bd517961a44350876b0d7201c40298097088e0ab2015c70b001a1944015805d04e209e473486511bfe003472d86510286018416f44078baa116216fc00d00a619446068be31cfa3084051844d012e1af43b4872719ae0db41e684a70a2e306a0a1c00d00a639346068e7d1842028c22680970d721dac3508cd706f23a8a02ec651001a39a43858651005637fc1fa800d00ba101c60a8c5b014639345fa405d8e1600ac328805d00c3055c02fc0250829017602e83f5001a014c6108c0d18122f8422680a31db239fc00881fc80bb19446ff800d00a609d466b802506f238b46098c0d182a3024605803301460184350876b0de61a94738402b801a054c16f802b04e233647268cc105be00ac1388cd90ca2055c05d870b1796014c02e8bd718e200bc037805f012e38dc083c5171995017616f802b04e23364328815701761c2c5e5805300e2017404b8447089238a202ec00d02a609c402986b90ed61a8402e85a11751017635c876b0d423322015c00d0ca239a438582df020e00ac5e58e4d1d420b7c385810700563934307860505f6050c02e84491de9017615780710ca2055c0568bcb1c9a014c04b86b90d7a1dac3b486a10da6330c2ba868d17920172346c07100a6025c35e87690dee1ae43b587090d5a08fc0068153051638fc2de8e871ca207fc1fd8007035a0b7403d8be704aa2e922bac05317de312c62941438ca2055c0568e4d0daa227a015c00d184233646068c17182a302403884491d26028c006815300a6025c35c86bd0ed61da435086f700562f8c16e88a303f616f40d589fe8057028c006802b01721a445e1402b801a014c763805d180e00ac01981b900520ddc609410785be1c2c0068153020e09c466c8e4d17963304736814289a30d440cc414399b219440ab80ad1c9a0f1c759800d02a6014c0a18071012e1af43b486d3069213442d08f05020913460298edb18ed0d266428c028287014c6388bf7199601bc2538e80820f3a6c328851705be1c2c1a48e4d179619440ab80ad078e3acc029868d012e1af43b486d302860b7c38583491c9a1a343288157015a2f2c1e38eb309a2041c157823f0ae91a3630283c70c1a163c0388ccf17ee332c45984a70fa515d61e386050c1a163c0298e311c7e38f42bb8ebb067a228a083cc871bde2fbc7748071020d13461a48bcb078e3acc0298bc11dde2fec03784d086930f1c302860d0b1e3acc00686530caa308460b8c090aee15d42f38349142515d62bb8071001a32f460642df84f23a6c32885170e160b7c5e5827500a615d46278bc918c601bc3468e348aeb1c2c60082df1c9a2f2c328815704ea00943988bf507be3a740d8806f00a615a42ba8e71088e1bec5ff875505ba3a425face4717e91cc67238bea85bf00343288c171812145c0068275181606c40388c0d01460b7c60d8bbb0e61300613c8c011c9a3a6c3858bcb04ea2f04750cc5d1d3b391c5fb4e9b801a3a4e3288e698a2e0b7a5e5c0a101463a6c7344bc186ea1114038865102ae02b47268053012e1ae435d86bd0ed61db43b486a10d1e1b4c37b8bcb1782050e5f4814302092f063288157017602b472680530362006c0178bc105ba39225e5c65102ae02ec5e58691189d30060068c1704f21c2c0068c0d0ca2145c0068c0900e20b7c60d8c01183d2ea67628bca8e1700340a9865104de1c2c6088cb902ae00945d485a11cbb10546574ba99d861c2e135800d0ca21c2c5d48dff1cb7105460a802502ad2ea6385826f0ca22ea428b8e5a913f014c6018c7d18ce063416e889f1985396e134800d05be2fec59a86d58ca2055c0568e4d001a054c0298071089216846278beb05ba040c36a87630d7e025c0508099184e39ec5d74bfb801a0b7c3288157015a39340298c7d19c6330c0378e370daa1d8c35f8bfb012d2ea61348cd88e17194428b826f001a19445d48415004a38b43854ba984de0f1c00681531d662ea41348eef00de3ac4718c65102ae)) (q (ReplayFast.packedGroup 6 0x1dac384860f0c0a0bec643813d02a6196432983671862029c1a8893f051208d411f82af18e1025e04b821b044204ac72682db027a08dc13e8c59185e320c65a8c430302029c71681ad00e204f40a980ad01762f5401d835b1ca207f41fe86ae86b701c42b68cb906b632c211bc6530cb20d9c726860f0c0a0bec038813d02a6257c1ff84011c9a0b6c352865102ae02b405d8237184a308c5e282dd035a00ec0fd86af80361e8437d42378ca2055c05d8e5f02b2063472682db046e029c1a88e62846f0b6c6298bcf187e37bc0d68e59046d1a967268be517de2f9c0c180a706a238fc11f8241055e2faa04bc00d1716025c1a4c0711cbe05a40ac8e7b1c9a00345c18b6f0fb62d9c5b58055031a00d41a480770d5e1db435d86cb17290d26006823f04860abc5bf419984e21eac13c8348812f39340068b830ff62dbc5ba818d06a200347268b6f00aa01c43288e5f02b2066437487630d7e025c223851717311a460388691012e322c0538c32846f02bc0814061801a018410b8219170d050e01283c280c30174726800d0c1e181417d814300c209a473d813d02a6393411b86b904de195c32a84390d491ae60d08e5e846f0d7c11182368b3f167c4af44d589aa2fc2346c00d170d08de4af800d0cae19545be8b9116de0b741fd8439046d050e006806104d201740a182230d191a9664f895f06920fec11b82dd189e1684633468d8cb2194c1b2805d1c9a183c30282fb193e257c72682db027a054c32b865500e20ffc1fd8c6b17e2063426a823708723a5c62b8e490df61d5436086d7012e040c0578bc501522f6a2cfc3fb046d135616e8c56846f08dc4ac42db80aa015c5f44143827a054c0068b9104de2e7c2d0826916fd0176006805d02862dc410d8c0e855b0a942fc414380ba003416d805d04e2196432a82ad09aa050c10d821504be327c73683250ca2320465284d310d609046204143855a01741388279001a2e0c5c886530caa2e7c2f3814289ab0174138800d16fe086c63542db9716086c64c42ad84d60172083cc390475017602e8107001a2dc40958c0e80bb39b402e81071822194c32c83671812303460280a7182e01c40c1805718362eec04b86b90ed61cdc1a88c05014e305c0a986570ca2194c60c852b148e0fec22d85d7183d041e08382db05590d6e0d680ab087a015c3658e510d7215a43b585cd0e12173c13a8edf05150b6e64c800d02562e2a156c10700ba32bc61782ad1caa32e464180a702fe316402b806d0c1a181432986550bc6161c65a82db0ada3a5426a8e511146167c0d9862f0bf10b6e65c8c830c1a181432986550bc6161c65a85d3166d0ab662c8e6d185e05fc0368c83014e015c6598447012e1afc3b1875309a616ec28682938c5a19da083ce6d020d08de19f8292828700345bf8b95064a1684431410786b63bf40a1810706b6017411b8f010ce6318c30686050ca619542f1858719c2174c2b68a61067e284a11bc00d173e1a3467141438ca6017432c8363020e0d6c0a18c9702863c0430686050ca6195418185e30b0e19cc67085d30ada26e45094143801a04ac5cf410786b61944083805d0ca208dc36985170ca6196402e836706b6050c36a82db055a318a16dc6530cb20d9c32883510d4a0b6c52585bf1d16293216dc0a70ca619641b382ad09aa112402b818900da0b6a352c0a700ae06240368ce31c6e134c04b86a516761af416c87690dee08840fd81ad18991b5661d867318691b4e329865906ce00343288b83055a3a9a2c7c05703f90ab6307860505590d6e13a823780ba08dc1ad800d172204ac64f435b98e20c9464386590ca2194c1b38c3106a2145c32889c91da6332a16fc6bf012d0ab626986a512be046c17d423780ba19643288655055a08dc627832505be0d6c28986d30b1e097c1108c568da7314c6278c610cb2195c32a826308722eb420d824310d10d6e62783250da6318a16fc237189e0c9402e8c530cb219443298367184a0d444e484d306b508de02e82ad05be39b411b46cb887a29922c7c1a31d7908de02b81890b1e1b2c19281b10da6334c21e82368da7195c32984d3025a1494771423780da323c05580970d761db436e8701046e08fc75e8e4f02b22f7405881448d9731dc346c4d302561a922c7c6590cae194432a82630872163c19286cb0d1a322c669824309a621aa365c6590caa098c3288bb11772134c435876104421a9632c860f0c0a194c179836312bd1a36328841b10d2279412184d3191d163e32c865504c61944307860518d22ebc63b8c7509a6106c44789e50ec20d1c11082f313050b7e02e82ad0cb21944329836705be145c02b818900da163c19281b10d4a1aec3b686dd0e0208dc11f8ebd0d1a05640a48145016e3be2352c691191630cc66980a71cc91a4621e8097015602a4615468d8cb2195c75a8ebc8b1f194c32b852b0ca231a46138c7706a2134c52342df8ca6196402e83670cae194432a843902f2145c32b86510ca614ac2c7832505be134c4fc458f8ca6195c2958c69175e309c63a841b06a228b2156c18900da00345be8b9516fe2e0c02b80ab087a0c940d880970d761db436e8701046e08fc121824116ce2de402482ad1c9e2dac04080b102b20512156c3250ca2145c1564575898e14ba16fcbb9186a334c0ae841b101d0ab632986570a56) (q (ReplayFast.packedGroup 6 0x5960b287ef09921f7a5e5c6210ced2f262388490978b0dfc1ec4bc38cfa19ba5e0c06b00de2ef60e6824c8fb317d42ac43c58b5a17aa1ddc3bb00420f123e9c37907791f26309849882cb05943e987c909f21f7a0b2c1650fa61f245bf84b10fb2124a5ddc4f308e2124a3e9c6230fa6191226fc50709bd2ee6238840086570cfc1954b3780d601bc59b4bb780fe10ea5dac5bb0ce92ece0f582d297631a1414f85e2975f0eb424b4b6b8c462daa5d6c32f03d60b5a5d4c6870a492e96034813a973f1a0c2974b9985460d0c1714b958c2215842af805106f60ef23e9c4b30fa52e4615982d28f3b0ecc24c41658fbe0334036806b02ca1dd43c4c7890f391ea6038806f0f511fae25984828f531fac3cdc5bf0b511e26036806f065a333419582a50f360cec19f87890f520bf419b8687171706941b24b878a8600a23ecc06d00e2118423887d8970701a41f94b7f8c4619125bec685053e0daa5bcc5430a8200a25bac47109cd2dc618d80968fb313743ec4b6f8c4e19125b5c4b10c892d9e07d82d4967703bc2494b378506092a59ac0d502c92996259864494c316ec2d449fd80da01c427884f913f92936094817693fb1f244fe87d894970a941964a2d80e201bc4ff4a13861e0b5a508c29906c527fe29a85aa93fb119426e472b80ae1cac75288611d5e00442c7444980e2112436549fb8cd619b421949f989ea13b24f2c37707c20f5a4e8c04b01052726208841506f237d24dcc0a3142d260e27e817c92bf0f3c4acc409142d254627884fb02a2007404149498082020a4a1c0c1029d24fe2718dde8a5b131c293c52d0cbe149a459c0c7029d22ae2b18567035106ee30b81bb005215040fb48a3831a0b7408146af8d5e163a44fc025017a02fc1ef888f8afe160430b486b8a0219ba434c3830702185a431c337059d041e0378325020d20f6175858e90231c2c1de480f8c0e0ffa3fdc2b3059d1f6e22086ca8f5700b420f8a170f43282c03c475381321d4a3cfc4430d950516192818902891db61b783cc8ed702e408547698ad20f623b3c02507ad1d960cd80791d821b923b1c70b07811d862b685d30b911d7e36486b08ebb3b2433884568eb71a740cd475786ee0f5a3aac41f00f11d4e0168a168e9704143a4c1bd0cad096e152832684b3096c12c866e8e8f0aac1944741893e066c45581048e6b11fc06d42f9847e0be2398c37707bd1cbe2b483de84c30dbc1e7425d84c219ac12e417182e20202393c0770e431c5c358471b8d2a3b2238bc695142d1c561bb83c08e170df41bd86168e130a8c16047058cfa37c217cc15901010bc6178860b05f11c0674f83ce80cb014c03246fb80ae394237bc09b1d7d11be236846e8de7016473f46f181e237b2377c06f13a11ba605284568dc301c477246df83023baa2d1c06b0b451b7630c8df280c7014c031414580da05120fdc05703f508e60378238828f01b40a3414b80da052a1e7c059079d01de0358076880b01c420243cd80b20f321e9c05907a50f4602c83d0829301b40a4420180ae08020ffc05703fd041602a810482070154081440380e2100a03cc06b00f108ee037823a8c9f1da432746db8ed21d6a36ac7690e8d1b4e3b486f08d931da436446cb8ed63b72325c76b0c951b063b5872e8d7f1c5c3b346bd8e2e1d7a35dc7170ead1ae638b874a8d6b1c5c3a046a58e2e1c8234dc7550ec91a5e3aa875c85631d8c15846938ec61d4a348c7630e911a3e3b186e88c9b1db4326468b8eda1c6a32cc76d0ddd0ac638a82b080371a6c00d46578d2e006a327c69300351936347801a8c971a2c00d464980ae39222cfc0b700aa39e22b3c6190c9d159630c8df68ac718646fc45618c361582169c61f05a50b5630f82d48927187424944e98ca213a2275c65109d513b632884ec89cf1944273455f8c36157a277c61b0acd135630d85628933186c2b244978c3a126224ac61d0929124630e84908803187424b42d18c3e0b4216bc61f05ad0b3e30f82ce87ff186432443fd8c3219321b4c6190c950d9e32884ee86c30dfc1eb400d801a2e621adc00d17050d260068b8a82eb1a0c2f5417382ea19b40b942fb866a16dc12f42db814e0d4414441fd80de062419281fd02890abe747870084fb16dc21941fd83fa08ea11bc51f0a2907f638286de83331b8437d41538cbe19b41b1409786d219841b0407b8e2e1cd2030c76b0db5017604b8c9f00ba025c64c405d8332017472f81691cf601c409e860f0c0a393404b82f502a6194c030865906c60d244af83ff07f607f41388bf100aa063411b82150ec231045e88bb30076027403d423780c2025c64041fd80ba04f430786051c9a025c17a81530ca6018432c8363033239ec32b865509aa10e42cf4199812e326402e8061012e1a34038813d0c1e181472682f502a6194c32c836312be0ffc0fe8271042a06646408c2d031a015405383511c8a38fa0ccc0711c9a2f945f786a506a206620fec05d0c1e1814726809705ea194c030865906c6393409e815309aa0b6c4af83ff0ca2055c0568bf1031a040c7448690812f018402e8e4d001a025c5c88caf190e2fdc10d822100aa317462282dd035a07ec37d87550d6a07f473d8e5f176e0564035809d048e00dc03b41fd80ba018404b800d1722086c62e8221188a06b46578e4d17ee015416e81fb0de6) (ReplayFast.packedGroup 6 0x254627e895089bf11a426f4b378b5e17aa3d5c09f0f5529860538eaa8dc3111437049fd89f231023f9c43d1d611f9619b8bd48fc700d473d47e18a062eda18fc31f19011f7619789fc8f970cdc5eb47c18b222f923dcc30f17591b7633f86dc8f5b03b45fb479b8822103c238837908011e1e03483ec8f0715dc379477b8042103a3bbc06d00de292a2f4c6690cba1efa26dc4db0f0e01ac03785e90fe61ddc2d68bbd0fc517a63c384db0ef60a5c03780710cba29842f4478184ea17923bfc5390b551dee3cd877b082e1e0c2dc807100d601bc12684230b56070c1c5853109a91dee2da85b1145a1f923bbc7f30b621e0226dc7871de63bac03684db0cd2197403587e10f7214bc0c981a502c61dda26dceeb0a0a1e6c036807100d61dec3e0842309b61f841c583910fba1ee477087ca8ef71eb477585050f3601b4038806b166e3bb421184db0fc20e2c1c8877f0ef62f0477047ad9dd61eb2779ceeb0cd219743f087b90a493bc60d385288f733bac26387b89ddb1f043c04bc19dd612ec3dc47c38c4e19023e0c5b50fc51efe25d85248f3701c403787bf0b5a16cc3e0879b0f851efe5e087bf0b5e1f943f18eeb80e201bc3cd4bc197823bb42db8eea9ddf0c846f84eed945a1e02775ca2d0f811e2e31686748f0f3bac3c785ad0f1628b43c34eeb80e201bc3cd878a9dd318dc772c32107fd3b8e31b8c709dc311c43d440dd88fe037276fc6130b153b7616085f709013b6e05186f292bf1dac09d46f392be1bca76bc1b104013b5602680fe9da7165c2ca8b529da30e4460a44ad8966118c2564ec789f2124a568cbe50aae14d456841b78a0e06da762c5c30b7e2ac2761c8f114fa035440e4ebf95fe0e4456a4ebb8b22165c55a4c19955e30645544727805a1c9a271c0c909c53ade23884e89d6b151c0144eb38d0a179a758c3710832100a393c0990e4d3a9e01f855307313a8e33e8ea186320ffa726c4fd06721a0c7264e9f8b8619da74ec5d715953a6e02580809d3318943214e97854617e274ac5770b1d3a4e0b580828ecb00d43b24e918dea163a747c4e502a136860c080a7181136166d38da10b423612745c18f094e0412744cbbb07793a1e14183589d0311ec1de4e47831a391a73fc18103351c5e38b86e69cf7058473d4e7d80de06c43264e7b813601e23b2c1610ec91d7e01a809b0ebd39e630884009ce313fc1d98e6d8fde1002734c5ad1965399628686bb0db1398e097817c9cbf06b40fd4e5d846a374a72dc5c3068638ca72cc6a1142d39560d886fa9ca307341634e4f848e38f2726c5b10cdd392e3948ea5037a3abc00781049bd314fc2b046f78c3e37a22c6c06d0ded16262c686070b1139260178a168ebf05843af4e458c4619d2289c4e50a252ede2db8bb69c7f06b437d4e3786ea100a613c187184d38d623284808ebf01e43af80da9817302c50b495f8032001c4af4e318c720c1c6374e2d8b6a19ba386c70d051538a634583969bf318ac2e186749bef0d0c70a4bef86722fba6f9c27f045115ce15184630ae537a619b8de89bdf13dc33747c98f920b3a6f6c53f0b15377e35387291c951bce379858e99cf184430a81c099c706b42c74ce18e2e1cea399c43d0832100c1cb871d0e6533662148cd786f21032271c4e302ad334e269814a999f0e1c30b4ccb89ca38022f2c5e50cba17a2664c0c50215331e1c3840e998b050426c4cc38b2e38aa660c473077d32fe29a8554997b13f42954bf786022fda09fc27b027d32d63118640996714fc2af47d38ac2157c02887d2996316fc7294caf856e03a416a4cad8b7a14e42d24263867216dc03f8262994b0e841d88028993f0c540348136828700740a14c9986860d5264bc4bf1775324e0258088991f11842fc4c8b9ace35c42d08d7a990f18dc6374c85819a0b12641c1e305ad320634084c306d120f641e8a1698fb01a41174c7789922f6a63ac1cd049118ce31985390bf131c618d8c6f8d020ffa636c4c906d131a60d3836a98cf0aac631c34718553186258886c98bb01a409c4c5b834e0d925f8c34717e131661c8855498a70e442404c4f8a0610e2626c5051c45312e2dd8676988b0d1c33b4c4383d61582620c4bb092130fe314864298770a8c1614c39839a30f261ac5350aad282e06682c28b4700b450b8a0b0b4530ce19f8e2297c30cc45f04c3188ca120a617c04b010930b62e28e32985708d41934c27816e3022612c071088e1b2a611c1ad03a5308607882d6983f094c0424c1b8b2e2aca60cc5950b262ab260bc5c31575305629a855898270a0c1a9495992b20f3245bc241116d3046016841b00f11cd601e8734981b11fc6068a16981f02bc05b8d06981b331406d4c0b8c9a1a8a604c0551d01301e0288028980b06bc12288b698071514600c63b0c2d0abe14482af116d2ffe226856b079d2fee060810a97ef0acc19b82d097eb01d42124bf38bda19d25f8c2350b7e363a5f7c50300fe05f25f5c4c90acd2fa60d384f90a5d2f9e29985f897cb14cc2ab4be3899213f42944be185320daa5eec31705a12f6e18e856297af0c645eac0ed05a12f460f182ce93fb03d418882d08fdb1a0433747df89f219ba3d4c4f909211e2605d814e8eeb16fc33b41658f521fb40b2806b0f121dd4036816303261f7c4fe8b9e8f131e243ef4bcf871612023f7c6110abd))))) (q (q (q (ReplayFast.packedGroup 6 0x14142964a7994f212cc54350c189fa1a1c70550bf97f605da85ec5930b2e24d285dc62b163d42e60d1852e87b70ddc1ed50b7844204ca85ac3fb15853cfe2328f3ea1670c3c5be50b1a0fa0b3a857c0a1142d42b61c88a74a157131c5cf50a99176073449e50a78a0a1492852cb2318a62b5a851c069098e0fca850c62d0c5e267a84fc5bf0f1542762098738a137132429742b18562195a84cc34318253eee2328fbaa12f16442de9072a12b3d1c57550938a72169a848cddb1331423e2588dda9d6b151475a508d8b5e0ea4219508b839a155a844c0690455421e7ee8028a10b0e8c20050778b7e41da7d3c6851f4d420e0348309045542060e6907f858e0b0406685f520ca100283ec1d903d200a283dc63b041615141ea858aa0f30c6c5be4df385c20d4c0fc8df2a0ef165c83950758a0605b421a5073986a176c120905aa0e30e4453642df85be1a4c286506f8a0a19e2836c13d02ed41ae281905c97e72fcc2d350698676304a833c31707f941961c58558a0c716fc82d4f5381de3d4a830ca0b02ed417e29a85f8a0bb16bc5e14f459e8a136282dc5350b4d4166088811702ed415e1d49008a0ab033479e50538c463774322505185fe0b42827c3150fc941361c5904b83d61352824c6990e49411e18e8b7ca08b19747725043994a157a820c5bf1e8140fe30583fea07b18ac546503b8506176a81cc3b109a940de1228422949b04bc52650358b7e19d2819cddb11953e4e7c98632a06316b46f4502f8b5a13ba816c31b027540ae00f8027077940a632285ef0901300630d8c00a04f0fec2104c018a7e3002812cfa116fd408e0f684ee8c4b18a4312898ea0430a8c31482e0a03f15dc37d4fa194f63e84553501d8a0203bc80dcc2f02f540662838de6a02f14e42de85a6a02b08242c550138cba1582808c1ed09a9403e3138629132d403606d877d0335402e1bc840ea013140407784c1092d401e31d820b0a7e161a802c3fb1f11400e2d68bc29f2b18ec7ca478b8a0e1e2a800c13d1bc13bce0668ef29fff0f5c2c54f358b663cd27fec5070ce93fee2df82929ff316cc1d98cb29fef16fc2d285ed0ced3ea61418fa89feb132c2b24ff3850617727f8c53f09a93d7e2348f5e9fdf2adc2cb8aaa9fdb189c3214feb8b66157a7f4c4c317b53f9e14b82249fcb19a42f04fe3839a30527f0c9a51fbf333c4524fdd8c76151c30b4fdb8a0e2c5a7eccddb117939b60778e6c9faf12c43204fd58cc2179a7e9c43b1d7a0fb27e8c0cd18753f3e2a181db0ac13f362a181df0ac13f2e1c58c149f9313042494fc796fe0a8c25882c3019a2eea7e2cc3b1bb6033425884929f8716b47974fc184fe297a7dfc67d1dc93ef63428e249d6716c47594fbb88d22b8a7dcc46508c62c32539c39114e53ede2a685f88fb31f641604fb58b8a18ac33a4fb38a0e2c3a7d8c23104c93ebe0af84229f5b182c30985849f0b3e1445c42c58bee0b127d5c4cb17b53ea61ac8fa9049d2e1e2778561076e2e1a7d4c161058d3e9e14f8362966f1a1459b4fa587162e0a7d1c63b05ed3e862598a889f3f14fc7bdc63b1ef52cde14f8b369f3b07347704f9b8cfa3e5e31c8f969f3312cc4884f9786160ffa7cac20b0bf93e4e23e82c28c8f13143234f91896626627c7c04901113e362dd827f0bc93e2e2dd8f40999f07343844385870a333a7c4c5390b8a16927c3cc4b0bc1093603a824c9f0b0e447c1c07508453dc61518f709f030d4c1a1898a9eff0a6c12f4f7d8c4a19127bdc20b0b153de614d8f689eef0e447bac0d518813dce2dd85e08a930e1c2a44f7183860b027b7c6850bd53db60348228988331042424c5388c6314a7b5c37f081d3da60f3825e9ecf12cc4174f6584f6179a3b9cb350ee53d8e3408dde9ec30c241134f5f8a0e135a7aec59711ed3d6e3168f598a0e19e270bc6391c2d3d5e2838e449eab165c55c4f538986124a7a8c0cd037d3d3e19f83269e9b064c1aa4f4b8c3219fc3374f498d0614927a3c4b3161d3d162fb82c09e870a6c1334f418c5e0d0c33b4cbd834a1a1c65e47e187161f8279fc46316153cf625884829e7703540df4f2f870e3cba79cc5951c553cde2598a909e6b0eac6594f338c46191425989189e573cac5bf4f3181820542797c3790abd3cb619d86769e5712cc48b4f298a6616442aa4f2788ca121273ec2991cf93c867908b009e4b01a41f74f238c6e1612790c5c315f53c7e46b834311793c762df85c515653c6e2df85c516953c662df85c515f93c5e2df85c512693c5614d85e69e27141c6fb4f118a0e2c42786c0ab1e1d3c062318f00978718645e14f0b853a17aa3f5c4630fd5257e4af81388fdb18643f64f098b7e39125dac62d17693c167628ab69e0712cc5b74f0181aa1faa77fc0d518753bf606a84829df707cc24c4ef98bea0b0a77bc85501aa2c1277ac5c31c653ace14e8eb29de7070c1634eed81aa0b0a770c0d5058d3b3e19f83549d63079c2774eab904a3a662cb88229cfb079c1334e7b80d204ca6efc29906621b42669c29b0bd532062418c418bee0b0a3a0c1850e81308e0528ece820f06240834065814a019206ec03d01b9306e2c98e988ecb026c3b24bf7814a377a399c3710e652f8e050819a895b189c2564bd780ae39f25eac18b19a52f060d18be2976f00c46114bad8b26306a3aac09f0ea9) (ReplayFast.packedGroup 6 0x35f28aac67f0a5d454e054819aa2870dfc1ef4e918e560f3c009c01300321bea5ebc5ad17611d265eb8e9085cb0b948a180550e91454607a82d68e1b028c3868a16a29f06841999078901f0c5c0f59013059e19ac330880f0ac1404e305861320260ffa8a3c315228d4536871802901c20b428a4cdd922911efe27c86830f7d452e0f5853f059e19ac2b0514981ea130424a51478b5a07ac7e781f50ac20b4c1be804f01c200a28a2c611198e13b28a1c2e105ca06340824c038c3e300a3a7c50d028e39cc3a751418462096a377c32f0ddd44fe19781eb0ddd3d9e7b388288da30a7c34286d0a27b0c7489dc271044d44e618281a1012d446617e8e1c8ddf0bf43fd42f98a6a44642ab4145828a0be437744078156101a89bc371007e195a6c9c02f0162056c05081471b26285a89ac18f093e43fa899c44b0ed944c621f84a10ed944be2228375079944b60c28be2a257030474751298ef6020a606c02f1819449e1b7912588fe0e5a75bc4f31d6d12ae0e1822888d702bc23584aa8e0311340d687009677140459d4fc98a0203bc7e4512389822eea890c4f31f89447e1d683f2a23b184c30382f6a2370aac19e82e0a233416c0e1823104bd43461d68cb2a0a30cd415990509cfb0cc473e50b3866e4342846c32f21653d4e2808f529f9b13fc8464e858b6a3ac23cec5b30f392f0633f8bc0829b13dc0a64e4b8b6a3f325e4c4f3179131b631c867f061a31b25fbc0551d092fa63438be8886f01547254435886e19a421a47018aee1c0474a4959830243fa36fcbf7037a1b7c00b800512b1445e87187caa1970a6c0f1822ea16f079c6f44bd1866a2f42808c55f1f9e32927e1c3350cdd3bc602783bc9cdb042c15b82d09b3712fc7634d95897e3bc2621c53f188510ee15d82b90a7e41ec652901121c10a461488266837716b40dd833703d60c5487241bb8b5a06ec21d833900fe079c7a1455d867e19da21dcd830376140c2d6843b076639b221dc1bb222e16b47e7855d0abe15047e185ad0aba157c2a086130c223f3c0dd8fbd222e00a406f8fa11b2a037c2d68503087613bc060816b099a366a2aec1bb222e16b47e783a50aba3f0e01485030a2a05322aecfa10ab9354e08482f68abb16b40dd91190aba0e945c380df0c2618447de8d531b2b032c0848511099a0d345bf90ca9aa716b40dd91190aba0e945c386070c263ef428180c11f8610e40b58d53061242da6a9c34d0a220a5c2668b7f21f6354c6ca51198b5a15840e188ef187a2762865d0fb1b2a432c6e151178b5a0edc8114fbd8b5a3ef20ddc5ad03760ce414d87811ef1445629f91138c76082c7ff50fd8a820e9c2af50bba20213b280ec4ef0ac215041de4e63867e233a6cfc5cb0e4f0a5c2f241bb852e16b40ba82970b5a3f3c0dd84898cc217aa0ddc61b0b5a1c9c28082970bd6194c7078dd9091213bc2af84010c26181c07381ba89131c9c70783a721ae0a5c39383a70c3616b428085eb0ca6383c04284b1091212340be812d1cc608bc0e1855d1b3e188487e4e0f8b5a0ee48114d9fa03a00a46ec8e0e8e4f16b439382970c362e5481184ef0abe367c30686070c260c240dd8109216f081c17b4d9f838605d488a4d9ba16e04d26c9ce730d4505ce0b98bfb02611c9e3938d838b5a0a5c0ba4d298c4642ea67dc5050a511c9e6c18727185e33ec88983091f4213346c98b7f115133ee2d685eb0ca6186c2b086130c0e204402287d3861208ba393cd83185e09a42d6872703da157410f8211043a0ef43e98377099a3e846d18d9b1a5233ec6cf8d75088a15c404c86f28e4f16b40ac861b0ac218343098607102201143934d839b06445c30d85ad0ac2183430986071022011411482790bc943f632290fc9b070a7c7d0827f16fe28ac86583529ab318ec2c54727899a0c247d08d290e4e360c1228d58a22f070c88ac8ef0e1225d2657c3b9195d055e238847502ad444e1288780964730ac5914c038566300a888c2a105a1319650e84b3143d0d6e632835aa21f03bc64b510d84820d4a885c24104b54426330817ca20f16b42b04d939b06364c1218d289f873f0c20a5105867e0ca2862c6091ffd05360a690c4a2073f0c207475580721d5285ac23514952c3658690b5164544061bc80288b1b106c2c650ff815e0412873d0e710b508e62d08238a1fb24ac61e8a08a1f73f6c59750f9987a280285dc62d21752e663178b98984f129c61350ef881610ca6cad0ef10f1354e6a98dc306a2365287bc4f708f2053420784eca1eb18ec8708616a1bb432c86e50f3867e2502878c37721c543be4b589d318ce299a876c10b026143ae51e833f13dd43a617b80c50c2d439e46a8235127543962b08613059d03960728028a1c70ad415b8028995f0cdc1d38caea1c30ae415d8028a1bf19d433d862b142a0cfc5314caf81f632ba86ec9d3068e25aa86dc27305e532be65782d5056a00a286cca190b8a2852869d0d30ced435e2808dd90052039c24950d582ae05ea869cf41067e252a627c07f189d1c9e67d87271a51434607682d6a19f18541794947867e251a866c1a30a4d353e6cb8d9306a2353a572cadb0a0e2b924adc9c5068e256a865c343067e25527a5c4fd1e9502f605e80bf0c2d428631190a09cc714047318492a19313dc27350c7867e3bd2862c47909d1430e0d1852c950f)) (q (ReplayFast.packedGroup 6 0x348a8f6d1e31a39160e0128582a3b7476c6844acb830a2b2a730d1e308be346402c843f237e1754692827504f6343c68a806f03060d44730445fa3c6348c2eb872308bd47ae8f18d1b19c247a621e84568237046c68251e787ca0d828f2c6b508ad478e05280a923c5028e05380a323c734240958ce8a3c31b6439683d0a3bf13e42004e59842e344a37dc5d305191afe36580071cb1101e139827704da343c6868d1100de06c435f80a3080e1bea8ecc0a51d71160e2c183de981f086c68946bf8ada4762339c2711a1e01bc1358d1104f2349402a80ab088617543618ba70d7e39cc2e485a10ce6346c6908517099e13946838c0f064a052a786c5d51e192b2e2208aca907b20f468551dd80de3aba8edc1171a2547260488095087e10f42218d191a3634948a1826f23923442175c2eb03fd476613d8d24980f1c2c60351d78ae2348a8eac0a5142d04ae0958d12844734441118d12a3a702ac2eb845c801300246914e5580de39523b0c577089a3a945ae83cf00323a5237ec4e51bfd101e2b68e770dfa1afc3b085a1080e346a3b0c76123a3110c68e51cf8ada473c03791cca39f1bec0d891cd84e6343a41ec2211a25101e2b680951a3a002468c837f1bfe20f468a82731a1e39dc37e86b5080e472e20b840e907b06440c48d2109ca341a001c003002220f28e4cd230b0634342b482751a1e01bc0d88e770df61bf435a8d1d0bae10f422f8d1b0e47105c7b547139d9233a2004c56b0baa02ac21f80090e460f3a004c5d5015610fc004873b08b9002600c80090baa02ac389828b0ad61a545ae8a170b1e33a468682151a1609041388d0e8e271754055843f0e261ad422e51af887e34724e6ce951a31046e08d8d1292cb124c59d878892c716c414d9182929b25344b18347139925361a1833f1299253e4b28343067e253a4e5d1af12c20d1c4e551c797020d445c451c5947a205406a88e69a77140c2194ce199c234ec20e8d1c99c3107c20c8d1a88b70294670845aa3870dbc5ff51c19d7e2d528dfc43f08b946f60b791ba8b4702642d151bb808e03fa8dcc41908b6168439c8413080946de02780fe88b7106422d51b5814a338422e487790ee11628d9c379078146c600b83cca35f0cfc1a1894aa1e70d0c8794eef8cfa3bba81ec62d2079138683e82d2884f109c2708cd6a35b0a7c1e251ab853e08ba855c4fd034642aa8d4c20b0459447e034911ea34f0c045c851a5867a30aa8d1c20b0455447e260911ea34307ac818519f89f212ec5d74e7d8b6a39f28cec4bb1d8d466e2d785e0a33314e48ca51978a7216f48cac2350b4d3dbe33083fe99ef16b47b74cef8c164052675ccf719d609046774cf78486091467b51939ee215828c8c5ad0bc53b7e3058ede82bb05740cd4a11866228425c3c5b3170d463e330866b19a546365e284389ec3082c14d8f60a317078c8594e798b622f0a3cec4ff076639e43ce518984ca09a41335187804a11dc0a789f89df716d41dc8efaa30b150c0ef879ca3070cd40f1825ea17b0aa406782c29fcb3f942924931a306243a496d0bd125a165449851838722240261bc0a5014632220d9c26b0b0d06b60d681b3058130762fa82c08813018c204912e826704cc60e86190c3a187c7d08a7711d6068c06a8818983b12c4332865b0c3218742978fa0906329ec06a881a826720c4099482f9cd61c62099c069019a12c409d8309026620bc61b918302b62fec60e5183905e01a45cd802f00c61a9c347882f186e2e6c06684b102760c240998bfb183a05fc5f14fe38c36186430f893301aa212a7a3c18d21fd20c6418882f0c3238ac58b483180d212c441883f29d5b02947564831834601a44178b9b005e018c3538691096a0e2c417861b1e8e20c465f88349e8f186c30f80d5122632fc48b4df3834e41e258fc84501aa2bca56fca7d0b2e2a0a56ec2a30c5e0d0c38481c31be5267e0d0902c9127070c61e482f8c36186430e861f105e246c5718b1d01aa20e44498069224e2c942c88b1f0c32187c48d85ff0bf6180c104858704f609bc2fe82291ee2267a481c297040e08b2449c6190962199432d861d21723e82417c4b10cca196c30c861d0c3e224c4178fa111d6035485c8818905f033425886650cce196c8938069120604ec099830917f605dc2ba882e9207186c449861f1206165c7a38913034603544184903962a24640d180d5106d224e258861b0cb61874331861f15ba240c2cb8ae114ee3e942f5829b15be3f8c44951278cb6198c6fd4adb807a449a417c61d0c3e20bc48880d515b531163178c44a3030c3c7d3517f8b76416a17cc27f05f121ae30e833910d545f60f3917b8b6a15828bcc4ff0766124267ac0a319e945de15382c299eb029c0558cf4a2eb187432884f30cdd45ce25f8496a01b02bc0c0900ca2e3010404250b78b6a42da8b7c5b309dd45b62808400a19f0bfc3fd4e918c12433a4e7c5711d2125964e7834712c91e0e2268782a2d7060c05486c2a2d3082c113516789fe125a706c67f097a3832387c68f0e1d459601680768e2f00b438b5163816e04128b0c0b7028d457e2728cd68513090c144515d894212d28adc6290c4e25c28acc4f91b5535f600e8d7ca2af1c445304dab897e14ba157c1af04820aba6bec025077d357e35286b69aaf355c2b88d5f0aa636aa6abcd570aa6) (ReplayFast.packedGroup 6 0x19ac16a445f865e284a22dc53f2071101e159830101e20b4a1efc33902ed0f4e2b0866b0ff50d4619a81e3219d0abe32e866b06c509863438333171508de30f8fc284470ea48b34221862a432a10ec33716cd086e36480da83ff0b8c24f8e1483f742fc09841ef83de03f416a41b18cbe059632e8432829716dc627411ba1f619d2064c6130c0e0bca051c44103221b2a049c65f2211004e05487da80230cbc88c400998322eb475d8aba800f147c2894003802233a400180071a0a063468a81b104f6101a003cd1d0362052c68c80091a1a0044674801302160b6404986a11cea19240fd81ff1a1e001c2b491430e62346c68b827502363492049c01119d21bec04940038436343c0d88093001234340088ce90146014c0648eaf04ea34940b28569000505960048d0d23de059210dc1b10126004467480a300a601bc75780c9802233a406480928363472468e414b9a3a024c0048d0d002233a4051843f23ae1bca004c2791a4a024c68e82771a2a00446748013001234640a58569041e042c682818d0ce504ae019845a812734440498d228237338422d837123aa16f435086c10809024e15780930ada09bc6924093855e09a468791ed1cee39d435087130023088c68e87610236028c691812b1a1206040088d19087e273a008c011025634240c08d230bae028c0498443087a349468d827b08be34548ab873e8127015c74e40119a4601c404980111a360dfc8e9873b16ba1cbc2c74199887e09820a5ce591a220f7c1bb8d1700660dfc68d845b0bae348a064c0a30e3501ee0c28c248027032468c91af23da066403d8d0d019234640a58d05002634240c0821c8027032468c807b1a1a004c692826f1a2204ac67491d71db5004e0648d1900f634342bb91ed0332052c682801303021e0c6844199a3da032468c814b1a0a128468f821b1a4206640c082371a11066603d8d0d019234640cc8d1504e609ec6878d2500de06c480f41998296341403d8d0d05ba086c69081991a0e08840388d1b0477139428b422180f634340a58d0500aa3abc5ae82211a4a09d43248d0e8443032468c857703fd01ee1388d0f00de09ac68880a30296341402a82771a2a063436586e300f634241a8818d033d01ee1388d0f00de09ac68880a30296341402a82771a2a0634361807b04f2349410d8d210332341c0648d190442128468f851f0a26143c68d84cf0dc108861358d110146052c68282771a2a06341388d0f00de02b4604421b844234340a58d05031e39646888d130146086c1098ce91a1600c42c14221a3da052c682818f01923464253821da3ae004e395801307a5066610e8d25033234340a58d05030e01b40648d19015a47b468e843f17ee0b7413d8d14843b47b40648d19089a0664686814b1a0a061c03680550dfe218410e8d11107a3a5435f8ce8843b052c68281991a1a344c0648d19089a061c03680550dfe21842bb821d19c6342a0ccd1ed0332052c682818700da032468c82791a4a344c10d8d2319d215ac75441998192346422682791a49032611d80c904123432064c22119d208ec2b480c90296341416e81991a2a023c1398d0f1cee39d478341998296341406482dd1a2a08ec2b4819904da09cc6888d0f01463952110c0c9029634144478761047606640a58d05025634240c08d1d23c615a45d18ba11a2608846858d231c7e473c0368d251a0e16042bf8e108333066467480c90296341436b888f9a2a0b743b0cc0f1a191b5e13d91d11a4906660cc80911d9106663508e751a3a0664686823b0ad203240a58d0505ba39dc8e68d148b0709c4687806f1d71032601283d7019206f435386d719d2160c68886fb81463b220ccc44303311b5e06486d90d6a04ac1f18d091a3a345c8f58e610b063442064c14b1a0a00945d18ba10dae345437d80950302061c6848d070256031c0648ce907be223c203c4071a491bee0a58d05015a040a36bc14b1a0a02b40c681028b07052c68280ad04de09ac13682691a4a343468a8d0f1a4615b476b88610dae228a157ce591a1906662c18d24829700940cc91f10296349413c8d0d04ea343c0d882af23ae163a157c14b1a4a09e468680570182341c13d8d1504ea343c192826f1a22028c8fc806d015a009437a8b5d1ce647d475741998296349413c8d0d04ea343c0d8826f1a22028c13d8d150182341c06280c317462e842b4888f1a3247dc0cc858e82970abc688826904d6343c686814b0dea1bec2b48e768df7052c37a82af1a2209ac68682691a1e06c44e6823b804a0f7a0a5c0c11a0e0abc688826d1a2a09a4687832504d634340d891f9015a00946558e730476052c2d091f2855f0abc68c87611a1a009410483de855f1d8468682af19d2014c0608d0704ee345405191f900da113437f87110df60d448ed46fb81461bec69142af8182341c3b08d0d04ee34541388d0f064a34540958d0906a2028c15782151a1520f605185771c7e20f23b0d1d100ae028c8fc80c11a0e01b437f871123f634543b08ce90256342453085d31a451d868fc80570182341c0368eaf004a3b643b08d189db30f7c2b48ed8a3f7028c8e78d22a3f30304683809502fe06246848d1504f604ac6928ce9080f101c691478382561e0c67451f7831202b401283251caa47d60a5844523e7133c20a8d1aa3e30f7c68c51ef8ada))) (q (q (ReplayFast.packedGroup 6 0x25fa84dcf031519421e7cd896c8f0716c43c1508589662a2a83cc927152141b654290ad155d41564b888eb10323bfc53b5043a37600a46ec895d87462572072c0f701c940e61b7839683e307c42da90e498b70c44197868718b53a0e34383331d05408e07d821d0c2a45b280fc6151d8d40462e2905a977313cc5dc44bd9c1a12f43048ec6a01f10fc1e64dd3867a44346e94fef8672097a7eec33900fe16dc1334f4b867216d47a54fd7811e285a7dbcfb709013f0e0c2819a9f5b2dac09c4f6581f60cdc8b6861505a124e625f87a88fbb16c411b452589f2149218fc31f0986130425f831b065e24e43ee8fad1eca2a942cb8a9e9f5b0c7c18d832f053e2df40968209045924e649c8f65863e130c26084bf154d24e618d831f097e0cbc70e900f1fae0c7a3eec0091eca0a7c83c812d0459162e4e78dca863f03d422f87dd0c2a125402890f10926197c3348311056e366c7e1860b063e0cbc7d6893900520e9c7128c830716070c309860b1fba0d8c108858b153e00242ad4fdd85420cec5518c2b11053f0e5f48fad06221f7430a832f13b224e649c914d073e45227d6c2b50fb939c62d98e709ef3140424b4f699d2a17626c6cdcb1b7616846c64f6584f209ac2f2489d913a12cc44a4f5d968608d45014f5592923af427d827c8c033fbc5ac8f5516c5032e300860301953d0e43f81b710f53cf61e083bd1e5716cc6f44f15a3c204126a1c06f00da350a0bac5b102e93c4e25d8f0d89f2125a785cdd908013bbe1c88424984f01b46134edb87aa3eb276ccd1509293b5e32886171d7711e475d4ed5834613f41ef4ebb88ee00a275cc311012d32ee2218cba9d533b548db8498885f10bc4e84e9d9bba2d42001ca170ea600bc0014c83866a320a74dc27121b53a6624f8bf680f710f4054807b1ccd3a5620c85a49cef3bd445a4e6588863c32730c8b5117616444574dfd9bfa2fda72cc6690cba42e272bc61508e611d483e821c9cab182c3098586887310e474d84329c9f12fc7a88ec699a719843358cd30672204c19888151072215419f862d0eea214a71bc4bb170538b61d48b829c2313041114e0b853619841e24de3828233326cbc5d306a536561368f649b27009401080fe9afb392c8214d5f83ae07940144d25867a1d1a691cf5d11f134865a68fb5169d347e6be8d169a3b056c7674d1b867e3272424ce9910910c9e3a3832717ee395c73b40c38186042a68cc2750b0d345e0a784ec818f031c0aa4d1581c603cc014415d82fe0572689c17f1b253446019872e9a1f02a48df42898816461a04ec09d051131663088c5896bb111471b4939898224e237dc68716b915fe34286fa861b0c342bf476d887e1db20f7c33503dd343627f90849a170c548c54d09893a44ca5bac4f316e9341e0b786e09a0b05a43794ce98c0a18342e6858b0ca237fc13d805c99c7391486f4c278896309a670c2bb21d10a461988290999316c47a14be9897e2fa262cc4772189313e27a90ee984b13ec2ba4c1d8b6a3de260cc2b91fb9303e73290fe98070d8421c415d813605725fbc18722c52ed622384190fe642743744bad89f605942974ba3848645925d0c09d1c9d10562728414973f13ec2d983ab0865249e2598e0490d716c4435435f86be249a5c5c3f30e620fc259dc4711f9124ee2658eee927303cc1d784948b0b14fc6f682790b0923d610681c086bf23d41af893b06421b72183c30704c11dae664876b092524be1cf8490923b12fc59d491789fa382a1afc35f1c5624e447a8597171624ba485c0cd20d923f6181826091c70d8413e48c9867e3d6a323c5c30bb117a626483210acd178630d8e2c86bf0d7c47a44c589923bba1afc5e10d060d7c33485ad0b5e17a4292892f11fa242c48b84b118a50d7e263835f0d06178429284f912163cac49d435f8bc21a0c32384c50dba05d448b86390a4a149c46484f106be247478988e297172dfc48b84b312162d9e1d6919f13fa03cc0718dd903b61afa5aec4f91b2916f630e85bc91a71a0c27d852a8bc3234c2828683122e2ed42f048d38d0619a44698b5d213624ea5aec91716ba23d425d8f0312152d763348b9e91a7141448b862d034e238c33c833f11a529862da833105323da2509c14f2175273e4e78b610b8a2d8a4e7c5bf0b862d7a4e6c075049d257627f849086270c4c42b895d1fa221724aec639019a0c341fe84b10986257443e4313862603d4066867d10fa0c5c6f884b112bb387c43f4319869a365a189c88b062621c407a887d06322574441867f18da0da442e86371cb6221a4aec87f08c64152189c0f510fa21fc23180cd0d023cf4197831311470b3c3058368911f14cc62c4459887e116241ec039072e357c03c47fb983a155a3efc5c52125113602c844c8fb703242c346df887e1b7a3c1c67d1e291df61d5916e8ec721a41eb47618046009c8158b87078102560278762812312d43a186d51cd61b9c1e680950122066a397d12d0d3a42ba395d1530efa1cd2270c31509f203d4249861508e611d427047138566300c84346fb866216c48ba46f381760542370c04701051b5e4a3895c8d3f009c11e444da386113434f46c3862a42ca35fcb7909a919ce2d786831bc516f634187de8b0711cc8894581a0223f3c5bc8ca5204515fe265863907f915de34285b11e150b5626a84ef0c26) (ReplayFast.packedGroup 6 0x2ea43de48498e26165c57b884895371c4c2c9859716961c4c2cb8af71549284e2348b2c90d321a41f747c38fb60022074c0e900511c4e389863d00121f0c3edc4c70e632e0c3988e128e27284c38988d31515083e1a5820f0fb6025a389ca13153618f4469881d21961c4c54b8adf88d2141c662471395361f0c469820b0ca231646d587131f6e2b7a509ca1315ee2a2a509ca9b0f862bdc5118a13152e141c61989da942713c41058c590ca2207431d830905761c4c4788f0116fe29f4258861d17922eec60c804f14251c4e31d820b06120aec30f84070e251f6e31d87da95ef082c31d830900d246a43edc26d04de1f6a15dc2bb1aa52a6e54d863d00121f0c6668b1b0f86068c18484c700d204ec06680ef0fd62bda666c595163216540d18309098e01a409d80cd01de1fac57a4c4d898e430254dc7c315361ffc53e8ba98b06247254dc7c321d21ffe18481a3041618ec83d84c700d204ec07590e10ffe17f2476c06901de13044cf48d3860a01a414a91a88fff01a413691a88f871f0c5a2859516811f0e54f820b0c7641ec50187c312460acc17f82f700d2101c3ff4881856600443ee80b905ed219e6f58d5910d2444a3ffc7f9021200a23fcc20303b208aa203c1e9080d1f7683e86ee8f8730f40e190828de30a0c4584301866a0acc82883010de20b3a3decf0315bd1eee33484908df72fa454f44e1863631a2171c4e103fe25fc0ca82e3154e278c37d8a9b1b562a7237dc825150a1bec77f88f88df7378c54e84f10ca21a1437d42e383fe0b8c55346fb8fba180655c8c6711190b8e2708195066637ca0cac1ff154e07fc4bf819511f20b8c270868313c60aac30084bf09f228ac4bf83470c5e3f1a300c825064f3bb454242e383fe065451589e312fe2abc47c82ab0e120b0c88480cd1a4a04f476a42e1856e3aaa0cac1ff09c21a0c51589e312fe0d1c317819509620b844128de3153a13c47e342e18d06278c515897f068e18bc27e8fc6832b07fc55784e11456278c4bf87bb0f7a0b844128de3032a2a743e18a84832b0d1c3178de31932311433c8193032a065c227850505be234c8568e0485c3187c270868303fe278c4bf8ab921720aac1a38f37153a19447268c2b111907fe2708ccd0c0207fc17182e113b22a7c3e18de3063e23b4667857711010b862708ccd0c0207fc5bf862905c212c44ed832709f214145d4432789f219e419d8e450b763acc86b886685c713846268ccd0c0207fc40e831f0ffe15dc66787f885c30d1c314906f0df507fe30084e1199a313489990f122ca421415583470c520b840ff8a7685c312cc15583470c520b8c1708c1b064d45964ea89d9034e3bfc84688cea267376c30050d7865e46025b8c1a716e118062708ccd12ee2504300831f117a15dc8b24f498a0a1bea666cc4d09c2270c86b91331e922764314881b20de333409e81411d6e2a527a4d1330c52270c6ed84b120de13e47a44fc79f8e0d52899c9c31282255c4ba8b7f0962188c34184f91d9e3f1e0c98fc6a1db12fc34184f90a51435e2708b7f0c023e844e18c650962388a842d08514f9388e1aa81930d060d4c711827f0a0a3d0429485bb0cd2178a626cc4d229e1382755c1a313063934339917121d931364e18eab21ae31343148ddb096203bc5dd912d8cf243ce54a85071511435e7558c4d1f42376a7bfc5b106723dfa626c4e11386313475550bb8a0a38527e3d06f0a51313627e86831bb612c40d18c4d0a513d6619c807f0a0605e2755c4e112ea180434190b88c0325bc781897089c31804270897f13c63aac4128de3153a1f0e1a38e150a0a1f0c3a34eab89c218047558a9d221e2a9a755c4e113c625fc54dc34721e51f0e09e8eb689c3180427087c32266432c8e18f591a463aac2cb8de31f8e2a6a6d5c4f30d0e36aa7acd1332196470c3e184e10c0223c440e8de31f8e2a5a6d5c1a71b551f0e89990cb238618043e1912d0b2e0d1c311910f15223d6454d47c3a266002430091d1153e12c407781a31b3642e47bc86090c2211cc049804b1ffe081486b44e18f8638ac30090bb0b2e376c25884e1154942ee715860123a212c42708a9e8f871f0c4bb4e579cae124a79bc2ab0c5e2abc8e68a8498d31a1c63447c3a17638aa300c601157625fc4f183470c5e1dd455c4601a266432c56f86230c02165c79b913315be432c31186010b2e470c3e18a908c03470c1a38aad0eea18028e8cddb2385473e2df82f8846f13ec11b51cd88ca17e429a8ab8a39312c48608974a38742ec4bb4e4389fa068c0bb8e43026945fe5418a1d213221f2879cf5b152543c68788816938743cc4ab90f3068e270a5d8d17f1761462e44084f3231546be23884f32101462e42b888108e23f128c3c8f322eb333c4435165987221728b1cc3d13c5455e384895690cf306c467886713ba333c84085831281452625f84e0863f03d418f46af8d5e0b92899d15b0c8544b62cb8aa4a213442447c42658672099288ccdd9040a3ffa865d0cb13c5160e3088582a213073444650b98a0212fc85c50f1904a12cc40c42378b6e08da877cf9b12e13ede76187ea8f87189c23182ab1f6e1f0a525c13d0462292a874cf031515437e0e687faa197276c2cb89e0a18b0cec62d42658b6e01fc13242f985f2176a85fc2ab067a18a488d8f03064e0b8a85dc97d0b2e)) (q (ReplayFast.packedGroup 6 0x2454259905491ff20cc47f8dd6922b3f6448a88ff838623fa410cb7f096220cc4108935122e430447749179ee2245a49ac0672391245e7f88de90cba19a42d9838b066612c462080cd203604f448b8883154642d44ec482196fe183c419806710420d7c45e88f70b7e311446748219042070c418cee10e12200a410c4b11fe237a41c5865d0cd231047ba8831104620840d38cfb1e1124566ed8803058b03541628efc91ff24d47f8460f906640c40f588330c1e40c40e180671229183e41991a111fe20cc81881c30c7a06ec033893914a6183c6324a5390363b844774939927220ca506c481090e118c06a88c0927339a449ac38b205124564b7870911d123fe34291ad1067019c3c7c63d03fd183e25884b30f1e25c2170c3150c3e413c19b80ed0c1e0b823ddcc6714191e3e1a18e228f1b049409483648e271654445458386721782292ce0b18391006137822c86470e947f542d58a7e37b41bb8ffe856323dc2ca88f283b707ac16a41098f76100424840b383861eea033c0b300ce447c19185950166019c08483a7222a2a342ca8ab11d8a3c247ab850515422a6425f8471145e149432e8fce8213019c08480b3064616542c182b1154207b40ed84f9097e376424845838c3614fc10590070b06444c704855f19d2306401086691e1609bc09481272351135609e90b4864702cc033911f0645100623984751db10f4e03484c107e50c8e0848ae10b9a02cc033830906462adc2e283d307720e9c1ed8d9d154a15c46bd82031c890f4e08480b300ce0ac40f681db1bb224e4552432382122b8455942b189aa13bc30885410a8619a468a8400841f3c0c48a41b59e662432059c20f0212019c57080b3036a165421d8908836b10ec48640b380ce10ec033820f15c202cc2ca81b5122a12cc2318713124906d621d88f28167019c084820f126a02cc0848067041e0e2c1d881b5124e24620dac30903d60f4a059c0670212083c52989190966083c1af81091232118c5708f1700ce20cc49a862305b202cc5cf892881670d7c29c878d0f1e23fc24185f90b4e1204616803d064606d4059838d0561294e0f58407234e038435f4935887623da419c93508770bfc0f5840707a7469c1e980e116f1083e419820f0b2a10ec53f87db15d910ee033863b0a7e082c803843b1bda16ec8898a7706c20ddc1c0862704f609bc5294833841e2b843118ae715fa29942ca830900d2131c5c1838b18823dd40668833034604ea588c4b316212bf61078ae10c4629942ca8b1095cf165484d4ae180ce2b8421dd0070c76082c13d843b0bf92b863118067200e18ec1058ded04de09ec2dd853f22260d841bb838114a7157c3348a530a2a139c8798674841f042410785cd0c46019c6a78f3715fa2c0478c8ae106122a0c2638b9f157e369429c900515ce38cc7da8deb1f1213c419d85050afa0fd40fc8e9109cd3cde0848b7f09661f6c5484d9b8cd616025cfcb9f0756450c3c34d4f8212414a107c067200e09ec137820f14a718ec1058ded0a7e0c2415d822705e246a476c811d022a0ddc6cd855e841f019c803826f02123774105830905e246a408e8115041e353c5294f0183d6433a76cc1ed03b600a2755cde91f9e07b40144e459bb228ba6cdc6690cba14ba3ddc4d509de18443dd4d7d9c3a19b478542d589aa0b542a0854301d12dae2da8d7c945f34546cd410980ce360c08447d380d21f4a084ce4500ce28bc2d6858100d20c2408480df16d604da468c8d1067e2372722ca2f00ce16b42c08109061201a47de81a91f5938861d690089b570eb426089da842b0f8c10a8dec9aa728fc2598a32949302f409b4a2f80ce16b47e7863d03760c247de8a2f21fa383c68a802902122dac0d48134945f18f481249dba1fa157c30885431db11fbe1d987ef22f11ef687e83b31ce2157c2a18d1486970a6c2d885ea81e7295c5178a49200a2962033cdab1aa61ef41a5806701e612fc31187db144613e434189db067e3f1a6f5c56b093a19d26d5c0f300ce0d2c3de8d530b2613e434184bf0c461f6c5128fc7067e2772649cc9322e20fca6a9c7bd1aa6019c3ed4d539aa643a453e4d5380ce164c84d8a7e9a4b450c7e9496792ce2d4a691cf0310651ef669187bd153d348e3de80670b262a82666c4f10cdd2bde2608e12869703cc1a5829f060a2bda62ccfb3164d30ce311912c975304341784b1b8d0a0abc2f14af78d0a12241b144ad9a2e02ec27644898cd6122224bc3af07e6010c24b43b5878e12b207ec66b1fa903a607e80e8874713fc1da849309220e8c68a43b589fe11cc6ec8d15076a125a54dc5470c22151468a849292071a0c8cd48678d061ffe2d78dfa8b9719a432f85e280cf2dfc07987ff00ce18fc25885cb06761a0c33b86790b7614147f24849853605d23ffc34b0b951f0e1fa8b7480cf1ef407985cb00ce28822e5c20b0c7617f42e58e5480cf0c24105863b05760cec3e180671d6a172c2c347bd8f7a03ca3e1ce2123511ef61848069120503ce31e8a9b01e61f0a389c4c71f4a1202079c0f30e2618f4184820b0c760aec57b8d230c3e0acc20385fd1d6a219a079c7130b2e03cc57b8a9081e71ef438985971536082c31d830905762bdc7808a83097e160c6cd87a901e63ad488983771ab11ef654d87130b2e1ef441b87ff15211ef654d88490ffe) (q (ReplayFast.packedGroup 6 0x164c3df8b4311be03cc27983b883e3367c24a87bd104620c40f88a5690632b7449241f19b3e07c447048239b3e019c4d48593134d20862d784ff075234947e647bf86863d042e2856d20420d7a24ac4950f7b076c034831b0f730a7c116827904ee2c6a3d7c8b30f120b42389c0fb1cad18ce07d83371eca0b4407bc3af073e438a072c0f703d2076407240f7866e218c16b80f721c5039619b80e521c60b4224ac067092a188c4e583531f1a19da23ac47510e5121e18a8486892b25843148d530c89121e03480f5098206a409d4475938a319c51c43a781ea448a119c5170f7d07c666782a30c52076c6ed82c309620334160854f0bf2118476381f110e907fe18d829f18f907c60348adc83b718f411981ff074e00240f883a708ea165438983a704662adc47b81db1452397448b41db83fe08cc31e83a7001238bc0ed8613090e413483c447584660e9c0ff8ab1110e2a8447b89170556397461590c5144907c619a831503e10e9e0ff8833056307ac8838613228d07fe11981ff05620e9c033863d05c611d48be861111ee12542ca8831154912567e284f9154111d61d381ff092a08cc15886330a0223dc033863d05c63f14308847308ea3b643dc8560892b0e9c31984f9046607fc15888f7092a16541dc8ab6892b0e9c31984f9092a08cc0ff8823056223dc31480670c7a0b8c558888714e219147e284b108e204245298a988c6708cc0ff8820892b019c31e82e3074e099e2d987bc83ff07fc1d3823311e6164c4788e0f0b5a3f3c6ec90fd145e23bc0ffc1ff04cd0ee6151863308c23f12133c3a70772099c1dc8233109224d21dcc939074e0ee427c89db1f8a184438481c3220d0ee655187af13b60a8c1d383b91bb60b0c31984b1019a11843848bbb092a0e2c536888313ba40dc3bf49dd87f62a524edc3a7127216b487e8e0f1f9e3764517806712e91ebe3d789398772164c1d38067155625dc151893914de18cc802846122422a5a49cc867153d0ee61d3823300ce25e45588887103e0a8c1dc85ad127229c44ee84b1058603345dd8a9913b6294e1fd838b1f05277611980671bb625e249cc06704661ebc1dc4267927216c414d8e0b1d62079c4e88266927316c41d98eb0906313e47e247af8b5a1ef41d3c23300ce18f41d3883105c60ac447b848703ce24e441187af04fe0a644ee8595156e28a478e8f4093bb08cc47b8a5f14491ebe19c85b50f5d24e61198eff11ed07fe033863d037607fa49acaa10b262a7a418c3a710920e9c1198aa10b260a6c54f8e0b0f0230723d7cfdd04ce01f480e43b992f2461c55443a7874e0ee43d788e9096623aa3d7c4b1046620c447b89170546121c7768823218224d42ca8713156e1ebc51449359562221c3d78a249047207c2ca8822906318fc033863d03fe06ec418887d13aa25bc6338a80906320c40e1902f220e0e2c2988c4108fa0afc2fc491793c216544ee48f780ce25e42ca897c874f08cc033863d03fe220c477897513b22a8c1d387af1442453c410caa50b2a2a823d7c2a323490e9e11a88ef00ce25d4151881b154230ac77685950a720cf454185a7074e28821dccddb0771121e53f859515050ee611980671efa25e21d3c5bb17ad08ce11990b7106508ce24380670c7a0b8c11983a703d61eba1d3c939090e08cc033863d122e0b8a119c4870466452411983b9090e019c4ba86290c8a12c451080f517760d0c619423394a6019c243863d05c624e48ad84f90c8a12c4410863d090e019c1718ff9126a0ee411983a711ae426447b4935926a462a529c067090e08cc31e82e31ff20ee44bd885d12fa255c401896d050601d41258235128124e6033893912e91ebe6578ff08773121c033863d05c6076c5298687090e1ebc31480670c7a0b8c32284b10772208627c8108877308cc24384f9074e0d7c47b90a71e110e9e24380670c7a0b8c1d383b90a7e2082529c7af127324e40e18a529273121c033863d05c614fc7f88de907720e9c33488ef104320847e247af890e019c119897b12fa25d47a48f08846720cc81881eb090e20cc7fc9031038639a41c5863d037624e411987af14a508ce033897b10ba1e4c3ca8957100622f44b6862317ea3e0c12689cd01560fe41fb85a1046619dc16390bd068a4774069864e927320cc2438ff92062070c03389390e120d7c42b8c67119d24e631e81bb1271294e38488ee92732174401896d139a09fc67b49359e86222248bc7b9123a43f423a8eaa9043182488c47b9897e3962361c1eb0d85076e0ed87b91c5e0e9c15a80e88f6307ac8a847af9cd20ee42d690fd1f9e3912307cddb134d121e41990b70c1e019c243896f22fe1ebc243830f122e29ea3d7c48700ce25bc4748f71090e21f4474806712de183c5418629150220cc7f88de90716197433485b31042287453d87af1bb612c472c47af850629ac15187b10f5e205c5fa89cd18263e0c161843d08a607140e5834107f2033c66f482194f631843224487906620840f584870d862082243c821106607ac410831510663fc46f485b31c0640ac335866907160b3c16b8615019a013c2438485220211942568a78922f0cbc48ac29518d123fe0f58f2a904323fc25988eb11fe12cc2588833104224540338569122e25c438481c31cb237a248bc975144242fc4ec48ff80ce23fc7ec491580ce) (ReplayFast.packedGroup 6 0x15a410b8875146a18a40fc9099112d07e618a81e3045607e44f542178b2e076c034831500ce085c49a84b3148242fc4f94217842e42420a1c1ed03b6131c0338623019e01a40a1820f862a069c4af414383b601a418a81d70286083c43a8b011476088c44c8e5d13d9088e18a81e3045627b40fcc1f92235083e2b481d700ce12cc4ce8a43217e27d20a1c1d703b6019c1078143042f1fac70280cd071604dc1f781010769083e6ed899c83db033c0ed892f039714fc18a81ed2096452c1d090e2838b07a4078845e81a71a5c00d40cf819e075c06981db016624b45b381c50b2a083c48440d383b602cc06980cf16ce019c0f684c700d2428c1c581cb0446093c493821711b5093e10b88d8844722fc49388c081a7033c05981db038a165c111890709f2019c46380d3042e237a111d0a30716249c48941c5819e02cc0e284f900ce075c46581db01a6239410bcc991bee064c54341c5819e075c48681d7123212cc4d540d3898e034a067c217038a165c2ca80cf0166076c27c81d700ce18f45b38e371da6211c4d8838b075230ec7e28acd08c211c459889671f5e378210bc0b303b6033c25d81c50b2e2d9c27c84971c6e0ea40338af71ed6085c0ed84bb09f22a6c7e286091bb21c2410281c30b0e09d46734217936626642df8f091eae14145ba89a2838b033c0ed80b316ce075c25d84f91c6e0e2c033806901a6035c151806703ae076c5b3862309f23f1423087090bf2153c47040d78c4626f44da8535182a23dc06682bf191e4672067c0cf0166076c03380d70b2a0714312898f0c8a30ec25880cd00d224e456e8a36838b165405981db2146348c1c58f7481af075c31180cf01ae071477f8851109a0a8c7c98644838b035c0ed80b303ae07120e5c1a70636088a0e2c2a3098e01a416180cd12722b7451d40d783b602cc851838b00ce075c4c98f751015034e343886c819f085c31f84b101a6033c85b81db1e6a07b404485690166019c0e289890546072c25988350ede1dc416180d708fa03442fc853d0a761aba0e2c1db21460e2c0348f35216e15a47ba81c50397076c03490b7187603343848939038637a432e86690a5e064c104822904fe0d6423a41c580ce1e5c3cc89911302217c03a8f8317ea0fe42e885d708a6093c12590bd039607143a48c0b19da09e4679421783b602cc03390a30716085c6ed83d2842f033c0338216844724e448b80fe842f15a416240d3819e42dc0ed8f350a9615a405981d700ce16643ac90a30716034c4158f03106d034e85e8f7513261f3458087cf157e226461d87091f06034c0e283f90c9907b60f6845a8287376c43a40cf819e02cc0eb81db00d2050c4188b7e82871a1c0d38c24819f033c0a191b70166076c2638069127222ca067c62303b611b432240b383b6033c88f82170166165c4914217819e076c88f806703b6033c0598597044602cc2cb8841042e12c403381db019e02cc2cb89a7158e2d0c61d80cd17762c9c5c183fb161e0e2c234842302be137210bc60f0165033e5bf898d0166165c2ca81db019e085c40486290c8a12c45a083ab1705085e06781db1e6a24ba067c0b30b2a019c06789a905462bb47768842819f24bc059859503b642dc40482a31bb612c464987d515de1f1441487c7157a225403a87091876070c01d81c5019e3fc41c580691f062fd41fc85d708a6006c1258c0b10c233c4675858f042e33b23eaceed1ecd164e410898a87a72014702880685cb0ee46ed40b383b60b944b083ad0166075c1e981da81670b944b081db03ae019c05943d39baa2e0a172c1d712520b940eb859285cb076c49782e507520f4a236c4b117050f4e1e981da85cb24bc4e289db03ae376c25882a30c5230ec0668709177607440e4854f0bf2284c06680b517760a8c314856903ae2c8456087d516160fec23689ff0e920b924edc1d700ce26b24e2c1d716891fbe2d987ee8447088c4d340b3875a02cc4d649ab83ae019c8194997898e2e924c4c8050966201a162cddb058a2dbc4c4498d9f3224124b0c1d700ce26b44a9cddd1bb502ce6ed82a3096202cc160480980ce262c40480d50fd6265a162ca0d01aa0b141c587eb03863fc44cd42239bb612c41114939834e40b2111cfd104451386198829909c1164e5a585931689183e2cb80670c1d24d67c8898c925f075c1dc8b7e922f04ec05c813891ef0b0c0df82a312a5238652d8add136922ce0eb81db16fe01a4418c83110e621d603389930b2e2632439c8730b2e28ec56e890c90e7241c56e8a34906312cc2f5c0670bd6165c521899d15ba24622f5c91314822b744cc43b99bba165c84a41d7877203cc2d881db0536463c2f588310cbe075a419cdd91f9107962608e2c83af07940eb8dd90982124c260892f1a2920c67b6882384e2097a410c4b3132d1efe1f883f307aa0f0a3dec9cb0ced0ee6079829b0bca16ec0338623109215dc5bf90d31aa507c65888aec81e703cc0ed90ab03e203cc36183b88e4f3c4459443b980ce367c31181db0f7a272c0348677077217142b6835f204226aa0f8c0f31b3e453c0f886230cee16ec39344958b5e0e7469d8c4f1bfe0fb21dcc9a9106229420f8c067129a164c4a740f39b3e03cc3ed81da81e7076c24a80f30b5a36aa079c1db092a1ef424387bd03b6367c24a8821104603cc03481f081e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f7460388688f9b145427447c995b22d6c5b0888f16091f1e3ce83648f7716442cb884f139a22d23d8c855139a22ea3cec5910b2e213c4dd8b391bc628523ccc7270b2231622b8c65d0ae11e5e09a8e53168d1dc645d8b631436319c4e0476f95623bd455b476ba0e229ea3a7c74f11591d864d38a0316862fc4453474f8e9e26d22f5c5eb156d1d3e3dd8b568d5f08d4409436590962ccc5078de3136d04d635789be81e70d943a7830f06ca03cc09a8e83043e42ca09ac0f30ed603b418780f3065e004416882b70342042c09a436581e61d8434083648ec31d84079876b0d0e0d923b5c2bf09991c4e38b871307751d86079874981da267a38bc5010a060eea1b2c1a101da0d92079c2bf01e51abe4298a191bc62cf22b8c2af06d6341c139825c8adb3c747824311862215b42b88d9c862335bc2b58d7a859716b4872419f809e0f02079c19f065e0c44079876106221a14197821f06c609ec2f240f38622067c8d5819f0d5e0c4419782cb17a237cc846812511563e8438b80f3154d1b4619786d106220a7c13b822c8d5f0c44342832f05a2182c7518365034e13343a4436586220cbc35783648ec30b5c0908b7c8e9338743a447599aaa349c1228d66833f0cbc1888915033d1d3e188832f0ac631bc093860b17b9067e0cf8aa28e9339b409b4717861e368a1d2c5b3074a1f220cfc141069e067a36fc63b0bf91abe16880c302611916116827706c518fe3098388841f25e42c88976833f067c62d833b041e2a4c7fd8aba8c5308d444d4625905a27bc5748fbb1989083e197831118d21a1c63684c91146087c107419f954e0c442b18311190e17340cf460f962a141c596419f9e361a04188832f18de182c56982d1024a049c089836b1aa233f469f87f1014206046968717033d17ae4be89e118ce222a2f0c6371d4116f632884f70bc101f6077807c8b33346c68e81be8b2b020c6644171859e0b4c335866101e237d40b88c248b2713346ba458f8f3a0ecc8c281f31e15160603484948a7b0c545d943b7856e0ad424c83a5076e00a2110c069044105f633090b880fb068c27e833902fa01f45f7891d097e33047bc41098c4e042207cc0751a55039e07c80e716f114ee0f385b52276097a294c2352021125e5ab8e5b16a5121e138822488fb16b40fa4475876645ba170c7ad05c111b617f87f888bf02ac65d443181322e8a17dc0a905f50f4e05086de87730ba45c342bf865e0afa191c02521ed0ba62a0832281870ba406143af88e634321d5c43d23710c7e0c5874e803f007c3b04013830a004a0abc15712c90bee21f845685cb01c489b42c581da033a15fc30f0f620c7a127c5b10b79088e18a8c8303c60a6417d827104e608940908096842f01a426383d5073a0fba102c209051e08920fdc28f1fb907e6147822683e301ac5d041db84d2089a07bd02301ee08720ebc10f044906d6218898281d303a483e82d682e70c548718222828702cc61f4141816638aa084c0b30c85035e0f38299045d033e0da850302e502ce03380d70b2a02cc0678109131e3c0c4cd410983b6050408480cf0286019c263824f01be39642c0414180ce033c059859316fd033e08481db1c4236ac16280ce821302cc06b859700ce04244cc893516dd042608480b301ae019c2cb89b303b645244cc80cf20ae443c7e489851346118480c410980ce035c2cb89a7016704240ed8141019e40241d78fc91bb2184430480b320ae2cec0eb80d70b2a165c5a082050b0e16ec4918b43158e2c9c3848de5038608c467341418212076c07a8e11074e02cc0eb80d70b2e0c54319884116862c3c5638b2708d237840a08a0283af04240ed8067097613e48a480cf01de068c15f410983ae376c05983b91bb612c408480cf0166075c0ed81f100d2430443941f19bb612c408480cf0166075c0ed84b3218201a42f541b586660c6c0d081fa821302cc0eb82e5021202cc0fc80d6821302cc06b85950b2e2bd406b80b30b2a165c6ed84b3163102ce05981db03e2434433483ad021102ce0ed81b503e242dc10b80b31bb601a444e83ab076b27a46338aee87573c0c258889d1f322c4c4f88c3b1cba03344cf8d5282e70684042817283e3076c0da8217016607c41d685010213423c08441f181ae16540da81f11bb50b1626080f50cd22eba0dac1db042e033c27e80d700ce131c0d1824f019a037c2c0865d0a52141461d8f0906bd035e0eb806701ae26b41da83ab036a18a406b81d703b60b147e4846112520a8c5a285f90a9e0b021dac3ab036a035c0eb81db062a18cc17243ab83b606d471082c581ae075c4a941b581ae076c06781b512c20c7c2434223a29a008c85841b583b607b406740d783ae019c0da80d713263c0c4ce40d780ce075c11181db019e06d416288cb01de3c4c1c580d6858b088c067806703ae06d40ed899d00ce0b147818992858b03bc8cf41b583b6131c0338223019e068c27e81b501de0afe3b58e7a836b076c03381d70446033c0da82a31416093e03484fd0346131c73d813b17f64164330852e8447076c2638067044603b40d184fd066e05dc5fd8c9e8447076c263914900d2050c5c5421783b607b60f581ed062a0b4c16780e11b3507b630982b5056e329482541cb84ae02120a1c0cf03b6072c06781ed028607e60ed84c70b2e019c03481d7041e) (ReplayFast.packedGroup 6 0x1ac86e834d057a0b3c6ae82a10a9e00dc12281af056e1e1443281d30c5e1bb42fc84670c9502263688089042e07ac1d28172842f031c10b8beb056b00342ab4217818e2fac0068089018e1b440ca821702e5022606380e9001a0d34368808907de07b440781eb05ae0b3c30582b5028208f486e85850b9a273c69a8d8f1ac6091471988b48b0b3fc477883770b09159e5078b5b14ba431c5aa42c5929a050416243ef818e00341f785cb0ace155e0a089cf21ba38cc2ab45cb87de1b4406380e9001a15940ca80690f7d0fbe063800d098e13240ca40e9897e03a20e2c95b067e0d0c4a2413580d20fbc63e40e981ea0712063c00d01d2180406381351c3216bc3028621178613d44e1912c826b03a440787490e9e00342e585650b9a0d3432081348e9303a40068601018e172c2b289c30ada04d40e1876f182a394c1c583f5036237c2368c1e91841190637c87608b9703a40068601018e19042e6834d0b9607640f4835d0a22270c879856d1b91190631b85e10cba197c2e581d903d245341ae84390c4b15146ff90148c0301a47fa84cb1715031e074880f153e03a43128e190c6e18040e180c7001a270c5518a6d1da230b453f462581d2180437c880f018e00341a686250b9a0a5c2e689c307760d342b6876f1b8236c429a8e9514d9189607485e10cbe18dc0068601138607a40ec914d004a189432084771a2d19062a28f6b202918968798e1512e9180607482cf0c160ff42e5c2d70b13049c2b8c22f07df09ac11542978ec21d3a09ac2cf0c160ff2074c00d052e07640f480e9028243741ae87dc81d30fbc063829703d607a400680e902824374162806903860cbc3df8b4d0a6617142ac81351605054e0a090dd02a61dc22abc141139e298c7a089ba81d3003414b81eb018e050486e82c507de07a40e184b10fba0cbc24185bf182a17143b88ebf01d205ca241d0a5160503a61ea81d903d23aec19790a10b7619e42c48edb0a0a084416885cb019a13a409e80e90bee120c57942c5941e26dc5ac82ab05890fbe14b83af83d60d9a1aec28922990a5e1d7806906ba0a5c117435d85ae0d741d78e39001a0d340a090dd0ee20b3c15a823d00d20b5c07883ef0c4a45321f7c9cf0b9a358c6c78d35048a39da1d7c14112fe18044f14367801a06521aec2cf05420b5c066800d018e12c40a090dd056e387c1ae436598ce2d621aec9f716462282162ca0f185622ba15bc2c5113503a61948a08818f00341a680f522a20b440ec86150c160adc0a0836521ba03a41d7835d1f1e031c87d85111a8a34e4699815f10723d6c41f43658986124c32f836886bb0ebc279879b1a2d0b2e0f582ca865f428433b430f828208962e6822485db155c3cc86791c2a18b4315899a858b2c0c61589ee857f19446664277a1ba08964e78d98838b407c16841559f72120a006c32f061e24540064153a1421dd45a7413587222b5a006c1c501e601a4197830f026a0d4489f90cf0f5a38741598e3103860764070800d0ca20504112829104ee3aec0aa89cf159a34a433b833b02a609fc3dd87b084ef04d43d68351038a0cbc86781d9061e3874070800d052208940798e3102820afc32881c3056644fc034815504ed0a46144802884ef0a443e4400d865e0c3c09a8e1d01c203cc71882b3219e01a4288814121f6003413b8155853e2df40aa8fa684ef04d4718814121f6144418782250b9a273c6d3422581e60c3c31d820b20f622020aac22d024a0bb43e74135826a0a640f18224826b055436880f303da0714197817300d20b143a4813505120afc0138ebb17b600941878277038605043b889cf05222b3485086770676054c13f87ba84ef0a54112c1c5065e05cc01381351d7603cc03482c50e920094187822504ee054a148c2231152283c5aa919716b1088e61a855b15a22f941c88afa82ab0714197817301e601a41628749026a0a240f682bf0f7d04d636880f3058a2f6c15f81ed00d21d240e2832f02e605540e181e304460a443b8813506ca1e7461a42918166188c3208e9d212a0d9c2fa855684470f540a083ef026a3f2c1b24155858a03cc034830f02aa09dc112835d12bd0556187832f05ae055414c82230ae20a446838eb882ab03cc03486d1038a0cbc0b982c515a618941508bdb057e07b43a4815501661f1c3b841558a22009c11e85cd004a05543c68e9d06ce43ec4e78d431aca1e5c2ec8dc91a8e340c21e8189006247621b3d0950c46227483b836716561c9c572846517cd1e3628885cd196a1f52312c3d507e10d9e7848df916910b160e2832f02e6009c0798069061e189475d878d03c60b1428a87af0ff20d9a3ddc8a90f763d74124415382a6053c3e6478d838a0cbc0b980270c4a3aec0798069061e0b5c859880500d21e3432f84ad0ff30dfc3f5c37907d9189607984cb09621fe40f182c50c4a2dfc19d87dc858b07140798069061e0b12312c6d101e607b43fc81e30a22132c25886250b9a2dfc3b890fb139e1f1c6e84625857e03cc0f684cb09620714197817300d20c3c1ea814121f61fac1688edb0b763b9c3cb83ed161a0e2c70286248ff303cc034830f0ff2201613b822a8ff30c3c19787eb05ad1e663cc860e8da303cc03486d08fbb43ec3ee47eb824a0a5475c47dda14219e204bcba9012d1f5687d89cf1b9d1f3e0ec80f30c3e)) (q (ReplayFast.packedGroup 6 0x84330806301ca008433080630bc2173419a880f001a0d3407a83bb138617ac551831302e615b41c3907281cb40fc16940899bd20652031c141154d0086031802105c2018c072800d0282008407686dd21ba0d34044822481db022401080630c3e03ec407867f025611dc15f83dd01da320c16885b90c16102c1b490c90802147c0da40ed81da018a095c0fb0042018c07684c91c8503ee04480938b9a00340a0834d04ed02260068021004e018c27e86c301da068c0bb8bfb026201a40ca40278cfe1782010c06301ca022401081e3053644ec4b1402181120714013802109961c12013c3a108f90086031800d069a024c0e28027047a0884147814106ca00841c5837906ee0e7461780fb21b204ac29985550ab215ac6d98d8b1a62168412288b881f70d346e58db702ca15bc33b402180c600340498089038a05043198365069a0884013823d051e0db401080fb0b5e12542f28d3b043e08641bf8279070e355c09590d881f70d341b280850446436407d812b0a660a841c885551b12156469781c3042d0a8651889871122397456b42239b6238cc75f422180c602240e2800d028218cc86e87051c3212c430583a505a10716006806301120fa40dd819482cb2854095c8b516be319c4dd40fb9606171457f40898126003404480fb02560e744e1856d044104ae049808900c6059417480fb001a0714165812b04461d3a095c00d01260224031816505d20d3434f81c501f60ad41658141139e0a841f783810a9e070c0958d8d17ca2d22150c2e90542144416b8dc71b5a154c2a682ec85af183c77a872685970ba41a68dcb0596102c23b834885971e642888dc88543102c23b89f908020a8215ac56d001a08861a68d98838b018c7b2808905d203ec006814121ba253c4a681c50a66088431882cb08c6387c23385f8854341d41684297960618a44f742238b7e296424b89b283f7120c78c8f2082cb078c0fd40fb8126018c1478093011223fc031800d032a15142818f230bc20fbc1bb8164811300341a6808906ee0e0c82580fb056a0b5c11181e30a9e0c3a111c02701120ddc1c1904b001a024c1a6823d052e00341a6808907060ddc82580fb056a018c04983ef05ae0e04111855702570a841f2851521921e646dc8dbd1b9233fc6d685d10255153e2a782ce844700340a08f6507de0d346d78dbb1b96273c2b890670c16218c0e182228ae30f942b88dbf0386106456842d780c600340a090dd05960b5a2a7c60b0ae20f9483342d7929e08843188f65038a118c4a682d717ce119e0669110856b03ec044838306ee412c0318f65001a024c15a834d0ada36c43b58172856b00344e140fb81120e0c1bb904b012600341ea8195070618dc10485868113018c07d82b50542022407d84cb056903ee044806301260a3a044c0630d86018c006834d01120174233837b0c3e1c5c1dd80fb190616e43378f530d11119e04480630fca100630a863e81130de43c38088870f36c42a98d6284f3372c6da8d610e0235fa044c093070e09e4791880f00c60de47b2800d07ea270c1a6856d011205cc7298a731b610e263288dee84f3018c1bc8387001a024c13c828f0aad0b2e25882a187120ff2147cedb0fc909e67b2904b099a0b2a049c06305420fbc049850301ca0ddc7b282790b5e10ca13cc00d02820e041bb834d0b9a0f5469d865d0bc24374147409380c6039403182a107de09e404984670e0a386430582d1024e1002233c00d02820e0486e83490fb9024e13c806308ce173413a85e10aca09bc116865d230603b48b8812d0125119e03182a106ee3d941c083ef001a0d340a085cd21ba0f54147c349051d0fbe1bf80e4854300341a680630542140c1f7805d08ce16bc82e8d3b01ca0e74174819486cb283c4db8365115d120e572867a88cf018c2e687e50c16184c80a43ef8542018c1f7846720d6181470c446780c6039415083ef001a1b0c2c0819487df018c072840b004a173413c83ef08ce18dc3124467801a1a2467486f687df140c21680ed21a90fa670c83898c161f2a1a4c51521910a86150880f0692018c36887e50c2a182c3098f53040a0eec1c49116874b033416b42a180c61b0c1508e1306cd0a8600680631a16050436190b3038612c41d2806909820b141f6838b05410b2e006871305950e9636182e28693018c3f2860b069238646638cef0b990d2603186c301ca0de400682cb00c603941bc8f65099a01a43f542d7838a387c11042cb87d20652110c6d7068e251c4e3417395522ab44bb8e5b1445022653f8a83143a396c4b7406381122f44309917d01122f44305806307fa05cc04442058996419a0b9cc8303c61622074c009139e17346e640638112003403182210329018e368808901d205cc5e881e3047e00341a682bd06ce01a41ce8141040a437476d89cf1ac636c4680803f00c50ade004858a851f13347d0851121f6370a102c5b704ea0a3c12f40e98112078c11f800d069a1b4415e81410b2a43740ca806901d2273c2e68d631a0200c4031c0630d4619640e98bb7035e36041388d8e81d3003404481e3032a01a410240c79292121a044c0c701122fac1658089018e00341a6861f01d219cc2d7865100ba05044e490dd1d7a0d22074c00d018e03a43ed819481d3031c07486d106ce01a426387be8543305424142178282) (ReplayFast.packedGroup 6 0x31f20e0c1a7063601a4263895e8193151c06440938642024a0dac47312b9033e18d80ce8363011c821417381522b2a0b8c371075505562df8f6882a72f24119414f86660e22095c3390b7903ee8b4826f200d03d623182ac81e30ccc18280ed83420daa073c61101ce45b2074c069234503862e2919881930ae447a409586720a6429d40898d060afa013c687057d00960c78c0e804301240e5400980120c540a982b30c76082c36f840705763ad413d8586801b012c8c4400980120c5c40780250c3e054c1598639001a03d4203820501c23e5c1fe8653024e02542368026801b00240a98639062e3dbc70e400980420034004815305fe07b401280c9019a02240ec81e9059a219c10c835d01d9022606480cd001a00240a982b305fe07b401290cf01d2022410c80e101e203b41488203038a181c0e080fb1fcd03b60aa8af28113054c1a8802501e20222074c2b10011032601280090b5e054c17f8e1d0cc237ea044c66d0b5e02043ed812a801b054c012800905fe0882004c1ed001a054c1a8808901d2054c15982ff004a002414480e101e20324014400981da054c867866d0cd603a40f689cf06a2003415982ff004a1bcc07080f1019208f4004814f02e2440421c414fa1f6338a004c9cf0b9a00246a48d911a5219dc19289e281f709cc13c40ed8876054a074c00d02a60d4417f81ed172202260e181eb139e03ec0448d290ab9022650a8a0f0f82286a013c089036100960128021862a1eb40104025862a03a401280210c720812012c173001a0c5401081ed004a0334013866d09e63c0486781c3044e197c3348dfa804f00940b9831500420acc30f802701da07640f581e9036903b630f8173062a00841598025004e03a486781c50cd6080c076814f0c22101c0eb414f8ca212b42a4861681db07d42b083a10c22053a013c1ed062a00841a8802501d205cc3048607095a0fd40a783792096009c3ed80ed169a3e2458188531f0a2b5a0a7c40f095900960748173001a0c5401082b303da187c70e8b910cda070c0ec81eb03d20e9c1228217004a0bdc1118ed6804b0c540108e1d172200340f681c303d605cc07483a7048a085c3ed866d0c12009417889430f9900963108609062a00840b98e1d0cda0cec0a78025081e41bc273414f8c421824336814f20de13a2074c315004203a431c880f02e60acc30f821104ee07640f481b50cbe3e5a0dacebb036a3b5a13bc315004203a431c82070389084610880208447250c8a2421185423872074c1ed02e60c540108027042241b411183150042081c18a8021219e07b40b98027042241b41dd80e904ee0a3c178810f1fcd0a3e13d826d01f909e608782f084ef07b418a802102e6009c108906d1722088e0e18223155d084620386510566187c0f58f010a7a038413c82771021009e0b9831500420acc07a853d004d03b65ac8b5501da1dfa0b9c31500420a3c31c8205062a0084147863907fa0ad40ec831500420a3c7cd817318da14440708407056618e474d85cd0c3e049c08982f705ea084419d835b00520e148798d850edd0ad618a8021051e0a84867428f83da003414787db21f62d346948fb5056a19e2147cd2902ca0a3a15aca67067e28620b9c315004238743308f97062a00845c881eb03da0ad40b987db21f634820b9c1c320da05ca15ac31500422e440f681eb03d207640e18d7d071605ce1118172848b09142b34227844e159a150c6611f2d0a3e5498ffd153909e63358b79093109de304860b0c0e0b3c335866d093212b48159100844f089c2ac85f30a66121457f42458446089e8e087c116c62b647688b0481db03b45ac4027874e11c42798027177108962e885a48447156460a853316bd03ee5348a5d01f6298a110c0f51c3a19843ff421989621cc47d04217842212220fdc0670c85071615982f3172209b40e240c98406089c134826d019207020f6c15303c7019c71541d79dae080c86d81c0838b075c17b41b58a9212b20cfc5330af506562e1903a82e72d645678b55200a2cca0b2cab90b8a2ad20a9c315004104d655c8a7507f62a7207dca67212e21e2013c79b1a3d008609a80fb004e0084300866b0cc23dcc1974135801a03ec30080e4825737d48d9843881f7008407d800d0cc2270c0138e190c4219ac7c340fb804e0ac41b340e582824372049c4c30e09009e0068021066a024c01386010282273c07d4093804e01a400681ed01260e2c01083350cc2178409584c7026a070c166813b03260824116827f02824374072835714cd04ae00680210cc2178401381ed01260e2c19a812b038605040728b4e825704d40134093804e180401390a3012503ee0a090dd1c660592049c00d00420cd40a94089870a00a2013c089004e008433084c91be1009e0498089004219ac006802718860652044c00d0042198404485e113860ffc2b68bca81130ebc04440ed941e08d445740e5982a0b12044c0210cd6039407682d30c260edc01080ed05a602242e6860b001a05041a6866113860ffc15b4089801a0222076c00d069a03b407a81410b9a03ec4078fa1099a273c86e8dc481f703b401080f5019a03940068337138603ec1c5819f051207ec242846508c63cfc5848f29160d03ee006802101da03944fd83f50ada2a8c729817281db003401080898cc21784335808881cb))) (q (q (ReplayFast.packedGroup 6 0xea6027871501762de41bb83bd0b660ea4281816d1d5646321d4c04f0e2a0ddc1de85b300123aa2071c3a908e635bc3ab80e319f235cc1d484731ade35b4205cead0d561ad415a843881c7102c1d4804301c611dc6b98d7908fa087c6b485d705a21c14031447d9af235b46aa86bf0aa62a7a23bc3a908e61d5c6b74473881635d41d4812b093a11b628a8d7688cf1d4c35386ab0d1e1ad4233849d094235dc69e810d1a96057417d8d4108360bfc6b844678ea61a9c34884b48753102c709840b07522e0a232c43504fa3af21d4c0ef08160ea44e883e31a4e33e43a986a70d2235d423d8406881713042328417081511966b9848d1ada11ec0938cf900663ab4351868b20720e5c21dcd6f06e210e61b08d70881712346b68d7308f610e46b7812706c233e46b880331d5a10641b8840a887312346b68d7308f60dbc07781270dc233e469380331d5a107c205ce290d45101e0a084b8880309b411643fd813e0fbe43b807887d3046469e43dd88860ee61378d7a876f107c41e43b380a606142208ecd23b90ebe65180788757107c6518754874f133c3f940c3830606046b580c31a790e966118d72873b3b2c67c4389801203fa1c3c3f306c10e162508383821e34f21b5cd4122be35c21b4d1e91ae10d9e5d3818106cb047469e435d9d1e3502121c5a304860d6e13a8d66848b0c0c12243579dc62bb21a8c5cd1b5105ee525817a867b0cf4182434d9e6a06ea131c27504c50ba61748ed9077109de79a8276857f0cfc15f434993ee2b8c79d891a866b01fc19c85b503ce462212ec25d14290ca61fd8ff6862b0ce419742f5987a070c1a9825b04fe08c417a43059ea23d345f7425d862a30f41828a63067e096c0e1834904fe08c412088b50652097419c826505ea01cc12f8ad516c22d7c2da8b55066a3afc29a8aff1dde175c2aa4349860a22c45314335860a298c19f832906721404197cecf032607a2194c84f060a16645314305865215dc182868716990c161948ddf060a26ec317833b065d039e07381ba865f273c33b4329916a0c144dd8b5f18ce2852182c305065222d432f8a15065e1eb449b82a503420ccc16180cd02ee04f485a8b5e86530c1432f8a15065e1eb449b82a503420ccc14c9061227204f419d8328860b0cbc18281a106660a541b5432f942a0024197893684a317346c340979a5219da008c27100220bf4377825104e6025a197c84f054a3bb457f8be916990c5e77c85a6862b002449b431381420b9a187c80d01aa2652183c49d1a121ca434884b685ff139420642f79252164449142f58b623fba179c8f30b2223c2108c21112650bc60a089c085c3133c2884221955e31345a340c78442216a04aca611cfa0a640f38095018d0b4e227818505020b9a168c2d305a202cc55d42d78c86189c09542d385a238ac55d42d186420b4c1688df085a719fc55242d189922a9209fcc17156904ae16b812b05c2287c14f82d319ee2a2a095c2d1151a2a442e1812b10fe2a3c29c919513ad04ae17882f305a22a3454885c305c2287c1698a8b02563d2c09f85cd13ae0c1c65c834712e104ae1708a1f05e21a041698a8b05e604ac1688a8d152243cc6fc42f195220bc454942f385e629dc1688a8d15220bd479c8a9285eb0b847f48a1e85e7206454880d505c2287c1688a8d187625c479c8e3115250bc61688f3915190b864eb82d1207a0cfc33b82d1151a171454742d393ae30e41688a8d207a275c16982f115220b8443f42f1867e3a7a170c2d1151a0b4c60d8a931f361e0c7c5897085a70b4481e8a8d143e0b4c168903d151a1a041708a910b861f040e6831d10fe3cb450842e185c20b5618e82d485c3275c1988c3910fd0b563dc8563025a411a169c6c715250b4616a82d11dc6287a168c2d112e23e2c16942d7801223aa168c2d105ab0b5416b8a911516330c54942d785ae0b4c2dd8ee3143e3d0487742d5801223ac170863b04160b547f881c3187a275a170c97105c214fc2b0814115260bb631b904485c300247b888ea85a70b4c16bc14115250b4e5478ee3143e0b3c54882d303860b5c820897085af18dc70b830b041608ac2c3811d22390b4e00488eb0e1225c4168cf970cfe2a22167c6371f7d0b36515833f13c507ce73188d683bf07cc0ef802885973d9c42242c580b201c42228eae801b014400641f7837200240fb42bf8b7e3fdc33d84d31a350aee18d8be08573160c306917c856f0ad484e87f2856b10f420c86e88567390473584a7089646c474542b18066285c75680a11a99076e37c81da855f13dc3e642ad9ade112c6bb42a1855a0a844fe40e7875a039c2af42ad8b6a150c0ef84988543184477d8dd8852308c480b428f89fa03bc1d9917285130eb44fe4279834e1a1c33a85050a5509de29f82e92225091614a820b0a7e18ec30d900719d233846ac91691db20ddc2af827b055d08ce31c83ff0cba32cc6f486530a7e18641058ded19c2089e1bb8ed88447214c06a8b028443226c06a87fc84331974335836a842f3e8c178827b1ca9084649e8591126d081e6738490840b130c70b41f9840e07e2101c48704bd07d627e81a30ae907b63388ec880fb415c03e41eb853203b6199831b01d907a60df890b19390766667887082a712ec0a941d7839a0b1c16080cd0bea419478941cb8a66422a0e2c31b0532) (ReplayFast.packedGroup 6 0xc42121c40d19b2105c693809f08ad05a61bb816919f2089e1f183d682d335cc0b48d2703da105c20d846c83db1d4c35586b50132115c2218d7b04860f746b441699ae605a467c80a503da05220b4c02d06ee013c09386e1008e001462a8c5707c6048411391550fde122c1ec8eb521ea0b8a093c377009e011c0168023024e349c71c86e11ae602dc1d183c1216e0f620a4c02d1ae61b840528038816f0f8c67c80a5016d049e05c8d3d017635040c3806d00aa0ddc62a8c5707ae0f8c67c8d7301321d4c350889f0f3e35ea023c00502d2011c0a481271ada013c24683770e2a3bc427d85b31805049e6b9814902d2049c67c80df087a10e2023c005005a1b8427d8e3902d2011c25d848d11c5011e002802d0dc213ec71c8169008e09f40b6c4c706c1011e0b6804702d20ddc1f08f3d07b505b6002802d0dc213ec71c812719f2315462b87f104aa05b412c8d691ace35dc2918cf51ae60ecc6a54169824e33e46b781491ae610fc05280df1ada12340b4841708ae05be24a873a82db146428e825882d3037c6b680a5005a27447788d2706f21d4c6b886ab083647920a4c4c70009037e016843b1d5a19c4374402d82b200b4693816f02da352c6a0817f01be35b46b980a903361b9c34a8ead19f205240938d74829300b4693814901be35b46b9816f1a9605b46a0817f02b202a40cd86e70d2a3ab467c86eb0d6a3a9419281691ade0e143b6416982d2380422b84191ae10c9606f8d6d1ae600b4693816f1a9605b46a0817f02b202a40cd86e70d2a3ab467c86e51ce6133c8b0838282d310f4236414981be35cc0168d2702de352c0b68d4102fe00140ac80a903361bac35a86e51ce6105c0b48bad05f6115c6b784431af609ec13a8d6b1ace0c940a48179899e37fa0b4c0df1ada35cc0168d2702de11dc6a540df805a349c0b78d4b02da35040bf81591ae602a40cd86e70d2a0e746b980df1ade10fc0168d2702de352c0ac80a9024e120c6ba40df805a349c0b78047000a13f41bb816919f2049c1f1852f0cba0f6407780df1d561c520b4c02d1a4e05bc6a5816d1a8205fc0ac83a48073105c2148368805b056401c8d6d02f233e40168d4b1ae6007e04c8753003e1a9c6bb868f1f8501366b384311ad100b60bc80391ada05640b48d41009a33e40168d728753061c365402d830e00b41e98753082e106c3508d7100c245841d3c4cf19ad05e61d38d73000a00e46b6847d024e35d403984fd02b2064c297866102f20ea46b7843f09070e0c0c08e7f0942041437143a987c603bc1d44039800a00e423ec09b08f900e62448d3d02b2120c01c83d3021e33e2244c0050072056424180790d661a3c73f847d8346352a236cf6b1ae10f4e3a980990f410eae4c6892a86e702e400491ba86d70f741164005800a11b20a8c41b1a4d04167358e41079a005c08240e381521b8405bc417085235c421e875c803f02a401687530d461a9c760868f00f230440ae841706d500166b980e302b2001469e810f19f202dc00f8d4a816f0014026c10d1a79007e0c28c22800b038c0ac8d73088201346ba818f093e007c67c81511c820dcc0828d4b000a1cba00fc0e302b235cc05b8d6d003e0f8c6b7847d074f04846a540e39ae611040268d7501c6352c0868d3d06e605440894373893e063c720874d1d3214346a084cf1a0905460528f0681c7013400f80e303263172071c0b71ada038c05c8226824b02a40f640b7809a35d46b985151aee11040928d4b016e34f40878cf91d5a344435581590d6a10ec37440b7830a02a4220849f06e6143426781511a8202dc74c87410db2056435a843b08ad054605d815102b205b41d58d2686e702a434986bb0e7a1bac22b83a71cfd04966b985151aee11040268d75021a34f424f8125031e350468284cf0a1a04843a88cf90d2a3ab2092c5151aee01346ba8d73021a34f474c81bd0d4e3ab4089c12119f1016e02d8138809b35cc00f84b1024a049c0898d4b19f234f41e98d6f07c235b46bc8ead0d421b042448d7706e601346a044899d5a1aac35a86a70d1e02a42208e7f0dd20e9e0ac843a86e7144c6b880eb874e143a026cead0d461a2c3508e41006635bc0c080530152315462b806d016e2fdc2cf863500261b2c221843d1af635c444f837f06e619340d58029009a03ac6aa843b1d4d0dce1b984a887a704946a581131a7a06040938cf900a635cc054843f07a6129c6bb84891a8201b475784958e3633e2244ccf90a2635c438d82c4890f37f43b6447d81520acc3718e7e8877105c20f83078dc2349a00fc307003e04946a5401f88fa10ec00f8d6d082e1b846938483883e35ca21dc12b003e35b4241836f0875120e183812719f2007c6b680330142285c351868b0962033470f839688fb0c1c0938cf9003e35b40ac8d7308ee1eac693447782b205b46a0817f024e02a467c875b1d590c1e07183071f4235d2183c5151aee18f46ba801f1ada0c1c6b783611ae211dc67c90f3099e2ed46b94477821e34f424f812a803f11dc0718d75003e35bc1c580cd0256126c2428a7a88ef04946a581131a7a049c67c801f1ade35cc1e984a708d911ce2eb83b98ba20ee46b440bd8b5a19f46fd401f809e038c62a8c570e2a007c11383db0a7e02f431b8fa10b25089e00491b6803f037c071804f0e2a0ddc0148227003d)) (q (ReplayFast.packedGroup 6 0x11467c80171ae6027c002807301be35bc00186a11c82007c6a5804d1aee3a2c1f4404d800a027c03980df1ade000c35586b5087e0de428f82430a26013200fcd73003e005a022c4b1002e0e2c6b9809f000a34dc02283e7025a352c08e8d3d01fe35bc0808d7106f2060401a8765201a105c7404101813e00d420d80790ebe1ac47468959094a120207fc017025a352c08e8d3d030235cc0028d3701be35c420d8764802f35cc6b687550d621b243d58cf9083e001469b803500e604046ba801708f6043c06c80ff1ade0f940168361086a29b207fc7550d621c7475286ad083e01ac02c80ff06de06641cc864b024307243e0410f800a34dc0578364802f1d5435886c9013e00d41db801701b504063aa86b10d92027c23f8735002e0eda071cd73013e001469b803501c635d40808d6d08fe1d541db86b1002e086a080c5cf1ae6001469b8035020235c420d843d07f90406080837701c6173c6b980051a6e00d40878d7708820ff48da841719f2380402283e31d11044e1f18360821f04041bb810d19f20f8c6cf8bc4821b001469b80350ea60f4c20b8e0105fe0136267804d1a8104062e78d73000a34dc01a8d6f087e0ff420b841b201635c207fc43f0201038e07185cf1ae6027c0028d37006a03fc6b783e506c235c420d843d07dd04160968d4a81ff173c6b980051a6e00d421f80ff1ada040620f83fc81ff35cc21f85cf000a34dc01a80ff1ae2106c1fe40ff81c60f9c02283791ae610fc2e780051a6e00d41fe841722060efa071c5cf1ae6027c0028d37006a33e43d58d6d0ea60f4c355841b0d6a35c406f91bf1add037e1f08360817f01ac0028d37015e063c604404d800a34dc0af80b10d421a8c0308ec1028e001469b815f031235ac139826d009902ee05384d0817334248248734809f00b40278d6e8137127425383651ae9013e6b9843f1af211cc027837d05a21a0c04d88670775026e1e2821f220d013e6bc80451ae60f041de854b082e013c22a873b0db6016e059859c809f35e42398d72805b00b41bb82271ae633e405280051a6e00bc50b8d790d561ad41b5804788ba474c1dc402d805a35b46b980470a3e35dc220804f025a33e2027cead00861aac6b886b50e461ba2023c02d1ada35cc6a5804707ca0d841b28d6d1ae635c420c843d00e202a40028d3700aa06043b28d271eaa0564173404799f2010c0b68d7080873ab433882b4805b001469b8d6d007a35cc6ba847f005a34f405780471a96149c0c0872b02b6010c6a040479ada35cc02381a3214600b469e8d6d1ae635d40028d3708fe0d8453b8d71093e10646bb8a6b0a361192016c02d022a35b46b9804799f20fcc205402d9ada35cc6ba80051a6e11fc01e8527005a13f4297866102ee010e28b84cf09ca1ccc6b8402d8a4e352c6b68d75000a34dc23f813b005a428c40b402d800a34dc0b0815b1a4e3504020808312a244ac2324005800a00b4023804f1ada026c6b780431a7a02e46b9843b00b6043c67c81ed01be349c21e8e39237635c4086837f0602257a02dcbc9021a145c29340439ae6016c67c8043013635bc0278d6d18aa315c06f8443113e35ea02dc04300d2026c3b38d6e8087040404d8d6f009e011c016800518aa315c05d805b19f2010c00480ff09f21244304861500d21d8a02dc04700b502ee0278d6d008e00b40028c5518ae02ec6bb85210a3635cc21d812119f207b406f8d27088638e43708d7b046e096413a91bd040e06c205dc0bb1a82011c6ba8e99037a1a9c089804f1ada3ab46b940bb809e35b405d8d77017e048467c8d730882037a05fc0bb008e149c00240bb8202013c023802d000a3a3c49f86f31ae21ea426780bb0272010c1c440bb809e35b40908d73056e33e2019c033215d026e02780471aea00b4002809b08f613e424880bf017634f4250915d0e8639ac72082b3225e2fdc6bb835d1ae102ee04d804f008e2f2423d8d6d005a04347988d4b1a82043c67c80330142285c35186a70d161a3c81c815d082e0c1a04dc02d0136349c05d83731a7902ee071802d0136349c71c85b7000a13ec0238d75009e35b41e384a1025635cc21983eb090e350409080bb1d1e14b2071c02d0dc2349c04dcd73008e35d40278d6d005a10fc21d809f01be115c67c873b021e3a948988d3c809f011c016800501c610bc2788d27009e35bc04d8d71084e35cc6bb8527013e34140868d41184e34f2027c00501c613ec247866d0cd2013c0168377024e0f0c8db810521c9026e01680e3085e349c0238d75088a0dd40a48cf9021e34f409084a11a960f340c0809b086d0526222802d01c610bc69387530d561ad40a48d7281c7038c6b9410583c203fa071c1691ade011c6ba802d087e054439d87370d2a038c6b8816f1a4e1d4c67c810f024234f46a584a1030204120b7c4290dc105460b48d6f02de0544023843f036a33e40528457082e0fc477841b582d235bc0b781510242352c17d841700d23bc20a8c02d0012364a0a4c0a50292054422b40e3808e35d40168ea50d2a44bc25083851a7a33e408687531a96038c693416f808e00b40b78379036a35c44e88d27083607b412a8cf882df11ec6b7825519f202940b780a5008e35d421f814908ae349c20b846684ab11ec6b780471aea10fc1c284b50e861b546bc8e6b0e76474c1e88d6904de) (q (ReplayFast.packedGroup 6 0x33e200cc0031ade001c6a5800f000a34dc1b086fd07ca350467c81791a25000e0038d4b002635cc20b80051a6e000c6b680191a8201b4058817f02b610fc1b78059015200f43658eaf1e1e337c36287191d4a03641cc81210331006611d80131ae6000c6b6843f000e352c05484171aee115c39d81251d4a006467c4013803e001c6a5800f000a34dc0098d6f1c020d8466584cf07ca35046898cf88027007c003800f000a009467c894922e200d428c801307bd00d60128cf922e2252400f8007000a144c1ef84f7082100966b9843f00b2007c0038d4b000a34dc012823b1a810096036817f02b60c4a00fc0071a9635cc0548d77030a007c03b819a803f000c6b6800f0dce1a547568cf9003e479c6b7401f800635b437386951d5a33e47528d770033026c3b64007801e35cc00381191a7a000c6b68cf91d5a1a546b98cf9014a014c2008d6b031a08b41ee826923ba359a003c12d001d000e00780051a6e006469380df1ade35cc00b809f02c2057c6a58d41025a33e400186a1023234f415980071aed0066214900a801f001401a8d27003e0104012800f1ada10a41f18078801f01240ac800f1a8200646bb818b000a34dc0588d7508fe1cd436286cf00c21ae40a385070969012601280351a4e007c02080191aee003c6a08d75000a34dc041842922ce35b423f8049096a12e424f863d005a34f4165811502b6352a024c0051a6e02c43a287430d32390439a913502b634f408a8d4a804b00d4693801f008200646bb8d75000a34dc6b7849d004a020c20b84291ae635b43b6882f15b5009600c8d771aea35bc24e82ad000a34dc0078d41016200d46938159017235b421483a7063d007e00c8d77003e35ca00cc0051a6e00d46938d75004a105c2148d731ada006467c8ead0d461a2c56d83871add006601280351a4e006403f80051a6e35d42148d6d08fe00f42168417001e350405880491aaa014439a86cf0d4a35e42a9839a80a3001469b815b1a9635546ba8d6d08fe459c6bc84ef1156154c0598af88093009401a8d27003201fc0028d371ae610ac0078d4118aa315c3f882591ad235e42eb804902b6352c29081a90aee01ca024cd69006a349c0128d731af2175c00c807f000a34dc6ba84291ada11fc8b380511056352c0ba8577035100660028d371aea00d46938025085235b423f803d1ae6459c20b800f1a8202c4024808102b21cd402886c50d9a1b3c0158bab00c21c4435286a707360e5c756854b003233e402f821f03ee35a46b38d79015605142eb83550519017e00280351a4e009421491671ada34dc0078d410162105c6b98049010205646ba8735007a11fc36786a5073635542a98d788093001469b8d7508fe00f4020804919f2355475686a30d161a641cd80dd039a422443e40258ef6402c6b680051a6e003c6a080b1006a349c6ba808302b21cd4362806100a2352c20884cf028e023c0c38c0d004901460028d371aea003c6a080b102fe1cac6b940259a7a045467c400f801e35dc012815900bd00966b98d75006a349c0078d7709ca33646b680051a6e009469e80af0e6a1b1473591310dfa35ba012c0351a4e003c6bb912b02d6352c2728cd91ada35cc6ba8025082e10540028d3708fe00f41b6837f072e35bc38e873b05f500960078d7700271394208400f9ae600d46938d75004a022c0b58d4b00a2003c6b68429081d003e054818503361b9c36486e3000a34dc39a800b001e004a045c025006a349c6b9801f1aea001469b8949085235b48b3847f00d2205a012c0351a4e35cc00f8d750882001469b81591292105c2148d6d08fe009422b873b0daa101a012cd731aea00d4693815907ea007c4a484291ada001469b803d082e3af4220813d011a022c05480ab1a9635a408a82530fe234f46b38d55093e06bc012846f09b9007e67c80a5003d01de0ac912880a3001469b836d06f20dfc6b68d6f08fe12740484035800a34dc01a80451a9500d60028d37006a35040af8016806b01dc01a8d7719f235d40568d6f013235cc00b815922560142056c077006a35dc67c8005015a350400b8159225604da056c37f000a34dc0af810c80ef01dc6ba80051a6e35cc00b815f1a82045469e80ad0dfa35da056c09f0882127c05f40779ade35d40028d371ae6005c04f815902be350408a80519a7a001469b80511aee017e272805f1d1d014625080af087e063c1598f150e6e1d0c22e8f39096d01360028d37008b058400b403599f2026400fccf91ae6001469b802f142e1aac35a8441008e35e200bc04d045a013467c8017008a01440028d37003e02c46a0800b015a35cc04f803507a61d4c20b841b0d2a35c41bc910105fe06e46bb8d67088209b46b5819123b901ce03482d0808b01cc6aa80450eb2091c1348d68808b35e41158d55000a34dc00f80af1a7a00540718d73013e00d403b86b10da61b540e981d501a201a408e8d7505a2165c25c401f802e001469b8035003e01141bc804d19f20f4c3a984170d461a6406d847b01fe08ac02883f1077903fe0028d37006a01140268cf90e460f4a026c017008a044c026407986f23a24700404d808a005c1bc91cb1ae635bc21f809f000a34dc01a83ae808b001469b80351ae635c420d809f00f21adc35a91e8803f35cc04f80051a6e00d40228cf9003e35c43908c10803f) (ReplayFast.packedGroup 6 0x2cc2ed82490c86177c2e085ed0be23a1c2d5824b065a00dc2c6400b82822bca003c0050c72262c3158a330686396c5788c4b0f0500167b1857706763bd4578400384de06ca000cd73000635c40008cf9000a34dc01780a5142e1aac35a8d79087a011a000c0010042001c6ba8d73000635c40028d371ada00f41b8841908fe0e5c38f86911af202cc25c4007800e0412000c0071a96000408a8cf9000a34dc017800b000635c42048d6e801735cc6b78001000e352c005811519f2000c6b88445000635c40028d37005e02940218a171ada1aac35a8457082e106c4e88d268017001c6a580010232002c67c8159000e352c6b78d75093a35dc00781a3002e349c6b9804b002635b2007cd6f1aea12746bb800b19f2001c6a581a3001e000406280051a6e00bc0ac80071a96000c6b88d6f06ea016403880171a4e05ac6a08d73016202940098a171ada1a841bd864b035600a2007c159000e352c2888017055e05ac693400b800e352c08a80019ade001c6a58d3d00160004250812d1ae900060008d3d000635c46b7912f000a34dc0018d7106ea11143928729082606f42028f47001e35aa005cd3d1ade000c6b880051a6e33e40178015001644ba00accf9000234f46b784a7094235dc6ba80071a96147c0028d37005e000c6b88d6f1ae6029450b86a10d820b845ae4013800635c475686a10d8203aa000cd3d000235ca005c7290e5a06f43558fd721fd000620b80051a6e02bc0018d711ade0dd402c80071a9601c420d84191a4e35b40258c2f1d2635040c3800b014a02ac67c8d69025a094c12b8d751ace35542508001035e1d2a005c1871ade000c6b8800b1d1a0b12005c187000a34dc0018d711ade111402c80071a9601c487f84a11aea04b467c802f142e0ea43504007800e06146b9804d0152349c00a8d6d0032105c4e8815903361b9c009804d1a4e00546b68019082e012c042800b06ee0efc85b83da8033002c00385050326006402a80531a7a33e408e85270f6500660038d73000601ec6b840139ade000c6b883750d2a3a946b980a9000a34dc80780131c9233e200ac00b009a349c0038d73000635c42238185000a34dc1b88419008633e4004803d071602a422b873b0e7a1c743478397033603540ac8f5511dd002e0038d730152000c6b88447000a34dc00c8d6f001635b401e83710832010c22b8cf90e760f9438e91251ae9002e00c8d6f009a349c0038d73030a001469b83e319f2002c05b80148033013469380071ae602a40c280031ae20dd40128d6d003e35d424e900f0e523a943478018804b000c6b88375000e35cc05484470832010c22b8cf90e76004c752900e803f013469380071ae602a40c283e7092a1b9c00cc73b004a066a00ac15913a1004e04d8006801700bc857869d17c5001e0018d71000e10f46b94007802635ac0c180031ae201c40028d370056006400a80071aea000c6b880051a6e015400580591a7a35bc6b980211ada11fc20c801e802b00546bd80131ad6060c0018d7100e21bfc388804d1a4e01040168159010208fc13782db1ad100b60c180031ae201c436586e322a635ca00ac015009a349a00ac0131ad6060c0018d7100e2001469b8015005733e4029802f1c75005600a8d6d002635ac0108d6f00b235cc0c180031ae201c4054916b05ce1ad4012c15900722742010c3e30ead00560038d75000635c40028d3708fe005402a800b1a7a007c20c8d72803f000c6b88371000a34dc01e83970e321c7c360802b0806036c267815902b63cc46a04015800e35d40098d6b002a00660548d72802b000c6b880710306006467c8371000a34dc23f803d1d5e2e9c22486c90e3a32ac3718397082e10746938041129245c40ac823f01761cd46b48015183e08e46b3401980a6028470d80328027000c6b880051a6e35cc02680a91a4e09ec6bd801319f200bc02190af236a35b435086ab0baa012c5d586b51ad200e40428c1f004208fc6b38d55035e08e2009cd7304f635ec05480131ade000c6b883751af217445ff8ea50e76343a009c27b1af6000c6b8801304e609b46b38d6908be175439f81710d3635b42e4837707c61da2009c003001f09ec1398c8a800f001469b8d77003233e401780a1142e1a840018d71000e35bc222805900e2003c69e81810d95003e6bb800f009a349c02580130256001c6b780031ae211141ba80051a6e006467c802f0142285c3508e6b079e18c402c84b100e2315462b801f02fe030c0c18d411ad603045fd82ef0e1600a40d5846b0c95007e0018d71088a016403886ca8033003c0098515097e013a007c0031ae2001c6b784451ada006400786a300b2064c0388d73056202a41b38cf8803335b40018d71000e35bc22280051a6e35cc05484190086115c67c87390e7a3b0434787e31a4e3d540ac811d1cfe34f2007c0031ae2003c6b940138032131c0094019800635c40038d6f06ea111402c80051a6e0f9c6b98cf91af202a40178a17092a1a8473583cf062209ec6b5818323ba0d6a009c0071ada000c6b88d73083202a46b78d7908e6116439c800f882603aa003c0031ae227946b68d73000e0f940218cf8800f00144f283d7070214548ef802c8007001469b80071a96000c0228d268007004c6b980071a9600646bb8441000635bc0548417001e0d8422b83e5024a))))) (q (q (q (ReplayFast.packedGroup 6 0x214a038ceed0bee3bf2005c0cd001501be07b8633059207bc10e81dd106501ae0a0806a80db3e74027406b818601ac2f487a700da01bc195803680d701ac63b87f500d628b43f48d831dd61fda035c06b00da01c43eb84df0fa101ae036806b018618643408bdb0012011c261800509b6053c3b940c380121e443bb87a481832f645e685d517bd02fe13881da817716bc2f340b980ce23e205bc68510d502be2c882d0815b0e2c0668f0c814b002403c409f834605f448e80ef02ee138c866409b8012011a04cc59704b9024e33e834a8123002446b408f993a056c0df408d835e22da045c353187a09fc0e1914104bd020e1a18a5f06aa0a1c0414085875a0a82040c30901d101e60a0893c80cf005c01d804e809728ac141888c8077012c6368f970cba00ec27781c3008b30f401b403b807631b41028f970cba385c2588e31061618e41c58067202637a474d856d0b9a356c6c381f905a200dc0228235048222c45134067838630f476e89d48097018c025806705ad012e01d89e30096209427e89e3054a0b0c03c80cd0cd616d40d18177111a135455c407985a230f40e18de904ba04fc31590c704f228aa025c2a5064e06fc066812b192e2b7c54e404590e2431c443403b9f3606ec7de814113c62094012c5991455008e292829b0f01005e027801705a2360c4ba4017809e008c012801712da0cd401d4017809e00940118417002e25ec04089730646012c01dc85d12f616fc2e78941054a08d4615833b13863b8c1998681063a17341b182691b0d005e0278023004a005c4b7897b0c7a1e543c985bf008a17b42f8862b0b4e169416082c30b3606bc1fc803b01a2034a022c5bf0cea14145e08974804b1e543c9880300f225b485e897b0b7e00944b780d51dda3dd418b91770bea17c41c58393071a3a542d287750cea3a1432785dd07ee064442e828523b90096011897b0b7e01e44b6808112e60094316812a804b25ec022853900490206802802592f200944ba4023802e02cc4bf4017802e38ac4bf40178046005c401808112ae16644a040819006105c040831d10ba021c07c404ba2fa079c85b85b51d0a0ce45bc897912f6012c7d89016802f005c4ab897509fa021433f82b8810b217481d85bf12f5005e2e78ee3063a005c4bc402392da0ba4715897f004601e6401807912de39c477984748047008c2d983350a0621744bd85bf128208f481d823512ae31ec19987ec80f303547708c4103860e2c8b7404f811602440278a2301e61a14478808f1c6225dc15182c31d860a7c076404f809e01e44bb404f9bee02140ac83430c5e023444287b50f6e013a042c09114fa207477f80848123022c049808e811b022c046857714450236046808f82822aba046c07912ee01cc045c08b144602344bb808f1c622aba047c08d03c625da046c08f14fa023428282d90f1e2abc0458a2301e623c41518eed103a2f0454f408d8116288c07988f10546023440e808f1dda29f2047c08b0df6288a046ca9f0116288c16c878f155e385419d831d04c1022e03c897706860b443db835306aa0a1c0048e5b010623c203cc079153d021600488f081070a8c7a08df70e12381c22781851c7d01e60f18c6d155d01861818a10808f011c02489290aee017a024c35f00be011c1988061124614d40a0892b009216fc17c8cbf0b6e055447d406180be42dc4928079008e38c40304081853229840f3913c80f323144888635006e0d1c3ba40498a96173c02382f71dc62492023c35f009224a42df804711b9012603c804880f7118c5e740799f362374462805f00e73e2c3c140619e7224aa02fc1411256017c1af8061125201e403988c480f30504495830d11dd01de185823280e73b8c82088dc80bf017c492406180be24940a082cf1255017e1af885901c200da028c5ad01cd013e52f867705a60d52026ce530bb210642aa404992220424495404792220d3c31688d10ced011633a85050f861692021c3430c5e19dc020c5bf06bd00e60e68fa8806f276401a894b006e00e46ed8a0909960c844e583188073276401b803512963eac6ed8a08806f2814258803914122f6c01b8a070b7e00d44a5862f0f7900e601a8143129500de4ec81411276282201ac03514120c344ec403580ce3fb44f8403389fe163a016c33f14d100ae0e181cd0efa2cca012c6371c19008661e8a18803f002447c40198b8a0d7a00ac30f1199004e437833f10f1003e4e08591136d002e281833900fe05ec1324007925a0842002c00b000e001451940078026002c0078895000e262c7cd8af100323e5c85b865d0cc2005457540198016001c4c58f9b15e20c2c0098aed002f170c1a8400780322bb400b800b0642003c44a800707fd0066005863706423b9470c8af1001e225485b8aeb002619743308014802f002c33e8e5b15e100568e78aee802700545198013067e27a200ac00b000b003c44a800506ad004e00489050016004c00a898b06160d4c33b827f0be218ac1608aed038645a200ace270027002c00788950b761e0c6cb8af0801f002c0078a331c620ed44c5400f8016004c578867d00122414007898b068618bc3848a5f0cee073413f85bb23222baa009c2831f02003e577800b1f3627a411a87c515e20a0c0078af300120c2c4828c3d18ea405c0e18aeb01f62bb2007c283046a) (ReplayFast.packedGroup 6 0x7e7238bd2802f17344e78ca88003007c2f4806d0002081400f400180da00240128035009e019c3d98047152a001416c8017003e0c2c1058565000212c40d68e35186208041ca838f01a2039c37a403b867e022a01ac017006a01b4004803b11e500d60368077003d0096036801f0616005c5508025003e026c2b284b100e20012012c01700d6007c30c80250d023b8c0a7881e804b01b400f809b002e2a84510881b1f2e082c2b284f70cc2085c01a8119004901b600f80671dc628844ba801701ee026a033caa1002f005c033862b0ad2007c2bb8f630ada3cb2033c06700da0b444e18ef480db005c049801e80cf01ec1688067144e431c4ef406780da15a403d856d05a20b6431586750cee064403380af033e30d432385db00ae397c430812080db15a403d856d001218ac036407b9f36007a036c1f30ced005e00f806d017a0b4403d80910a9615a42e6856d0172002472d80168173007c05e82d10a960d3c16c830b00ce41a400481f31b310246036807b003e02f4168854b001203c442b406d809e02e43bc809100f6007c05a885d1f360b44057806d0b86176c77a8287023a0d1443080de816b18ac2998e971e8230ec1a18b991bee0d5452f80b50b8e128c07540b9809e02440e680d3003e3e6c38485e912e9024603d800910ae024416880af03290246004834f00d6007c33e8f9b1e3e22f471985bb1f82178a03dc09101e602e408788e900f6013c079801f0c5638c445e812b08c62f9c15588ce80f7024407980b9003e043c4748bdb096201ac63886070abe01ec095410f81223fa400f40b9803e02445ed80b90992220a05cc0b900d6007c069804f00ce043c63840d3815e072a05cc01f0d0201ac7124091803e21c4048804f0012235c0e581cd015e3e6c8ab40918122007c05e82d10b86152c315867700ce0b644e1406d8a66170c3158579089637e2035c00901a6007c05c82d100da01ac1af88f31f363c7c61640d385da007a05cc0090cba02e4036835f00da22f40358f1f0b7e389a036c06d00d62884334866b003e1954069804f20060b44078c04b00cd034e035865d01e2034c05c895681a701ac07880d303b103c607886690caa007c335813505a24174069887b039a1c24843413581a604d444481372082217209bc65d017104d632e81cd0e1230f405c894081e3007c06980f10bd2220a078c01f01e20b447cd81cd003e0b1c0668ccf12f625d476884bd12dd03c603580d30cba03c402580b910ba270c60940f181a601ac438865d003e333c7cb895681a701ac33586690cba195400f8e7905a2034c513804b1f2e25ea069c66b003e19543348e7905a216dc32e80d301e2012c7cb896c81e319ac00f86550cd239e416885bf01e2013629a804c81e319ac00f86550cd239e4036865d015e3ba455040d380d601b451040b99f2e007a036c5e9003d01ae00f831d00d62fac551406b80d603cc335801f00da3b8c18e80b905a2034c07885b3009e083c17980af22e903c6335806b0172007c771831d0256034c0798bdb0b72152c00b80f10a722fac0238fe90ae629ea078c01f09922a82036c66b00da0b4405cc2d5003d01b62e7801f063a3b8c2b6835080d738c400fc141003d009619f81e8803f009400f404b9cb601aa012c0f105a2012c01280b9009e2ae409a8cb0804b02e40278025027e2232012c025104a0ce427b8025104a01b451589e3059a0cba025c9e3004a2094078806d14560b4419f8305009622c2012c9e300da009205cc137057a02e209bc06d145603c41689041157101b607988f9026e20940a1888d028a2a14036854b01aa30ec09d897e828b2fa4553413b81e604ea0a1c4e1154d04e615282c3216a30f4066813d0386465c12e8de91fe219a42d9901a826f03d4553412da16e2984148825c81eb1a1c07a40f1827204b44468137028a20940788142828b278c54e8adf0255050e1668a2b13c6002447c812d111a0bd42cc8824825b002447c89e3025a30e402740b98a9602e209cc12d05c504de00f8137111a04e4027813f839a458a09cc1bb025a04e2014c539005104ee16c80b88273209409b888d009e3e748d78a84826f007c09b833903760b8c55c89e30b6230f40e1829b1ec2097c12e81650462424a09bc82513c60a947768a850b3215fc51540f18d0a0a74078412d9b062a9a06dc0ab01b5049e50781cd11a903d614a80ec805318c407a400d8a82392c2da81df005200342774017802e22f207bcf411bee113c1a182a306a60d543848e07014e061407b412582820972090c0ab0882037a08ec62b0b86164429987c11cbe15ea08ac141147a17a40024113912640c2087c6072325020e6c1800480d701ac041410d80d60b9a084c06b0899028e03580a2820b01ac16f410180d605ca07fc06b1cc903ee035916a81f301ac66f40f780d638fa075c06b1b4103a6035865681cf01ac32640e380d61b2a06fc06b0dfd006e035801a81bb01ac32740db80d638f2064cad7112208d44f340c58a7e186c31d80c9018a157c32a820b19c237b41ea8ed8818b14fc7bd863b0192085434683a107624384600853f0c360f840628ed8819314fc30d863b1fe237a422d83a10caa43d47cf83e107c60314652820d1a320322062c0c5149103660048c3d1241034e3408be117b604b4340833105321912061c8550b7e)) (q (ReplayFast.packedGroup 6 0xce2f48010801f2c9c00b83430022003c85d8bc0802f005c00885e9134100be19f82f4802f000418680118282005c5998033038600bc0088b3f0b62003c19c829b04be08c42f285bb20b62cf2008c033002e2ccc02b804f002e2ccc0088ac50aa2055459e40578066005c599800900ae293c490804b134a019600081c3010201aa02bc0330002070c0e2802e809f32fc59e4033967a005c5998535000200244908011158a003c1638ed10ab20334574838b09823de2017c0091242004456280171666003c45281cd058217d42ac838b072200048048ae8805707343ec401f8716054c0004017967a005c00f8023167d007e00b90b704ba280409690c7149d005e00788a5002e2cfc5008b3d001224841528c2b067e293c1998138802f22940078a01005e097481881c3167a319c4d28c3d0f5a2482008c00f002e2cfc500801116660cd41a68b3d114a038412e40119402003c00889a50056293c00f88a5067a00ca015ca010022269400b8b3f001e2cf40158c67114900ae14e82631d6500460018017167e16bc007850300560ccc342866f0022229403f829d1cde0182008c003001e140c0158017167e0ccc59e86850b5e19bc50082351872248400882fd18d500ae5008a4f067e003c00f88a5060a00ca00fc01f1401005e007802b16660cd42d98b3d114a280400b8de903860362015c0090002248402788a5005643e2027c0091242003c0278265038643e2027c23120c62cf2019c0091241005e8cb825c801f050400b883f0066003c2cc8a00802f17a400b40338012005c0a085e91241003e0078017028217a45274031816a03da00bc009008e003c01b8a470b3220ea007c031002e188c0fd800e806338c40074017965e138400b825d005f229450080e11679007e0048c391241005e00b8b3f114a28040048921003e30e4599401f8226280200bc8a50b9e0024490800f002e2ccc59e824504ba465c5004017839a43e2007c009001e050449089a5003e2ccc7ef800f028226943178017167a16fc270811a803f003c0a0801f114a002449089a514020a8c6318b3c803f007c18d8094803f003c0a0883f0012248400f80cd01aa00cc574401f801e05044d280091876248200bc00f002e050459f40178282007c00b800f166615dc0078fe0803f003c0a08fbd167d005e004800f02822482007cbdb09923fa400480471076268477f8004800700040348002800f050458b4003a24e000c30c861d0c3e015c0298c3700ce01941848ec90d4200bc0978117001e001c0a08017003e0eac02589ae803f33445fe8cdb0882063c07140178a2a001e032802f022e048c0338057000e007c0a08016803f000c61b8bc701822efc13d801e802f005c033800700ae01940178193025e045c00780310bae000c61b8ec90d4e1a4466e84b90cb600040fa806500e2005c033800700ae00bc0c98117001e00c42eb847f000e000c255855a8063000c61b8c5f17f2391c1aa400f80ca00bc09781230636000432d86190c3a187c08a803117b2334400791c503ea2952018c0650636000c0338017000e175c255861b0c32187c7158a5d0ff6239a017c003000e08a40008077005e070c30f82c7008d00be032800100ee0c240338057002e001c0188141038600bc30c861b00f6013c38489b680f7187c023404f8f821fec2eb8c5f0e12013a03bc6650cb615d2033c003000e08b418480670c320bc2033c003000e12ac30c861f0e1201e2032c003000e08b202bcb8500ae2da4032800102520fca02bc07700ce015a03bc06507e60002033c12f1709015e066806700ca2e340038b7b00ae2e4c5b98101172e01dc20b8419083e2e3c5b28001000e000c3328667045208b41f983ed023e0dfc6658a4d0196357c7c7407780ce2e4c0038b7b00ae005c5b980650002000c11683f306120c6c08f8b6d030203fc5ce827b1712471c16e896880cf005c5c985d71735019601881c307162e4c00b861b0c322e6c2eb80b316c630545ad4031800e019a00bc01700062e040038c510006322461b8c7f0222048c5f68c291c8e06041a98064802f000c5e68b81186e3b243538691028200c400b80010006187400284b900ed005e0018b81000e314430e80170c3e186400a8003186e3b24353868f0cca196c63f831b238a0d4c723834117da0d6408f8117033614bc06a804680ef131c64640718c36186430e8fe315f100c60a0801700062e0461b80010cb607d4076861902b23b24353868f14aa26bc1a9834103360d6200bc003061231fa007c4b30265001e0018007191201c4007824104e231ca007c0030412001c66a807b0426199c33188230121001e104801700f600c4138861b0c32187c03b80070166097404983090e12003a049c0b30c3e186c30c8007000607345ad85d70ba2173464a407780063244624824118f100c613880030412199c331801704be02446488077189200c438685d50b9a3392048c61b0c3202cc730407b802e000c11740178412084c65386190166005a03bc07704262e1203bcb9b0166186430d800317022e4c2eb8b5b0c3e199c3318b77104642a2038cc4704263282036c0b30b3501ae2c8809880cf000c114400f8c361864007404f85d626e201ac1411609009650d85bf1431000e0a09127052a17fc2fd86030c3209b4137826b0006273c2fe90dd196d) (ReplayFast.packedGroup 6 0x1720d4cc3d02be0b1a0d3c093017a13040bd8491073e1e240cf4027875a009a014c03502723a746298e0500ae0e2c7f88021005204920d2c3fb044a409a0b4c5b50c2205a45b58b94833f103c0b64199839a03ca0b7c50502dd0656181802101e600dc1228235028e09420c8cc150041052e004814a82ef00540108177066e0ce403c80f701a60a940168c2a82ef005409780cd034613f40bb813d01a600b43a382f11a361eb403c418f9872015a0c0c0b30cf217c40c0802082cb4104010415f816e035406740fd89fa00dc07e84fd02ca063c0af833f0261063e00485030256037c0918c3d054a19b43348f4f116200ec120812c82bf19e42f7815e831b012409c8c130169059627e813f01f9057e6f380208297420403c40ed839a059206bc009022503260db802081430e443ec409d8012000a043c0ef123a008476a84612002024a02dc1a31eb2430c11d814a80a70c0c2e68da900020d3c2a581250a7201a406b8cfd00a606840438d2d0b4e1d4c35485a50e221a5c064841b013a177402d4053860601a467e8053024a14e416c8d51014218ac76486a10d2a169c73a86490afa19d4225818523b901de00a807700f1031e09e816e80ef06fc0694015834e31dc5f480f500121384063831b002a008407680771b060a7c02b8219176100560af80f501aa02dc1528be900121384063802100ee319c61587df002a0cec0928b7118720a7c122805682bf2fa407a800909c20434027818d04fe033c0c8815f031d064607a800917d2138406390b50041063e0638077049506360048be9021a03d406782a516e20cec27080c7031730ac010418781c2282a0bec17d0842026a044c0bd0111060602b85350ab230ac093417d8fb204ac0598bf5015d05ee04980bd092505e609590df025905d60ba816b06a905d602381930a5a00020b9c0b301db01040764171899e1042007c4e9001d05be275800e82db13b4007416988f2003a07ec4f7001d02f6279800e817713c4007407d851e01f2030c6830175014605e8050804f13042484003804e01e42bb811302220cfc03085bb0b6205a4007804700060d4c13f80fc82d3009c03c857702d2044a030c02700f215dc0b640278b9e0104013810f188a0442013c02102de04440b8833f00c2044c32e8661004e011a0b8c1710ee9018619d833f00c2044a0b8c62d026905be010800f213e04d20b6c113026a18b433b816b867e04420b4c33f02cb3d6c09a40ed80420444633810f02a600840b28111004205a40898153048a03b20b4c55d067e17c461541658082424c09241619b06056a08bc1e50001042e01d80b681d306f407440eda0b6015a070c2a50546034204dc12b039a04b2038d0ab0289017e023805f067216c4098803b006d00860388021021600241af80e10136045a070c0210216166407040ad839a0b1c05687d880e303b4070802102160cfc1a9800900e20d7a0a0c27700ad026e070833f05ea026a03bc14100ed05760a08b1e80af050402b402582820092093c141024d03260a080c882b70504504401582820052061c141018500b60a0802c8027050400940c78282031a0aac1410691054e0a090e682a3050477b414f828224c20a6c14113c505260a08cd2828f05044e74145828247120a1c14121d504fe0a08fda827705043c2413982822c9209bc14113ed04d60a0891a826705044e9413182822952097c14114d104b60a0889082570504480412982822b0a091c141146104860a08ad8823f0504564411d8282209a08dc141108904660a08854822f050442941138282239a088c14111a9043e0a088cc821b0504487410b8282299a080c14112d503fe0a0889a81ef050445d40f3828222a2078c14110f103b60a088b881d705045a840e7828226ba070c1411431037e0a089e681b3050443740d38282286a068c14112a9033e0a089ee819705043d140c18282219205cc141102902de0a08812816b050445040b38282216a057c1411001027e0a08838809f05044164021828200842708b4e80430504004835f1172013c02b81cd0041013e0a0809f016602bc4df804f1c2a141465e40af828202cc6c18b63016a0cec77a80ae816b02cc47e809e816705045a740af848a097204fc14100120d7c04f8223037e286204fc14117d22d3a04dc14114322d8c60983551172064c19c808b0cd207a204cc141117616fc45c4041808201e204ac14d001d024e238800e803b01a40d0831b0262033c00e810a8123068c4cb405f80be02da044c4e7001d020675b800e80ff140425f809e80ef031c14b90e701aa1abc111405f8ca607aa02bc07700ae088452e40579096015c03f8af901aa017a03fcb4700ee2fa452e407b8d06456203bca0f00ee212c0048599126501de58e8a0f0c5a088452e833f0cf2142c284822114ba0cfc0ac87e706aa0d4c053810c80e71a1c0d282ba80e3442c61e40679ba630f202fc1bf141d015e0048932809f26fc1a38a18809328fc2f48048801730f40df81c3001501260a08a448007000c04440278006009a021c0031c9900ce8408046802f13d40074011916209047a7400f800200447d5800f0066291a007c009001e005c46180111f36247c7cb867f0091005e004800f002e010c48f4017802201cc008800f0012131402f400f802e00c400780170066004405e804b1659))) (q (q (ReplayFast.packedGroup 6 0x3c405a83550c5a064c33c80f30a0a43b2019c01700ae008401980b51ff603da019c00b005e304c3ba862d009100be0028121027206dc05e8093029500b67ad8093006500a63fd81c903a200b485e80f8801700145f48007001600dc01480e7068e3d6a014c00500c6002c00480470982061c0bd400b8016234c00040238256026c3ec4015817a024c83f400b802a002c2bb80f300463ef40054023802a049401080570a52056a00ec2670009002e00b800a8033447c031400b802a051c00281250c560004476800b034d005e08b8004802b2fa4002400d81260222005c13f0ce9001600280090016173c0b9809d000b003401b800509c20af40028015002e0b1c0e1800d0016173c06c8001024e1df41228021028e014a00bc00503820002006c2a505860034002801502b900360068017000a01cc01b401791260004006800505320ccc18d81a100d20864101400d800a03d400280370016173c18d8021001a02fc079819518ce039a006c00d0002002c02b87c1024a001446980e1190a0072006c00501ea066402b400b80160c6c002400b801a002c00b81c30351002e002914f0015005e0008017024a002c00480050aee00840a980192125005e0048111001600142bb80b3001a070c010801700ae2cdc0a78190802f0314633810e801b002c00281ff0001002e075800900ee0016002800b001a00d408c80a502a23dd4640838b09622e0c00040118292042a006c00b001a00240898145037e04ca006c00500160034011801700220024020401180220cfc33d8505003700240ba40178042005c2df80d5058e00a419f80cb1dda3dd485e9177062e17d401f85a506e20b9400d819d0e0e30142f88b3517aa19d2016c287032e0d62014c6770be23bb200bc021016e030c08e833f1a360afc7fb867b027a005c1fa816e801b0034011c0cf00120454005804f0b320432006c021001616fc00680cb016e00240888eed02be3b847ba90bd0bee0a9c0118317007e0e3406e85dd0e060232011c485058617d474a400d8016003405c8f3b01ad00360058021067e1dd4316809f00120552005c009004200b4014800b01fa003409580df025a0ce4007c33f065d0036017800d00ae008c2df800f1da20194026402f805a00a407e810d019e03fc0a18314801b008c01680290016003c07e800d0256037c09682bf1a3604f42da8169033e3cbc0b6400d8b7e03f4017800d067e3fdc33b83290cf60fd42f88505018e4412006c0d903ce0032017c5bf0bb2176c2288453000209fc01780d903ce1f4a017c5bf067e3b3c8638677065219ec0c281250c5a1414082853f012a2dac09d402d801e04cc004802c801b16d42df833922f613bc6f48531001a0e2c67181a5010500b608981bf019a0c240008091026100a6014800b0246008c07e8133004216fc11a8de50b4e16a45f985f507ea1414063832c8053008c0078029000a002c743828306a60cfc0a180df005a152c01780cb0042009481d8ff308a2106407d8cad0d7a01b2017c28306a60cfc62080cd00020c24048815a805b0af402b8127014100a601186f10021002e0048029005a002c001402d804200a4011802d005e003c01d8535028100ee01480230b7e4652017c021232e0492016c021000a004c04c8097005203fc00480b3054a003c13b80b500ae118c316905e8053032c0998005082e008c01480d90506009474383530bba02a409b862d0cea14240518e66805300dc02d814c804700140528005025e034c0168023024206fc61e81c302ee00a2011c0d3054a0c147a78c3d221a03da007c0e5000a008c00780e100760184025802f05e1012e00780e10046039401d804b03160302025c0e101ca012c030c18b01e100ee0728005007604bc080862f008719dc2df802080770394011800f067203f4197402f80ce03da011c00f000a034c099804b01a100460048110801f035c002800900f2059408740058012003c0238043001e008c0028c3d054a00440794023801e00da002c00f006e00140d58042800b0014007c0430012003c086802301fe033c01781ae8047003c004810d1b06015c011802a801f010c0118009001e044419f80031b0606042828174801f010c01d80230b9e0cfc0388d1b027a003c06a81b500c1003e2428f2708c217bc05d906f001d01c66c180570b9e056461e81cd00c33b3c4588d1b014e05fc145870f033500ee011884901b2360c01d40438262360c02b8009022604cc08a802300860394080825b0c5e08c433b85bb0322360c02b81c3039a03c414d8f7f00c202e47bb81228087360c02b81330012044c08a80231e7606fc61e80b9019a01c40e681a301e22fbc18480430776326a041c505012901166c18130807700ac02b4023804606c409840238012046c01180cf021a00bc07f80cf0106063a011c11b0046000400490ab008d008e08d80450b620ce43f0803b0722008c02b403b8076037a022c1ad036201120d6c38b038640bc02b8391039a04b40798013120616ec14980b4823706b40d981b10716046a0dac0b703520a94008411b8012011c08d80f31f3a3b8402b81c3205d06ce00281b18716428c00041ad8012000c0d680cf035f166402741ab8012000c0df8009000616c40d541ad8012000c2d88171037e06ae06a833f011705240454171909200da02ec1711b2a) (ReplayFast.packedGroup 5 0x1a007c0090006008c00a8057003602d409b813501da30f2003c055039a39443ec82c1007a0dc415380e90205000e04e80030046003c0088f5b000e04da007c0150046006c064801e80070ce400b8009000600142808023002a003c09b80250f15005e002801700be00140378000802f16c419c8023002e0014127868300b9008e01180050002005c0d34023800a024c7e48000803f005400b833f01bd001e00a80170b32001c2d8808a802b002c09980090226007c00a80b8803f0014011802b003d008e02b800b01e204cc0048c390225007e005813080370cfc09b40118022008c0148f5b026d0046005804901722b7c099400d801600b400f800d00360ce40088131000a1404007402d800a003400d802b8a0203bc25f81571da9007e01b800d0036001403e808701bd006e02b80110036007c000803703ae001200fc01b031e004200dc00d000a01fc07940118022002400180b280230024006800500fe0034088800b02260cfc002813500ae1404016400d801200340058003002202e40998015801600140248adf012600540984011801a000c00d85b1002200340018599001a05c400dc00d00ae006c0048003004616640698137006218b4068801f004a19da00fc05706760d1400f820b078e3b7c7ca4029811e0d52011c09f023202dc316833f0085006e0058005009202e40998adf012604c404e80159c9e0012006c01700ae002c002800d0036008c0148049017204bc09180090226437c0e68015139a174c3c54029801200a419f80b68053015c0b58039005e0082011c00b0026003200fc059024a01ac1e583c90051006e00680170016015c00d80f1068a002400580f10b9e00140598023003e00ac1ac819300f603ca015c12d00b200ac212817d088a07c2015c059087e036a00fc01f0009008e00287d9003f007c079401b801a005c02b80050036027c08e8009015e073400a82c100563d7c28381b705520a9c20e8f4503fa2ef200dc01700ae006c0198009004500ce00b800d0016048c1a280050066064c03d811e8067015c00580050252048c1ac8281001205e4095809b02121e2c00a401b803600041c583c7000a1304792401b8b9e003402c801b03062fd421f80a901c61cdc8df401b801a015c03a805900162fd47c1843f06ea058c0b381890162006c0e781c7039a0374019835901ad00ce05582c480372fd412689cd0ab230540558537020d00360198017000f00d40058005000e012405c81230c5a3d6c03a86790262141400f800d07ea108a003c057000a006c0038009097e02b409a401b80ae00143168f5b0cf202f404985052102006a01ac00b000a)) (q (ReplayFast.packedGroup 2 0x141404084d50265001e001800d000a001c0498289000100360028007012602f4001802700c5001e0018007026e18b4283867502c20092003c00b0006001419f88c9026a06340148051013d000e011800f0a0e11a431680090016000c00a800d00ae3d6c46484d709b20d0c1a280130222049c16384af0162) (q (ReplayFast.packedGroup 1 0xc00380850001002600180190009001e00480030016001c006801d024500360058007000601140108007001603c40978005009218b40899035036e) (ReplayFast.packedGroup 0 0x180050001000e1908002800b1804001c009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31382 : (runProg 6 (evenMask 217) (s31382,get4 s31382 0) p31382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4085 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h87 h93 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4950,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z943 u23 23),(R Z5564 u93 93),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1888,(R Z6228 u116 116),Z1888,Z1888⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5250 u36 36),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1196,(R (R Z5668 u36 36) u117 117),Z1196,Z1196⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6496 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3303 126)⟩,⟨⟨Z493,Z5371,Z493,Z493⟩,⟨(R u76 Z1423 76),(R Z5783 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2393 126),Z6855,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩,⟨⟨(R u7 Z710 7),Z5454,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5986,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z7604,Z2656,Z2656⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4998 u36 36) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),(R (R Z5591 u36 36) u48 48),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6292,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3018⟩,⟨⟨(R u7 Z339 7),(R Z5283 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R Z5688 u36 36) u48 48),Z1235,Z1235⟩,⟨Z2198,(R (R Z6550 u28 28) u104 104),Z2198,Z2198⟩,Z3351⟩,⟨⟨(R u76 Z583 76),Z5395,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5811 u107 107) u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2490,Z6898,Z2490,Z2490⟩,Z3641⟩,⟨⟨(R u76 Z796 76),(R Z5481 u48 48),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1741,Z6030,Z1741,Z1741⟩,⟨Z2735,(R Z7756 u28 28),Z2735,Z2735⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5036 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R Z5619 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z6364 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z424 65),(R Z5318 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5722 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2283 76),(R Z6636 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3388⟩,⟨⟨Z609,(R (R Z5419 u36 36) u93 93),Z609,Z609⟩,⟨Z1559,(R Z5838 u48 48),Z1559,Z1559⟩,⟨(R u121 Z2541 121),(R Z7322 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨Z859,Z5506,Z859,Z859⟩,⟨Z1762,Z6104,Z1762,Z1762⟩,⟨Z2828,(R Z7790 u104 104),Z2828,Z2828⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5216,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1125,Z5644,Z1125,Z1125⟩,⟨Z2083,(R Z6432 u104 104),Z2083,Z2083⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z469 76),Z5347,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5758 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2323,(R Z6704 u116 116),Z2323,Z2323⟩,Z3447⟩,⟨⟨Z663,(R Z5436 u48 48),Z663,Z663⟩,⟨Z1653,Z5866,Z1653,Z1653⟩,⟨(R Z2608 u116 116),(R Z7537 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3821⟩,⟨⟨Z899,(R (R Z5529 u36 36) u93 93),Z899,Z899⟩,⟨Z1846,Z6168,Z1846,Z1846⟩,(R (R Z2925 u104 104) u116 116),(R (R Z4659 u48 48) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4959 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u84 Z950 84) 87),(R (R Z5570 u48 48) u93 93),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z1897,Z6244,Z1897,Z1897⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z298 u69 69),(R (R Z5254 u36 36) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R (R Z5673 u36 36) u48 48) u107 107),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2164,(R Z6514 u104 104),Z2164,Z2164⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z522 76),Z5377,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5791 u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u63 Z2418 63),Z6886,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3545⟩,⟨⟨(R u7 Z719 7),(R Z5464 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z5994,Z1706,Z1706⟩,⟨(R Z2662 u116 116),Z7652,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4295⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5014 u48 48),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5595 u36 36),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1957,Z6306,Z1957,Z1957⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z343 7),(R Z5296 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),(R Z5693 u36 36),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2210 u171 171),(R Z6566 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3357⟩,⟨⟨(R u76 Z588 76),(R Z5400 u48 48),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5818 u48 48),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2503,(R Z6997 u28 28),Z2503,Z2503⟩,Z3647⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5489 u48 48),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1749,Z6044,Z1749,Z1749⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7768 u28 28) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5044,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5626,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),(R Z6394 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u65 Z431 65),(R Z5323 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1316,(R Z5736 u48 48),Z1316,Z1316⟩,⟨(R u76 Z2287 76),(R Z6656 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3415⟩,⟨⟨Z623,(R Z5423 u93 93),Z623,Z623⟩,⟨(R u63 Z1569 63),(R (R Z5843 u48 48) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2556 u117 117),(R Z7397 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3729⟩,⟨⟨Z873,(R Z5513 u93 93),Z873,Z873⟩,⟨Z1779,Z6120,Z1779,Z1779⟩,⟨(R Z2848 u23 23),Z7795,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4571⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5224 u93 93),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5650,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u57 Z2095 57),Z6452,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3207 126)⟩,⟨⟨Z476,(R Z5353 u36 36),Z476,Z476⟩,⟨Z1379,Z5766,Z1379,Z1379⟩,⟨Z2344,Z6713,Z2344,Z2344⟩,Z3472⟩,⟨⟨Z679,Z5440,Z679,Z679⟩,⟨Z1657,Z5958,Z1657,Z1657⟩,⟨Z2613,(R Z7578 u28 28),Z2613,Z2613⟩,Z3854⟩,⟨⟨(R u84 Z904 84),(R (R Z5544 u48 48) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6184,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R Z2929 u104 104) u116 116),Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4971 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),(R (R Z5577 u93 93) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6260,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z306 7),Z5266,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u87 Z1210 87),(R (R Z5677 u36 36) u107 107),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2183,(R Z6526 u116 116),Z2183,Z2183⟩,Z3320⟩,⟨⟨(R u76 Z575 76),(R (R Z5383 u48 48) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1432 76),(R (R Z5797 u48 48) u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6890,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3550⟩,⟨⟨(R u7 Z725 7),(R Z5469 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z6008,Z1729,Z1729⟩,⟨Z2667,(R Z7687 u116 116),Z2667,Z2667⟩,Z4307⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5023 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5606,Z1023,Z1023⟩,⟨Z1969,Z6328,Z1969,Z1969⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z392 1),(R Z5303 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1256,(R (R Z5698 u36 36) u117 117),Z1256,Z1256⟩,⟨Z2242,(R Z6584 u104 104),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u76 Z593 76),Z5405,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1541 126),Z5823,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z7002,Z2507,Z2507⟩,Z3663⟩,⟨⟨(R u1 Z823 1),Z5494,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z6060,Z1754,Z1754⟩,⟨(R u126 Z2813 126),Z7775,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4475 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5051 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5633 u48 48),Z1103,Z1103⟩,⟨Z2033,Z6406,Z2033,Z2033⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z450,(R (R Z5333 u48 48) u93 93),Z450,Z450⟩,⟨Z1337,(R Z5743 u117 117),Z1337,Z1337⟩,⟨Z2308,(R Z6674 u104 104),Z2308,Z2308⟩,Z3422⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5427 u93 93) u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1614,(R Z5850 u48 48),Z1614,Z1614⟩,⟨Z2570,(R Z7452 u28 28),Z2570,Z2570⟩,Z3753⟩,⟨⟨Z884,(R (R Z5517 u93 93) u117 117),Z884,Z884⟩,⟨(R Z1790 u36 36),(R Z6132 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2884,(R Z7852 u116 116),Z2884,Z2884⟩,(R (R Z4595 u48 48) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5235 u36 36),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5658 u36 36),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 Z2115 121),Z6472,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u76 Z480 76),(R Z5357 u36 36),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1388,(R Z5771 u48 48),Z1388,Z1388⟩,⟨(R u126 Z2377 126),(R Z6721 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3491⟩,⟨⟨Z692,(R (R Z5445 u36 36) u107 107),Z692,Z692⟩,⟨(R u1 Z1666 1),Z5968,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z7591 u28 28),Z2623,Z2623⟩,(R Z4087 u107 107)⟩,⟨⟨Z908,(R (R (R Z5552 u48 48) u93 93) u107 107),Z908,Z908⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6196 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u57 Z2941 57),(R Z4709 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4993 u36 36) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),(R (R Z5582 u93 93) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,(R Z6276 u104 104),Z1925,Z1925⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z335 7),Z5274,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),(R Z5682 u36 36),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2188,(R Z6536 u28 28),Z2188,Z2188⟩,Z3324⟩,⟨⟨(R u76 Z579 76),(R Z5387 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1436 76),(R Z5802 u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2481,Z6894,Z2481,Z2481⟩,Z3632⟩,⟨⟨(R Z779 u12 12),(R Z5475 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1735 u36 36),Z6020,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7740 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4331⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5027 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u23 23),(R Z5613 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1974 u104 104),(R Z6344 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z415 65),(R Z5308 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5703 u36 36) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z6600,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,Z3382⟩,⟨⟨(R u76 Z597 76),(R Z5412 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1546 126),Z5830,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),Z7142,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩,⟨⟨(R u65 Z843 65),Z5500,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z6092,Z1758,Z1758⟩,⟨(R Z2821 u117 117),Z7784,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4499 u36 36) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5201 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R Z5639 u117 117),Z1119,Z1119⟩,⟨(R Z2053 u36 36),Z6416,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z461 u12 12),Z5342,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,Z5750,Z1341,Z1341⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6688 u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3430⟩,⟨⟨Z652,Z5432,Z652,Z652⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5858 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7527 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3794⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5525 u36 36) u48 48) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6150 u104 104),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4631⟩⟩,⟨⟨⟨Z269,Z5245,Z269,Z269⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5664 u36 36),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u121 Z2128 121),(R Z6486 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z484,(R Z5361 u36 36),Z484,Z484⟩,⟨Z1392,Z5777,Z1392,Z1392⟩,⟨(R u126 Z2386 126),(R Z6808 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3503⟩,⟨⟨Z702,(R Z5449 u36 36),Z702,Z702⟩,⟨(R u65 Z1692 65),Z5976,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u179 179),(R (R Z7595 u28 28) u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R Z4205 u36 36)⟩,⟨⟨Z917,(R (R Z5559 u48 48) u93 93),Z917,Z917⟩,⟨Z1877,(R Z6214 u104 104),Z1877,Z1877⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4925 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4954 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z945 84),(R (R Z5566 u48 48) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1893,Z6232,Z1893,Z1893⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5251 u36 36) u48 48),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1197,(R Z5669 u36 36),Z1197,Z1197⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6500,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z514 u12 12),(R Z5373 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1425 84),(R Z5784 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2394 126),Z6882,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3521⟩,⟨⟨(R u7 Z713 7),Z5456,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z5988,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z7648 u28 28),Z2658,Z2658⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4999 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),(R Z5592 u36 36),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6296,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z340 7),Z5287,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5689 u36 36) u48 48) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,(R (R Z6552 u28 28) u104 104),Z2202,Z2202⟩,Z3352⟩,⟨⟨(R u76 Z584 76),(R Z5397 u48 48),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1458,(R (R Z5812 u107 107) u117 117),Z1458,Z1458⟩,⟨Z2499,(R Z6899 u116 116),Z2499,Z2499⟩,Z3642⟩,⟨⟨(R u76 Z797 76),Z5482,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1743,Z6032,Z1743,Z1743⟩,⟨Z2738,(R (R Z7764 u28 28) u116 116),Z2738,Z2738⟩,(R Z4413 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5037 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z5622 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6368,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z427 65),Z5319,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5723 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2284 76),Z6644,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3390⟩,⟨⟨Z615,(R Z5420 u93 93),Z615,Z615⟩,⟨(R u63 Z1560 63),(R (R Z5839 u48 48) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2542 121),Z7340,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3725⟩,⟨⟨Z864,(R (R Z5509 u36 36) u93 93),Z864,Z864⟩,⟨Z1763,Z6108,Z1763,Z1763⟩,⟨(R u63 Z2830 63),Z7791,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4543⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z5218 u117 117),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1126,Z5645,Z1126,Z1126⟩,⟨(R u57 Z2086 57),Z6440,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z470 76),(R Z5348 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5759 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2334,Z6708,Z2334,Z2334⟩,Z3469⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5437,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1654,(R Z5869 u117 117),Z1654,Z1654⟩,⟨(R Z2610 u116 116),Z7538,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3823⟩,⟨⟨(R u84 Z901 84),(R (R Z5530 u36 36) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1848,Z6172,Z1848,Z1848⟩,(R Z2926 u116 116),(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4963,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z952 84),(R (R Z5573 u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1902,Z6248,Z1902,Z1902⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z302 7),(R Z5255 u36 36),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5674 u36 36) u107 107),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2171,(R Z6516 u104 104),Z2171,Z2171⟩,Z3317⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5378 u117 117),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u84 Z1429 84),(R Z5793 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 Z2420 63),Z6887,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3546⟩,⟨⟨(R u7 Z720 7),(R Z5466 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨(R Z2663 u116 116),Z7653,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨Z35,Z5018,Z35,Z35⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5596 u36 36),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1959,Z6308,Z1959,Z1959⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z344 7),(R Z5299 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R (R Z5694 u36 36) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u171 171),(R Z6568 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3359⟩,⟨⟨(R u76 Z589 76),(R Z5401 u48 48),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5819 u48 48) u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2504 u104 104),(R (R Z6999 u28 28) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3649⟩,⟨⟨Z811,(R (R Z5490 u48 48) u117 117),Z811,Z811⟩,⟨Z1750,Z6048,Z1750,Z1750⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7769,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5045,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5628 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),(R Z6396 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3120⟩,⟨⟨Z436,Z5324,Z436,Z436⟩,⟨Z1322,Z5738,Z1322,Z1322⟩,⟨(R u76 Z2288 76),Z6664,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3417⟩,⟨⟨Z625,(R (R Z5424 u48 48) u93 93),Z625,Z625⟩,⟨(R u87 Z1584 87),(R Z5844 u48 48),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2560,(R Z7413 u28 28),Z2560,Z2560⟩,Z3732⟩,⟨⟨Z881,(R (R Z5514 u48 48) u93 93),Z881,Z881⟩,⟨Z1782,Z6124,Z1782,Z1782⟩,⟨(R u87 Z2858 87),(R Z7796 u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5227 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5653 u36 36),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u57 Z2099 57),(R Z6456 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z477 76),(R (R Z5354 u36 36) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1384,(R Z5768 u48 48),Z1384,Z1384⟩,⟨Z2345,Z6717,Z2345,Z2345⟩,Z3475⟩,⟨⟨Z680,Z5441,Z680,Z680⟩,⟨Z1658,Z5960,Z1658,Z1658⟩,⟨Z2619,(R Z7588 u28 28),Z2619,Z2619⟩,Z3866⟩,⟨⟨(R u84 Z905 84),(R Z5545 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1866 u104 104),Z6188,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z2930 u104 104) u116 116),(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4977 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),(R Z5578 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6264,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z310 7),(R Z5268 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u87 Z1212 87),(R (R Z5678 u36 36) u107 107),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2185,(R Z6528 u116 116),Z2185,Z2185⟩,Z3321⟩,⟨⟨(R u76 Z576 76),(R Z5384 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1433,(R (R (R Z5798 u48 48) u107 107) u117 117),Z1433,Z1433⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6891 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3551⟩,⟨⟨Z758,Z5470,Z758,Z758⟩,⟨Z1730,(R Z6010 u104 104),Z1730,Z1730⟩,⟨Z2668,(R Z7693 u28 28),Z2668,Z2668⟩,(R Z4321 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5024 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R Z5610 u48 48),Z1030,Z1030⟩,⟨(R Z1971 u104 104),(R Z6332 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z395 1),Z5304,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1265 121),(R Z5699 u36 36),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z6592,Z2245,Z2245⟩,Z3376⟩,⟨⟨(R u76 Z594 76),Z5406,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1542 126),Z5826,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z7006,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨(R u1 Z825 1),(R Z5495 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,(R Z6064 u28 28),Z1755,Z1755⟩,⟨(R u126 Z2815 126),Z7776,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4485 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5052 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z5635 u48 48),Z1105,Z1105⟩,⟨Z2046,Z6408,Z2046,Z2046⟩,(R u126 Z3195 126)⟩,⟨⟨Z457,(R (R Z5336 u93 93) u117 117),Z457,Z457⟩,⟨Z1338,Z5744,Z1338,Z1338⟩,⟨Z2310,(R Z6680 u104 104),Z2310,Z2310⟩,Z3425⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5428 u93 93),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5853 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2576,Z7483,Z2576,Z2576⟩,Z3754⟩,⟨⟨(R Z885 u20 20),(R Z5519 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,Z6134,Z1791,Z1791⟩,Z2885,(R Z4603 u107 107)⟩⟩,⟨⟨⟨Z247,Z5237,Z247,Z247⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5659 u36 36) u117 117),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2117 121),(R Z6474 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z481 76),(R Z5358 u36 36),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1389,(R Z5772 u48 48),Z1389,Z1389⟩,⟨(R u126 Z2380 126),Z6730,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3498⟩,⟨⟨Z699,(R Z5446 u36 36),Z699,Z699⟩,⟨(R u1 Z1668 1),Z5970,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2626,(R (R Z7592 u28 28) u104 104),Z2626,Z2626⟩,(R Z4095 u48 48)⟩,⟨⟨Z909,(R (R Z5553 u93 93) u107 107),Z909,Z909⟩,⟨(R (R Z1870 u104 104) u116 116),Z6200,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u57 Z2945 57),(R Z4711 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4995 u36 36) u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),(R Z5584 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,Z6284,Z1928,Z1928⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z336 7),Z5275,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),(R Z5684 u36 36),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2191,(R Z6540 u28 28),Z2191,Z2191⟩,Z3325⟩,⟨⟨(R u76 Z580 76),(R Z5388 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5804 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2484,Z6895,Z2484,Z2484⟩,Z3633⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5476 u107 107),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1738 u36 36),(R Z6022 u116 116),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7750 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4351⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5029 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1049 u23 23),Z5614,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z1976 u104 104),Z6348,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z418 65),Z5310,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5705 u36 36),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,(R Z6612 u104 104),Z2279,Z2279⟩,Z3384⟩,⟨⟨(R u76 Z598 76),(R Z5413 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1553,(R Z5832 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2524 57),(R Z7158 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3691⟩,⟨⟨(R u65 Z845 65),Z5501,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,(R Z6096 u116 116),Z1759,Z1759⟩,⟨Z2825,(R Z7785 u116 116),Z2825,Z2825⟩,(R Z4505 u36 36)⟩⟩,⟨⟨⟨Z141,Z5206,Z141,Z141⟩,⟨Z1121,Z5640,Z1121,Z1121⟩,⟨(R Z2054 u48 48),Z6424,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z462 u12 12),(R Z5343 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1352,(R (R Z5754 u48 48) u107 107),Z1352,Z1352⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6690,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3441⟩,⟨⟨Z653,Z5433,Z653,Z653⟩,⟨Z1638,Z5860,Z1638,Z1638⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7530 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3795⟩,⟨⟨(R u84 Z894 84),(R (R Z5526 u36 36) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6152 u104 104),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4633 u117 117)⟩⟩,⟨⟨⟨Z270,(R Z5247 u36 36),Z270,Z270⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5665 u36 36) u48 48),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2136,(R Z6488 u116 116),Z2136,Z2136⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z485,(R Z5366 u48 48),Z485,Z485⟩,⟨Z1393,(R Z5779 u117 117),Z1393,Z1393⟩,⟨(R u126 Z2388 126),(R Z6844 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3505⟩,⟨⟨Z703,(R (R Z5450 u36 36) u117 117),Z703,Z703⟩,⟨(R u65 Z1694 65),Z5978,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u179 179),(R Z7596 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4215⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5561 u93 93),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1879,(R Z6216 u104 104),Z1879,Z1879⟩,(R u121 Z2949 121),Z4929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4956,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1894,Z6236,Z1894,Z1894⟩,(R u121 Z2954 121)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5252 u36 36),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1198,(R Z5670 u36 36),Z1198,Z1198⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6508,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z515 u12 12),(R Z5375 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1426 76),Z5786,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,Z6884,Z2401,Z2401⟩,Z3522⟩,⟨⟨(R u7 Z714 7),Z5458,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5990 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u116 116),(R Z7649 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4245⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5000 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),(R Z5593 u36 36),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6300,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z341 7),Z5290,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R (R Z5690 u36 36) u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,(R Z6560 u28 28),Z2204,Z2204⟩,Z3353⟩,⟨⟨(R u76 Z585 76),(R Z5398 u48 48),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,(R Z5814 u107 107),Z1461,Z1461⟩,⟨(R Z2501 u104 104),Z6900,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3644⟩,⟨⟨Z800,Z5486,Z800,Z800⟩,⟨Z1744,Z6036,Z1744,Z1744⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7765 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5040 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5623 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6380,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z428 65),(R Z5320 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5730,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2285,(R Z6648 u116 116),Z2285,Z2285⟩,Z3412⟩,⟨⟨Z620,(R Z5421 u93 93),Z620,Z620⟩,⟨(R u63 Z1563 63),(R Z5840 u48 48),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2547 121),Z7367,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3726⟩,⟨⟨Z869,(R Z5511 u93 93),Z869,Z869⟩,⟨Z1764,Z6112,Z1764,Z1764⟩,⟨(R u63 Z2836 63),Z7793,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4561 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5220,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1127,(R Z5647 u117 117),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z6444 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3205 126)⟩,⟨⟨Z472,Z5349,Z472,Z472⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5761 u48 48),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2336,(R Z6710 u116 116),Z2336,Z2336⟩,Z3470⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5438,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1655,Z5954,Z1655,Z1655⟩,⟨Z2611,Z7565,Z2611,Z2611⟩,Z3824⟩,⟨⟨(R u84 Z902 84),(R Z5534 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1853,Z6176,Z1853,Z1853⟩,(R (R Z2927 u104 104) u116 116),Z4683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4964,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z958,(R Z5574 u93 93),Z958,Z958⟩,⟨(R (R Z1919 u69 69) u103 103),Z6252,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z303 7),(R Z5256 u36 36),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R Z5675 u36 36) u107 107),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2177,Z6518,Z2177,Z2177⟩,Z3318⟩,⟨⟨(R u76 Z573 76),Z5379,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1430 76),(R Z5794 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2423 u48 48),Z6888,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3547⟩,⟨⟨(R u7 Z722 7),Z5467,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1717,Z5998,Z1717,Z1717⟩,⟨(R Z2664 u116 116),(R Z7658 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4301⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5019,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5601 u48 48),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1960,(R Z6312 u28 28),Z1960,Z1960⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z387,Z5300,Z387,Z387⟩,⟨(R u57 Z1253 57),(R Z5695 u36 36),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2213 u171 171),Z6576,(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3372⟩,⟨⟨(R u76 Z590 76),Z5403,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5820 u48 48),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2505 u104 104),(R Z7000 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3651⟩,⟨⟨(R u1 Z814 1),(R Z5491 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,Z6052,Z1752,Z1752⟩,⟨(R u126 Z2809 126),Z7773,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5048,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5629,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z6400,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3121 u116 116)⟩,⟨⟨Z440,Z5325,Z440,Z440⟩,⟨Z1331,Z5740,Z1331,Z1331⟩,⟨(R Z2289 u107 107),(R Z6668 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3418⟩,⟨⟨Z632,(R Z5425 u93 93),Z632,Z632⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5845 u48 48),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2563,(R Z7418 u104 104),Z2563,Z2563⟩,Z3750⟩,⟨⟨Z882,(R Z5515 u93 93),Z882,Z882⟩,⟨(R Z1787 u36 36),Z6126,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7817 u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4577⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5231 u93 93) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5656 u36 36) u48 48),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u57 Z2100 57),Z6460,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z478 76),(R Z5355 u36 36),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1385,(R Z5769 u48 48),Z1385,Z1385⟩,⟨Z2346,Z6718,Z2346,Z2346⟩,Z3488⟩,⟨⟨Z683,(R Z5443 u36 36),Z683,Z683⟩,⟨Z1659,Z5962,Z1659,Z1659⟩,⟨Z2620,(R Z7589 u28 28),Z2620,Z2620⟩,Z3868⟩,⟨⟨(R u84 Z906 84),(R Z5548 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6190,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u57 Z2939 57),Z4699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4989,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),(R Z5579 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6268,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z315 7),(R Z5270 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 (R u84 Z1213 84) 87),(R (R Z5680 u36 36) u48 48),(R u87 (R u84 Z1213 84) 87),(R u87 (R u84 Z1213 84) 87)⟩,⟨Z2186,Z6530,Z2186,Z2186⟩,Z3322⟩,⟨⟨(R u76 Z577 76),(R Z5385 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5799 u48 48) u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z6892,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,Z3559⟩,⟨⟨Z761,Z5471,Z761,Z761⟩,⟨Z1732,(R Z6012 u104 104),Z1732,Z1732⟩,⟨Z2671,Z7727,Z2671,Z2671⟩,(R Z4323 u36 36)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5025 u107 107) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z5611,Z1032,Z1032⟩,⟨(R Z1972 u104 104),Z6340,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z396 1),Z5305,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),(R Z5700 u36 36),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z6596 u116 116),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3378⟩,⟨⟨(R u76 Z595 76),Z5409,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1544 126),(R Z5828 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),Z7008,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨(R u1 Z828 1),Z5496,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1756,Z6068,Z1756,Z1756⟩,⟨(R u126 Z2816 126),(R Z7780 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4489 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5636 u48 48),Z1108,Z1108⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z6410 u28 28),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,(R u126 Z3197 126)⟩,⟨⟨Z459,(R Z5338 u93 93),Z459,Z459⟩,⟨Z1339,Z5745,Z1339,Z1339⟩,⟨Z2313,(R (R Z6682 u104 104) u116 116),Z2313,Z2313⟩,Z3427⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5429 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5855,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7491 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3756⟩,⟨⟨(R Z887 u20 20),(R (R Z5522 u36 36) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1794,Z6136,Z1794,Z1794⟩,Z2888,(R Z4611 u107 107)⟩⟩,⟨⟨⟨Z267,(R Z5240 u48 48),Z267,Z267⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5661 u36 36),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 Z2119 121),(R Z6476 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z482 76),(R (R Z5359 u36 36) u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1390,Z5774,Z1390,Z1390⟩,⟨(R u126 Z2382 126),(R Z6788 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3500⟩,⟨⟨Z700,(R (R Z5447 u36 36) u48 48),Z700,Z700⟩,⟨(R u1 Z1672 1),Z5972,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2631,(R Z7593 u28 28),Z2631,Z2631⟩,Z4103⟩,⟨⟨Z910,(R (R Z5556 u93 93) u107 107),Z910,Z910⟩,⟨Z1871,Z6208,Z1871,Z1871⟩,(R u57 Z2946 57),(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4996 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),(R Z5588 u36 36),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,(R Z6286 u116 116),Z1931,Z1931⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5278 u48 48) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R Z5685 u36 36),Z1223,Z1223⟩,⟨Z2194,(R Z6544 u28 28),Z2194,Z2194⟩,Z3326⟩,⟨⟨(R u76 Z581 76),(R Z5393 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u84 Z1438 84),(R Z5805 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2486,(R Z6896 u104 104),Z2486,Z2486⟩,Z3635⟩,⟨⟨(R Z782 u48 48),(R Z5478 u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1739,Z6026,Z1739,Z1739⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7753 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5032 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5615,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z6356,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3071⟩,⟨⟨(R u65 Z421 65),(R Z5315 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5710 u48 48),Z1288,Z1288⟩,⟨Z2280,Z6620,Z2280,Z2280⟩,Z3385⟩,⟨⟨Z599,Z5415,Z599,Z599⟩,⟨Z1554,(R Z5833 u117 117),Z1554,Z1554⟩,⟨(R u57 Z2525 57),(R Z7217 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3692⟩,⟨⟨(R u65 Z847 65),(R Z5503 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z6100,Z1760,Z1760⟩,⟨Z2826,(R Z7788 u104 104),Z2826,Z2826⟩,(R Z4507 u36 36)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5210 u36 36),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1123,Z5641,Z1123,Z1123⟩,⟨(R (R Z2055 u36 36) u48 48),Z6428,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z464 u12 12),(R Z5345 u48 48),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1358,(R Z5755 u107 107),Z1358,Z1358⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6694 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3443⟩,⟨⟨Z654,(R Z5434 u107 107),Z654,Z654⟩,⟨Z1640,(R Z5863 u117 117),Z1640,Z1640⟩,⟨Z2596,Z7531,Z2596,Z2596⟩,Z3799⟩,⟨⟨Z895,(R (R Z5527 u36 36) u93 93),Z895,Z895⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6160,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z290,(R Z5248 u36 36),Z290,Z290⟩,⟨(R u87 Z1177 87),(R Z5666 u36 36),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2140,Z6492,Z2140,Z2140⟩,(R u126 Z3301 126)⟩,⟨⟨Z486,(R Z5369 u117 117),Z486,Z486⟩,⟨Z1421,Z5780,Z1421,Z1421⟩,⟨(R u126 Z2390 126),(R Z6847 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3506⟩,⟨⟨Z704,(R Z5451 u36 36),Z704,Z704⟩,⟨(R u65 Z1695 65),Z5980,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2639 u179 179),Z7597,(R Z2639 u179 179),(R Z2639 u179 179)⟩,Z4221⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R Z5562 u93 93) u117 117),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1883,Z6218,Z1883,Z1883⟩,(R u121 Z2950 121),Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4957 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u84 Z948 84) 87),(R (R Z5569 u48 48) u93 93),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z1895,Z6240,Z1895,Z1895⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5253 u36 36),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1202,(R (R Z5672 u36 36) u107 107),Z1202,Z1202⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6512,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u126 Z3306 126)⟩,⟨⟨Z519,Z5376,Z519,Z519⟩,⟨Z1427,(R Z5790 u107 107),Z1427,Z1427⟩,⟨(R u63 Z2413 63),Z6885,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3524⟩,⟨⟨(R u7 Z716 7),Z5462,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5992 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),(R Z7651 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5010,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5594 u36 36) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1955,Z6304,Z1955,Z1955⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z342 7),(R Z5292 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R (R Z5691 u36 36) u48 48),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R (R Z6562 u28 28) u116 116),Z2207,Z2207⟩,Z3355⟩,⟨⟨(R u76 Z587 76),(R (R Z5399 u48 48) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5817 u48 48),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2502 u104 104),(R Z6961 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3645⟩,⟨⟨(R u76 Z803 76),(R Z5488 u48 48),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,Z6040,Z1746,Z1746⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7767 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4443 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5042,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5625 u48 48),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6382 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u65 Z430 65),Z5321,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5732 u48 48),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2286 76),Z6652,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3413⟩,⟨⟨Z621,(R (R Z5422 u93 93) u107 107),Z621,Z621⟩,⟨(R u63 Z1566 63),(R Z5841 u48 48),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2548 121),Z7396,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3727⟩,⟨⟨Z871,(R (R Z5512 u93 93) u107 107),Z871,Z871⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,⟨(R u63 Z2842 63),(R Z7794 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4563 u48 48)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z5223 u36 36) u93 93),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1128,(R Z5648 u117 117),Z1128,Z1128⟩,⟨(R u57 Z2093 57),Z6448,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3206 126)⟩,⟨⟨Z473,Z5350,Z473,Z473⟩,⟨Z1373,Z5765,Z1373,Z1373⟩,⟨Z2342,(R Z6712 u116 116),Z2342,Z2342⟩,Z3471⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5439 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1656,Z5956,Z1656,Z1656⟩,⟨(R Z2612 u116 116),(R Z7568 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3825⟩,⟨⟨(R u84 Z903 84),(R Z5540 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1859,Z6180,Z1859,Z1859⟩,(R Z2928 u104 104),Z4685⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4968 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z961 87),(R Z5575 u93 93),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6256 u28 28),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z304 7),Z5260,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 (R u84 Z1209 84) 87),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u87 (R u84 Z1209 84) 87),(R u87 (R u84 Z1209 84) 87)⟩,⟨Z2180,Z6524,Z2180,Z2180⟩,Z3319⟩,⟨⟨(R u76 Z574 76),Z5380,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1431 84),(R (R Z5796 u48 48) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6889,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3548⟩,⟨⟨(R u7 Z723 7),Z5468,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,Z6006,Z1720,Z1720⟩,⟨Z2665,Z7659,Z2665,Z2665⟩,Z4303⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5022 u48 48) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5602,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1968,Z6316,Z1968,Z1968⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u1 Z389 1),Z5301,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R Z5696 u36 36),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2215 u171 171),Z6580,(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3373⟩,⟨⟨(R u76 Z591 76),(R Z5404 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1539 126),(R Z5821 u48 48),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2506 u104 104),Z7001,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3661⟩,⟨⟨(R u1 Z817 1),(R Z5492 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,Z6056,Z1753,Z1753⟩,⟨(R u126 Z2812 126),(R Z7774 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4473 u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5049,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5630,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),Z6404,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3123 u116 116)⟩,⟨⟨Z446,(R (R Z5328 u36 36) u93 93),Z446,Z446⟩,⟨Z1336,Z5741,Z1336,Z1336⟩,⟨Z2295,Z6672,Z2295,Z2295⟩,Z3420⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5426 u93 93),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1606,(R (R Z5848 u48 48) u117 117),Z1606,Z1606⟩,⟨Z2564,(R Z7449 u28 28),Z2564,Z2564⟩,Z3752⟩,⟨⟨Z883,(R Z5516 u93 93),Z883,Z883⟩,⟨(R Z1788 u36 36),Z6128,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2878,Z7850,Z2878,Z2878⟩,Z4579⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5657 u36 36),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u57 Z2102 57),Z6468,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u76 Z479 76),(R (R Z5356 u36 36) u48 48),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1386,(R (R Z5770 u48 48) u117 117),Z1386,Z1386⟩,⟨Z2347,Z6720,Z2347,Z2347⟩,Z3489⟩,⟨⟨Z689,(R Z5444 u36 36),Z689,Z689⟩,⟨(R u1 Z1663 1),Z5964,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2621,(R Z7590 u28 28),Z2621,Z2621⟩,(R Z4085 u107 107)⟩,⟨⟨Z907,(R Z5549 u93 93),Z907,Z907⟩,⟨(R Z1868 u116 116),Z6192,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u57 Z2940 57),Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4992 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),(R (R Z5581 u93 93) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z6272,Z1924,Z1924⟩,(R u121 Z2964 121)⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5271,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u84 Z1215 84) 87),(R Z5681 u36 36),(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,⟨Z2187,Z6532,Z2187,Z2187⟩,Z3323⟩,⟨⟨(R u76 Z578 76),(R (R Z5386 u107 107) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 Z1435 84),(R (R Z5800 u48 48) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z6893,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,Z3613⟩,⟨⟨Z772,(R (R Z5474 u48 48) u107 107),Z772,Z772⟩,⟨(R Z1734 u36 36),Z6018,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2677,(R Z7737 u28 28),Z2677,Z2677⟩,Z4329⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5026 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u23 23),Z5612,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1973 u104 104),(R Z6342 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z398 1),(R Z5307 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R Z5702 u36 36) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6598,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,Z3380⟩,⟨⟨(R u76 Z596 76),Z5410,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1545 126),Z5829,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2516 57),(R Z7097 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3689⟩,⟨⟨(R u1 Z830 1),Z5497,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1757,Z6080,Z1757,Z1757⟩,⟨(R u126 Z2818 126),Z7781,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4491 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5196 u36 36),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,Z5638,Z1114,Z1114⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6412 u28 28),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R u126 Z3198 126)⟩,⟨⟨Z460,(R Z5340 u36 36),Z460,Z460⟩,⟨Z1340,(R Z5748 u117 117),Z1340,Z1340⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6684 u104 104) u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3428⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5431 u36 36),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5857 u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7492,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3757⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5523 u36 36) u93 93) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6148,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,Z2897,(R Z4623 u48 48)⟩⟩,⟨⟨⟨Z268,(R Z5243 u117 117),Z268,Z268⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5663 u36 36) u107 107),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u121 Z2126 121),Z6484,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z483,(R Z5360 u36 36),Z483,Z483⟩,⟨Z1391,Z5776,Z1391,Z1391⟩,⟨(R u126 Z2384 126),Z6795,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3501⟩,⟨⟨Z701,(R Z5448 u36 36),Z701,Z701⟩,⟨(R u65 Z1689 65),Z5974,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7594 u28 28),Z2632,Z2632⟩,(R Z4107 u117 117)⟩,⟨⟨Z915,(R (R Z5557 u93 93) u107 107),Z915,Z915⟩,⟨Z1874,Z6212,Z1874,Z1874⟩,(R u57 Z2947 57),Z4723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4997 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R (R Z5589 u36 36) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,(R Z6288 u116 116),Z1937,Z1937⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z5281 u107 107) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1226 84),(R (R Z5687 u36 36) u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2196,(R Z6548 u28 28),Z2196,Z2196⟩,Z3328⟩,⟨⟨(R u76 Z582 76),Z5394,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),(R Z5809 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2487,Z6897,Z2487,Z2487⟩,Z3637⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5479 u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1740,Z6028,Z1740,Z1740⟩,⟨Z2731,(R Z7755 u28 28),Z2731,Z2731⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5034,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z5618 u48 48) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6360,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3079⟩,⟨⟨(R u65 Z422 65),Z5317,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,Z5714,Z1296,Z1296⟩,⟨(R u76 Z2281 76),Z6632,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3386⟩,⟨⟨Z602,(R Z5418 u93 93),Z602,Z602⟩,⟨(R u63 Z1557 63),Z5835,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2535 121),(R Z7256 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3694⟩,⟨⟨(R u65 Z849 65),(R Z5504 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z6102,Z1761,Z1761⟩,⟨(R u63 Z2827 63),(R (R Z7789 u104 104) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4531⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5212,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1124,(R Z5643 u117 117),Z1124,Z1124⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z6430 u104 104),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z467 76),Z5346,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1359,(R (R Z5757 u107 107) u117 117),Z1359,Z1359⟩,⟨(R (R Z2321 u61 61) u173 173),Z6700,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3446⟩,⟨⟨Z657,Z5435,Z657,Z657⟩,⟨Z1649,(R Z5864 u117 117),Z1649,Z1649⟩,⟨(R Z2607 u116 116),Z7532,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3800⟩,⟨⟨Z897,(R (R (R Z5528 u36 36) u93 93) u117 117),Z897,Z897⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6166,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4655 u48 48)⟩⟩,⟨⟨⟨Z293,(R (R Z5249 u36 36) u107 107),Z293,Z293⟩,⟨Z1182,(R Z5667 u36 36),Z1182,Z1182⟩,⟨Z2151,(R Z6494 u28 28),Z2151,Z2151⟩,(R u126 Z3302 126)⟩,⟨⟨Z491,Z5370,Z491,Z491⟩,⟨(R u84 Z1422 84),Z5781,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2391 126),Z6853,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3517⟩,⟨⟨(R u7 Z707 7),(R Z5452 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5984,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R Z7603 u116 116),Z2651,Z2651⟩,Z4223⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5563 u93 93),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1885,Z6224,Z1885,Z1885⟩,(R u121 Z2951 121),(R Z4940 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31382 ok31382)
