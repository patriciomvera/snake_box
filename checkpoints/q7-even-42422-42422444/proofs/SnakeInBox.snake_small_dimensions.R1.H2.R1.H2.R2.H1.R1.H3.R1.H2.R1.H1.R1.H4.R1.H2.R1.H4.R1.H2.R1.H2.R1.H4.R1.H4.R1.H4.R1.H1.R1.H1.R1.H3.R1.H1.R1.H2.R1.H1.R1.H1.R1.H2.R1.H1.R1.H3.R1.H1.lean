import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9329115236) (lf 57349) (lf 57349)) (node (lf 12819095707) (lf 123152148201562) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 5682227753418909384712) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076833839) (lf 104465953177632) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9739988966106397196292) (lf 85768618442780) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515687) (lf 1103496267310956556) (lf 1515687) (lf 1515687)) (node (lf 42336231399437) (lf 7969741112153366380552) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449862207) (lf 8191246178216592326704) (lf 7449862207) (lf 7449862207))) (node (node (lf 5436088337) (lf 1008905280631341108) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 138001460477984) (lf 16040452267) (lf 16040452267)) (node (lf 48384216547396) (lf 909804095509102604) (lf 48384216547396) (lf 48384216547396)) (lf 3309863)) (node (node (lf 18143619768341) (lf 128649974726714) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 1130517867491098672) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054863) (lf 8781541973183208931348) (lf 6376054863) (lf 6376054863)) (lf 83572212580376))) (node (node (node (lf 1138821) (lf 83568655548440) (lf 1138821) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 1103463281693196296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 47833655337027) (lf 7231790284410349322248) (lf 47833655337027) (lf 47833655337027)) (node (lf 17248690353) (lf 936859778536783904) (lf 17248690353) (lf 17248690353))) (node (node (lf 42334217805837) (lf 810742498980167724) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827026571307) (lf 1103490770289606676) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 891813890416492552) (lf 1695823) (lf 1695823)) (node (lf 3293443) (lf 7674728344649111994430) (lf 3293443) (lf 3293443))) (node (node (lf 3422773267) (lf 864791189785149494) (lf 3422773267) (lf 3422773267)) (node (lf 12953460911) (lf 138001058660388) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 7969885229540465754124) (lf 52232641372183) (lf 52232641372183)) (lf 3227973)) (node (node (lf 119307280490633) (lf 105559962107968) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576050203) (lf 134705074077790) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490649) (lf 7674638250666331865110) (lf 141302345490649) (lf 141302345490649)) (lf 94567328956460))) (node (node (node (lf 1409359877) (lf 1008889885857857560) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 138001058430984) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 693629111553441800) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056371) (lf 882806693175001126) (lf 2056371) (lf 2056371))) (node (node (lf 385041) (lf 94566053642284) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 1103489670912180246) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7674737322161552801800) (lf 14966972619) (lf 14966972619)) (node (lf 3211535) (lf 8191291226307494019142) (lf 3211535) (lf 3211535))) (node (node (lf 83417800140907063963435012) (lf 100062403969078) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 1130507971215212582) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 792714901499150356) (lf 53332287332425) (lf 53332287332425)) (lf 3244369)) (node (node (lf 85232590831888008332066826) (lf 123151745499208) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 1130514570298343492) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778798116) (lf 8191291199919214952470) (lf 6778798116) (lf 6778798116)) (lf 128652189450298))) (node (node (node (lf 11074183301) (lf 7084369465202851627036) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137507) (lf 1130534357481406472) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979607107) (lf 972852292208558088) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798647) (lf 7969786166841337839658) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 1053936877919060012) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 138001058578458) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 7453151215494289850380) (lf 15101206735) (lf 15101206735)) (lf 3162395)) (node (node (lf 7822230218758660702340) (lf 6040387642) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 1130512369530224682) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123159866671256) (lf 7231916391796985692180) (lf 123159866671256) (lf 123159866671256)) (lf 3219847)) (node (node (lf 10537353364) (lf 116556286312532) (lf 10537353364) (lf 10537353364)) (node (lf 140750441873584) (lf 1130534361642156102) (lf 140750441873584) (lf 140750441873584)) (node (lf 60480320978986) (lf 747687700647411744) (lf 60480320978986) (lf 60480320978986)) (lf 123154362794070)))) (node (node (node (node (lf 548869) (lf 702645112806801432) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 128649974825050) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 828739306377019400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13503516619794991923246) (lf 118759604551712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268844169) (lf 954848888681562140) (lf 10268844169) (lf 10268844169)) (node (lf 1450149) (lf 1130534357749841932) (lf 1450149) (lf 1450149)) (node (lf 114912724082829) (lf 7305676339897124077576) (lf 114912724082829) (lf 114912724082829)) (node (lf 7382745150) (lf 891820490707484740) (lf 7382745150) (lf 7382745150))) (node (node (lf 14026940557) (lf 100060390441014) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 138001997414432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 828753600296828940) (lf 119311307530437) (lf 119311307530437)) (lf 3309867)) (node (node (lf 48930482233367) (lf 128649974825018) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076626847213796245654) (lf 1103512762401538096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269275294) (lf 8781587009179482718228) (lf 123160269275294) (lf 123160269275294)) (lf 83570936971271))) (node (node (node (lf 1138823) (lf 864774697110732824) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 1130488177992351752) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 7969660047360073564168) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 7674638258362913259556) (lf 811059) (lf 811059))) (node (node (lf 95118293082253) (lf 864785690750566444) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 1130517865612050452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1071957875511640072) (lf 7449747535) (lf 7449747535)) (node (lf 3211529) (lf 7969885257028256448574) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 864791190858891318) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 1103490771363348516) (lf 11879686289) (lf 11879686289)) (node (lf 4353854988144777773078) (lf 6051207677487115059220) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3211591)) (node (node (lf 972861642219094152) (lf 105561170149440) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34088820228122) (lf 1130511271360757822) (lf 34088820228122) (lf 34088820228122)) (node (lf 123709958062288) (lf 936849887629803542) (lf 123709958062288) (lf 123709958062288)) (lf 864791193341919286))) (node (node (node (lf 2483134469) (lf 1008889887468552216) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338083) (lf 1130511267736879112) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964745) (lf 7305604282303086018568) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224480056518695862450) (lf 972878685722574886) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385055) (lf 94564040491052) (lf 385055) (lf 385055)) (node (lf 26391299309604) (lf 1130514567211335702) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040845519) (lf 8191264170624869285896) (lf 16040845519) (lf 16040845519)) (lf 3326223)) (node (node (lf 99516339626131) (lf 1053942375477198902) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 1130512369261789222) (lf 12148170915) (lf 12148170915)) (node (lf 48933972287513) (lf 891794094777696276) (lf 48933972287513) (lf 48933972287513)) (lf 3178841)) (node (node (lf 86871888846986) (lf 128649974825032) (lf 86871888846986) (lf 86871888846986)) (node (lf 105565935485086) (lf 1103503967650562116) (lf 105565935485086) (lf 105565935485086)) (node (lf 56631493189671) (lf 891797393312579610) (lf 56631493189671) (lf 56631493189671)) (lf 105561169854471))) (node (node (node (lf 73735) (lf 819740902141902876) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 137998104789004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 828752500516749320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121139288) (lf 7969849217236121141290) (lf 8121139288) (lf 8121139288))) (node (node (lf 1695903) (lf 819754096281436212) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1130512368456482842) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 7674521151578461880332) (lf 15101206673) (lf 15101206673)) (lf 3293467)) (node (node (lf 47830836387863) (lf 112156226453562) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307680295) (lf 1130522265135022122) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905995) (lf 855785094202769428) (lf 52232909905995) (lf 52232909905995)) (lf 112159246352395)) (node (node (lf 1302559) (lf 1053958868151615572) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1103503968053215306) (lf 5033746499) (lf 5033746499)) (node (lf 9224444023324234498218) (lf 891802890870751264) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 8053768203)))) (node (node (node (node (lf 155659) (lf 810731503863889944) (lf 155659) (lf 155659)) (node (lf 35736342749209) (lf 123153356210272) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747289283) (lf 7674476113383164837896) (lf 117111747289283) (lf 117111747289283)) (node (lf 2105583) (lf 999903577189629984) (lf 2105583) (lf 2105583))) (node (node (lf 221195) (lf 85769960734748) (lf 221195) (lf 221195)) (node (lf 12416589961) (lf 1130493676355878932) (lf 12416589961) (lf 12416589961)) (node (lf 130306155323589) (lf 828759097586614280) (lf 130306155323589) (lf 130306155323589)) (node (lf 3162371) (lf 936857586492899398) (lf 3162371) (lf 3162371))) (node (node (lf 936845489248239752) (lf 100061598400566) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11215908654132681342992) (lf 138003205521440) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070630109332) (lf 7969759128750899150860) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244337)) (node (node (lf 48929945329673) (lf 1008911876090298432) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526455) (lf 134703329247300) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018385) (lf 891795194289324054) (lf 53332690018385) (lf 53332690018385)) (lf 85771235688476))) (node (node (node (lf 1204363) (lf 954846689523990552) (lf 1204363) (lf 1204363)) (node (lf 3422871587) (lf 1130493675550572552) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 6051207670890045292552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007267) (lf 7674737337554715590692) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 94566053527596) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 137998775877654) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 7969849198544423469064) (lf 6375989319) (lf 6375989319)) (node (lf 3326217) (lf 8781587032269226901566) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 100061330079798) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1130517866685792292) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 7231799298206673846292) (lf 66526426882133) (lf 66526426882133)) (lf 3342663)) (node (node (lf 1269787) (lf 112158239719496) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 1103496270666399806) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 7674728322658879438870) (lf 1859683) (lf 1859683)) (lf 105557411708935))) (node (node (node (lf 4630814725) (lf 1053925883742339096) (lf 4630814725) (lf 4630814725)) (node (lf 12148056227) (lf 1130514566271811592) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852041) (lf 747672307484590088) (lf 48933703852041) (lf 48933703852041)) (node (lf 991351) (lf 7674728331454972461094) (lf 991351) (lf 991351))) (node (node (lf 1187979) (lf 94566053756972) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 1103503964563554326) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 8781650052977196253192) (lf 53331750395977) (lf 53331750395977)) (lf 3277077)) (node (node (lf 99516071190661) (lf 954868679756480570) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 1103503965637296166) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 6493992585651732906004) (lf 66526963769369) (lf 66526963769369)) (lf 3318163)) (node (node (lf 18143888236565) (lf 112158239801420) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 1103492972668338246) (lf 35738356162593) (lf 35738356162593)) (node (lf 65427854647335) (lf 855785094605422618) (lf 65427854647335) (lf 65427854647335)) (lf 123154362794056))) (node (node (node (lf 1122439) (lf 85769960505372) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 1130500272888872972) (lf 11879637157) (lf 11879637157)) (node (lf 927853687049044106) (lf 6272640657369000624136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056429) (lf 891813893100847152) (lf 2056429) (lf 2056429))) (node (node (lf 1140957193) (lf 864790092555223092) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1130525562596212762) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 7305604284502109274124) (lf 6107619411) (lf 6107619411)) (lf 3277089)) (node (node (lf 84023517546408279848181766) (lf 116554944118842) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65425170161687) (lf 138001058758704) (lf 65425170161687) (lf 65425170161687)) (node (lf 51683154083914) (lf 8191210134026410508308) (lf 51683154083914) (lf 51683154083914)) (lf 702645113813434392)) (node (node (lf 6375612447) (lf 128649974726742) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1130525566220091472) (lf 13624713411) (lf 13624713411)) (node (lf 15906726093) (lf 882796790993436704) (lf 15906726093) (lf 15906726093)) (lf 128651921014874)))) (node (node (node (node (lf 548883) (lf 819738700836945944) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 128650914381924) (lf 53330676293661) (lf 53330676293661)) (node (lf 112163408068740) (lf 666607513789169672) (lf 112163408068740) (lf 112163408068740)) (node (lf 1941713) (lf 909835981346619424) (lf 1941713) (lf 1941713))) (node (node (lf 1269899) (lf 85769960849436) (lf 1269899) (lf 1269899)) (node (lf 828759099600830600) (lf 134702523645972) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062963875027697860) (lf 7674638242969750470664) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3227907) (lf 972888582535184458) (lf 3227907) (lf 3227907))) (node (node (lf 3422724115) (lf 1053942375476838454) (lf 3422724115) (lf 3422724115)) (node (lf 1369129474381430800) (lf 1130494776941264932) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232775721031) (lf 891813890684928012) (lf 52232775721031) (lf 52232775721031)) (lf 3277119)) (node (node (lf 119307280507029) (lf 954868682172563520) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622745) (lf 138002266783818) (lf 12416622745) (lf 12416622745)) (node (lf 53332622901328) (lf 828753600967917590) (lf 53332622901328) (lf 53332622901328)) (lf 94567328596012))) (node (node (node (lf 1597603) (lf 918817894920978456) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 1130496974085505032) (lf 11208532131) (lf 11208532131)) (node (lf 13356253318) (lf 7305586267904576503816) (lf 13356253318) (lf 13356253318)) (node (lf 2023651) (lf 828755801064947750) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980976582794) (lf 8633941012189639344172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1053937981860438154) (lf 1130500273559961622) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027448519) (lf 7453367386077380771848) (lf 14027448519) (lf 14027448519)) (node (lf 3260685) (lf 8191246189211708604484) (lf 3260685) (lf 3260685))) (node (node (lf 29139004497941) (lf 8265096208204882935862) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 1130496976098770982) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348761) (lf 828747003763834900) (lf 53332287348761) (lf 53332287348761)) (lf 3293515)) (node (node (lf 50029859659795) (lf 123151745466440) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362592303) (lf 1130534361105285182) (lf 4362592303) (lf 4362592303)) (node (lf 15772442819) (lf 7969885235038023893014) (lf 15772442819) (lf 15772442819)) (lf 123154631229498))) (node (node (node (lf 13221568645) (lf 774704905868115996) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 1130522262853320712) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 882780298318970888) (lf 1663051) (lf 1663051)) (node (lf 974951) (lf 7969885243834116915238) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 94566053789740) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 1130493676758532122) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396576851988690042896) (lf 6493920523659648335884) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227927)) (node (node (lf 117110136283269) (lf 105559827677242) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 1130500274902138922) (lf 3557064724) (lf 3557064724)) (node (lf 103972048137830297449857048) (lf 7231871355800711905300) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3285391)) (node (node (lf 17594132414484) (lf 1053954470105104460) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691389105) (lf 1103500669249847366) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076801099) (lf 7453376403172240179226) (lf 61030076801099) (lf 61030076801099)) (lf 954875280248963148))) (node (node (node (lf 1122313) (lf 864776898415689756) (lf 1122313) (lf 1122313)) (node (lf 12416589991) (lf 1130511268005314572) (lf 12416589991) (lf 12416589991)) (node (lf 1053955576127045770) (lf 7231871349203642138632) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140754267570412) (lf 7969876242132420296752) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 2214731785) (lf 954862085102796852) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 138000118136864) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 101164465258508) (lf 14295916691) (lf 14295916691)) (lf 3162407)) (node (node (lf 819738705199775878) (lf 128649974693946) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 531454995955236886) (lf 1103490772168654896) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332690034775) (lf 7453376399873705295892) (lf 53332690034775) (lf 53332690034775)) (lf 83572212318232)) (node (node (lf 4228112407) (lf 8053882966) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1103512765488545886) (lf 14161600707) (lf 14161600707)) (node (lf 15906480301) (lf 101166881308704) (lf 15906480301) (lf 15906480301)) (lf 9329115226))))) (node (node (node (node (node (lf 90117) (lf 128649974824967) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 1053965465221333082) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 630578716770140168) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960527) (lf 107764488110112) (lf 7449960527) (lf 7449960527))) (node (node (lf 79791760533807327459983364) (lf 1053928081825792028) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368201) (lf 1130517865075179532) (lf 1368201) (lf 1368201)) (node (lf 44535388872717) (lf 8191102041038283653128) (lf 44535388872717) (lf 44535388872717)) (node (lf 7919747166) (lf 7674755358550294872112) (lf 7919747166) (lf 7919747166))) (node (node (lf 5436219409) (lf 98964100399156) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 134703328296992) (lf 12819226791) (lf 12819226791)) (node (lf 48384216547348) (lf 936825693675978764) (lf 48384216547348) (lf 48384216547348)) (lf 3162411)) (node (node (lf 13745439023113) (lf 8053801018) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 1130522265537675312) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212558) (lf 7674755343157132083220) (lf 15034212558) (lf 15034212558)) (lf 1008889888475185176))) (node (node (node (lf 1204357) (lf 1008889885857628184) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 1130484879457419272) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56629748359235) (lf 7305577260705321746440) (lf 56629748359235) (lf 56629748359235)) (node (lf 1153052362329948336) (lf 999917870841004064) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 80999653353768227677749252) (lf 7084369473998944649260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 1130512368053829652) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 936849886690279432) (lf 5436465227) (lf 5436465227)) (node (lf 3318163) (lf 7969876249829001691198) (lf 3318163) (lf 3318163))) (node (node (lf 5570256915) (lf 864791190053584950) (lf 5570256915) (lf 5570256915)) (node (lf 1450159) (lf 1130507971080994852) (lf 1450159) (lf 1450159)) (node (lf 65427317907479) (lf 8191246158425383026700) (lf 65427317907479) (lf 65427317907479)) (lf 3260741)) (node (node (lf 119309428007061) (lf 1053947873035239488) (lf 119309428007061) (lf 119309428007061)) (node (lf 32439015923739) (lf 138003608961118) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490641) (lf 855785094336987158) (lf 141302345490641) (lf 141302345490641)) (lf 1053936880133685292))) (node (node (node (lf 2483101701) (lf 83570937479192) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 1103486371437723656) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 6125012661583527231496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 891813892429758502) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 8265096202707324796972) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 1130511268676403222) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 7969885227341442498568) (lf 16040714443) (lf 16040714443)) (node (lf 3244303) (lf 8191327255104513048646) (lf 3244303) (lf 3244303))) (node (node (lf 83418980732527781374738436) (lf 100063611928630) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 1103489671985922086) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769429) (lf 101165002129428) (lf 66526963769429) (lf 66526963769429)) (lf 3260753)) (node (node (lf 85232590957989897477251082) (lf 8053801032) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 1103496271069052996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 55531914428452) (lf 738675003700281370) (lf 55531914428452) (lf 55531914428452)) (lf 9329115194))) (node (node (node (lf 13221666949) (lf 819740900128636956) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 1130484879725854732) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 999873890375434248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 882806693443436586) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 94566053888044) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 1130507970409906202) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 7674512144379207122956) (lf 15101206733) (lf 15101206733)) (lf 3195163)) (node (node (lf 7822230220957683957892) (lf 123151745351738) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 1130514568553513002) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564360344) (lf 7305703368091958116372) (lf 14564360344) (lf 14564360344)) (lf 83571943604235)) (node (node (lf 10537353356) (lf 116556286345300) (lf 10537353356) (lf 10537353356)) (node (lf 1597507) (lf 1103496271471706186) (lf 1597507) (lf 1597507)) (node (lf 58830449360938) (lf 792723697592205344) (lf 58830449360938) (lf 58830449360938)) (lf 123151745466379)))) (node (node (node (node (lf 155655) (lf 774702702684110872) (lf 155655) (lf 155655)) (node (lf 999903581552459926) (lf 8053899354) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 7231754255613330292744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943791) (lf 122058139484192) (lf 16040943791) (lf 16040943791))) (node (node (lf 684626317392527492) (lf 8265096193911231774748) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416491657) (lf 1130485979774369812) (lf 12416491657) (lf 12416491657)) (node (lf 130305886871749) (lf 7453250292487068925960) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105569) (lf 936856486981271620) (lf 2105569) (lf 2105569))) (node (node (lf 11879456905) (lf 918834384642457654) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 138002265882656) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 7231871351402665394188) (lf 117112149942421) (lf 117112149942421)) (lf 3326251)) (node (node (lf 48929945346057) (lf 8053899322) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 1130534360165761072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 8191327227616722354196) (lf 123160269275294) (lf 123160269275294)) (lf 83571944390680))) (node (node (node (lf 1204359) (lf 864774697379168280) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 134699301470216) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 8191020976244990836744) (lf 56630687883331) (lf 56630687883331)) (node (lf 679987) (lf 7969786163542802956324) (lf 679987) (lf 679987))) (node (node (lf 112710479126669) (lf 94564040261676) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884478223274941366282) (lf 1130525562193559572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 7231979435594699227144) (lf 5302214727) (lf 5302214727)) (node (lf 3227913) (lf 8781541996272953114686) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 8633941017687197483062) (lf 14161191059) (lf 14161191059)) (node (lf 1450157) (lf 1130512369127571492) (lf 1450157) (lf 1450157)) (node (lf 1777753) (lf 6124994653782087483412) (lf 1777753) (lf 1777753)) (lf 3227975)) (node (node (lf 972878684850667668) (lf 105561170165824) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 32438948806682) (lf 1103490773108179006) (lf 32438948806682) (lf 32438948806682)) (node (lf 140752589668568) (lf 972878684648833046) (lf 140752589668568) (lf 140752589668568)) (lf 100063611633671))) (node (node (node (lf 4630618117) (lf 83570937593880) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 1103490769484300296) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 7674539163777948139528) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007253) (lf 999900283486847014) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 1008900880974135340) (lf 647199) (lf 647199)) (node (lf 24741830492172) (lf 1103496267982045206) (lf 24741830492172) (lf 24741830492172)) (node (lf 8781650092566125297862) (lf 7969930263337716285448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178773)) (node (node (lf 117110136283283) (lf 100063612026934) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 1130514568285077542) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865689) (lf 936830091722489876) (lf 66526426865689) (lf 66526426865689)) (lf 3227993)) (node (node (lf 85772310036618) (lf 8053899336) (lf 85772310036618) (lf 85772310036618)) (node (lf 864796144030826654) (lf 1130525565414785092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65428391780423) (lf 828753601236353050) (lf 65428391780423) (lf 65428391780423)) (lf 112159246352456))) (node (node (node (lf 188423) (lf 864776894657544220) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1130493675819008012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 7453223270889304653832) (lf 113813212455107) (lf 113813212455107)) (node (lf 991320) (lf 8781505956480817807402) (lf 991320) (lf 991320))) (node (node (lf 1695919) (lf 864790088797077556) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1130514567479771162) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 7969669056758351577100) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178785)) (node (node (lf 47832447000599) (lf 112157031759930) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680279) (lf 1130525563669954602) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909905947) (lf 891813891221798932) (lf 52232909905947) (lf 52232909905947)) (lf 116557292929035)) (node (node (lf 2214846491) (lf 116556286443604) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 1130525565817438282) (lf 5570650179) (lf 5570650179)) (node (lf 9224444023324234301610) (lf 936838887815544864) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 123154362794074)))) (node (node (node (node (lf 286731) (lf 819738698957897752) (lf 286731) (lf 286731)) (node (lf 53330676293663) (lf 1053965466160939104) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289221) (lf 8190984947447971807240) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958097) (lf 891820483057057824) (lf 1958097) (lf 1958097))) (node (node (lf 352267) (lf 85768752807964) (lf 352267) (lf 352267)) (node (lf 1515697) (lf 1130494775867523092) (lf 1515697) (lf 1515697)) (node (lf 114912724033677) (lf 7231916385199915925512) (lf 114912724033677) (lf 114912724033677)) (node (lf 3187075) (lf 972886383511928902) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 1008906378532044854) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430828) (lf 134705073340448) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9002984002601856041108) (lf 7231916387398939181068) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260721)) (node (node (lf 48930482233353) (lf 105561169920064) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288719513) (lf 138001864130628) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332690018337) (lf 936831191234117654) (lf 53332690018337) (lf 53332690018337)) (lf 85771235835932))) (node (node (node (lf 1597579) (lf 83568655663128) (lf 1597579) (lf 1597579)) (node (lf 6644097059) (lf 1103473177297993736) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 6493929528659879837704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007251) (lf 7969885242734605287460) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 7527136367765052981292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204227498147) (lf 1130493676490096662) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 8191210127429340741640) (lf 7449731143) (lf 7449731143)) (node (lf 3178765) (lf 8191327250706466537534) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 1008906378532159542) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 1103503965503078436) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603545) (lf 7305586274501646270484) (lf 48934106603545) (lf 48934106603545)) (lf 3162443)) (node (node (lf 32437539397651) (lf 116554004594760) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592315) (lf 1130517868430622782) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 7969876227838769135638) (lf 6913040483) (lf 6913040483)) (lf 105557411708939))) (node (node (node (lf 9463472261) (lf 774704903586414620) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 1103496267042521096) (lf 99517413499043) (lf 99517413499043)) (node (lf 396360752573235268) (lf 792708304429383688) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 8121147495) (lf 8191237165519779430438) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 94564711612460) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1130525562327777302) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395921) (lf 5534689831825006821388) (lf 53331750395921) (lf 53331750395921)) (lf 3326229)) (node (node (lf 117110136316053) (lf 105558888153146) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557179428) (lf 1130525563401519142) (lf 3557179428) (lf 3557179428)) (node (lf 66526426767385) (lf 7674584206371291693076) (lf 66526426767385) (lf 66526426767385)) (lf 3162479)) (node (node (lf 18143888236557) (lf 112158239834188) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584112) (lf 1130514570432561222) (lf 4362584112) (lf 4362584112)) (node (lf 531485236082262086) (lf 891813891624452122) (lf 531485236082262086) (lf 531485236082262086)) (lf 123151745351691))) (node (node (node (lf 1237127) (lf 864776895194464284) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 134702523580428) (lf 12416508069) (lf 12416508069)) (node (lf 8634004080183119200394) (lf 6494001586253917896712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105589) (lf 972878686393663536) (lf 2105589) (lf 2105589))) (node (node (lf 2214731789) (lf 1053941275965325364) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1130534358689366042) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 738667307118886924) (lf 5839151171) (lf 5839151171)) (lf 3293473)) (node (node (lf 84023517546408279781031942) (lf 116556286296122) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 1130507971886301232) (lf 65424633159703) (lf 65424633159703)) (node (lf 51683154083866) (lf 7305793440084505690132) (lf 51683154083866) (lf 51683154083866)) (lf 702645114081869848)) (node (node (lf 2080595991) (lf 8053801046) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1130534362313244752) (lf 14161584323) (lf 14161584323)) (node (lf 15906726061) (lf 891803990382395424) (lf 15906726061) (lf 15906726061)) (lf 128652189450330)))) (node (node (node (node (lf 548899) (lf 8264961083723387158552) (lf 548899) (lf 548899)) (node (lf 35736342700049) (lf 128650914381926) (lf 35736342700049) (lf 35736342700049)) (node (lf 116561454579844) (lf 6124985639985762959368) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906513073) (lf 936857579513495584) (lf 15906513073) (lf 15906513073))) (node (node (lf 1400971) (lf 1053928081826037788) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 138001058529300) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697804) (lf 7969786148149640167432) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3252619) (lf 972891881070067792) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 100063611666486) (lf 1812127763) (lf 1812127763)) (node (lf 1369129474381414416) (lf 1130496975964553252) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 52232775720983) (lf 972878683977744396) (lf 52232775720983) (lf 52232775720983)) (lf 3350935)) (node (node (lf 101715094462601) (lf 1008911876090413120) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 134704134553680) (lf 12953526425) (lf 12953526425)) (node (lf 53332622901280) (lf 7305658333195195957270) (lf 53332622901280) (lf 53332622901280)) (lf 94567060389932))) (node (node (node (lf 7158066364012550996100) (lf 954846689658306584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 1103478674856214536) (lf 11476967587) (lf 11476967587)) (node (lf 13826056326) (lf 7674521149379438624776) (lf 13826056326) (lf 13826056326)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 864785694508711980) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1053936882281627786) (lf 134702523662358) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966989007) (lf 7674728314962298044424) (lf 14966989007) (lf 14966989007)) (node (lf 3293453) (lf 7969930296323065118788) (lf 3293453) (lf 3293453))) (node (node (lf 46731190542357) (lf 954863184614424630) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 1130500274633703462) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 7010456383720266088468) (lf 66526426882121) (lf 66526426882121)) (lf 3342667)) (node (node (lf 50031738740763) (lf 6711590984) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 1103490773510832196) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772442787) (lf 8191246163922941165590) (lf 15772442787) (lf 15772442787)) (lf 9060532282))) (node (node (node (lf 10000375941) (lf 810733700873879580) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 1103503963624030216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50032947060803) (lf 891787497707929608) (lf 50032947060803) (lf 50032947060803)) (node (lf 974935) (lf 8191246172719034187814) (lf 974935) (lf 974935))) (node (node (lf 1302667) (lf 1008900881376870444) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 1130494776270176282) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292496) (lf 828743704692031500) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3277079)) (node (node (lf 6641530511650192507012) (lf 105559961894970) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 138001058709546) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493337) (lf 7305658332095684329492) (lf 123709622493337) (lf 123709622493337)) (lf 3342703)) (node (node (lf 17594132365324) (lf 112158239932492) (lf 17594132365324) (lf 17594132365324)) (node (lf 1153027620231119024) (lf 1130522267014070342) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61030076604459) (lf 7674737332057157451802) (lf 61030076604459) (lf 61030076604459)) (lf 112159246549068))) (node (node (node (lf 13745036271621) (lf 918820090991411228) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879637129) (lf 1103490769752735756) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 7305658325498614562824) (lf 1679437) (lf 1679437)) (node (lf 7986864223) (lf 8191237171017337569328) (lf 7986864223) (lf 7986864223))) (node (node (lf 3288473609) (lf 1053941275965440052) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 138000520839200) (lf 16040468655) (lf 16040468655)) (node (lf 116562394103954) (lf 855760899175350284) (lf 116562394103954) (lf 116562394103954)) (lf 3211559)) (node (node (lf 819742003801809030) (lf 8053768250) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015777091751) (lf 1130512369932877872) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338139) (lf 7674737328758622568468) (lf 6510338139) (lf 6510338139)) (lf 83571943997464)) (node (node (lf 6375596055) (lf 128649974825046) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1130534363252768862) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 882802288551657504) (lf 1957999) (lf 1957999)) (lf 123154362843232))))) (node (node (node (node (node (lf 155653) (lf 6715317487938654404632) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 123153356161114) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 6124949611188743929864) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960495) (lf 108863999754272) (lf 7449960495) (lf 7449960495))) (node (node (lf 9740205138888510980100) (lf 85769960620060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 1103503963892465676) (lf 12416589989) (lf 12416589989)) (node (lf 43985633050636) (lf 8781397851398063046664) (lf 43985633050636) (lf 43985633050636)) (node (lf 7919747134) (lf 7969930285327948841008) (lf 7919747134) (lf 7919747134))) (node (node (lf 9731940489) (lf 1053941276905127988) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 138001863180320) (lf 16040452263) (lf 16040452263)) (node (lf 46734747664404) (lf 7674584201973245181964) (lf 46734747664404) (lf 46734747664404)) (lf 3195179)) (node (node (lf 48929945346069) (lf 123153356161082) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 1103503966308384816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269275294) (lf 7969930269934786052116) (lf 123160269275294) (lf 123160269275294)) (lf 1008889888743620632))) (node (node (node (lf 1335429) (lf 1053925882802421784) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 1103464381204840456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 47834058006599) (lf 7453151213295266594824) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 8633895976193365557292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 1130514567077117972) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 972878683709308936) (lf 5436465223) (lf 5436465223)) (node (lf 3350935) (lf 8781532989073698357310) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 8265006136212335362102) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 1103489671851704356) (lf 12953460911) (lf 12953460911)) (node (lf 65426780905495) (lf 8191291194421656813580) (lf 65426780905495) (lf 65426780905495)) (lf 3342661)) (node (node (lf 119309428007049) (lf 105561170067520) (lf 119309428007049) (lf 119309428007049)) (node (lf 34088820293674) (lf 134706147819630) (lf 34088820293674) (lf 34088820293674)) (node (lf 141302345441489) (lf 882806692101259286) (lf 141302345441489) (lf 141302345441489)) (lf 94567060668460))) (node (node (node (lf 4630585349) (lf 1008889885857890328) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 1130507969201946632) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 828747002958528520) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859763) (lf 909828290939273254) (lf 1859763) (lf 1859763))) (node (node (lf 385035) (lf 954857685714108460) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 1103490770423824406) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 8191246156226359771144) (lf 14966972615) (lf 14966972615)) (lf 3260687)) (node (node (lf 83418980840614172431630340) (lf 1008906380142968886) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840787) (lf 1130511269750145062) (lf 3959840787) (lf 3959840787)) (node (lf 53332287332377) (lf 855765297221861396) (lf 53332287332377) (lf 53332287332377)) (lf 3293521)) (node (node (lf 85232590957989897410068490) (lf 123153356161096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 1130517868833275972) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778552356) (lf 101165404782618) (lf 6778552356) (lf 6778552356)) (lf 1053947873035026439))) (node (node (node (lf 13221798021) (lf 819740900933943324) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1130485979237498892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 1071931485487104008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121139288) (lf 972878685991010346) (lf 8121139288) (lf 8121139288))) (node (node (lf 1695879) (lf 1053936878858616876) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 1130511268944838682) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 828744804203675660) (lf 123709085556881) (lf 123709085556881)) (lf 3244315)) (node (node (lf 7822230220957885309060) (lf 6845694010) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296204436) (lf 1103496269324222506) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15034163352) (lf 7453277320681902964756) (lf 15034163352) (lf 15034163352)) (lf 85771235328007)) (node (node (lf 86321998758028) (lf 1008922872817385556) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 1130517869235929162) (lf 4765294659) (lf 4765294659)) (node (lf 131407411765419) (lf 855774093314916384) (lf 131407411765419) (lf 131407411765419)) (lf 6845808651)))) (node (node (node (node (lf 286727) (lf 774702706844860440) (lf 286727) (lf 286727)) (node (lf 35736342749213) (lf 128650914381914) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681115941660810297348) (lf 7305541231908302716936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407344681134) (lf 936853181466918944) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1138699) (lf 954848890963263516) (lf 1138699) (lf 1138699)) (node (lf 1515685) (lf 1130488178797658132) (lf 1515685) (lf 1515685)) (node (lf 112713566560397) (lf 7674611221371986198536) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105537) (lf 1071964475802632260) (lf 2105537) (lf 2105537))) (node (node (lf 14026940553) (lf 954863182198292534) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622125) (lf 134704133701664) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 7453232280287582666764) (lf 119311307415701) (lf 119311307415701)) (lf 3178801)) (node (node (lf 18143619751945) (lf 128650914381882) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639157) (lf 134702926594110) (lf 12416639157) (lf 12416639157)) (node (lf 14966964382) (lf 7305604289999667413014) (lf 14966964382) (lf 14966964382)) (lf 83570936971275))) (node (node (node (lf 1335431) (lf 8265006119719660945432) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 137997836353544) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 8781316786604770230280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 64877763379250) (lf 7231979450987862016036) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 112711552868493) (lf 94564845568044) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267570048622602) (lf 1130534358286712852) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 7305766411889671651336) (lf 6375989323) (lf 6375989323)) (node (lf 3260681) (lf 7969930293024530235454) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 864791192066850870) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 1130514568150859812) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 6493929535256949604372) (lf 53332287348821) (lf 53332287348821)) (lf 3260743)) (node (node (lf 972878684850667656) (lf 1053947873974894656) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 1130512370872401982) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 999900282413105174) (lf 140752589668560) (lf 140752589668560)) (lf 100063611633675))) (node (node (node (lf 2483200005) (lf 1053925882802782232) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 1130512367248523272) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 8191047997842755108872) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007221) (lf 1071957877524906022) (lf 2007221) (lf 2007221))) (node (node (lf 647215) (lf 94564711579692) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 1130517865746268182) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 8191291192222633558024) (lf 1712209) (lf 1712209)) (lf 3195157)) (node (node (lf 99516339658901) (lf 1053942376416755766) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 1130517866820010022) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 972858889278324756) (lf 66526963769417) (lf 66526963769417)) (lf 3277145)) (node (node (lf 86871821664394) (lf 128650914381896) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015575691422) (lf 1103512763743715396) (lf 105015575691422) (lf 105015575691422)) (node (lf 65428391780391) (lf 7305658335394219212826) (lf 65428391780391) (lf 65428391780391)) (lf 116553870278663))) (node (node (node (lf 319495) (lf 918820090991296540) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 1130494775330652172) (lf 12282355879) (lf 12282355879)) (node (lf 129206375243971) (lf 7674584199774221926408) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056427) (lf 7969876238833885413418) (lf 2056427) (lf 2056427))) (node (node (lf 7600842271574581133446) (lf 98964100038708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 1130517866014703642) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 828747003226963980) (lf 5839167571) (lf 5839167571)) (lf 3211553)) (node (node (lf 84022336846697872777953286) (lf 1053954470104891450) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 1130534359763107882) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 936849887495585812) (lf 52232909840411) (lf 52232909840411)) (lf 9060401163)) (node (node (lf 2214846487) (lf 1053958869091172436) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 1130534361910591562) (lf 6644392003) (lf 6644392003)) (node (lf 9224435015574619766954) (lf 792724797103849504) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 9060532314)))) (node (node (node (node (lf 548875) (lf 7084369463003828371480) (lf 548875) (lf 548875)) (node (lf 35736342732825) (lf 128649974825060) (lf 35736342732825) (lf 35736342732825)) (node (lf 116561924366530) (lf 8781280757807751200776) (lf 116561924366530) (lf 116561924366530)) (node (lf 1958065) (lf 936856480001851424) (lf 1958065) (lf 1958065))) (node (node (lf 614411) (lf 85769960767516) (lf 614411) (lf 614411)) (node (lf 1450121) (lf 1130496974890811412) (lf 1450121) (lf 1450121)) (node (lf 130306155323533) (lf 7305703361494888349704) (lf 130306155323533) (lf 130306155323533)) (node (lf 3195139) (lf 999907981276201030) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 100062269489206) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 138003608223776) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1098995421161226388) (lf 7969786150348663422988) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309873)) (node (node (lf 84122774184073) (lf 8265060184905422045248) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 134703463465030) (lf 12416639129) (lf 12416639129)) (node (lf 53332689952801) (lf 972859988789952534) (lf 53332689952801) (lf 53332689952801)) (lf 85770967482396))) (node (node (node (lf 1335443) (lf 1008889885857742872) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 1130494775062216712) (lf 3422904355) (lf 3422904355)) (node (lf 113263053914246) (lf 828744803935240200) (lf 113263053914246) (lf 113263053914246)) (node (lf 2007219) (lf 8191246171619522560036) (lf 2007219) (lf 2007219))) (node (node (lf 7526974222789667537028) (lf 864785692495446060) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 783720904639398026) (lf 1130494776001740822) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 8781505937789120135176) (lf 7449862223) (lf 7449862223)) (node (lf 3195149) (lf 7674737355146901635140) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 100063611781174) (lf 14161240211) (lf 14161240211)) (node (lf 1581233) (lf 1130525563267301412) (lf 1581233) (lf 1581233)) (node (lf 53332287348809) (lf 7674521155976508391444) (lf 53332287348809) (lf 53332287348809)) (lf 3195211)) (node (node (lf 50029725442067) (lf 1008922871206674504) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356211759) (lf 1130522266477199422) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 8191237156723686408214) (lf 7181475939) (lf 7181475939)) (lf 9060433978))) (node (node (node (lf 10000343173) (lf 774704903854850076) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 1130517864806744072) (lf 12148121765) (lf 12148121765)) (node (lf 396360752573235208) (lf 101164196823048) (lf 396360752573235208) (lf 396360752573235208)) (node (lf 8121147479) (lf 8781532975879558823974) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 94564845830188) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 1130534358420930582) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 666609712812425228) (lf 53331750363153) (lf 53331750363153)) (lf 3162391)) (node (node (lf 99516339626117) (lf 105559156588602) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179412) (lf 1103512761730449446) (lf 3557179412) (lf 3557179412)) (node (lf 103971162662587912732344344) (lf 6494001592850987663380) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3211631)) (node (node (lf 15944730714125) (lf 1008918474770874444) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584096) (lf 1103496271203270726) (lf 4362584096) (lf 4362584096)) (node (lf 531485236082262054) (lf 8191210137324945391642) (lf 531485236082262054) (lf 531485236082262054)) (lf 9060515912))) (node (node (node (lf 1368199) (lf 864776896402423836) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 138001058463756) (lf 11208532105) (lf 11208532105)) (node (lf 1053955576194228362) (lf 828753600028393480) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2105581) (lf 7305793455477668479024) (lf 2105581) (lf 2105581))) (node (node (lf 3288473613) (lf 98964100153396) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 137999715434528) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 747674506507845644) (lf 5839151123) (lf 5839151123)) (lf 3326241)) (node (node (lf 6715326495144419672198) (lf 6040502330) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 531458844581576742) (lf 1103489672657010736) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033282596890) (lf 7674728321559367811092) (lf 50033282596890) (lf 50033282596890)) (lf 774702707851493400)) (node (node (lf 4228112411) (lf 1053965465221333078) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1103503968992739416) (lf 15235326147) (lf 15235326147)) (node (lf 1941709) (lf 936839987327189024) (lf 1941709) (lf 1941709)) (lf 9060679770)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738703118647320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 1103458883646619656) (lf 53330676293657) (lf 53330676293657)) (node (lf 116561924366468) (lf 6493920521460625080328) (lf 116561924366468) (lf 116561924366468)) (node (lf 2105553) (lf 972886377069330464) (lf 2105553) (lf 2105553))) (node (node (lf 1663115) (lf 85769960865820) (lf 1663115) (lf 1663115)) (node (lf 25841543503907) (lf 1130507970007253012) (lf 25841543503907) (lf 25841543503907)) (node (lf 1062962225558880396) (lf 855785093397463048) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3260675) (lf 999917876880851032) (lf 3260675) (lf 3260675))) (node (node (lf 3422740499) (lf 864791188845625398) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 1130500274499485732) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 7231979437793722482700) (lf 48934106488855) (lf 48934106488855)) (lf 3178821)) (node (node (lf 119307280507017) (lf 105561170034752) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576115755) (lf 138002669437008) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332220182560) (lf 7674593214670058078230) (lf 53332220182560) (lf 53332220182560)) (lf 94564040146951))) (node (node (node (lf 1089541) (lf 954846691940007960) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 1130500272620437512) (lf 12013838499) (lf 12013838499)) (node (lf 113263053914246) (lf 7969669054559328321544) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023603) (lf 7231916401692590342182) (lf 2023603) (lf 2023603))) (node (node (lf 139271) (lf 954857684640268332) (lf 139271) (lf 139271)) (node (lf 1053937981793255562) (lf 138001058545686) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040730831) (lf 7969876220142187741192) (lf 16040730831) (lf 16040730831)) (node (lf 3326221) (lf 8191291225207982391364) (lf 3326221) (lf 3326221))) (node (node (lf 46732801155093) (lf 1008906378532274230) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 134702523793446) (lf 3691421747) (lf 3691421747)) (node (lf 48934106505241) (lf 738671705165398036) (lf 48934106505241) (lf 48934106505241)) (lf 3178833)) (node (node (lf 50031738707987) (lf 6845808712) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341815) (lf 1130512371275055172) (lf 4228341815) (lf 4228341815)) (node (lf 55531981545509) (lf 7674755344256643710998) (lf 55531981545509) (lf 55531981545509)) (lf 128649974464519))) (node (node (node (lf 11074117765) (lf 810733702887145500) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1130525561388253192) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 909801896485847048) (lf 58829979623499) (lf 58829979623499)) (node (lf 974903) (lf 7969930279830390702118) (lf 974903) (lf 974903))) (node (node (lf 1433739) (lf 1008900882584829996) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 1130496975293464602) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632502259728) (lf 7010429357724455305228) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293463)) (node (node (lf 7822122132367603810436) (lf 1053947873035026490) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 1130507971483648042) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034163412) (lf 7674593213570546450452) (lf 15034163412) (lf 15034163412)) (lf 3252619)) (node (node (lf 86322065875085) (lf 1053954471044661324) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441922744) (lf 1103503967784779846) (lf 140750441922744) (lf 140750441922744)) (node (lf 58830516477995) (lf 7969885237237047148570) (lf 58830516477995) (lf 58830516477995)) (lf 116557293060180))) (node (node (node (lf 40133852209157) (lf 954848888547246108) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450151) (lf 1130512367516958732) (lf 1450151) (lf 1450151)) (node (lf 44535388921925) (lf 7453232278088559411208) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986864191) (lf 7674737344151785357360) (lf 7986864191) (lf 7986864191))) (node (node (lf 5435957257) (lf 98964100268084) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 16443179040) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 882782497342226444) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 819742003734659206) (lf 123151745499194) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 1130514568956166192) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338135) (lf 7969885233938512265236) (lf 6510338135) (lf 6510338135)) (lf 83567715745803)) (node (node (lf 6375858207) (lf 8053899350) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 5460866824533992112136) (lf 1613893) (lf 1613893)) (node (lf 7449960551) (lf 891809487940616224) (lf 7449960551) (lf 7449960551)) (lf 123154362990688))))) (node (node (node (node (node (lf 286725) (lf 702645110793535512) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 8053882970) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 6493884492663606050824) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927759) (lf 114361557975072) (lf 7449927759) (lf 7449927759))) (node (node (lf 9740205143287027277830) (lf 918820093944234012) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 1130525561656688652) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 7231889363602151653384) (lf 114912724082885) (lf 114912724082885)) (node (lf 7919616062) (lf 972881985465417790) (lf 7919616062) (lf 7919616062))) (node (node (lf 11879456909) (lf 864791188308705334) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 134703462531104) (lf 16040583343) (lf 16040583343)) (node (lf 48384216432660) (lf 7969732107153134878732) (lf 48384216432660) (lf 48384216432660)) (lf 3244331)) (node (node (lf 18143619768329) (lf 8053882938) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 1130525564072607792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034212510) (lf 8191291198819703324692) (lf 15034212510) (lf 15034212510)) (lf 83571944243224))) (node (node (node (lf 1597573) (lf 83570937249816) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 1130485978969063432) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630151028807) (lf 7674512142180183867400) (lf 56630151028807) (lf 56630151028807)) (node (lf 811091) (lf 7969759141945038684196) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 819749698234925100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831861283) (lf 1103496267847827476) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 999900281473581064) (lf 6376005711) (lf 6376005711)) (node (lf 3178761) (lf 7674737351848366751806) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 864791190724673590) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 1130511269615927332) (lf 12953460909) (lf 12953460909)) (node (lf 4353854988144777773126) (lf 675621310113693716) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3162439)) (node (node (lf 828746454143238280) (lf 1008911877701107776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34088820293658) (lf 138004682702958) (lf 34088820293658) (lf 34088820293658)) (node (lf 1153045214564909264) (lf 891813891356016662) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 864791188308672523))) (node (node (node (lf 1409392645) (lf 83570937511960) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 1103489669972656136) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 7231817306008113594376) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 936849888703545382) (lf 1728691) (lf 1728691))) (node (node (lf 647175) (lf 954857687056285740) (lf 647175) (lf 647175)) (node (lf 26941055082509) (lf 1130512368188047382) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7674755336560062316552) (lf 16040714439) (lf 16040714439)) (lf 3293455)) (node (node (lf 99516071190675) (lf 100063612010550) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 1103490771497566246) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865737) (lf 882786895388737556) (lf 66526426865737) (lf 66526426865737)) (lf 3342673)) (node (node (lf 711654513434574986) (lf 8053882952) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935550622) (lf 1103500669115629636) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808365607) (lf 855768595756744730) (lf 61029808365607) (lf 61029808365607)) (lf 1053947873035026443))) (node (node (node (lf 1105927) (lf 8633895967397272535068) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 1130488178260787212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 6272631650169745866760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 991350) (lf 7231979454286396899370) (lf 991350) (lf 991350))) (node (node (lf 1433759) (lf 8633895980591412068404) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 1103490770692259866) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 7305586270103599759372) (lf 14027432081) (lf 14027432081)) (lf 3277083)) (node (node (lf 1237015) (lf 8053653562) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1130517867088445482) (lf 1499191) (lf 1499191)) (node (lf 123159866671256) (lf 7674638249566820237332) (lf 123159866671256) (lf 123159866671256)) (lf 105562176487435)) (node (node (lf 10537304204) (lf 116556286427220) (lf 10537304204) (lf 10537304204)) (node (lf 5033730115) (lf 1130522267282505802) (lf 5033730115) (lf 5033730115)) (node (lf 9224444023324234498250) (lf 882795691481792544) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 9060679766)))) (node (node (node (node (lf 548871) (lf 810731501582188568) (lf 548871) (lf 548871)) (node (lf 53328528793629) (lf 123153356193888) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681115943860034904068) (lf 7453115184498247565320) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1958125) (lf 972881979022753824) (lf 1958125) (lf 1958125))) (node (node (lf 106507) (lf 1008892084881113116) (lf 106507) (lf 106507)) (node (lf 1351817) (lf 137998641659924) (lf 1351817) (lf 1351817)) (node (lf 130305886871693) (lf 8191120055436793167880) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248821441) (lf 909835988728627270) (lf 17248821441) (lf 17248821441))) (node (node (lf 14027202705) (lf 100061329965110) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605713) (lf 138002668584992) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098997070630109380) (lf 8191102043237306908684) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3211569)) (node (node (lf 48930482233365) (lf 105558888218688) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107974297) (lf 138001461477438) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 101165136347158) (lf 1843297) (lf 1843297)) (lf 774704907143184412))) (node (node (node (lf 1597575) (lf 864774699392434200) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 1103472077786349576) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 675614713043927048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056437) (lf 7674728330355460833316) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 1053936877918699564) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 1130488178931875862) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 7674701293364533772296) (lf 7449731147) (lf 7449731147)) (node (lf 3293449) (lf 8191291221909447508030) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 954863182198407222) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 1103496268921569316) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603593) (lf 828744804740546580) (lf 48934106603593) (lf 48934106603593)) (lf 3293511)) (node (node (lf 972878684850651272) (lf 1008918473160097864) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244535) (lf 1130514569895690302) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589619408) (lf 7305793441184017317910) (lf 140752589619408) (lf 140752589619408)) (lf 100064887242806))) (node (node (node (lf 4630683653) (lf 83570937610264) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 1103492968507588616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 738665108095631368) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 7231979452087373643814) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 1053936877918928940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1130522263792844822) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 8191327221019652587528) (lf 53331750412361) (lf 53331750412361)) (lf 3227925)) (node (node (lf 117108525703317) (lf 105557948629050) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388627) (lf 1130522264866586662) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 6125057704176870785044) (lf 53332287234073) (lf 53332287234073)) (lf 3342681)) (node (node (lf 1286173) (lf 954875279242330188) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1130534361507938372) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 7305703371390492999706) (lf 61029808136231) (lf 61029808136231)) (lf 9060401224))) (node (node (node (lf 581639) (lf 85767947239452) (lf 581639) (lf 581639)) (node (lf 819750800901554310) (lf 1130496974353940492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461699) (lf 7969732104954111623176) (lf 129206509461699) (lf 129206509461699)) (node (lf 2105595) (lf 882806693846089776) (lf 2105595) (lf 2105595))) (node (node (lf 1187857) (lf 8633941016587685855284) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1130522264061280282) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 7010456379322219577356) (lf 6107603027) (lf 6107603027)) (lf 3244321)) (node (node (lf 84023517438318590189256710) (lf 112158239719482) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65425170161703) (lf 134702523875376) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033349713947) (lf 7674701299961603538964) (lf 50033349713947) (lf 50033349713947)) (lf 123154362793995)) (node (node (lf 4228128799) (lf 123151745499222) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1103500669920936016) (lf 13356277955) (lf 13356277955)) (node (lf 1941739) (lf 101166210138144) (lf 1941739) (lf 1941739)) (lf 128649974726663)))) (node (node (node (node (lf 286739) (lf 7822239225953552613400) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 8053899364) (lf 53328528777241) (lf 53328528777241)) (node (lf 954875284410613892) (lf 5534689829625983565832) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040730801) (lf 999906875724562464) (lf 16040730801) (lf 16040730801))) (node (node (lf 1155211) (lf 1008892086491807772) (lf 1155211) (lf 1155211)) (node (lf 1515657) (lf 1130500273425743892) (lf 1515657) (lf 1515657)) (node (lf 130305886822541) (lf 7453277314084833198088) (lf 130305886822541) (lf 130305886822541)) (node (lf 3219847) (lf 1071965575314260038) (lf 3219847) (lf 3219847))) (node (node (lf 1812111379) (lf 100062403706934) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 138004682096672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070629994644) (lf 8191147079233580695564) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3244351)) (node (node (lf 101715094462613) (lf 918839885153534016) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 138001998348358) (lf 12953526453) (lf 12953526453)) (node (lf 53332287299617) (lf 7674584207470803320854) (lf 53332287299617) (lf 53332287299617)) (lf 85771236081692))) (node (node (node (lf 1597587) (lf 83570937364504) (lf 1597587) (lf 1597587)) (node (lf 6644129827) (lf 1103475376321282056) (lf 6644129827) (lf 6644129827)) (node (lf 113263053914246) (lf 7231799291609604079624) (lf 113263053914246) (lf 113263053914246)) (node (lf 2056439) (lf 7969930278730879074340) (lf 2056439) (lf 2056439))) (node (node (lf 7527046280383705464964) (lf 864785693166534700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 1130496975025029142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 7305793433487435923464) (lf 14027448523) (lf 14027448523)) (node (lf 3244301) (lf 7969885260326791331908) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 918834387595395126) (lf 1220629) (lf 1220629)) (node (lf 1450129) (lf 1130534359360454692) (lf 1450129) (lf 1450129)) (node (lf 66526963769431) (lf 7969669061156398088212) (lf 66526963769431) (lf 66526963769431)) (lf 3260747)) (node (node (lf 50031738724379) (lf 116556286296136) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592311) (lf 1130525565012131902) (lf 4362592311) (lf 4362592311)) (node (lf 7181492323) (lf 7674737329858134196246) (lf 7181492323) (lf 7181492323)) (lf 9328869434))) (node (node (node (lf 11074084997) (lf 774704904660156444) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 1103500665089097736) (lf 12148056197) (lf 12148056197)) (node (lf 396360752573218824) (lf 855758700152094728) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 8121147447) (lf 7674737338654227218470) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 1053936877918961708) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 137999044313114) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553310987325458780586000) (lf 6124985642184786214924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211543)) (node (node (lf 117110136348821) (lf 1008911876090232890) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 1130534359494672422) (lf 29140413874196) (lf 29140413874196)) (node (lf 103972048137830297584074776) (lf 828753600833699860) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3244399)) (node (node (lf 18143888187405) (lf 112158239916108) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738289045536) (lf 1130517868967493702) (lf 35738289045536) (lf 35738289045536)) (node (lf 1925227) (lf 7305793443383040573466) (lf 1925227) (lf 1925227)) (lf 9060679752))) (node (node (node (lf 1630343) (lf 8633941003393546321948) (lf 1630343) (lf 1630343)) (node (lf 1368229) (lf 1130507969470382092) (lf 1368229) (lf 1368229)) (node (lf 1053954476615417994) (lf 7010510420318724866056) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2007277) (lf 7674728336952530599984) (lf 2007277) (lf 2007277))) (node (node (lf 5435957261) (lf 918833288083767348) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 137999849668640) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 792710503452639244) (lf 14295916739) (lf 14295916739)) (lf 3178789)) (node (node (lf 711652314142883974) (lf 123151745466426) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 531458844581576726) (lf 1130511270421233712) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1826911) (lf 8191237155624174780436) (lf 1826911) (lf 1826911)) (lf 819738704393715736)) (node (node (lf 6375596059) (lf 123153356161110) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1130534362850115672) (lf 13624729795) (lf 13624729795)) (node (lf 1941677) (lf 855777391849848864) (lf 1941677) (lf 1941677)) (lf 8053800971)))) (node (node (node (node (lf 1106053) (lf 864774695634288664) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 1130480481410842632) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 828743704423596040) (lf 1630279) (lf 1630279)) (node (lf 1712305) (lf 999907975236206624) (lf 1712305) (lf 1712305))) (node (node (lf 1155085) (lf 1053928082765594652) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 1103489670777962516) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027648652) (lf 882806691161735176) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3285391) (lf 7305793463174249873470) (lf 3285391) (lf 3285391))) (node (node (lf 5570224147) (lf 7822284278442500816950) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 134702523777060) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 8191210129628363997196) (lf 47834326425623) (lf 47834326425623)) (lf 3195205)) (node (node (lf 119309428007063) (lf 1008911876090445888) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638576115739) (lf 134704671424600) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025179345) (lf 7305703369191469744150) (lf 123710025179345) (lf 123710025179345)) (lf 94567328858156))) (node (node (node (lf 872488965) (lf 83568924213272) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 134702523547656) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 8191029983444245594120) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056403) (lf 855785095410728998) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 1008900880974020652) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 1130507970141470742) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 8191237149027105013768) (lf 13893198023) (lf 13893198023)) (node (lf 3162383) (lf 7969930297422576746566) (lf 3162383) (lf 3162383))) (node (node (lf 46732801187861) (lf 100063611895862) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 138001058676774) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882073) (lf 747678904554356756) (lf 66526426882073) (lf 66526426882073)) (lf 3211601)) (node (node (lf 85231410240267290920763402) (lf 8053768264) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341791) (lf 1103492972534120516) (lf 4228341791) (lf 4228341791)) (node (lf 6778798148) (lf 7969930271034297679894) (lf 6778798148) (lf 6778798148)) (lf 128649974464523))) (node (node (node (lf 13221601413) (lf 819740897981153308) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199971) (lf 1103512759717183496) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979639883) (lf 936823494652723208) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798679) (lf 8191291208715307974694) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 94566053871660) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 1130500273828397082) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 7305577262904345001996) (lf 123709085573325) (lf 123709085573325)) (lf 3326231)) (node (node (lf 7822230220957885309074) (lf 105561169854522) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319140) (lf 1130511270018580522) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123159866671256) (lf 8781397857995132813332) (lf 123159866671256) (lf 123159866671256)) (lf 3187075)) (node (node (lf 86321998758028) (lf 1008922871206690900) (lf 86321998758028) (lf 86321998758028)) (node (lf 140750441922736) (lf 1130525565549002822) (lf 140750441922736) (lf 140750441922736)) (node (lf 60480320979018) (lf 8191246166121964421146) (lf 60480320979018) (lf 60480320979018)) (lf 9060434006))) (node (node (node (lf 40133852274697) (lf 85767947354140) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416508041) (lf 1130514566540247052) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 7674593206973476683784) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986733119) (lf 7969885249331675054128) (lf 7986733119) (lf 7986733119))) (node (node (lf 3288604689) (lf 98964100300852) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 16845832224) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 891789696731185164) (lf 48933972254741) (lf 48933972254741)) (lf 3260711)) (node (node (lf 1253401) (lf 6845841466) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 1103496269726875696) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087639) (lf 8191246162823429537812) (lf 6376087639) (lf 6376087639)) (lf 83571944112152)) (node (node (lf 10671579287) (lf 128650914381910) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 5534653800828964536328) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076833871) (lf 936845484885409824) (lf 61030076833871) (lf 61030076833871)) (lf 123154631426144))))))
set_option maxRecDepth 524288 in
private def p37210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb619986710cda034406a80d707920cb47b882d91eeb0b747b9c23b05793dc619980d501ae0f241968b8b079e3cb406c80d1057e19bc33680ad0212041423a8bf3162e0f845308bed1e960dec034809516ae0b8c79c4f6f88f619b4780848d09122f845e78bf307ca10fc7b48bfb1edb13042c64f6b8ebe1c9a7b4c4a500de07dc06786bf0d861a4c34d873d0e56135c2bc842c9ecf070406786e31ecb1d84360433386662e9a7b1c6eb04453d7e08d806b1ebd3d5e1e480ed079e128411080cf1e761baa79bc09903913cbe79b81d3012e2a2234fc6410c6e01cc03a83891e5d0cce1e38b6d066600a4015807101a603840718f2114c20f2457983d9162e3cdc34f8b8a86670f1c5b68b1706662e2c1ec83c506ce0df41bd8ad516ae01ac11782e9050a0a441328b3714c21be402180f9030e3d4634986a701010cce1e38b6d06660b0459b82c31512017404b82e11eae2c5c7a5828b14c21a7c0e780b301aa3cb40e4836706fa0dec5798ad516ae046c1178f508d3f01a407f8f4b05c2024c34f8209040a08045fd8ad515e63ccc0c38f618236033c7afc6bf0d821b0c34986970d361bac37186d9044607042bc816e8d3f0b841e683c906fa0f3c56a81870d3d3d761008f209eaf0ccc1e38b6d01ae037407382df05f22e2c16082c3166e2a2402e80b3039e3d5c1e283cf162e3d6c1458a609eb71a7c0bf818d030e2ab456a812502e91a7e07f8f4b04421bc434f871306313d5e1e38b6d06660be45c582c1166e0c0c5ab822f05be0d9c1be8ad50516298458b8f5380da099437c86930d4e03ec7a58f51030e00140404f5180da061c0b68f4f84ca233e36d88c98eb21bfa42ac16d0102214e36a879d8ebe1a9a39bc6ed0d131d84366433386661cdc42983c50d120ccc39b88531e9a0f1c5b683ad15aa233c32d86848e6f1e7c3ce8f4d078e2db433680d5041208141008bfb15aa2bcc08d873717da3c0442a4853879e0f1c5b68333115619b446b82a50f3e1e747a6809310a63d6a42acbe10a422322199c3c706662db2429c0d701d63d5a3c7c3d9174d0f1e336809b1e9d0cce7a983cf078e214c7a680931ea22fec19980d701ba03ac16f830305f22d5c5c5806d10a90cce0498073079a0d9c1be838116ae01b411782e904ca1bf434d86c31eba3d341998b170f1e03b425084bb019e04045f9478f962e025c04c8a8903c62bcc0e9878e9ea3024c7a983cf078e01cc4298f4d1e663d441e6836707022d5c036822f05d2099437e869b0d86033c0778b1701e604045448bf3012e3d040768af3096e15b45f64f5d8cde0f827a8cf330cda037407582df06060be47a08b5717162bcc0368f3f0ada3ce407a8f5117d93d6624484749ea73d4c1e34f5188ea2fcc2448a88878f214c1e38bfb1ea20f24792c0eb0b19233e467811302363c927a8cad500d6214c7a683cf1ea2035c06e80eb05be0be417f8b8b16da024c42a4f5190a63d6a1e3cad500d6214c7a6857f078e02542b68af3013207347a8811316da233c1e78f591eb70f341c88ba69eb302647a680d701d60b7c7abc2f91716215642a8b16919f01ac1e283c906ce0b7c181817316ae232e36e822f04ca177e3518700878f15fc1e3866d119e16d42ef48538cde19b406a80db01d208241008bfb15e62c5c2bf857b0ada3cdc5f6847510a6232c0f184890b593d5638080cf0d461b1a7a9c68907893d463368f4f85fe0ae27a6cb171e9707a40f581ed15e62b547a4c0991e813d1e11782649e8b16345fd4f438d122b527a0c12d03993cfe1888f3d819e1c3479dc75f0d7d3ce6336810306221c3434986bf019e128c2528f3090ab03fc188870d0e261a4c34f86bf0de2033c7998bfb0b12163c11281cf1e6e0724579473795e62c5c79b8f33012219b42b688d711560a9442a81c103c6078437186e700b602dc34b869f08f61b0439b8463019e0f9c0808bcf09262fca79bc1cf03a2074c5568a891e6b016c0594f338cda12c42568f3197c23c045f64f2f81c2038c1e64f2d81aa035c1e64f2b8a1a0582794c3e107913c9e29586649e4b3c845794f238cb21a12790c0990399234e262858c8ca7194c33348cd86f62e9a344c37d174d0f1e1d6868911a615fc46643c5878e039c1e24f1f8cda0c1c30680e907913c76055849e9e37194c33241d9836e076278cc6510d0d3c563268f148cd314dc3344f1789da140a78ac34706c13c4e11e803a9e2308741ea4f0f84320f52786c65d0d0d0c9619c832501d9183e30786789e170bfc15a4f0985fa0ada783c52f1e0b13b42804f03804600dc20b4ee987ee3ba2780c09d097e0fdc23c4eff8c9a0e5c1af4efd862a3bee37c875f0e193be606a80d90b093bde26282070b093bd603b84349de71d6436d423d847a08fc3244ef180ee12fc21a4eef899203b2776c4a309b53bae3af873c9dd3027425f84708b47168c33c4ee794a215b452e4ee58d1e19e276ec09d07e23b72771c4b91dc301dc2c3c3ef086d160e2c380e90b053b7e038810d01153b7624384b708e13b6e25c84348c6718fc31986788ae311742b84ed984820ad276bc63f0c663b562fc86789da719443334ed18caa14fc3344ecf8cae19a2766c4f709f200ea765c341075e0e92764c24105fa09ba763c579132313c42b8498f931e14dc29d8990931f263c2a6899a9d8b26744d385351325) (ReplayFast.packedGroup 6 0x38c0758fc31e823efa7e1c22f1f120bc4036866d1e922b7c7e182670b9e2dec7808fc516fa033c2ed86c10d2e1cd42c68b870ada11a47e8c3e3086d3f0e7a48adf1f120bc403686fd0d361b0c7e180ce9f9f003459d81b3017a3f345ac822f012e3f247c482f100da19b4320863707920f341c883670d3e3dfc1c4826501da3d2437e8adf0d361b0c06781f7170e13142608b7b16fa173c2ed8989037628227e6c66f05fe3dea7e5c5cf085d3f26336809101262b7c5ac8fc79e420bfc7e0c03505793efe7c482f11eef2dc414682971eed3eee036866d04ca3d1c1148b5905fe0af27a0c0971e8102f60d98f89001a2cec178806d1ee229c41e3808f16b202f47dd8fc11f7e033c1e680dd1e832bec0f581ed15be3d0455c4fc59e922b7c7e1c1f70b1a2e1a7e0c22f011e0bc4036866d0d821b0c34b869b0e0a1bf413385cf16f63c045be85db05560b1458e828d16e13eee7dd8a70817b003459d8f71078e2d641178a7103663e24178806d06ce099437e869b0d8602f47dfc08f03d23efa05ecb3b1ee20f1c5ac822f05e201b41b382650dfa1a6c3618a71011e3e2405e8fbf819e3eee0798afa9f1319b425784b30f432df47808b7a817b02f47a48adf03d62bea05ecab903da2bea006c303001a07a47be400d83663eec05e800c818f19b43d185fd0f410036181866f001a0f841e283c906ce0e04104820116e2024c55e82831f11003617680931ee20f1c181827306f609fc1e283cd079e082410280c71eee00345348a6514d63e3450f4f7795f62c7451e8f8d1571003604982c301ea0032063c66d018e12bc25a84b31eee3ef67808bde9f7702f47b883c71f093ee636c816c9f6f044c08d8f5d15b93ed65748f0115d53ece040800502d93ec605183111f5f1ad47d6c7610e1d3eae04e84b701d93ea67d180ce9f3f3e7c0674fa78eba1b627d2c52115793e8e36c8fa18eba1b0a7c4ca4100d60b9c07d8aff15c23e240c3811b1f3f1b147cecef302d902f613b80bc9f371a8c38a4f999f2e2bc40fd8aae9f2f07cc0fb8ad29f2b0024217400d85ce19b41888f3f0e1a0034035806f0d262adc56387031e020aac2ed8ac89f2702440498adc9e73040c07d8a54817b0c0c33780bd1e713e4659082c116b53d863af86d4817b19c4181809706660b5c0d980d503d2082410282011f0a024c17680bd163a2acc56c8af5166a03fc25a8f8f1ec2061c590827f14613e3e04b81cf03a202cc02d8a90817b06cc181809706663e141768093040a08240f480bd15f62ae45c384b51f1a3e3c51e4f6180d63d827c7c27f16e13e36035804301f2061c7c3c0811f07033c79dcf3b0d4d02f60d98303012e0ccc7c2822d0402081410481e901d219c416b82c105023e1c04b866d017a03fc0818f83161e3d645854f8b8a4205ca7c3c2ed01263e1c38686930d7e3e2655e8ba300d612d40674f8785da0c527c2c28116b51b9e3ac86e69f070bb4049866d095e176c46b82ab0e0a1a5c36080cf01fe2b5c2b68b149eff19bc06a8f28964f2c9c518844316553dde176809316fa2cb45858beb058203fc25a8f3e866719b47c141b38ce219b41998f77012e06cc19683031efe0b5c7c1c24105793dfe1968ba71e9b0f647a5c37b07890cb67a6832c8f1f0d9c1e78efa865b06cc59b8b57045601b47bb8097065a0ccc7a58b8b05f20b3c5b6809305d23dfc3c783cd07920d9c1ec82650dfa1d7434f86c301da1284067478f86663ddc1678b6d05d2024c036820917f63ccc06786c30d361bf47a383670f1d3dfe1998f4b17162c5c07c8a611efe08147c1878f8f1e0f127c1c6410c6e0a441c44f7f85f23d4e19383c89e9706cc59b8b5704563ddc04b8333057e19c4336830b05ae0bfc15e80351eba2bcc0488f4b119a03fc58b4f4b85fe19b47bb8097057a00b419684a11e6603b41048bfa919b0b8c03680cf1e7e1b0c1e7869b078a1bf41b3826483673ddc19982bf05a20b4c5b68b8b01260b840d981e9041208145fd8ad5162e3ccc03580ff019e1b0c34d86fd119a2d5c79f8f439e8e0f3c1b383c4919b06cc0f48f7706660b445b6809305a62e2c170820917f63ccc1028ad500d62c5c07f80cf0d7e1a4c38682bf06220f3c46683c483673ddc19982d30cde06cc1818f39879a0f241bd83e083672c5c7bb833305a62e2c7c18a6101f60b445b68b57045e01b47a981cf1e6e2bcc02e832d012e02d41708093057e3d2c7a183c5079e0c4479c870d17e61a4c24984890d221c0c5e78bed055201141f381b300391e763ce86f89eb707cc0b64f53962e3d4c7c18a609ea73ddc19982d116da3dfc1818b5701c60b4c5c582e11e860f141e78f5a9e873ddc19982d317160b445b6822f05c20d9c7a98f429f070a2c5d34efb86223bec1324f818ebe1be27bfcf7706660b4c7bec66f1ef70f341e4839107c13dde7bb80db1ef53dde54483331ee22c5c079808f0ce23ddc5b682db1ef60824102820117f62b5457981d31efe061c7be4f7f80d63ccc7a58f5f019e0ba41388b569ef70ccc7b882f91ef53df61438a609ef71e3c1e44f798ec21b8a7bbca8906663dc458b80f31e960be404782bf0cda0b3415e8b37006a00e40248f5d15e6074c05186b30d261b847bb83c901d20824102847917f62b545f6811b0ada07027bbc3330f1e3dc6338866d05b20b7404d82ff1ee5)) (q (ReplayFast.packedGroup 6 0x200e0068af70366003405e80c7156a12bc04a82e70fdf07b414b828d146a3e3458c40c7801a235406343139696173c5e940c7818e08147a481b3001a3e4c46d87ef11c20c4c5a585fd100528563b086b491af3cf418a4803801a02f4401810301ea2d347ac8a6c900706cc006866d1e022d242598fcf017a0b9c338866f10060c543868693142a235c44d8f7090070b0458c828d167d0c4e0d9800d040a3d2406387ef11b63e4c05e866d06263c0440182c1165a0a345cc43138366173c117806d017a0b9c5e98efd1e320aac38187050d261a5c38686fb1e8e0d9c1e283cf06253c662fe81b29dfb06cc2e780bd0ce219bc161889b14f92f061b38f4691c319b456d8aeb0b9e3c0457447ef840a3d24063800d036619c433787ef15b6173c574862300e62f023f7c1b311b6081406380bd001a0eb44708f491f26176c3f78b5311a62d242e586868fdf12bc03982e70ce219bc0fb856d0c461fbc5a48bc1897210ea3f7c66d0fde0fa423487350d2e1b0406780ff15ed285635f870305560ab411681bb1632033c14780fb146923860d980c7075a1734470868693932f5c4698bf091c3031c0d985cd11b6176c336856d0cce283246dc2051e923e4c06381b3017a0b9c006866d16722b7403685cf16c23c0446988e116c62dac25781f70ada033c35f86c10d861a4c34b869b0e1a1cd437e88db04ca25961b383c5079e0c6246dc66d0b9e2d847808b63095e006c2fe8468841f017405940c7840a3d240d980bd05ce003433680c71e02234c10788d516722dac56e8b63096a0254470806d040a234c5b581f711b6033c79f86c3079e1a6c1e286fd06ce09a2470c0ff15f1236e10288d316d615b40fb809500da3d2415f88db019e03bc07d80f5147229bc7f68fee91b70afc04a806d0d821b0c34b869b0dc61cd437e826904ce0d9c00b801b1e5a0f340e0846301ba073c23d80a1017229ba46ac66d01360bfc15c8fdd040a19c4337828f052e0b5c17f8f2891270aac37d88578ec21c12107c1b3001a02f40638205041d200e049820511a619b47808f4915d62d2c5f581f7045e12d442b42a79f421bf2107c8d31e920b9c10784af0bb618243ab869b0dfa0a9c5a9875580da3f12153c66d100628247e2856d15b5083e04988d30cda3c047a482e715d62d2c5f5806d1f8a12d40fb86fd0d361b0c067810317ca19b47808f4915d60b9c25c858d17d612d40fb820f019d031e0d980bd05ce0034338866f1126031c04b82a7057e0b0431181091eb21d542ed82a317a62cb44b2805d051e02dc528849308862f023aacfe701263f3c33689c90c1228543aa87570d2e1a6c39a86fd1f8a2d245a583e908ca22b620185c4854f031c4498093001a3f3c1028f49036602f417386710cde0a9c56d822f1f8a1bec34b87050556176c575889b9eb2188a153c6710cde188c44982a7018e00347e781b3017a0eb47ac867105360b5c173866d051e226c2ed8a09143615b478c489b969629447e280fb1df90a9e0638893012600341028f49017a06cc338866f0cda235445688e1054e176c30186231eb22d2c57581bb10af2334107c0ff1615031e4498093001a3f3c1028f49036602f417386710cde19b47b881e31f9a3f9416180f511aa22b4470889b10ae0a9c0758623036e031c56d8ad711b6083c4664fe5812629b45338a691f8a03fc0f58f54818f19b406388d5115a238442b85db09c606dc23a8aea9f9b19b425084a9096a12cc7f38bd717be027423a84e30b11226e17388d51f9a22b2449c00d1f9e08147a481b3017a0b9c7f98fdd16722d8451c84b301f63f94537803f1fd6111c2218b6716be3b745b18a6f15ba3e4c33681e315f2074c7fc889b08ba224a7fcc1eb03a6033c0528ff58d7e1d7c3594fe59fea3fcc0068fdd14722d8404b8fe5088e110c5b38b5f0212124c7fbc05f016d3fd67f9800d1fba28e45b082051e9219c47b882d7012e3f9402e84470892110c5b38b6916be0424249841d016a14340f04fdd8cda026c17f82b91fba3dc27f9c2050cde3fcc17f83c9079a0df41f04ff3801a3f3c1028f49036602f4173867116723f7c0868fed051e0b5c58d822b04ce1be4349870d1fde29bc7f8c0f5058e0c527f7c09700a602ca7f6c0731fda022c0ca81e09fdb014c02a81e49fd700fc351808504ce1a9c00d86930e4e10ba7acc4b71eb13fa607f80fb14593f9e25784b317a53e5639886a5819e1a9436446a38df21c0434986a30d4e1cbc7ca4fe5801a3f7404b8fcf036602f41738b3916c228e425980fb1fbe04247f280eb1eb22d8c1f4842f0e4e1cbc34986a30d4e1c04042800704cd3f961028f4915ba3e4c03983cd01da0d9c25d826916d61bf40fb8fe38d363f8636180ce9fbf19c433786229fbb025c102866d05fe0ae41e682d106fa0a627edc0cf0d7e1b0c349869b0d4e1cac7cacf9501093f66067842f0d863f5e3ae872a9fab0bfc5ad4fcd840a3d241e483cd079e0d9c18c870d0d261afc37c80cf04d23f327e9c2d105713f3e036806f16913f360dd8ada9f9308a415e4fc5845e099a7dfc10115f53d6604b866d1eb102f605e8fbf147a3f0e07c8afa9f7f0a5c5b84f778cde190431b838907c20f127a0c3e90a4210ca05ec1b31f12003459d82f1017a07a4102820115be02447bb40bd817a025c0068b3b03663f247e68b591f9e) (q (ReplayFast.packedGroup 6 0xf7a7fec6410c6e1b36140838a817b0e9c1d4834506820cfc14f86cd1ffa02f45148ae120570a441458adf05822b627fec2bf15c629147a48abf1ffa29dc0ee8a9d160206047a48abf160207b40ee8a9d00d605b436a86db0ebe1d6436586ff20563d1c0268b4104ea2c8a7fec2c505862c8c1438b728d9b3ff45718b011e922afc07c81870d993d260ff8f488d9b40a403482bf01021a9c354875f0ec21be43668f47168240ac53b82c505862c8c1388b72a05702640ee8a9d0282073c0e481cb01aa008c05941dd81320772814c099007e010453b8a9d03bb049c0ee81ca9ffb01a40499025017a40a41e480e903d208141048aaf15e22b5c07c818702da1b5436d875f0eb21a9c36280cf096212b42538ffd15d540a63368ae1204f0e441cb88e6817b40941008f7b017a0f22812c30720470be406340bd866a080433780bd060e1a5c1f04f7b840219bc18580c7060e3dea810c341077a0e9a80fc18703062a3a80ec6cd0ec21aa280dc33f074d402e56e85db15d53b9e7738a289f6f402c7db50198cda183280bc2e105c62ce27dbc30b018e19bc1f08f1e9f1701ac5b58b611f6e07ec7c5501587d20072401c4b1095a200a1bec20506fa0f32809c1051fdd40460938f5c9e6b035406d8f34a01f2a440c08ab2a017402c802500d879a0e4c1e4500b860e19b434b900981d21832800c073040a4002803c66d0c1a128479f50058616031a801cb0b03da2b22800c37d02e93ffe19f83529e7b3cf455781eb15613e760f48af903d607b456e8f49156d3d0e7ce806d0d8a1bfc067860704d51c0e3af870291b73d0c46d8a6e9ffb19b47808965158e00fc7fdc18701013fce3368b631e022d82466c09b05fe19b415c82bd057e08a44664fed8cda11d44b2847b1fcb00fc0524fdd845e173c1354fd580da3d1c13485cf16c13f360678fc7854e3d1a7d0c75d0df93dde55b8a9514723dc60c1816c9e870b1c1618b1a9dfb1bbc53cc75d0d55235603688d4811b19b4046809101262b6c59c82011f8d27ee2ed8b4a909b19b425784b310072d2c7808b488fdf01ac0678fa302e51a6e089811b10991a4e290858d16a5031e349800d10062d2c0d980bd018e3ddc34d8b39012619b47808b4909662ad417387ef15ed1a4e063800d1eee0a34349469b813a19b417f82bd007211e4074869787920e441e646939006031c0d980bd05ce19b414b86931e022b245968a5101f6010c34b831500da1c4434d86ab14f11a5e15f82c1078e2d8a349c297100606cc05e82e70ce219bc3498b2d16563bf425985cf0c4628c4595806d1eb23b745358b271fd51a4e0d980bd018e200c4fd806d05ce0034115869714a20c4c07d804304ce1be434986a714f302040c38b0a8d2f06cc05e80c7100627ec34b85fd017a3bf4115806d03660b9c13386f90d261a9c53c8a4d008602040c38b089e730fc424f4efd81f603d479c8f59143d29e60d984b30df21a4c359809d017a19b453c8fdf1eb212dc76e8a1f08ea292404782c700963bf253cc6f90d261acc35380430d4602042238443030e2c3c04e866d1eb212dc76e8a7908ea023c1638efd88f6029a4fdc06d05ce2b245598a27158e08ac07d84b30b9e099c351844708862b3476e8ac2909b3d7456d4697801a18dc05e8803109a0f1432080c707121a5c0d9866d1dfa27ec5b18b4b01360bfc15c82bd07920afc1148b0b03d2082410080ff17d62bac25a8091119927ee03583c506ce06cc173866d1e0227ec17f8b3916c212cc2e782690eaf1bf434d87570c1127ee3368f01013a0f24074820908f200e415e89fb16713bf63368ac9156e027417f82bd079200e40748478909b200c063800d0cda3bf44268ac9156e02747b8484d9dfa200c06380bd001a06cc3368f43013a213459c8f7185fe0af401c8f7708f20e444a4c0e9079921363208637109a0e247ea8f70909b19b4780809d00d60b9c7d683911ee203ac17f847916c22be401b83e30966173c07f81ed1eba2524426816b08661cac7c98fe29ee319b4780809d079a03a4104847900720af44fdcb6116d6173c29089fa9e8719b45b18b4b01360bfc15c82bd057e00d41148f7716163d741c880ff03da2bac1e680910412233425a8bea9dfb003406386971eed2596336809d1e0211d453e848917ad1a5e0498803018e06cc05e82e7001a19b434b8b4b156a2bdc78087ef09662d2234bc0bd052e3fa414680931006031c0d982e70cda1a5c1608ab3165a3d0c78081ed165612cc4b24803817a3bf47d088029e5b3b4c4d6480383663dc42ed8f2d1dfa200c2578095017a0b9c4b281ed0d2e0b047a1c28d15e91a5e117806d05561c0c38286930d2e1c3437d8f4306213eb61cd83950789259603682e7019e1afc36186930d361c3437e89651e8d3dc67968efd036612bc04a80bd05ce3dc41e38af91f5a0a5c51c4fad83da3e341468b1a9ee33bf43388f71051a0b5a7b8cf71012e0afc7968efd100606cc2578095017a19b417f82bd006a08a47ae8f3d119a3e8607f80fb052e28b279ec1ed03e62b5a796cefd100606cc2578095018e02f43368f2d156e026c17f82b9057a0afc01a822915623d7407f8aaf03d62332796c09505ce176c1178297051a289c55980fb05823ca61558f198e0a3eb418a4efd801a031c7bb48db858229aa401c00d10062cfa46ac0410101) (ReplayFast.packedGroup 6 0x3bac35f505b81f22bda82cc117022a2b6c7a48ab4a0af2d641d08b72a0ab026c8184a75839e074c1078a74859b19b404d82cd057540de0c1903693eb3bf411047a393ea1e8a829c06901e2414a548c0f901e22bec57a820f14d1298e01f80411522298c1078a96a0a7028c041905194f21ada827c11b02d941361d082a8a09713c42bc8572a093080417c83c8a08f0ecc1e950318cda40c2822cf490c8218dc0d39011070d410e36386bb019e129c25684b11fda2c2a820c49317e140fe03480f903da08840b68fa70ddd40f679081271e92407c5459037831a2ac2384c7470e361af2169c7090ea21aea107c097020e0b4c10746a58d4a1d1a818c24105fa0af2815c709003a3cee3a886a09e3f2b4c588c68115a92b3e0678f3b010527d64fa8ab10326289a4fac18b031228b23d1cacf1622061c52c460787b20f12199c6c7019d0c765718f49157d09b67a48ae083930cfc1aa40bd8cda02f418e8f1f0f46181c7a4826d16e62afc0358b0103da072407380e904062edc4fa8b5d057a0ccc01c823b168211e459182e3175e0254256902a93eb19b44fa8f298c1a2ee24fac4b5206d07267a4826d157e2c040f6806b16e61e8c33681cd039200d401b812703ce40c45ae8f2913ea2ee481b84a1095e11e45d7503785c2024c07f80cf0d822e3c3b0870505020aac1178b4093eb2c0455f866f0cda406425e84c9098e2ecc5db85ad175a165429089f49e532dcc5ae82e1012603fc81b8305168208bc7945037861240d61408b8ea0633d2455f81ed0cda0d0c15e82d1016203ac16f8301164611d45dc8baf012a12bc815cf8d11732e3c412c29714891efe1398b8e8d9b0af45ae426d9e9219bc36688250f46190431b867107160e1c136833304e60e4416b88928d9b1e8c32086370ce20f3c449870f07160e1c13683330d991c3e1e7866d0e1d181e78f866d15c6181c45c83cf0e1f1c3c3df48b98cde0c7478f8ae30c0e20961ef87c78cda40aa303c60701ce0c7456f8f1f15c60b9405e86410c6e19b41b3826d15b60e140368391104a0c045798ad703de0f4407f87c71e7e1a042598af111a62ba2457c33f0755224e33688af076622e2412c06d15ba3e4c11788931e8d181e78f831d017a20943038ada904b2b8c3d1866f0cda0ccc4129031115e0ecc45c839107b540c63389030904b2b8c338882520630b5c1398ae0a0571c3c4ae48258cda20944574607863a3c7c337825d07be181a3d1c6710cda026c04b82d90f453eb65798f7b8d022bc2303cad71e3e2b6c036831d15be2b8c17280bd0cda07bc1e880ff12ba1f1c1888f3f077a1c44250875d0dfa09a480c860715e53c7e18e8f7b1f6e2b7a366c27305ad0c7605e831d204a3eb405e831d0d9a0f14452c3d915c11b3619a80bd063a4094320863707920814366829307111b3681283c904122bc41028aaf03d2036c56b827104f63c7c1998ad9145206cc56e8f93096a0bb47c6431d863a190431b86cd15c62294193870f052640c2452c6cd15c60c7432086370cda0ecc1de88b9114a0e448184825877a2292387c3bd0cda0ecc49546cd85263d2418e86410c6e19b41c386cd064e1c3c45246cd8c8218dc1c3831d0cda1b34495870f877a2e3a366c31d07662e3a18ec6410c6e19b44578327063a2574366902f1e920a4c1c3903e8d9b0f241008824817b1b343879025017a3eb61008eff866a0f2205ec70f0d9a02f4412cae115ae40943368fad05220df481a88248e1f1b3405e870f205d1efe1db89188e1f190431b866d1e920a4c1c389190e1e40dc4ae470f8cde0f72366c0bd0c8218dc336902b0e1e3d2482087bf16e63bfc366895c9dff19bc1ef47bf8cda19bc81e90411e92190431b866d0f7e1b361db86cd12311efe187830d057e0d0c7a4866d0f7e1ef455f8b5d1dfe0b041618b41164629dc117828b03ba0abc5228a9d0e0e40a40c1875d0d560202820cf490c8218dc337866d07b60e1c4ae903f923240de1db8b8e8e1f2b8456f80bd20562b8c33687c1057e40dc06b80e701d61c3c56c82c1058e2b7453382bb0602009457980b70d022bc481d8588a07b0f7c4ae503b8cde19c4473c4e30c451c3e05e902b15be19b43e082bf04e60a2c51480fb11ce2b6c5718adf05ca19b43df87bd15ba08bc15787070e0a1d743b086fd0e1e40e67a383b7063140de33680bd0f820afc15c8add05820a3456c502b857e19b41e390251ef62b745708fad06fa40ac4128ad7206b2abc0c38a28a05b08141c44f7ba04a08047bd869716e1409e32d8ffd8afa1a1a77fc27304f22c8c1608b7291df2ebc2578bb886870264336834291cf08ec15d4739a04a18be10083cc86870aec15c803501ce3c8205ec6410c6e19b405e83ad1ffa0eac1a18341067e1ce47a483b30c5e239c1399027071624aa473cf490c8218dc337866d205918be32086370cda18bc8138eff070e239a317c62f0c8219b4477892b071a0d7a39cc2bf0cda2b7404d82bb0572009401c823b0482035c07582df05ea0c0423c8ad915b62b7c5798aeb058e01b41328095095e299c38080b70ea211ec363873908ca0f9c572849315da040c1df80cea06309f41c24ffd9ffa40c4819c28d15c140c656c82c115be40be1498ae09ffb0ef41d683b31e92190431b866f0cda3ff4816c38707ba24aa7fecf490cde19b47fe892b0526)))) (q (q (ReplayFast.packedGroup 6 0x215683d8239162207a406d80691e52072c0898854a0f701e407c8fe901e241ec57d4f2980f23ca483e82011e5242140f4909f80d23e1a842c2eb05c22dca794c20103d203a407380690cda421483d8f51019e0bac1768f28a13b165429089769ea301a47a8509b94d20774547507b836202f407c80fd161e29a47ac907b161542160e781b1017a07a403480f1210a0a847c3508581e21ecc11c8b11040207a407480e100d2028c35b86b50eba1d8436c86c102e2033c29082eb08762eb23d9d05504722c44101820103d201a45db8b1516d603e404982eb210a033c35f86c30ebe1d7437586d90f660f445d18279170d421682a820316d6024c5888b15030e03a406d866d21362fac780847917be00dc1f884a50966072c5e58bf117f6073c02284431eb22a1c30b905305862e1a11ccb11018a080c10081e901d2039c07080db0cda0d9c11c8b53176e2c5482a8b6b1746024c1758273166a3e3484d908517d5426e07480e70cda12bc84cc60d17f5425e2ed8bea84732c44062820103d203a407380db00d219b411c905b16822bdc0c388031ff6424459c8343057a0afc01a8039039611e40e78b4b012a425c3b086b5014629b48308b3b07a20b9479f50978d821bb406783b5044142460628ffb10062c4457b818704022d0482d81e900d2024c1758f869ff700fc0208a6d03ba2a4a401c66d100508e611c8f85896a097479942399622080403482390e4e1d7c3538f85008642447fd8b00a1233e1402182390e4e1d7c3539055162201a48488af91ff703e47fd509585e62db2848c2390e561d7436181e900d201e404982eb2122033c07c8fe9212709e457d507b8bb6185c58b4f8584721cac3ae86c3040207a4034909304e641ec5918af501260bac7c2509384721cac3ae86c320aa08040f48b5b04ee024c591909180d20bac57f8f8581f2033a593c3d1063108e658882391f0a09dc07480db00d201e43368b2d1e0211e459583e307e21484593842ca0f741545ad827316353e1610083670472424482a907b1f09424607480e701c2036c3368baf210b11e401c826ea0f7024c58881e905d63e341408afe8473415458881b1017a08040f480950472176c5ae8af905e62d6c1398f8d163508e61b3907b01d2039c070866d04de183411c8b36a0f7025482a8b11040207a407480e70cda18345dc8b1716da0bac7c65043888610ba588cf4904062b4c1008abf04ba2c42467c59509b9097607480e72031031610182011e9207a40738069018a233c5588abf15a603e4177907304ba41ec06786c30eba1bf43d3c0e701b619b47a382651f922ada12ecf490402233c55f82ef156203e406286410c6e09741c580690cde0f7c55c83d10f4e4212467c079119e410c83ec0f91fd22bea821c0c504063d240f480e901b601a483e82ef1f6640dc0c38a8f162a07740938a690396023c0e7908d0e021d44821508d81ce036c3368f4704ca3f2457c4fb380d23ecc3a8870104ca005c0038854919f031410181e901ce036c034866d20fa0bbc467908d162a061c7d987510e023d1c1328fc916d53ece03486af0dba3eca467d07d05de03140f480e700d203e40788a6903ba41845478af9030604547a388cf02d9423683e82ef018a07a407480e700d219b484687590d8a1bfc1328013019e1834847c4b51e65423683e80c5211a421c84742a7854e09a2847c0c51e920804320863704ba0e2c101866f0d0215fc2bd8b170c2e16b449e508da0fa03147a482010c8218dc12e838b12220cd4491507d818a080410181e901b601a48148b01176e03e40c380810d4e1aac3af875d0daa1bbc0b68171022615f483e508b8c2a2c5a488c3b3122142265858f011611421e37886db03d2036c034818702da05c4089857920fb072c0e78222a0ef2be41668af48f6707a406d8069030e05b4110811320ed031606282011e9201a43378ab1157e03e4177907d07be41c41e89085077a1eca842cf491562080455f83d104062b4c83981e92107033c35f907f8ebe1c3418c507d9e92080c569907304022afc1778ab101f206c405e81e901d2039c06d80690cda41ec06786bf0ebe1acc83e8a65007e41fc81b8a8b024e072c0e780a5014611ec15f847506862b2455b847f0bb64206566861715a941fe7a4907d14ca00fc1018ad320e6080455f82ef156203e40f4806901ce41ec7c34f519ea21afa83ecf4904062b4c8398201157e0bbc55880f903d201a4073907b019e1afc3af86a703ba2a2c020818d010141ee049808f156e41e68308a64a0e719b425684b115923c0456340c58402039c06d80690cda0db48148b0101f2061c04086a70d521d7c3b086bf0daa1ad483980c505c60ba45b98b5d0686418415e82bf14ee00d40519077839e072a839c2011602061c07c8203176e07a4034866d20e62a7408a816f0a422eb47808baf012a41d625680cea0e7080458080f904062edc0f480e901b601a40ee812714ee072c04781cf019e12b425384b11fda2eba838cb7306da2ae2837c2f90c5d41b6387895c9ecb00740678f650d293dce3368b1d16b2026c7b9506b952a2dac834c12520cd41968328af2859b08ec166506780e6081c0bb506587422db2390c75d0e41418e09290008e631c6c3985061812e19b416782b8909b213430a8b56a0bf3fd4067505d8d82033a775c0cf09ba) (ReplayFast.packedGroup 6 0x33c02284cf20822f2a577cad915e2164c2be8aef02de044c08a8a8d00c20d740d1815a964329d40c380f9018a07a407380db00d219b43d986a70d561d7c3ae86d50dde1c44113822115562b7c1718311057e0b0415c8adc9557073c10481e9023607440e9816f0afa2e1c5438aab05c60c4415f8f3494eb0ec41b38209030e03e406281e901d20384034860715c22e8c048811b14ea2c84021822b0f661a9c3af86910daa00740b783e30a4210d45cb4a75818a2b84048818701f207a407480db00d20b3453a8b5b04423d7c17486f1019e1d6425384ad09621ae47f68b988f6701a47d4420f8472061c07c80c503d201a43d990591e5241ec5718b730236413c81f86d5039e074c3af858714ee1a9c041820f00862c8a83dc1e90f6641640c380f905de3eca82cc7b302ce03141058239030e03e40f480e700d22b6c5a0811b209e41ec81f86d914da073c0e8875d15261c5c79a908716720bac475c3a107811ece0b380c5041608e40c380f903d2039c03487b315b62d04048811b06d62cfc83d8a6d20fa073c0e88a931e6a0afc8438b3905d60e844759059041e207c58c81a3008608b45a782a90e0e1c143ae87610d561b64376808302de14d411348eb818a2b6c5a08b3907422a4c59f866f0ce20f7c16b835d06aa23aa843c2bf00d241841688b3b16320b940218311010229e4388507da0f629b40628adb0472061c07c81e901ce036c33682211f721bc41dd83a10eb22ce438982b920c20afc1888b3aa0f7031456d80910472061c07c81e901ce036c33681d304423ee437883a10eb22ce435c82b9057e00fc051505983d2039c8308b3907423ee40e88a93065e3cd27dcc11b01223ee40df47b3818a061c07c81e901d2039c07080690cde0db45718b8f0d9a024408d87b3039e078c82c822107be1bbc37890610eba1d645ae86990d561b6436282e902de033c83d8083003a10941f1907ca0f7010c1428b228f6703141b68ae301221b3407c816703d2035406d80690b0e41ec5d99087007a00fc021804514ee2c8c5d480b3016a083c15f848d20e22ebc17184a31e7d08e60c380f902ce03140f480d501b601a41e7823906ce0f143d9836d15c6024482c85870d9a41ec5d99087007a00fc021804514ee2c8c5d480b5041e12348388baf05c6128c7c18086a10f0314571811b0122061c07c80e901c2036c034866d01061a9c3af8691003a0f8c23c8baf07d241f621a8baca0f7161c0628ae3023602440b3820b030e03e407480db00d219b483e80830d4e1d7c348801d07c611e42c18baf0b1e41ea83ec0d501b600f401f804514ee416c5d4507b818a2b8c04880f903d201a404186a70d561d7c3ae86910dde007411183e720f62ea2366c0e701b619b4114822f0d99161e0b380c5041641f45d985871752113c5da8fe58b3e160a2c3c0c515c6046c04881670416061c07c81e901d20354034858702de1b543af86b30dd641ec111858f09d611ec2498fe514ed41ee06a80db03a2074c54e8a7700b6416e24980b48b0f03a407085830b3e2ed428e8587175941660628367078a0db4571811b02ce082c0c380f903d203a40708069039e416c11186ef0eba1aac36c905902de160c83e8bb30b3e2ed428e844f20f541f607480e1088e113483dcbad0b0e2ea282dc0c506ce0f140b38b11041541660c380f9206f01a40434fb98dc61d8437682231623163c2c147b3879e08e41b383c5076e2d0211cc18701f203140f4806904720ec456d8091209e1b5436d875f0eb21a9c36287b3019e2c4458c8fa980860202588c0f901aa036c0348081007a00fc536820f01662cec1689016909b00fc58847b390062d4c1048b4107a2213459d43b18762061c07c80c503d203a4073866d1f660bc43068af2876307a479483b1030e03e4034904f0daa1d7c35387b314e200fc0404f29830e03e41718fb28f6701a40c381e9209e1b543af86a701f203a4073866d0f663ecc04082f10086183442a4b1183a6028a42acb6d059a2cda3d9c18703d203e41748fb2847308e406281e3076301a40c381e90762413c36a875f0d4e061c07c81e901d2039c034866d1f66020417182e905e2010c7b990611f510ec60c380f9018a07a40738fb305c60ba456f906115b908e606281e3039e061c07c816703d203a406d80690cda2b6c048811b209e1b5436d86d90ebe1d643ae86a70d8a1b940df81c104722d2c78084751eb212345a48b4d168a111c0228082847302440f486410c6e15b45a9820907162d0438783b108be033a062c1e901d2039c06d86410c6e19b47a482010406031458882390f660e2c82d8b4116a62bdc7fd909116720d0c15e82bf006a00e40e58479039e2d2c04a885507a2244459d908720c21d6453686b9014521560c38ffb20b6088481f86f120b21d6454986b903ba028c53647b39622080c82a87b30fc63e1442a47e38cde024c047809515f229bc5b18ff31eb214842d68b670b2a1f8a42ad05504722c4410081e900d221545ae8af901f2061c81b80cf0d863ca43ae80051f7140de82a80e901ce19b41798fa98c1a2db2794cb1120aa2be40c380f91ea1215658882011e9207a406d806920f6215481b818715fe2c0484d8a8f05d600fc09380cf03961afc0e7875f0d66028c161909290ab41ec11c8b11040207a40348855000a40a40b682eb1f51)) (q (ReplayFast.packedGroup 6 0x10f237fc07b040a03143408ae28dd301ec102884d096a03140f480930dfe2b6c5718ad715be0f44374484d896a10d406281e901d2036c034866d109a02f456d890f1f262b7480580cf0bb63c0423c86c311c22ba41f183f10eba2b943959042921f03140f480e901ce038406d80690cda0af483080390452299c04786bb0b9e10dc574484d896a10d403d81e901ce038406d80690cda024406786bf0d861d7c3ae86a70dfa1bfc4268af715f241dc15e87b3006a42340bf836702f1213625a843503d201a404880cf0dfe1afc3af86b300f60814340809101ce036c3368b5d0572418415f884d14ed1c5e3408b5c8dff12d421a81e900d2024406786c30eba1bf439586c10ec21cd435f875f0d6601ec10280e901b619b437f8f0108ea11e423d83e30e2e0fc42668f59121e2aac5488a7d03a63fb2555c091168a29b402281d301492a46034892b8b9e3f12487c06915ee2c2458287a78b9e410a38bc0db01d219b403d8205096a07a40348091019e1b043b087350dfe11e41f18f010d861d74395871715ee2c3c58484471f951c5e03d866d01b603a410284b503d201a404880cf0d821d8439a86ff08ea11ec78086bf0ebe1cf43408bb3175a165422384d68dff024425a866d0d022ebc2b685db130211a42ffc3a30cf617fa1b7c36f06d30da431643c18cda0f0458046d58bb6260221ac07b040a023406280e70cda03e407d80f101fa2b5c5808b15162e2bec5348b0f20c23d6457c83c196160e842ed856d130101ee046807b018a07a407380db00d219b45578ab515a6024421a907307822adc15e803904ba2b5417886d50d7603ec078907915711b5607480e10b9e10f456346bb9eaa099a1e0c07b01d2039c33683c10c1a2b521e0c07b156a0ba40468ad320e60314557809103d201a433683c1159215b42ed89810cf60e8c55880f9019e1b043b0873508d217fe1f583ed0c590f060628aaf012207a407480db00d219b47808479158e0f8c1f885cf1586110c217872b0eba1b0c06780f91561023603d820704122afc558808d157a0f441498ab8811b01ec1038ab5086a0314557809104122afc1778ab101f2190431b838b03d203a407380690cda023413385ff0c1a2ae456a85cf158e3c0456484af019e1afc360875f0ec21acc38283c1156e0e842ed82ae8bff03145578091157e07a4337830b07be1f1c12e8ad50bfe1ba221ac0e701b619b4114822f057a2ada046c06900f6081c1048abf018a2abc55a8ab101f2023417786f90ebe1c3421a831920e110d6103807b156203e40628aaf01222ad41048abf05de07a403487010ea21b1c06786fd0eba1c1c35d83c1156e08bc1d082af0c06185456a43c1818a081c5578091156203e407380db0cda0ae483082bf109a2992046c09105de07a407480e701b619b43d387010df21bf43a8875f0eba1b1c3868717019e0f041d08ab7057a0ae401c82bf08f20c445648ab9095e128c840407b83d2039c03486410c6e059c04686d5086a01ec1d682ef06da0e2c487892b01e22a4437f908d14d21bf4830875d15f21c5c4754a91875a059c062820a94eb1a045b6492b875a059c062820b03d20db4177890f012201a437f908d0e021d4436380cf2116244633684af0966422237fc36d121e0eb4337866d07be0ec437f892a921f031456b407b80f6023458047158bb62d72374c2f100d203ec841407b811a1ba458a80c515ae01ec07480e70cda2bfc1ec87150c1a2c5a464c2bd15f11c562fd80c6886b023406287150dd210d456b46e984122c0221ac08d0e2a2c541e78b0100f71b5404683c506ce01ec17182e915f62be419583c680f701a408d88c9161615b4256809103d203a40708079211a1c043a886c70d421b7437480cf209e05cc0e08fe900f614840e78b09152208ac21a83e3003923260f480e901ce036c3368f0108f22c2401c8521057a05cc57c86db05d223247a347158daa02340b380c500d2190431b83ad05de0db41c589110e1e1c5456b80910dfe1e8c5c380fb03d203a4073890f04d21c043a886c7019e180c80c8bfa921f03a4073866d0bfa42623d1c29317451bfe1b682ef02ce07a40348079121e1e8c37f904e924708bc1d082bf0551243e04889231612243c7f28b0e8dff1b6c3ac86ff2119243e0f4806901fa12944874923812207a4034866d1e022c2c2c1845f0b3e2c3c07e890f819e1b0c3ae86fd21191c561b68911076615fc48746d5811a2bda34dc3b7121d181e1db89108763248c1de8954847315fc4a9420f8d022d02046c239041e0ec438a808d06ce181c59f408d8e2a08e410783b104122d4c401869b011a031456d818701f207a40738069209e40fc36a86db03a61d7c3ac8a6d0dd61b148308227019e2ce42ca82ed169a185c5ab4715841e03a4073866d0c1a031a1d8c209030e03e40348a7507621bbc378875d0eb21aac36c87130102061c0f48069000a05bc07480e10e2a2e1c290843b16f51c5607c8aaa876329d4104818701f207a403482270442073c1d886d50ebe1a9c3868081007a00fc0228aab170e165438a4aab85c60c6238ac0d501b629c45bb905b17010ec60f480f9030e08840e78227164219bc1d88367078a29d41f08209018a035406d806915de024408d81d3155605bc38887150afa1d743a88b87150e2cd435586c705c6017405a8081010e) (q (ReplayFast.packedGroup 6 0x128c048866d01360ae44668327170d220e048807b0ce219b41d08b6b013640c418082b9215a0af45a98beb045208ec1778b350086220c5f884bd2161220e034866d01fa128c06786c10c1a1d842638695202a2f7a19cc0732152220c843830700f60f241be856d2166027426180ed06723dfa441c6130ada01cc85490b50ce219b4859809d098611d423c847b07c60fc424f809f11060b7c183907d04e1220e338866d0ada42cc04e84c308ea11e41f8849f07c611ec039807b01da041c055888317660df47bf4883836e111c83e82a5110542ce5d78307216542d630990b489cf139c07650b580e601ec338866d216a02742618475215a11e45ae83f1060e0df424f80ed020e3dfa85acb63175e0bfc859c37d173142a62b683a12152419418090ad215542c60768617215f042416e50ad813619b418082bd0072130c23c50ab8cda2f4c263860ca1530e840dd90438c2612c42b6809100f619c43368371013a130c23a847908f600e41f183f1093e027c821907d01820c0415e507d81223da607e84471ed1410e33682df05ca03b415e810716b10dc6034866d16162d8c5f280f9013640c418082bd088e2d2c11d82ef165a0316067804320f901ee062837101f603c407e807b15be299c5768f590c2e410a853cbfb0a422b52852cb5d214729d45b5502b950e3d645f84b2195123d645f94b058d022faa138cbb7176629dc2b68b2081832dac5378b670ada3d645b1407b86e203ec07c807b15f603047a68afe81830dc407c80f114d203f45878f59161601ec82a8af904ba2c5c2ed866d160203041d083e713022c1422d849312d903061b880f901e229a407e8b0f1eb22c2c03d905515f2097458b85db01f62bec06080c51f262c041e083a1162a081c558811b205609c457a502b80d2010c116902b055d428656a8bb902360e840e2509997c22c2457784a903a6259284bcf4d16b5425682a8b5aa1271a0484b46c98d92033a848c3a10cf7176c2b7867b055d422e569856d1591422684482eb05da40645dc5089a0aa2d7480c8fca9f733f2c7dc4f318cda3cc2843c66d175a2edc780856d175d41967f9856d16d53ee65ae82ed17713d7e23c8fb907e22ea278fcf931ebe071408d8f1e9ebf41941d08f5ea103033c83ec6bf0ebe1a9c042507b88f611d283ccaf903a22a5283bc4470306020a839c18302dd41ae034818702dd0dc603d827d06e1416e0348fbca0b301a401e80848cf719f433d50538a422b22821c07b20aa0314820c0bd20162bca7f6ca7f151215b47f3c5db08d13f961cf862c9fb70ebc1104fcb85d642527dec0cf1f731afc3af86a700d23ed6022844301093ea623c8b629dd716547754f8f962213727c2cf4d17453cce53c874092230bac1d080190036071423082ae86e30dc403d828116e10dc612e83708b0f01a47ed43718b0e2c5c03480c500f6161c006905515562c047c981e91e662be42ed8911019e1b0c3ae872b122203a406d80690cda17f45858f0108f22c241f183f1085e110c582436b86e20dac3164f33817a3ccc57c4f5f8d022daa799c3a10cfa3cca7aacf0117d53cce3368667131919ee11b82350c590e8e33d83a30c592dde29087ee8f7f061c81f458780f6415433786710f7e097400683df1556161c13b82d69637061c8274aef9fce2f842558bec8b0f031403d90551f2607a4034858702fe061c0c68b1b16ee3d7c1608aee96ef41ac55b4b1b976e081c55f4587818a01ec82a8f9303d201a47998b771636081c04f803f03c63d541618f5f15c62afc2c381d320a53d7e1e88a9111263cfc3018af29eab0314103807b20aa07a456e8b5d156e074c1e8811b1f720ef481f4f3380d2010c04086ab0eba1c4418a8b2705822d7258dc07b20aa03140f480d516ee081c7998ab316462b645358f8f16360e847dc4f3384ee01ea797c6bf019d2bbe03d8aef040e2dde59a827317452c867ac8bae95df061c559827315792b0e003808495230f441d088a88f7f3e14062807b20aa3e4c0f4806904ba003455580cf15221afc3af870d164e1efa555d08505ca2d72548c0cf11ae1afc3af870d164e2d741608b22921f08bc35d48c98cda12b42588fb4909b039c06d866d045208bc46446e9888e1372366c3a112f901ee07480e70cda183403d44358cda12b42588baf1e022eb2046c32b057101ee03d8205011a083e10782f105e62d02107cb5705de2ee2046c43500f6081404680c503d203a407380db00d219bc336820f16ae2bcc58b8bb917f63ccc04880cf0d861d7437e86cd16da0af401c822908f22fb42b6826506ce181c1d8833507bd1b360628af3012207a40348f33019e1b043b087050dc603a406a80db0cda0e8411782a9057e3cbc0df81c3003200142b68bed1e0211d423c8be108f60fc47fc8bcf1512110c7ac8f6917e5083e21a807b040a0234062866d041e2d4c5db8af10d9a2dac1d086e9095e12cc37fcfbd17d51ba63668b6b045e0314578809103d203a406d80690cda033c36086c30ec21d74382872b055e176c5f58f0108f22f7c1f183f10b9e410c5e546cd818a2bc404881e901d2039c07080db00d219b415e8039045211e45f584af0d76173c21b8bde841f10d403d82050dd21bfc107884d040a1a04366484d896a07a40348091040a1aec2e7868101d2039c07080db0cda2eb45ae82bd0072) (ReplayFast.packedGroup 6 0x29d419c905520ca2d7418183cd079242d41b38381079e2adc57c811b0a421efc3f781b70c0a25e219cc0290e0e29d40dc809d211e07dc048866d06722ee407582df05fe0bd423c908716822dcc1f885cf01f6410c5d44bb9867200a43838a75037201ec85a8bb9041e0b9c17883c916763f8e1ec8b3e977319b404e82bd007211dc23d8479096e0ae415f8f01211e07dc04880690cde19c406786bf0ebe1acc85990b120c2188a53ac1b317710ce6383866d03723c04014908f03ee02440348b6d16722d741788339216a3f8c53a433980522db459c82f120ca06e404e866d01d611d423c847b07c60fc483e833894eb1b6403d83cd06ce3e2c55b837d16b51c1e0dc870701d60b7c53a82f5217203ec07e856b8ad63d645c050b9805219b40dc8f01013a11e41f8908f03ee024403480cf0d7e1d7c35386811f6b01a45f08fb5179d29d60148a748e0f06e401490b50e0e415453a50b78b9618b285ac09d00f619b407780fb01e203f406082bd005a03b425b8b8120c22a0a383c029075a083c0dc908f03ee024403480cf0d7e1d7c35986810e0d42ce01f80a6a1632a0c5368a7d088e3dbe2e785868e0f0274048807b0cda2db415c82bd057e00e411d8477166e11ec7b78043014e2a220dcc56d037242c42b68029037906e6014856d17da06e45b182ed211e07dc04880690e0e033c840c0f916151c1e014856d17da06e45b182ed03ee01ec03486c30eba1b6437e81bd175e0f341b3836f21022d2a0dcc0290ada2fb484781f7012242cc0dc8706a16703ec0788b7d20c229fa858d025175d42ae2e685c70c5942061c0908b16362c2a383c0690cda026c81882bd169600b401c822905e21aec21b831286df01a47a341bd8d022fb20dcc0e501be00a42b68bed211e07dc048807b00d219b481882bd169600d4114823b05e22cb406780430d7e1b0c3af875d0d4e1bf4040826502fe0d9c0ba83cd21160db45d74029812201ec034866d005206f40dc809d1e02130c856847917be2dac1f88bcb008a110c1b78bf11eb22a1c07884e705be0bec1828b8716a60b0c11782a9010a29e438344e7813a130c3368479005e139a1b7c09100d203f4252901905be0c1c5db81f5210106e630981bd17d615bc014809100d22fc407e84a303720b7c182830706022d4c5db8b6b045e07d406786c10d861d843ae87050dfa0abc7a385dd06dd06e60dc90189eff128c03483e91efd3f360348f7f888e10ba0dcc1bd17d62fc406f80d9098e2f7c1f4844721562edc0dc8b6b1efe3f347cb507f9e8e41fc37c4f7f80f60f2422381bd17d603f4014809100d23dfc1708b871fef0f645d14f7f89463fda0dcc07b079a0d9c1e48bf101fa0244034866d20620af45a9822904762cd402180850d4e1d7c348801d03723dfa855c1bd098e2f7c22380d901be128c07e8029012201a40fa8ac316d60bac7fbc0cf0d7e1b043af87610e7a1c1426c847b08ba11f423f82ad17962a1c7dec2bf1fed2b0e034866d20620af45a9823b05de031459a41bd8c2606f22b5c0fb01e229c219cc56d03ee024403480c11fe62d7c078803f096242c20dec1bd060e0b7c07580dd0ada19b419c9087175e2ecc23a847908f60f8c83e4339837a0c1417d82df01d603742b5856d03ee00a404880690cda0ce45618f0108ea11e423d83e307e242ac5c08bd7178a03ec2588fbca163110c84050ab83ee024403480fd094e41f40678bbd0d7e1134854c75f0e7a1362821c4430b0d2b0e0348be5169603f4253822f019e1aec36086c30ec21d7438286fd055e09942db836e867306f418080e30ada07dc19c41bd8cda06f4441c4bd0c1906f60de9018886b0c941ec869e837b00a40de856d0cde131c2618bd32166422c290857b0b5a25da0dec613215206f417590430ada07dc014809100d219b48458be5023603f425380cf0d7e1b043af87610d4e1cf43718705037e18345f280fd01be03642638bd3088e2b0c44182a8837b15b40fb80910cda06f421a809d098600bc23c50438ada00a403d867100e6410c25e86172156139c5b18b7d216203b404b8a7f05b20b0c3cc50b196fa2d8c1d6866f0ce2042458583df215f29fc16c8a9185862a42273c66d013a139c23a50ab8ce219b404d82b9057a03b411d90aea08701cc014843505d642a4336860d012215b45f280fd03ee01a425380cf0d821d8438286e30d7e1d7c39e86a700e601ec06f80d9098e2f4c2238ac30552220c0df8113000a3ea60418f6982fe05da561c0691585220e0e78671057e220c05980b900be1262441cbe5094e29fc050857b09ad10d62b681f7012206f48568339a0863fca0decbe5094e0dc48554029837606dc0de8339086a00a4071830711062eda014cad300f600a45db83cd07920d9c1e787bf162900a633683a111062dac0168029057910d60db81bb012201a47d48f69099a42c416f82fb060e0c041388b5d086a2dcc078803f0586417c0515015805e03b27b4cfa9012219c43369015013a130c23a847908f60f8c1f8849f013e42c416f830704e23da484350b1a02a42a62619018a02b3ea42b68339037a06dc03d908b175e0c1c1e683c906ce0f3c3df8b0a9f5315b433683a1215200b4014802f01c6039415e8fa8867306f40dd80730672220c5db83071f9b0df45d14f7f97e202442518f7f16d60ba47e64f7f97e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf435383a1005201ec3368b2b088e21cc23d845d08fe41643e082ad0b1a0afc06c84c9016e2a22595c07b0b1a2c4625d84c917e521ce2238b1109ad093e0148b2b049d139e04e866d098211e41f8807b08b20eb40d8866f1fe62d7c25984a508862db45b38f5909ce29bc0f182fb15f20f7c0e98b5907a221ca595c07b1ed9093e014807b0b0e41ec7e982f303ea00a4048807b00d2033c35f875f0e7a093c82a90b50def415413484bb16ce111c7c7426980f61632127cfd3005201ec85d8269049e171e4698bd2849f00a40fa809104e215bc127427180f6234c5a4424f85e601a4067807b1e4a026c03d866d05720af415f82290476234c361875d0dfa1afc3af86f705e601a45958043049e099c132833d215509a604d82f3012207d403480cf0d861d7437e86bf0ebe1a9c03d866d083e09c45a5831304ce09a4114800706ce0db415e80811592038c2e34271812201a4067807b07d209c47928a6b81361b043b086950d7e1d7c37b86a7012201a433682b9057a0afc0128035045208ec58c8043003a02041278085022e05fc1a8844908862a4c5a78f2b168909c604d806900f619b42e7858d01d60af411486ba836b026c0488069019e00a403d866d05ea0b342e682b9057a0afc11481b511a62f4c36087610d2a1afc3af86b3012201a45958a7d008609c20dac09100d2033c36087610d2a1afc3af86b314d6010c85e8b4b14da0fa40da50bd80d22f2a535c6c10ec21a5435f875f0d6602440348b2d14d60fa401f81b5836a028a85dc2f3012207d403480cf0d861d74395807b16c62ce484890b591a62d82848c07b0b9e3dfc5b39087897616327e9c0290b0e01ec7e9907b91a62bba7e9cb6d013640c41d6820f03ea024403d8069019e1afc3af86a71fa6234c5f04fd380f63f4c224844717ee2fcc830c4bb0b3e16227e9c09b00f601a43368085007e010c2c68a89166e03ac7e948558d861d7437e86bf0ebe1a9c5b6809b20622d5c1d6820f00f601a4336885505ea08ac3d982bd04ca05fc016803506ce0db40ba8ad4a0570db47d95023895612943098be49fef0b941778b3a9f0b19b45d3c3010c19161e03d83388ad7184c1b84339899216320dcc11b06da1fba014c66d005206e419c8f0117be161c5d387a3176e15ac383cbfb0e0e0bb4259809100d208bc5e5c5cf0d751e8e5d3809103ea0e843d14ba781e203f481547a397f60bb43368f0117be12cc04e8069019e1afc3af86b30f462e1c3dd8bf11eb212dc3d38a868f7719bc33884cd0c451e8e3368f010f462fec5ef84b305da01a406786bf0ebe1a9c361875d0e561bf413e8bfb05da2f7c259807b00d22d4c11785cf04d61eec217836706da002456980830b8f05fc0bd4587805206e45fd866d06723c045ef84b3013a02445b5903116a60bc42e78ba70b8e2edc0fa8586974f06e45b5833901f642d417a8b868b0f1e8c3368f010b0e2f7a3d1c66d1e022f7c221844717963b745f8433983720ce407d87a3170d2c862e789888b9b0bd4830433983722fac19c85cd176d1c1e5a98f850019173601481b9018e01ec17c8ff70791171e048807b00d219b404d903105fe2d4c15e83cd05e208a41b382650e021d4436380cf0ad707ac58a4339805206e45fd84af012201a40fa82f3019e1b043b08705067241548488b6a867300a40dc8bfb095e02440fa806905e6033c36087610e0a2d4c19c8b6b0bb60e8411782ae867306e45a9802917f612bc04881f500d20bcc067856f06720da45c3445b8bb218b21b4c09b05e6033c361875d0dfa19b446b82bf057608a435d82650b9a171c1b4433981361b043b086950d7e1d7c35981b9012201a433682f520c20ae415e8a87057e08a401f8271a166028c22d81b5836a00720dcc02900f606e42b58ba7067203e407880fd04e20c0c832800c86730ce401481b90ad62e9c53a82ed013a423c0fb809100d219b406786bf0d861d7c3ae86b30e7a1cac811800d16e6421c3838bb3164209c23d3c2c30f4d408e014908f012207dc19c81b90ad62e9c53a82ed00d2033c361875d0e561afc3af873d00f60bdc5dc90bb17663d345ce4ba78d020a045d34b21858612dc3d3d07b216515ae19c81b900522c8485e87a701f603c407e827105f215aa3d3c02903720ce459090bd013a19b4075847907e20f8c16f908f03ee024403480cf0d861d743959023005229d4034908716821e9c5d450bd85360eb4184868112f12c860dc807b164203e407d80fd0ad641965dc8b0e96430ce40148b210cda06e47809065217a423c04881f714ea0bb403480cf0d861d7437e892b018e2d0285ec0c717594196014908f012207dc19c8b2114ea0bb403480cf0d861d7437e872b0d7e1d7c39e866d03723c0403d8bb920ca42ee3368f0100f61c1c85ccbad07920f645cb5065a0ca2f5a858c07b1fc72d047f183c8a0fb0d9c1e64bb9813a19b45dc506585da01ec0348b4d176608bc2e783cd06ce09aa590c02903720ce40fb809107421a04590504387e24056083849e9643405407880fd164140565ab822f05d619b4780809d211e01a406786bf0d821d7c3b086a70e0a0aa44bc8b8b1f6a0b0c1f88a89091a11da5dcc4b7021e405423c470780d2111c383497985262e9a383c09d0cda15fc2bd842d09ae0f8c23d8476867319b40dc8029211e07dc048807b0e0e) (ReplayFast.packedGroup 6 0x2c1658286cca1231b043b0873500520244848885487db0bd41f64a6380d2033c35f875f0d4e021400386ba87db19b404d83eb85720cc407643a3837600a404880690cda037c07584a114c62edc5d681f71e02131c5d7820f14ea033c35f86c10ebe1d8435986e30e6a41f4004801907d60fb40e2909707462d7284bc66d0b9a0ae453b82bf08fe029a83ecfe708c62d7423f85cd14ed298e25081bb00520244034866d03ea298c10780cf0d821d8439a8a7d1e023c7c83e9091160b3f9c58250918d022fac5b584630b9a11fc543507d837601a40148a6314fa03941f184389e3f1b043b087050dc607d40488f3110aa244478f507996a61a045ab4f1f8d821d8439a86e303ea128406c80df00520244798885508c60e8423d847d08fe070c5e78a89039e017c05a4a7d97be1a045f04a6383ea128407580df012219b426184c717a62d2417780cf0d7e1b043af87610d661b8c38287350856118c004891112472d842e682b914fa0afc053442b85de036406f809108f611f423f8bbd14fa173402f8b61124602da0ddc09100d2129422381bb0c2a083c2158bb703ee033c35f86c30ebe1d7439e872b09ba15f4531442b8376185410784a5012201a40fa842b019d28067f3847f16721734536442b80d2129422386150d861d743958a630d821d8437186bf0ebe1cf435381f50cda1b34215809d08ea11ec26c442b899a19bc2d68447094a10ac7e685cf16a6233c57b46cd899a19bc2d6802917f62c5c42a85950d9910ae014809100d2002400c83e90856020c0e08b0b042e2802531c41f085a10c41f183e912d60c4c5f641bb888e1294048806903762edc5a081f70c2a29d410785cf019e1afc361875f0eba1cf439584dd0afa10c20ddc447094a107c266830b012201a40fa8615041e132c06786bf0d821d7c3b086a70dc641e478f80e5005206c403d80690c8218dc0dd817d02ee0e140bf8197010607840218a629e3f02440fa8069019e1b043b086e301d6037c01481b10cda3c7c8538ac3057a148411490bd156941e6361875d0e561b043b086e30d7e1d7c39e86a703ea037c22384a500520244034866d085a10c41f18009003211dc04181c5038211ec1d084d710aa085c2e78af68ad701a436086c30ec21d74371872b036a10b211ac0e50c8218dc0dd817d02ee067c1c241bb83ea03ac06f80910cda00d40898125057a07140e083a120f106d60fa8029012200641f481c5074215aa014c07b005208d40da80ef01f203ec07880fd16022bec53482f90792025c58783d9097606ea83dca751efb0c1c03d8f7ca0cb033c7d1816e9fc719b47a9c3070c1906d6014807b036a16325f3c1b103d63cf4580898987020f324b6c2f920c925ae336869f813a11e20ddc69f01d906d611a8029098a13240da8bad018e01ec07582350052131485c81b5846a00a426484bb036a2ecc063807b01d608d401484bb036a2ecc1e483d9173906d601484c9097619bc338862304fa08d401481b5098203ac03d81bb12d62ebc1e483d9173125ae01484c9046a29d4075807b0cda176c4c485cf1fc506ee11a8029099229d40da82ed09821284075809100f601a40dd80cf0d861d7439586fd216208bc2e78f7f04d641f45d741b58052132425d866f0ce206d431146b585ce0bc459d41b5846a06d482a909716b906d611a8029099229d426084bb094203ac06f809100f601a435a896d12d606d42e68b3905e242447ce8f94836b06d40f58a6892d719c404f847f093625aa4b6c66d16c62ebc7a982b892d719b44b685fd12d51ad611a8029094203ac048807b037606dc5f386b5036a17345ae83c907b22d6a0dac2350052132453a84c1094229bc0da8a6c97cf08d401484c914ea13042508b63169606d617881b48d6b00fc23f80a50d6a1d8439f8872846b00a403d823501f22f9c4698b08a02b0db448cc5db12313e3e25d84c517ad2f9e11a80f901e203f4534809701f62bec79583a101de01ec5f38fd31f1e3d645874fd380ea0bdc0764be7805213045f34f8f8cda18545858b1715ee176c5904bc597ca2fcc2ed8bc49e572be42e68a689e4b2a0c2e68b6697cf08d407e80f101f600a425d8b1117ca2e0454185cd16ce0e842ed827d178919ee382867a978b19b45908b4c969f027433684c108f20fc41f18037005e01ec2c4847509c60bac048807b00d22d345e2822f008a110c04286a70ebe1a4437c801d1e8e045c08d836715522b340ba8197173908d6014807b1eda08d25a2c44d09ad2cae04e866d08f20fc401784750ce20bdc5dc901501d908d6014807b046a12842c6424f87a2257211ac24f05d607d4014809100f601a406786c10ec21c1411a8b2b0cf6171a595c235005201ec3dd858c8f8319b43e041b983ea02440dc47bb898a13245f04235805201ec11a858c8dd311242238be70b3e2f9211ac24f05d602440fa8069019e1b043b087050dd219ec11a85fb005212ec5f2827d0f75243e0348009010919ee1d082eb012219ea157c67d0c5908d6374841f049e0bac04881f500d2033c36087610e0a08d45a582378626243a11ac3a105d60244336856f0bb60abc4c48237046a42da3e0c3050c191ba612782eb012207d403480cf0d7e1d7c39e802900f61f045f684c90c2616245f2858f0dd11f0612782eb012207d403480cf0d821d8438286bf0ebe)) (q (ReplayFast.packedGroup 6 0xa433688550742260482d81c50d0219fc5e7812302422fcc76e81bd0bba18b243fc0910cda130c25e8be5176628045b343a387420e8a13cc1bb05ee01ec13c879f83ea2f9a2ffc58d134109e62ff81bb04f21e7c7a6826917451e7e2ff8a03037601ec17b83c904f21334014866f0cda15dc2d68a7d086a0cbc3f982a30f3d17fe13c81bb00f621fc2ff87c10daa2edc4698bac9e3f09ac5d746d5a0aa00a403d858d0d9b19b45ef8b6b17f63c041d086d517d517fe048806904f206ec17b887f2112033c36087610e6a4154014866d0c2a1b345ae8a75175a3c042ff8bae90ff09e40dd90550052024403d806910fe18547dc80cf0d821d8439a8eff16ba29d45828b2b175d3bfe36087610e6a06ec82a807b157b16343d1c02901222fec5b587a3160a2faa43fc27903764154014809100d219b430a8fb9019e1b043b087350d9a2d7453a8b05175e02747af46cd8aee1a04366427983760bdc82a807b04f20eb41e68f4d17ce0d9c1c0887f13de2af40d94b09958e2c6c5844abd812201a45ad82ed019e1b0c3ae86d9157a413c0c38afe93df131c5cb487f84f206ec03d82f7079a0e041e483cf075a2f9c7a690550052024403489ef036621fc38384c114060bb406786bf0d821d7c3b086eb0e6a160c2c78b0516162b240c38226960b0fa47f34173885a00641f481731591280e0dd8f4d21291c1e3838b6a90ff111c014809100d215dc43f82ed019e1b0c3ae872b1f4a19b458249ef84f206ec7a684c9174609e40dd807b05ee0f341c084c9099a19bc2d683ad17ce4154014809100d219b443f89ef019e29f41528a030afa27c253ec97d14cb15f44ba49ef898609e40dd807b05ee0f341c083ad17ce01a4361875d0db227bc5858ac9030e046c290816e93df1b0c3ae872b0d821d8439a86bf0ebe1a9c2238279037601ec17b83cd07020f2406c80df0052024403483e9085a118c290847b08fe4164532832f016d21fe266866f0b5a2be455b85950a4227ba13cc27910fe07d44d084c5175921fe13c81bb20aa21fc7dc8029012201a433680cf0d821d8439a8a7d16ba2eb453a8f01098a2ebc5db85ff8bb641f42ff898094fb06ec82a887f1f72024403480cf04f200a43368f1f0d0229f45edc3a1130217f44bf4a7d96d613145b04279837629f40fa827894fb06ec82a887f1f7200a40488069019e29f436087610e6a2f6c5db8a7509822ebc1f4907c97b706ec82a887f1f72024403480cf0d821d8437186bf0ebe1a9c53e844700521bdc1d08bbd838a001404246f7a0aa2dac35f875f0e7a1bda53ec87f037629f413cc279171d2c164f885fd086129f60488069019e111c014885512c30e844b048558d02215243fc1bb20aa00a404880690cda132426184c7134221fc5d68b6117be2f4c500c3a105d60e8e4c080cf0bba19fc36087610dc60e8c0e249a183ea07dc5db487f812201a44d080cf10fe28041758b8e940306ec82a887f16b5268643f844709921afc3af873d09ba2e8c2618447171e24462be856a90ff09e40dd41b58d861d7439586c10ec21b8c7bf8fcd036a2eba38ac617173906ee0dd82f900f63bfa1f6c07b05f20f241ec8afe854f0a9c067426b8cda026c38a87f2837706ec135861f176509ae03d826b094216341f647ed894201ec2c4802903622bbc5eb8f591dba167c0f18bbd21322f6c227887e87db19b430a908f17f612cc2578f5514f909ae13581bb04d200a433680df01d612ec2608b111f1e2d345f285cf141225fc2ed83b32176268419782b884d7185483c81f5012201a40dd826b0c2a083c06780290cda0fb420f8f010fda24441d090931301244603b807b0d022fc45b5810f10e51fb60fa809100d2033c36087610e6a1c14371802917e62154798810f074208bc48884630f6e070c154847b0142073c15f80b915110fb6014807b14fa28042e787ed12fe0e8434083ed16d5280636087610dc607d4014809117f621541d081c512fe19fc09181210b9218b2135c1bb0c2a083c1358a7d0972248e5f8868117e509ae83c81f5012201a406786c30eba1bf407580df005219b449185cf12fe0e841de868116d63f24135492383ea024403480cf0d821d8437180290cda2fec5f98855096e06f41d08981038a177433f83a38246048431641bb83760e8c250826887470e8c5a081bb00f616340148091098a13242608bad14ea2ebc2e783e91efe41f4394890f8ec21cd21d1c3a3094a12a425186151e610e8e0dd807b07461632439c09b05ea03b2215c09d08e90e8e0fa81bb0052024403484c50992130410780cf0d7e1b043af87610e7a1cd41d18b4916962d5c1f48a0110e50e8e04881f500d2033c36087610e6a1c1435f875f0d66130426280eb01be00a433683a3088e1eec5e9842b08ce118c2ed800912450e8e04881f500d2033c36087610e6a1c1435f875f0d4e132426284c101ca00a41d18bd30856243c23143a3812207d403480cf0d821d8437186bf0ebe1a9c014807b07460e840e2897f0226001408d85cf01063da456a43a3812207d403480cf1ede21520ddc029012201a433681bb074642445828bb7175a07dc03b8f01175e18541078a75019e1b043b087351fa241f2848c66d094e128c37f4b05874606ec30a820f14fa19b4780809103ea01a406786c10ec21cd40149097160a424284bc0771fa1) (q (ReplayFast.packedGroup 6 0x130c26389a117a62f7c5d683a316c1001e00481b500f60c6c2ff8009036a0c6c014809100d219b40038bad16823c047c282e3175e2d7406786c10ec21834371873501ba035c46b82bf05860b0453b8b2300ba02dc059847b039e119c15181c2800f00242fd80290cda001c1d0898112fe16dc0b94007801206d4172831b1f0a2d840038077089a10dc1f78b5e863700a404880690cda037c07584c9098e26845a48bad05de033c35f86c30ebe1d7438686fd11ae0c6415f860705720d9c7a38b60836b17ec09080290cda2dec78084c71f0a2df45ac9057130217744bf81738cb2174a004c4cd024219bc33880090c4503165b9808797161a045c34009818a19b47a980c50f8201ec2ff80c5088e0484048807b00d219b40da9085019e1afc36086c30ebe1d843ae86a70dc61cac37e817307422d047a38085010e0d9c004817f0c1a10b4071816b02f62afa0dac121036a0c6c7fb82e316810c6e0da80c5088e19b45d38007812201a406786c30eba1bf436087610dc61afc3af870d0d4e00a459c8b5d010a001400381c504ca0ebc18c41b582422dcc5ac90ad0369031626681210cde19c4062862282e700a404880691779031606280eb00f613240b989a113123e5a0b9c4c30992031482a80eb088e0484014807b00d219b418d83c9079a0f3c1b3837b07020cb40b982e106fa27c4152897482e7111c090809100d2033c361875d0e561b640b9837d17460dc4829437d970e148455c432d883e2dac5b18ab707d23e2c29086df0e6210b218dc4c30992036406f8447024200a404880690636421406786bf0d821d7c3b086a70e7a1b8c82c84dd09b211ec1968beb176e11fc1d08a870386073c05a432d8d861d74395844700d224445d783e90afa10b218dc4c30992031482a8447024202440348b5d16d62d6417280cf0d7e15ac3af873d0afa1372062c4cd024219bc33880c50c4508d610786b506590316075812100f601a426480c5019207dc4d08b53170e0f241e683cf06ce06ec83f8b6a837703ac06f866d057a0ae411482bf1df5031626480eb0242024403d8069018a0f341b381bb16a62e1c17180cf1f8e08d20ddc12103760a6c18d836fa02e0ba459d431b837601ec07580c5079a0d9c1e483cf0986111c090809100d2033c361875d0e561bf418d837106de2d2a1b8c09100d2033c36087610e6a1afc3af873d088e00a41f48469200e0a8c53284dc863703ac0348b7d07d210b45b8852106fa2ae20ddc0eb00f603141e483cf0986037c2238121012201a433681bb057a0ae401a822904760afc11a837105c62c6402180850d561d74388831a86e303ac0728121012201ec0348b7d1ee60fa402180850d4e1d7c3938691085a00742908519022e2ae45c18a97033205da11ac66d01d6037c03d83c9079e06ec15c82bf00d2033c361875d0dfa3cfc03d80eb079a0d9c06f8fbb167506ee0348b5916720b8c84140c5899203ac06f8447005202440628bb7158625845b540c5898603ac06f844702420244034866d046a06ec15e823b036a2d045b98b2305c603120dac5fb099a0484014809100d23fdc1b880cf07d21b040da87610e6a11a413cc5b70bc108d626180d901be111c090809100d2421406786bf0ebe1cf426e84d9122211ec5d78b7308fe11f446b8a771f7a2ea20ddc4c3024200a4048807b00d22d645ae82e5019e1b042b587610a4214643718ab7046a2da2090c02900f619b40dd807520aa0bdc09084a104f21bdc80c879314ea12bc36a810f01da180c3f94793a11e00a403d86cd0e2f234c3f646f784f2128417b841f09561b545dc861715dd1b565958be484f3128425284a909461f04798412183760bdc03d879f04f206ec17b905500ea00a404881b100f601a433681210daa0f241e683cf06ce0e0438b90190366280417680cf0d861d7436c86f7021e2ee407680970fe6078c2ed87931616074c53f4a0180f62d9c57c8ab7021e061c08d80ed207e025c0e98a6e8e2f024403487070e2a0bb406786c30eba1b6437b84b916111bde0348b0f16362b3236ac12104f206ec17b905500ea00a403d81232032280436a86f70e2d28065d98a75021e2ee478f80ec8e2f1c5c5b641239f1e048c38a885510ff1a043664855976612e45d6471582462fcc25c8be08e0f2d9c25c8b60824712f42638bd6824309e40dd82f720aa00a403d8121079a3d341b381230e2a06cc50088550b1a1c1a091c121037601ec17b83cd07020d9c13c90550052024403481230366280442a8707097613045b38be505da21fa500c121037601ec17b83cd070209e482a8029012201a45668ab717720bb4564887f819e2c1448786c090ab0244336811b0a4227c430287ee82470244337866d099212f443f85ad16ce2b3453e811b0a4227c415287ee824309e40dd82f720aa00a4048807b00d2048430a8fb9019e1b043b0873502463bfc04880690376415417b8279024218547dc80cf00ea00a403d88550def0e843db868101da043c5f9412184f206ec82a809100d2048443f8fb9019e1bdc5d984bb176d1bde36087610e6a09e443f81bb20aa00a404886f70f4612ec2608b11160a2f9243fc4c9097a2fc2090c27903760bdc82a8029012201ec034887f1f72033c36087610e6a0484091cb5d176629d45dc8b05175d04860488069019e1b043b086e304f2) (ReplayFast.packedGroup 6 0x3fac5334587800e3eb22b5c52120e510ee04c8f37039a00ac093843b01d9139e29090731551119e020818301010c8600384c903fa130c25080df00f60c845758beb16963d240e68ac902260db45bb443b820e079a1f6cf6b0d4d0dc6003807b0cda2b8c5ae809906e10f5e003807b0cda2ba41b88b608763001c03d866d15d62d8c1b8cfc103990c8600380bd08ba0c820fec1f903fa2b4c7a48af08643025422380690243033c85486be805301a404a8f951efd001e00380f901f62bec014800701f20fb2014c00701f603e457d827d076201ec014800701f603c407e812106e203e4077866d087629dc53a80971eb22ebc2ed87f108ce12e4076832107ae268a233cb4114ea19b45d685cf141110ee01483b107420484336898112fe17f44bc43b1800e03ec07c8afb000e03c407c8f2a86e319b45c08bb317e62f6c79241218242185c003826b81f63f0a090c007001303f407d8b8105262e72003c121000e002406340c580d241fa004c009000e19b42508f52800f002409080290cde19b4062826b0246001c1d089810c060f7c58b832d87a22552003c00904d6423c003866d11de29d45db8f0109661fb2135c61304d50c162c68bb684d70314004800700f619b45d9826b17ae3c045f284ad139109ae00484a10f82001c25584b117ca2d3c5f841738c0e0ec2062c0090942001c090802900f60314847812302e606d425984af0e2e06ea134c3d1076106ee33686fe836b01ec32086370cde29d45b68bfb013640c42c4859f07be2c5c5fb83d103260ec44158395070905ce004908f000e19b45f98bf1096612bc3f68f0117c9048e7c48b8a818b002400d8b5d018a3fcc256858716d50316258902309ce2daa00dc4a11f09002609080090036031a05cc0690375006e00481211ef900260628007024200a4048807b00d219b41b8800920aa2aac06786c10ec21b8c382873502e606d41348123176629d45d68f01175e09ac2ed8fe708ce006400d847b03820aac0e782bf058629dc08480b88247048c5558371012219b41d089810f6e07140e18fdf002e045c0e782a9057e0b0c1608965060a1a042ed85c70d9909a60da8173000e0dc40488069018a048400490551556033c36087610e6a1afc3af86b3005219b41348bb314ea2c145d7809d1eb212dc3d38a7684d306d40b98371012201a406281210012415455580cf0d821d8439a87050dc600a403d83a10f6e07140e18019002e045c0e782a9057e0b0c1608fdf04d20c143408abc860b2ab45448b3700c215aa134c02907421edc04880d9097612dc3d18fed0d0202cc5568061166d06d6003800920aa00a40da812316c201d421d41b5836a00240b9807b20aa163485241b5801241540038b6716ba05cc5b68371012201a406281211556033c36087610e6a12ec34087a282e7001c1b8809100d20314090800920aa2aac06786c10ec21c14371866d060a05cc0da8883176506d6003802901220e843db81c50386005c08b81cf05520afc16182c10c262aa45418b310f82018406c80b282e70c1482a866d11062d9a004c00706e20314014809100d219b4004820f019e1afc36086c30ebe1d843ae86a70e1a1b8c38287350dfa09a40b981b517662eb453a8f01175e3f9c1f38ee3175106d601480070536048c1078371012219b41d08981038a005c15482c312ca06d4153c9fb16ad06d61b8809100520e840e2800502261ed403d80691e8e3f140408367036a05fc0ba90a082e709a40038173175a2154138c077087505ce1348009054e2d5c1388172854f09a41b8809100d2002410780cf0d7e1d7c38680c5005217fc19682a701c603ac35581b58cda17f40da89808d5710ec5f045ff84d200240148b6d1fe6116485d887e854f026c06786bf0ebe1c3433682a70d760d9c114860705760afc188432d81360314336832c84d30dc404880690012083c06786c30eba1bf436087610e0a1b8c35f875f0d4e0314090841f1fbe09a42ff83a1168224ac53a45ff8052024433689810f6e07140e1897f002e045c0e785fd05522ab47da82bf0586018c544856b821202ca134c009041e0dc4062809100d219b41348b4116ba29d404d85cf0d7610de11482bb057e235a134c12100123f7c1b8809100d2083c067843716ae2ce42b5826902e515ae07584b714d60fa45a54437805200241b8809100d2083c06786c30eba1bf435f875f0e1a031433684370136235c18c82bf0c0e0aec1b3822904c910de20f8b6d1faa173c1de897e865b0af419682b8874701a406786c30eba1bf435f875f0e1a40e21b8c1f503d62c02004c3710c26048484280c5000e00a432086370cde2d345d9822f03ea0e8400482c116620a341c283db0c0e25521b8c613018a001c3368b4d16ce2ecc177809b06020af415c81f5065b08a415f8008818b0484062832d018d0316090832d000e2e0406284bb04d10cb609080070c262e02003c007094a12a425190910b0e3cc218dc66d0f41001e26681210cde19c40038622836b0ecc18c41738d022d4a004c09100d2033c361875d0dfa00a479f826506ce181a003c00900f6001c18383cd02e61f041bd89ee82e704840b98fe300f60c1c1e68367012201a426484c716922f7c17181f7119a033c7e38b6082e72dec2638fe2800f00240908029012201a433681b5000e41543e08aab0992)))) (q (q (ReplayFast.packedGroup 6 0xa9e1538ad4862701a45b18ac9154a2fac04981830a42419217bcb7d16b2176c5c5423784de0484003820f05ee08dc0fe83d70052171a11bc12104de083c17b809900f607340938113006a3d2413583a30b1a09bc107812105ee02647a4826b00f6073401a8113024e0e8c20f8aef00d20c4c06786c30eba1b6423a826f0242083c17b8f490626026403d81cd022609ac20f8aef046e0c841a1837d857e0df2189c41f012a2fb45648beb062614843f2437d80d2235a190cb7d20e22ae41be80950fdd08de17b80991e9209ac03d81cd006a044c09383a3083e2bbc034832121461b540498236874719b407582bd0d550bde20f8aef000e2bcc5758adb05ee07bc56b42f78b9e02540038adf01f601a435d822b20662b62137c26f0f8209bc1eb826f00f61634090826f074602647a4807b04d60734093901906023fdc03482f716723fec55a8a9316a6024c0c188031f0d0bde090826f05ee0e8c04c8f4900f609ac0e6802b024e00dc7fb843d0d272b1c3498aa287473fdc003807b15d62b6c2c680071f0a2b7404a8adf01f607f457888c9074515a62b4862c85ef09bc3e0826f05ee3d241eb812104d6026403d81cd024e3fdc80c830106421b7e5a58ac9154a1a4e1b681831f650f5e003807b0b1a07f2190c3e9095602547fb809900f6073409381131e9201a406786bf0d821b0c3af87610eba1a9c34a86d90dfa0c841eb8475956a2a4c349907287af026403d81cd024e044c7a48069045e00740208a8b06da3d1a190c09900f607340938f49152a2adc1eb8b3885ef09bc0038aeb0f8204840038adf00f616340038adb20320c0456e822f0956025417280fb00d207f406786bf0d861d7c3ae870d0dfa0c641db826484df0484003807b00d219b406f80eb094212f426484c7001207f417b8f49039a00d409382bd07d609bc5e98ac71546025402081831f0d09be09080eb01be01ec17b81cd006a3d24072826f06410fae8428aab16b109be320863704de0a041c343b1801201a454a8ab716ce010483b432181d619b406f807b02420bdc0e68035057a049c0898f49000e13240fe84bd001212840348ff70762024c06786bf0ebe1a9c1908009169a2b3455483d783062352190c1211fee001c26481fd097a0024075866d01be01ec17b81cd006a0af47a48113024e0ec404986410c6e0e2c337832107be05ca17bc007099207f425e8009098e12840348adf15d62bb45788ae905ca025422380cf0d7e1d7c39e88cf15ad048600380bd00f601a4336861502422b8c18e8a75013207348148037024e2a740c182f701260bb42ed8baf1e0211e45d684a1096e13040048bb3176e111c0fd8ace85ef04841b882f516b9048630a807b0ce219b409083eb20aa0bdc21d83d70d9a133404e847508f2410c7e943eb8242001c03d866d0dbe0fac04e8f0108f22ba401b81cc87d71b7c30a820f024201ec1f5843b0b1a1bda303c06915aa2db45ab81f906da232c30346f785ea001c0fe86d50db606ee34081ba8db7026403d81cd024e044c7a48007017a01a404a84af0bb62ce454a8ab703060db40b686db0eb21b1406780f915f11b5600381fd013201ec0e6812702263d240348b6d17f6181c049908f0db61d6436286d5019d0fae003807b0cda2ba4366807701360bd41f546df824201ec2c686150242001c03d866d0dbe027423c80371e423eb236fc615083e083c0908007017a01ec577858708760bd485180932126026403d81cd02263d2400381fd15aa429c5ab836d0fde1b5607c8b168d9b001c820412184fa048235acab70f7e2be21ebc007017a01ec5768af31772402a090c0070242171c0fe80eb01be185405e807b0cda083c1eb87150d6a3d240e680350226049c15e87070bb61b347808bb917ad1b36355800909722f4a35acaed09722ba22e3c0eb01be001c05e807b0cda12ec58884c115da2f940e685db006a0af45b343d78c2a0484075807b07ae2ee449143d7800e07f430a820f01d6037c05e807b0cda0f5c7a481cd006a044c09382bd0d5603e48518b170bb62c2a1ebc4a101d6037c00380bd0cda2bcc56d8aeb201602542e682bd14ce08a407890bc824309f4003812107ae07f430a820f0b8d0f5e07580df000e02f403d87bb11a613041eb85db17a5171e07e84a101d6037c03d80690cda171c7a481cd006a044c09382bd0d5611647808ff316922b1c551809306da060c7cf46ab8942001c05e80690762024c06786c30eba1b6430385db16962b242658aa48c0f01a456a8aad09962d5a1d8c4a101d6037c034807907622ce455b809506da033c7d18f768b8f03f425080eb01be001c05e80690cda2ba45798f0120162bac16685cd0572025456c8a67057e033c021847f1fea029a090c6150b8e09f4014c0eb0cda037c03d81cd006a0af409381131e92001c05e8121098200a42ffc1f915aa2b24153c5db156d00a67e580fd0942001c05e8069005217fc04980cf0d861d7436c82a700d2173c56a8aad09970db47b8402981fa128407580df00d200a45f68b4b07622b243038aa48243107c075866d01be01ec0e68035057a3f2c01b844701fa1334250800700d207f4265847708f6429404981208c0f024c117836d03063d0a2ffcb6d0b9e2ce22e3c27d000e2bcc179844701fa128405e8adb0b9e171c80584c11ef5171e00380690b9a) (ReplayFast.packedGroup 6 0x73c7a48009036a1efc0fd8b14836b2ac40f88ad2824300f400480bf019200a4003807b00d219b456d8adf0242026c1e382ff057a0afc1e483cd04521e3a090c007001202fc064802900f61b3456e80c5860e0f241e683cf06ce0312004c029001206d409081bb046b09bc00641bb805200240da812100f60c0c1e6838106ce0f241e79055013a06ec79b81cd062610ec0e7811309861ad417681b2837701ec0048029036a09b409041b5805201ec07c80fd12da09aa090c009013a01ec336803d0242073401b847901d61284261823503750486004803d0052001c56d8adf05c606d406340098052001c05e807b0242415418183c9079a0f3c1b3838105420024840823701323cdc0e6826b039e044c30b86b50bb606ca150c029024201ec18183cd07020dec1e490550cde0c141f0831b013201ec0e681131e6e073c01483cd06ce0f241e78007017a01e481e90450d6a0a94150832f10150c6e014807b0792001c05e86cd15ba0b8415282a115be185c18d8435065e1e6218dcaed15ae2abc33784c9098e2bc42d6909d15d10c16014812100f60c0c1e6837b079219bc18283e10627026403d81cd02263cdc0e7802920220c0c1e6838106ce0f241e7905500ea01a421d903d0d6a036425080931eae033c54780411ea10c16014812100f609b618183cd06f6001c57041218052190431b8121046e3d24135904920de0f641c4423781f2001c56b4121805201ec32086370cda048416f83c9079a0f3c1b3823701323d2479b81cd0712073c01a811307b20af41b786b4846f00a403d82df0792001c56d82e3114a2b7a090c03d0052031c09084a11fc600a2090c029024240940ddc09900f6073408980351e6e073c7a4802900d219b41e483cd057a0f3c1b3903d0d6a024c06786bf0d861d7c3ae86eb0db208840b68ab0824300f401483ad000e2b7c5758adb024212bc83d4121800e2bac04a802900f601a406788cd0d861b3456e875d060e1bf45e083cc807b00a4003807b0c8218dc17c83c9079a0f6413683888053001c03d80690cda04840148ae3063a02647a481cd04d600d401b8113024e00f45d78f0108f211dc5d680eb0942130c25b84c108f60dc415e8fb9176e024c0fd831b019d00f60038029063a2b8c04c807b039a049c54e8183024209ac81480bd012a00f45a0905516ba0fac2ed8a750376427c0fd8bb703fb13243e041bb89421f0201ec00700520c7401e81ed160100f6090802916e6001c18e8ae3013201ec0e68127153a060c13588d50d4e1d7c35f82e3012a01a406784a1095a0c12014c121000e01ec01e802900ea41541f5826f03fa19b4780809d08b2001c03d82371e622ba40e6803708f213040dd42378cda027403d8069062608dc0e6826b006e044c093847908ee128425b84c108f60c6c0678093156e1f8c5b5431b80d21afc361875f0eba1cf436c831b159a139c5f8431b888e136211bc00700f601a456f8aaf1f262bcc07d84b3019e1b0c3ae872b046e25ac1f183f115ca110c21685210b1a2bc2189c00700f601a47a48adf1f262bcc07d84b3019e1afc3af86a7046e25ac01b83f115ca01142218fa884df130c3e04029807a001c03d802903fb3db40fe402982423fdc336803d1e02027422c800700f600a418d8ae9169203ec7a481cd024e1a4a014c121007a3fdc0da866d013a01ec13781cd006e11e401484b70982248a137cff7036a1164003806915e62b7c56d88e1096603ec11b896b07e22b942218a630d46004c13342378982161a0dac66d1e02001c03d8069098642b44b5803707e23c845728adf15d23e4c022844301f60214353875f0d7e033c252861315d900f600380bd04de00f482a86cd1e9217fc137803d20aa1b3404c807b039a049c090826b1e923f2c03481b515922a945b180410306024c7a880cf0942423c2c68bea836b09bc01e90550d9a026403d81cd024e04841358f491f9601a404a81b5019e128425684af1e8906d600380bd20aa0a9c03486bf0ebe1a9c0da85db08ce2a520dac6bf0ebe1a9c0348467155900f611b826f0242001c03d820f007a3d240da81f903fa234c56341b5824209bc11b820f007a026403d81cd024e09ac7a486df04de083c0908237007a02647a4826b00f6073401a8113024e0e8c00380bd06260a6c1be8123095a12bc22f84a3036a2fca1bec343012a026403d81cd024e044c1358f4900d2033c361875d0db20ec404a837c876301a455c8a9709962cea189c09900f6073409381131e921b6c303403d800e01ec57986cd15be2bac5748adb012a12bc01e88d303f900f607d809b000e01a433680cf0d7e1b0c3af875d0d4e1bf401e8aaf06da10dc132403d81f6001c01e8125151a23540c68ad6807b01dc04d800700d20c4c3d9808115b200f4022823b00760fbc572431380f601dc7b4423784de048400380bd046e41543668f4904d60bdc2ff86cd013201ec0e681271e923f2c20f8aef00d20c4c1d88b6315922a9404980410306033c35f875f0d4e020c22386e90b8e16221d8c07b0b1a3f2c0348095019e1afc3af86eb0d4e001c05e8f49054e026403d81cd024e3cdc0e784bb0762176c80f8b1706430f4411043138d9a026403d81cd024e044c7a4841f15de001c05e80690626025406786c30eba1b6415383210bb6429c8398aac864301a454a856b16d5)) (q (ReplayFast.packedGroup 6 0x1b40fa809106d106ce07f806d1fee07d40488bfb211e15b406781b304d21b0c1b3875d0dfa0a2c132822b166d048633783df03c6048458b86811629048633683d104ba1a040908a8684bb2fec544856d03a621d2091cff703ea024459d812317161a045c3825d0b19099e036826684bb01b457d809b0cda03ac25d84c5057a2e045bd822902022f2a127c09b0ce219b47ba82b8801319bc01e83df011a19c4184825d001202fc038824f012e0414154c0ed052312ec311424f807a023433783df04ba19c416c81e3049e0c740049087007a023433783df04ba078c12783a10ce20b6419180090b1a08bc03683a11fee07d404884c505221d8436082af178a2f5a148c3a101221c1433d82a905862a22127c66d16da2be453783d10243074c43a886b024221da05fc0070cda298451c8a2d0bb60e841274009807a023433783df041e0c4c05f8009060502fe18d83131fee0a4405f8b5284bb3fdc33682f716762d6482b8b8b0f7a26044ae8681076e19ec5c387610df6234c7ee8b7a811b0234180866d01360ae415f803d1fee07d4048825d16962df4585806d07a203fc00d8f3e84bb00f4336808d06024024338866d01360c0415c82bd04760b7401682bf1fee07d404880070036097426480ed020a0cb451e425d8cde0f7c7fb81f501220974196810501da12f42638fcf012207d47fb82cd0d7e1d7c3868305162a03fc593432d800e28d45168fe900da0f4479f425d800e19bc51e8afb170e04142b680ed097a16b45c08595133e0ecc4be408d84ba023218ecaf7152229b2181c30516a5083e337803d07be2ce4004820e811b00f40468302811701c4045430396c60e845be866f07be2c2c1e883390473255411c8bea844b2d8c5be8671215d023604684bd007a3fdc0fa8091000e19bc33683df060628d459c8b3b15ee01c408683a107a203fc3d8895d12aa117c2b680cf16a61afc2c4875f0b1e1bac112822703a2074c0bf8a9314da016c0454303811a12f42c6800881831b14067400980da19bc01e83df1fee07d4048866d06260c6c06083a1063a0c0c2b68b1507a203fc4ae845f019e1b043b086e30e0a00241608b3505162e8a18ec305170d0306029809f021a01c433783df099a190431b8b5915f203040cdc26903660e2c0cd808a863719c416c81e306360e8418e83230ada2c545488a868647255445583d1058629a218ecafb14e22e1c0e9856d10dd0c6e5ac8a6f15f22dac0e983d10ada21d2189c007147228f45168ee707420cb2046c08d16720e8401e8b3b0cde0f7c57b83d112aa15b419c8b52860b15b4181c2970367190431b866f070a0f6c0b9408d807a02347fb866f07be06cc19c8291820a01b40fa8091041e0e8411782cd0d821d84371870505520afc7f78291039e070c0df811b21150b361578b81161e2fc407f9074855f128c06781031f7d0a4608280711fde0784092819502ed083e33785ad16b22be45b58b6707a215b42ca899e836719bc01e83df0ce2126c0f183390ce20b6433785ad03660e84182856d10de25a44be89551156028410c8a68836719bc2d68b5914de2be45b58b6708fe0f442ca8994811b001c51c83a106720c0a01ec66d007a036c07381b30c2a023482041b3855e06cc0038a5105222e620d9c615041e190431b8313071606cc16685cd03c60a5404880070cda28d45138a61145a28c450f806d06da12bc02481d301e6219c7fc845d10c506ce320863706260e2c30a81b28627185401e8207052a08da05fc56d0d0202fa182ca87162a2fc40e9847f10d90c0e33785ad000e3b9c52e8a55145a16544be42af800e00a2137c917128206dc43241b3852a06ca0e2c3a1123106ce0038a39074206ca01ed02f000e00a40488615007a19b404d82f5057a00b415c82bf0b9a0b340fa826f055e0a5400381c514a10abe08784b901d907160038a61095e28d403681c4854b13c42b8426f807a19b404d82f5057a00b416685cd05720afc30a809103ea0a5413742a1873e0aba137caef1f9e001c52881c5046e09b608784bb01d908de0038a61046b1a0452e41c5800e28d452a8a31143e0bbc024847f01ee06ee82f80a6836b217c1db886a8367001c3368a35144e40545304121873e15bc33e845a817319fc1ce8568807b00f430a80b9208102fe5fd866f017d031619180ec817f16b405f8bf281730a5405c40bf87421a044be8595162d02e6003866d146a29145288a610742176c4c08ee711a62c84526407b800e28b40808a54807b001c51c829116b500a614a8a4480130aa400b822f038a2d2c2b68b52800f01ec0148009000e0c0c1e483cd079e0d9c1c0803d01723cf40da84c1087502e601e8007046a00a201ec029000e01ec18183cd06f60f2433783e1007a00a4003807b06060f341c0836707920f3c82a843b046e06d426481b2807b00a4003807b06060f341c0905500123e640fe86cc800f00a403d866d0242027400381cd006e11e407584c107920f341e783670369001e090809d007a002405f80c90052001c03d866d15b62b7c0628add05fe0f241e682bd079e0d9c01c80b908f1031601e800715be2b6c01480c7001202fc064802900f60312090c121007a00a40dd80c684d71d6436842378012001c05e8f9d0bb6400a0ddc02900f60c1c1e483cd079e0d9c19c81b5813201ec0e681131e6e) (q (ReplayFast.packedGroup 6 0x10ee04a8468855b024c15643818eba0e0221cc75d0e9510de3ae86ce886b1d7c797437b8ebe0dea1f5c75f0ea50f5e3af8732878f1c6c3ad43c18e361d3a1d8c71b0e8d0e8e38d8724873f1d643a6439d8eb21bc21bec76106f90e2e3b0871e803b1a7400e43818d3200721bec69500390dee348801c837b03e403481bc86e3046c0358f5a837307ac0dc436fa04a1a5a1b5c09b1e110da604d8f0a86cb01dc76d4363813a11c205dc097017502de04b80b686c319341b1435f813a11ca1a1c66d0bd10af604d82bc856b026c15a42b781360ada15cc09b05710cb604d8ed88577026c15d43238c96144218ec66d0bd905d6039817482fb01cc0be40b5812e02d2059c097016505de03981768637192c28b43138c96144a184c64b0a1d0c163258514860719b42f542f78cda179a17ac64d06c10b363268364855f19341af41c78132071a0e5c09903950aa603b8438832f065c83142a787ee3bc2150c0751d910a460038a5c8517001c52c427f800e2952137c00714a109a60038a4c84bb001c524424f800e28f211cc007146908de0038a2c846b001c5134225800e288a107c007143d07f60038a2883bb001c52241cd8326088a0e2c17f02f506f64fa80808373024408b81d1037d066e2dc803a82f704940bcc07302f105ce07d88d4824301cc0bd40cf8bf20b5a05ec2e501fe0f4418840b98bf21262046c71b0e7500a63af86e0801302e45cc80b9171e002401480b900f602540d886410c6e3d241c380bd0cde0f6c0b9845f019e415413a83eb011a0fac5b88aff03f201ac07f83d11f223cfa046c0951e922ac455c81b907a20232067c009017200a403d828f019d044e04780f5058e012405140b9801200a405c800714a209fc5a5828b165a08ac5d78ff71e922b24035836d04ca1be43af870d0c8218dc1c58b7d036202f433783df161603fc1e8890706220a8c15f834316c502e614b80b8819f19bc1ef8f49017e190431b838b017202540d880bd1fee05cc22f846108ba06e40fc811301ce03540908afb15ee2bd41b6884d211a1c043a886c70d42033c07a909b022a066a090c1f91fee3d2405f812103ba06f407f83d1019e3cfc35f82bf0ebe0d0c7f786eb039e0712090c121049e07341e888db1e7d07365388b1d16b20b1402481ba82273d2405f8ff7037202640e68113024e07f457b8af5151e0db4115804d04ca007479d870083fb02640e681271e6e073c0fc8ff71e9202fc0de80ff07a2033c79f86bf057e1d7c1a186eb038b08840c0900f05822a520dec0bf16762a5c58e907104563d3c0d941b99e922ac455c8ab303de03fc1e88f3f057e0b041a18ab6817302540d880bd1e92026400386410c6e19bc5228a3d144e0b9403581f907be3fa451680b907a20d0c81882bf07163cfc22f8268811b4154336806f0f8a2b1c04682a6817302547a48007147a3fa45138a2d00d607e41e880b9144604540c081b90406297425680cf0d7e1b0c3af875d0dd61b64113816d02de0d9c2bc81728373001c7a48a2700d6025479b81cf04421bc43ac86c5019e1284256858d14b902e60038a39147a19c40ee8127143e0b6479082c3112622d410188a90bba02e452e41b3822a06040b6419b809a0072091c0370046106a03dc007148100a6003802900120a5403d40bf80d601b455a407b836202f404c80070cda294430a8a610bb628e417a82bd006a3c8410182348013001c004807b145209fc570407b80f640d4004407b8cde01ec1ef800920aa19b405f8b7d16162d8c1e883a112ba08e40fe8bed0bfa256a090c0ff01e629c205fc00900f619bc1ef828320aa001c51e831303fa02fa03dc009000e048c00480070242185400490551f2609ec0fa90551f72001c3368a61147212bc2ed83a113021ef433d87610d82033c30f807a824709ec522412184f62942046c4c70f8100260048ae1000e0a5c514403d80b23b7a004c0090079021e0038824807b001c45c4009811a00f47fb81f50122190431b866f0cda0f7c00480db01ce021c5a58b7d17da2c2c03683d101fe06f45f5820707162b243e3836d120e0e84301819b16c5021e00480e701b619bc01e83df011a001c33680870aee081c09082b9049e048c516829715fd048e15f86410c6e0e2c0b9856f1fee07d404881b307a203fc3e3845f038a17640dc8ab506d6048a0e2cb57037301b479f41b38c8218dc1c581730ade2cec5c5907102461c3c2b883b3121602c42fe826e824705cc2b7825d0f8d04863208637071619bc1ef8ff70cda04840918af715f22c5c558836d0389048e0b9856f03ea02441e880ff0f8e117c153806b019e1b143ac87190246176c2ec8b3906da06e4483865b1fc9048e0fa8b5716da0db447541218cda0bdc82b906c810f00f404681230242021a091c66f007a0f7c046820f0742048c0d98b1707822c520d9c3d1010d048e336895512ba15b42ed8bfa801300f40468ff703ea02440048b4b16fa2c2c1e880ff024606f45f5858d094206ca091cb7d16160f440038a5100e219bc1ef867106122d8c11283a1012e04141548238801300f40468009024608dc090425d8bb20a8448342378b1a19bc3388290836701b404d866d01d6066e15c82bf1e7d048601e808d024208dc0d9819b20f106ce1828b148337041402980710cde0f7c32086370366066c07f856f095e) (ReplayFast.packedGroup 6 0x29965328c0303aa3102532c1d703a23002531c24d0b892986017801f0bea106235dc0a50d76050a30ac2f105c632a430a8c9094bb29446504a59880a141a52ac07714aa111c2268d7294ab01dc0388c23087e3082516c07300e228b2528c447089a3a22526c02f003e106a524ca39148b01dc0388ccf088e3b0a3e8c1871c39098e3d986a704c610d23e7c07700ea01c4222845118f51dee3bd87d10fc2153c3e747d18a7214f43e8477b8f061dec29a877e94830e2c2044a3d80ee01cc0388ccf187e14746624a3981ca03842c54a35994a062461a4a2d944e28b460f807300e228c60c08c34945b01cc5138a2980e23152513ca27030e06346974a279a86060c6c74a23830e382a50fc07300e230fc1b68cb294130edc7864a03830e063469a4a018286407404049fb80ee01cc0388da71942061c70247878f0e1dec214877e93eb16643c1485390a605c2395c2e30e5527c617184bc93df07fc4e4c19d02ed268e1f284410859179e26b85e70e812686029810501150c4e013802f006600e47668312898f131c77a499f81b2035c3064995891a263e1f8836293130b9c07a8fe0930301ac0fd83328eaf176c117875704cd25fe017801f0d1616bc271841892fb06dc2b949798142076a4b6c40512d316d42df438f871e3c524b2c4030b7d25862d985be85b317e405882d892bb0edc1ea49559d1a32a42218e96928331d472084431c8524ae71c8e450bb63932491c255059924661a083a492230d041de88669217186424e48eb813a025c01980210be223aa483c5fb0d0923be6a18d3903a6336a466c5f5119923ae20d849c91c3195c33348db867a0d520f2c0970132079246ac13906a9233e1268ffe919b027404b84e3093515162a2887e8bc716d4151845d0bc5232e0db8dd091930a8c1d547a9877a0ecc3d443a786820e9a45cc5b50b8122d612a82da90ef025c04c887590ea21da455c65706ed21d643a8d4503aa33ea43bc8771b8d22a63268678874f06dc1d348a58af615ca449c0970132078a441c03101b605f243fc4ef0a0521de69d81d719dd21d60e881d319b91ede2bd87b690df3e54216486d80be02da435c5fd1e45219e15183a48487090c122864890cb01b4115837a90c70254256843490bf03d407f8c0290ab0544166484d80b620ae08382cf016d209610081c69017175c15b47db898e09c202bc05701151f562da85c28f971f543e584050fb51f5620384010fa9200e17182e71abd17362ed85cc8fe700fc23f80a48fe315b421e47ed8bb6116a3f2c6e70d7202923f1c56f0d6d17b602785ec85ff026c17f80ec8f8f113c27f8083203a050a3e2c37d0d511f0603590648f7f019401d47bd85c208b416082aa8f773ebc18a47b583fe04b40be43c384020bfc1e147b1814212123d3c3bd1e191e8e1f0826d0b5d1e86276852d0a051e7e2d985c08f3b0c9c1f04799829a0bd23c9c255055d059609381c682bf0594011815e883b17bc33c42cb849a0b2a20ac415004e10723c7c48d08391d8608480b687530ecc1d4475f8162079a3aec61305ed1d6e3288f268eb31a2c33c47538ca219923a8c68d066a0f823a7c15706c11d360a783228e970e6c1f047478caa199239dc64b0cf11cd611d82b68e670c9c1ed472f8b6a178a317c2ff0c5d1cae036872f1fae177c009cfe10026099a393c095095e10d2392c05f01691c7e2158f390d3d1c6e1f680848e33075c05147178e2e39fc2278e748e2f110c2248e788e2b014c05a47118bf21272361c0a30d86088a0dec3d103de06f2387c1f906da05b22e6c2c1045a1732383c20502ed066e2dd819a8e0b196c278852687f70fec1fc86488e0304940ca81768af315e411146ff84561ecc3ce82648dfb0d1c15746fb894e10d237cc03f089a120c04186f7a0a20292378c20702e91ba62f8831c8c433d847b1461b8c42186c33c46e381e200fc04046e185da3f8236fc5f50cf109b617c820904d91b6e10486c08db305740b28129055d1b562cb84d68da30f9421646cf824a05f2366c1770d8f00dc77a46c584460294361ca150dd91b061838eee8d7f131413846bb886e1ada35ac5ef06391aae81b8f3309ad1a8e10284e68d433bf4111469d87de1a662628ef48a2f03fc0eb80470a2d1a5e24180a48a2f0b0c28b46958b2e088a349c4b909d51a4630e867f8c3219e233ec33f074919ee1a083a68c0f10d47b145ff87fe050a2f6c4ff028517ae10485848bd30f3c1e545e794f202122eecfff028117661f2842e8b9b0b8478c82aa8b8f17c433c4587806a04bc17a825a8ae329e481b456f94f202022b5c109092602da2b4c3ef0835145e05182d305551456429808087eb0fd41f986488a2707dc21a4511860e0f2a287c33d06a5132e07a8049058e132a273c12502ed132e0478fb08377023c0dd44bd80da1aea250c0f31ff111e60f68f8c88ef024c826447581fa2d12239c4a7119d11c61728b2688d312b47a04467931e3b120d9c1ed036511960f6906a88c707b47944461811e42ca22fc0071dcd02160348084810301a4040408380d2020a0dfc091037d09960368264814f023c05342ab81260aaa0e0c091038110be037842e8147023c051445b812a1192216c06f085910ce0378432886301bc21841c38122070a0b7c06b02dd05c6035817082db01ac0b6443d812a118a052c08f0149)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b43bf4a7780e601c42248dab0a4206b453b877e8ba301dc55a85d10892111c74d45d19d261144748435d80e601c46308ccb187a165429087e08463110c2248ab712fd08961ae85d10462089455c44bd845e12f255cc44308922adc345897f0b5d2ade5478bc692ff001c3484169858e05a43bd45d18462089434585af06ba0894039807712fe36e470e818701f23a4c2e88ab71d6e0114040807300ee36e470e81ed030e03e403a8e5901c60384356839d044e0f3c1498e7f08c60f441b383cb1d512ade4bf84cd07fa114a4bfc35d089e08c4112897f000e01dc5dd86908fc70b1c3f184608f3705a40dd47758d1616ba0b4c77502d21e6a55ac07700e232846528445194506266508c35194a31540d6818895670b1c46b4ab1803e1d84557c5f70cf11dee171822b058e06ec05384270d6e3e84133435d844a1dec1ae4aad80ea01c417182e118e12aae16182c718cd2a3e017801f0c96106a1aec07100ee33146678445151e3332112c23106ba08942cf8071151f0a4452d8690844b0d741128071151e1dec6668ca7087e068c65f850d0ac51f76015801f0c9a1f7254bc8a90056007c39d81608fbb192c0b047d98346158a3e5c7cb0fb2100c3ee4a8f86ba01c403b87fb998a1dee07280e10b190d762958231044a174403b80730ff61134221835d0ab62a3c6db877b1c352a3e295807700e6167c6dd877b1c3d0d76221844d07fa001c03b835d0b3e2f74348435d80ee01cc015801f149236dc0d1816102ba386c1ae81cf01f2061c0f68a8f1c611fee11882250ba201dc017801f152e167c3fd81a30ab6106c5288e8a8ff7089411887fb0a5629f2554ce07088e381254ece13088e385254bc02f003e2a5c53a8e16952f1fec03b80730056007c07c8a971d723a546dd850d034607b40b0815d06ba073c5478e34952f1fec2958447152e2a742ad8a7c954b1d1c3c54aa3852639ea54ec007149a2f243484a979d7a2a462868a4c951f1a843d947fb805e007c3fd8a758a1a106a3fdc07700e61fec2238a751b5d1fee3fd8db1030e38523fdc59f1b6a061c70b47cf80ee01d472c87cf1cad144671984511c6108962e8822500ee01c461185111af611443fd8a898ffa1d1c3f047fb844a01dc0388c230a2235ec2288d7d14aa2a540388077184601cc6998d490ef7061c53e451180e201dc1128c231afe01cc69982310b3e35f40d4818b0efe14ec3c542318ba21ff43fd82310a761f82118cf1b0ff9089611884430ba21dec2888a8900e208943484511888e01cc69a8d6d0a221e0c0c38d4a8a232a2c1cd82930a22359a3bdc2310886112422380730ef62a3c6ba8d851a96280c5488a958ab62932548c0731a6a1dfc401878a951f01cc038859f1a6e35340d481870f0d1dee5448071044a362c6c38d770a3f169411984910cf108ce017801f083108c60388c2b151e08c43bd8565185108c60388075183601cc60b8c1f01ca30640c48c290b3e309c52a84a502022a44214851f0a4a08c45498233011e02545fe899518492a4e038807518360b8c1498c1c846301c403a8231183508ce0f684bc846308cc118862c95233b4c3f34189831214743bf4a8f80e230ac03981a9151e167c2ad8c27149a2952547c52b00e601c460b85d114cf1f843fe88038a4a199200ac07300e2305c0f68075183601dc61180670c3e184c60e8c2d100603fc25985cf14ce10cc00a80190f81299e3968fd71de63f84008816e8ba3163c53345c98c961a4208fc29319310476171806720ba27c41be85d10b92047408f862c894302442504a67878e299c2cc4a8d8912337a545c28d1aa5144603a8d5d05c603ec11580731a6a03846a58a0303da118c3d9902b06ce1a9c6b78f810a22099c2e78d888f4b19ac3d24a89805e007c325841b153d2a1e01f8f8694ff36940c38e0294ef36ac0c38e08863311ec03b807500e6019c22180451c86369c7028e7105e203e40f680810d4e1aa43578727142a3e6c7478319091208640528d1894933a4450fc4431d151cae395801508650f1e03b8071078e287c650845114a23a4c5248d6b0a1a1572524ca1f00e201cc09b81a714ed29160a18a3989fa157250fc3c700ee01cc50f8a391b75287e1e38a4501ca038403b8a1f0b1635fa50fc4d5078e287c53f8a490aba13f40bf80e100ee00ac08a8a391c3e2a1c0e781d1038e377a543c07500ee396c020814304d61ab43d981731c6a0a1474046bb83ae1aea541ca831b92075467f4a8383ae07446784a4988a2292253fca45143e11441e3807700e615946dc8d7d030629f6335878a948b03940708a1f08a229dc0d18a4494ef287c22880e501c21594522c58b148929d60c38e1294e301dc0398d9103063522533c54d0a6a1f9a50fc3c700e201dc51c8cc48eaf068c2868566878f10fc2238445099e1354533861101ca038c070807500e601c4033802f005a16246678ca7190632fc61f8cd105e2173c50f8c4d012207cc36483c70c12175c34f8cc90eae0af46474a1f80e201d407280e10b12320c66885cf05e201cc61f80670056071c2b2817f0346079c6158c63132a04540f68cc9012a1d5c7cf8c8f06ce18bc50f4a67887e111c07280e100e2299c2c28cbe94df068c2b24a6d87d210f2535c4ef0a01299e017801f08362984533873a94d30a4c3114a6781ca038403885890521) (ReplayFast.packedGroup 6 0x4740c4822500ee01c403f823118b601c42888c588c2b0a4c62945118c2a169428f851108c7118c33c4615887e01c462f423180fe01f4514407f80fe01f408e8189044a01dc03881f1046201ec51f8ca1193e12c421f83e519461db430a872b181118560388067011e03cc30a86c88ef72094622476d80e201dc6508073186a148425887310866173c3098ca8846301f40c482250a2208c403b807104d215dc348835c8e57169433c8675092a2ac2118c189044a15dc03e82310cea16b428f85110d21118e2bb84628463089428f8189023a01f428886790b4a1c5c29082308e2f01cc0388c37087e30ea118c23103111a860388a55184d147e2bb80e501c201cc038802f005608d44b58f210a42117c3ef451180e200ac00f864d0c9628840d1816088c719c433a86770d2216b218cc07300e208d45128c37087e1a4461d407f80fa047403b807500e231ec63c843f18fe01c403a8a3304721a4203ec07700ea001c03e807f089a0c6438b8e56863301f4003818900ee147c23183190b4a14445ca86788a23169400380770a222a8433c4511800e068c54b431988c601f40c483190a2201dc5378d488a2301f40038077172a1a4218cc0e508c6034c275807f008a01f40c4822500ee019c07c81f10a2227ec309861f01023a5c18c86a7096a0bc43b784348a2307c407c80e501a613ac03b807300ce29bc69981870a22184c6c084b501021a9c43184351af2023c546446380fe113403e8189044a15dc03b80731d2235ec6db81a303f60a4c73e856505c603ec03980771b6e038c0708e1b0b5a061c231868f20560d9c1e58ea68bbf061c2e8c6a10101147e03f844d00fa174428f80770c3235ea2e8c07f089a047403b86191491147e0c481a3044a186433a85770b5a1592229c2c7014d01fe03e811d0312089403b8e891ae601fc537857706bb1a2c2d6407f80fa0624266852b08a501f608e807308860d7453f835d00fe111c22182250962047403a80730a3e36c472881fb0a421db4146829300f9147e1ae8443023a01cc28f8d31030e351a28fc1890a3e16941ae817f000e1f7433f451f86ba05fc2b2818886bb111c2218225096204740c4807700ea01c4033835d03f6148428f8a491c82184c30f89551cde173c07d872b157908c629582308a3f08940c4811d08860d7403a851f034635641498abf1ac1147e1128189023a110c1ae84698a421dfa1b9c2931ced0d7629580731b4a34c40d18a7c80fb38bc73b822b00fa108c4f8411d805e007c08e841884c71484118c66b0fcd04761188189023a14343ec426180ea01c463f810118a104760c4837307fa14ac22b8231044a0d741b9811d0a4207ec2588075052609841318493091a35746b38d83012a0fa403e426380ea019c6718cd719b2121c6708cd5012a061c55e4261896211ec08e81fb0526148403a8067011e03c41308487051a147c6aa8d411aa211a40c387b304c6214a28fc0f1007e023c03a80670a3e061c55e80811a9e1aa41638a15014d147e03a80671a7e1dec69e446980ce35046b28d51030e11a41f687b284c3147c6b3411d88f601cc69a849319a6349c0f8811d052634b208ec07300e2305c078803f00ea34ac033877b051a34a203ec2e301f6019c55e8fe100fa3f5c08e8433002e09843f7451f81e200fc03a8d5d00ce1dec54544798d4a136a1b9c35d088e08c4112847b09620dcc0388a9300e6305c0fd80e500ce306408084db0e7a218c21a8c25011e26545fe437386ba01c422382250b2a30621aec231044a01dc1ae83731af611e42ca8d4888f301dc0388c230a2201cc69981fb094e03f4033802f003e11e436483b1083211ec26d451180ea01dc6ad82e30526358a23cc0e500ee023c04a8cdf132a35e21b9ca9103110d760c4835d00ee01c41348a8f0a3d0d76112835d0fc215fc3f5435d83120894295857b0cd61fd2118c02f003e08c420d428b8b4a19e2118c189044a01dc039850d1ad634bc2908d4300e634bc0388c1f030e069c3bf4189844a15dc03a807300e2062411885d105160dcc25884791936332c61e8c8102060b8c290876d051a260463785df045609941b3836d19620d7456185a688f30dcc2bb8071088a14642d48ab50fc10dce03b80710aee01cc6608cc31872164428d85a90fc10a2e2e8857700ee01cc145837308a236dc28d87e70b5215343f0437380ee1f3c2bb80731d7e39fc6dc84a705c60a3428885a91c3a16543b784788517174403a8073096211242238e5d1b7e3a1414681fb0a4203ec55f8e370eda01f411589f108460472118c37304620a2a1b9c28b000e01dc03a83730e2f2d1c34843738516001c03b807306e62b14348437383120a2c003807706e61c5c5bc8a610c3b187433c4373851601dc1b9818b0fa10dce171828b01f608940fd8ab70aee3ecc815836706e62b1c28d86670fcd2b1e03b8ea90b562b0e07180e10d1e0f2a55bc00700ee2ae455b8bd90d212ade55c800708862adc3484abf8962019c0fd85210eda2af607d82e3086a1f04353800501012ae655c8a778a6a14ec3fe428b844a2af41458a770a322ae253bc07700e601c453b428b80e2295c1458690957b08942bb868b0b552ae63f0854d0fcd2ad62c98c5e94ef30e462d851b0b261f820c4c22500ee01cc0388293031201dc039807114ee3a4c6d3851b0316)) (q (ReplayFast.packedGroup 6 0x47403e83ff06ce0db465881ed00ea01c4640811501ca0384033829319360b8c07f80c10f820e742908a3d0b16038c070858f07010ffe3b181ed00e2045403385d11f3e03fc1ff45df852604722e8c07500e2320417183ff8526326a1f5c071002a0604630411d802a04dc516811c84bf156c3bf411d823a01c41f58ca300fa129400a8073186a045403a8c75026e038c0708067034e31543b181ed02021b741ff8fa70e1e06cc0b78c9d06ce108412f80c1073a0e062f4822684bf1d8c0388073186a045403a8c7500ce0b8c12f8c91070201341448c6887ff01c40398c3503da01d463a806700561bbc7f0822305de073c0e8877b19390fae038811d0d410996023808f022a07b43f580f30d6e1acc7d38381086a097c0b6418994c2039406984930eb213aa08ec11d01f203ec6fc861f00ee047407c8aa8823b00540208081023a1a9c7b086a9002a010403e8449026e01d4039807100ce069c3b183eb04ca38246d58e491dba06cc0f681151d3212ac1f4818887d701c400a813700e6069c3b186a71ec21aa403e8447008201d40338e071b52391c0d981ed022a05bc2108425031306241be426580e2005409b8073034e2a3c3548a1500fa111c020844901ca034c53083eb09d611ec24983ff04ca15dc4fa43ff9b1e1fac67243eb80e201ec145426580e2005409b8073034e1d8c3538f6100fa04541328e0b062307ec290816e84cb005408a86a71ec21aa4020807d00ea019c23281b303da1084290842506fa392c0c4c25f0869047603e844300ea39042238e8b0d5e3e6c35383eb1f02038c03b8071005a184c30f89551cde12cc2e782e7062a1d5430482bf1016398a08cc0d3005e007c05a8417039e1aea03ec0770232381403e82931bf901f600a80770232381403e80e1005604740e78189038e2a0a0c4c01500fa046403b8e05023a073c0398d91022a04dc53880751be605cc3538f610e1e1abc7cd82e301f6034c00f80b3057e0f54188411d80ee01cc6c88115026e29c403a8df302e61a9c3548689142a03ec020814309fa047470d81891c2610041ff80a519fe0a346f48865012a1da42448e18831301dc017801f082e11ec24980a519fd047603b802f003e1334226841b1539046600a807d008201dc03a8073031a047430c81890ba203240f681ef1b3636dc6cf844d08a21b740b98daf1b721a9c3548f810d12293427e8143002e046413288ab0ffa156c3c545d180fa00540c680f9008201dc03a80730ba2395c6db8e7d022a05cc35386a90bbe3d84344858f08ca050c53b84fd0aba3afa2e8c07d002a063407c80410dba174235dc4fd0285062630c807d01f20054020807700e61aec36e82930312369a36ec58f0db91aee08e807705263a4230cc11d002a038403b802b039e074430c81c71bb5083610683108c3300540e7807d089a1864070802b038d18660e881cf031a03e403b80d300ea01cc033801f150637346e98d8d1bae02d40f6848d1bb20a4c04a84a31b9e05cc1718f82831307b42ef411d831207b408e44cf83ce1dc208ec07300ee2b1408e418980fa00540c680f900820394069818909d611ec30c86bb099d1e5682881728d7704dc03b8073151e2b145dd8a7b03ce04540eb86bb080a1e5230cc0e501a613ac03b8493099e192c5dd844f0aba2f62267c077023b01c408e418980fa00540c680f9008206242b786ee8313163c03e8015031a03e4111801500fa06240eb818d026e1864039807719ce29ec03882690b4619e469185a50352133c690418983a2073c07080d30056007c05a8493038e0622267c51b0efd062603b807104d22b9c6eb872b089e377203ec07700e209a400a8073149630e408a807d0fbe330c62d818103da05bc7d386ef0312133c660885301e61fea429c58f00e201dc0398c3903da060452582690446075c3fdc72b1819133e2c7807100ee01cc61c81ed022a06040b78fa70dde038401581010446073c429418980e201dc0398c39002a01f462d81ed022a06040b78fa70dde062466081010dba088c0e781d7099e303236ec595078d133e038807700e630e40f68115030205bc36e8f9b099e1fec64444cf820201c403b8073187207b408a818102de3e9c377807518f60384015809305d21f04267822310a7071c0e88c488ff7034c00f80b3057e01d403b807118f60b3c64a82e301fe0c523f5c1d70fd51fd6069801f05a202ca117c093045e0df23f7c0470fd703cc05247df80e201dc0398c39030a14ac09b87dd83521dfa03ec07100ee01cc61c807d1986146c3fd47d9808e07540a1474780e601c40d4878a80fb01c403b801500e630e403e818118b501f603e852b154901f603e855b00e201dc52582690e8e1f462fa87588d8b075c362474780e201dc017801f082e1f2c65b4523808e089607986ba831301c403b8a4b023b09a4348407d80e201dc52582690d2201c403b8cc100e630e453b8c5b00fa1654291807f8cca1ff203eca77078e1d1c3fe401580ee01c4112818900fa01fc08e87d1002a29bc611401580e601c45378c171832148400a817f0ac91f4608e807d00e21a8603d8a3f0d21047603e811d00ee01c43508ca1193e10fc65146a1823a01f435047cf80ee01c462c8c5f087e316a350c6a10312068c03f85648edb10fc63f4511982210fc6054231992610fc64c407f80fa) (q (ReplayFast.packedGroup 6 0x32424683810366001c038802f003e06ec0478c1118061b743b7822f8ab6106a0ddc0c9091a11ec1c081b3000e047403e8015026e0384038802b045e317c6298c03094a040c0dd81f31882079c0e341bb808e01c403a8c5105c6019c0dd82c706d108be064848d08f60e040d9800702fe005408a807d01c201d40388067005607b41178c11180a301c08086dd05c6098c11181cf038e2992117c1ed000e05fc00a811500fa01d40388067008e075c07987ef0d8a285436e811918fe0b8c64c41b3890e1452064c007070205fc00a811500fa0394069807500e2019c2ef80c9036608bc24a81ed078613ac23d848907d631e46498c0b05c603fc0eb87ef142a04621f5c0e501a613ac244847b03da0454038806707ca013c1f580cd018612cc08c8a150fd6184c60a43eb81ca034c275848900e20fac50e846487d7039406984eb08f607b403a807100ce075c079826507d631cc173861319090f0e0bf81b3092a04542c7859f0ab614441f2804f0f9607b4038847b09120f0c06184b10d8a304a1e1c07500e2019c1e18c7304ca301a1e1c1ed022a01d403880ff0d8a30141e18c128a2307b403a807118f2324c65f82e301fe148425887c0892b01c45158465805e03944b5869086d30a34627422f80fa0e0400380c90366177c0bf8015022a038c03a807100ce00b41b48c5d18fa32e464b81ed07ca013c07f82e3023228541be822f0456322c63582b5057e0b4438c8c0e884b07b407f87c086d301f408e82310702001c06481b30bbe05fc00a80e501a60da4212890b09d51096118855b0d2201c433b8a47093a1f2a1b4c4ab022a01d403883690b3e1cac52d8a2b146628ec1e1c1fb0a4203fc17187c086d317242ae43178c961572118c0e301c2403400441b381ca01c40178095036625ac13741b383660254038823109121254527861c84630394069807109d61da42ad872b0ed6100452341b3811e01c450e820f0d21032603e8007019201c42ef823105c604743e780ff03da05fc00a811500ce06cc65d83e5009e0c5c1b4826302320884117837d039e075c646822b0a221fd4636436980e2024c0488767191a312c34683930c5e0f7a18bc0e301c201c41e783d1079232ba08cc6d7023241720d9c07d000e032403885df04620b8c3e780ff03da05fc00a8115005610fc36e8317079e0f4465581b30446073c0e88825188d0c5e17180ff03da01c4033802d044e1bbc37982631f4e3e6c049870f062e321c65582bf06d106ce0f6811500e2019c37782631f4e024c04881b3190e311c1b383c287d7045421a86cb1489098e37786eb1f4e10d408cc42502dd032603a80710eda31e2003c07d0886046413180c9000e062458186908193098c08c807d088600540208381023a05fc03a80c91be233d4146851501e2378423d82930fc637b2064c11d0526098c08c8381023a01f400a83eb019203c407d8cf681931454243847b02fe1194064451581ca034c017801f09d6156c20b40c9808204540338cf701920a346f14465808204540b986a708ca3404146809507d221946794465822a05cc3538f610e1e1aa450a804100ce00ac06480a5039e07541468de5104a370a1f5c26300fa110c00a8041023a05fc08a806719fa03c4064828d1bcd098e08c807d08860054003817f07020474033826300260fac232861f03122dd4348446581f2010428a80e501a613ac23d806700260454070831108ca108421282650b16187c68b43eb83da03e4020817f022a00bc00f858f0b3e156c2118267082e11ec36283eb06220a4c68b426783da04541338fa70dde088c0eb82931a25108e07c800703121454133c31115450626547818884c703e408c807d08860054020800702fe0e0408a807504ce167c2ad826307d60c445a881891ca50fae07c851484c70e042cf858f03da005408a807d00ea098c6858e5303ae188418842638702167c2c781ed0a56005403e8075005e007c20b847b0d8a098c687426783da03e4020826707d62a3c4bf43ff811e025468643eb81ca034c275847b00ea019c68586130c3e023c3f58e551c7a1acc25982e70869099e07280d309d6001c03a849316861a4208cc07d002a01041c0811d02fe0fac13380f907fe0464040844700ea045407280e10d4e3d8418885851cbd046607c8443088e01040338013051a02041b980670026111c02081150d4e1aa47b0868908ca0464210848d05263a0c714809510c9004e0f680f9022a05cc17186a714f23d847c084650852109400943ff851a04541ff80f9088e03940708d050f661a9c7b083110b1634921ffc0f9008204540eb80810d521a2452240c9811e0322133c443088e010408a807700ea019c54e8df504ce340c04780f1051a37ac064c22b01921ecc21087c484cf099c1468dea84cf01d46fa804100ce08ac119848d052638846ff809507d21f140b940c98456023c07887b30d4e3d847c0886502de108c064826687d7156c221844707d60a4c017801f083639da1f5c17f0ab60a3407d804101021a9c7c08f61022a01d452684470886394470a8e2f05c61194115842904cd0e061f58381002a060c09b874687d70e0403e84490cd50e0600a838100fa061428e813700e601c43ee4381802a01f409b807300e20fac0d48381084a1dfa1c0c3eb00e2005409b807303521d8c63080751902) (ReplayFast.packedGroup 6 0x130c3114505896e0d7a211c4230a0917ae27684070a01166e2be859a8bd30fdc25f835e8bcf14c444745df860e188a2e8c65b0afe1a1a1e5c0e90795001e00387d68b930b4416782988b4b3c840f1458b826e07222c3c3b3074916160d881e28a4b3b4c4c6451f827e07220e3c1ff025a071a0edc21903b5145e27785048a2b14dc2a689b28a23019420d44d58432166a267c57b1e19125e27788a487b71a34197828d07b5125632a8668891710a42e944778766261a239c3b3204d11c62028f0688d304fc46d44658d16138c2d64463880a1f52230cfff1319115e2a085430a5a26fa229c3b320350ca619482dc887b0eb41ef44238c560d52210c0fd0bcd0fae07986c2878f081c0be43c3824a161a0a2c04f028900b6079802c871f023c4c44381880625820e6c0f903990dce1708516823b025c08e436b822e1f621b4c04908a50cb607b86968633011c38c42fd81ee1be2133c2eb08ed0996080847284c703fc238407f894601fa03ac20300e9098610181c68057041c015425f808e1faa072c12d13dd0386078846080ef072c01b866d1e6e03a434f8201001101c6070807100ee09a4072851f0b1a0a4208fc203023d09060a6838e84670bf4196423189920c04076422f8cb61a0a0a2c4ff0289089609086cf035d06ee16080bc836713242f54189880e1f520b9c79f0b8216d44ec41699432281c4eb89f9026b15fc152411f826a3c8208ec071020a1b02071c1050e29034e02a8125032a0572066c20302c90326346862280ff0f9c23e843c80fb09041b5407589821622039c12d2001019e2f885b908da0bda017c68b155d00ae167801f80be02ca00ac5330a7214fc4f2401380b2022a003c013000e01f400a8073003e11242218db300e208d42238dbf031233ac09b81a91b2a075c0c684ce803f01cc0388137187a11142208c3b186e298455c801f187e14643f3807300e230f42a987dc803f01cc0388a25046a168a009c07300e2001c03e8013185e110c064807300e208d4348844700e6364a009c02b00e6001c08e807d002a01d406680410886111c0c680c9003e11ec009802f1b3a33a414987eb0f2a3682017c07300e201fa009c01f088603240398071046a1a440c680f9088e01cc07280e100ea019c0098d9d091a0a4c6de8da1012a12ac17181730d4e10d40f885891b81007e07280d3005e007c275841900250336038800700e600ac29580cd18761b7454440cd80e201cc512807f846a1a42015c00700fa00ac03f8443019216940398071046a19fa064c073151e2b0203fc02b00e601c4003823500fa28941458a61063100ae295807300e2001c08e807d005e007c009802b052630cc03f8419092e17e41468bff18620b1c3d2407f80e6001c038823500fa004c5478758805701f400380130a5601cc00a8137005e007c2238d93140603e4117800700fa01cc223811d0f1600ac1498da08057001c039807d088e01d46ce811d05c60a346cb8ecf0dfd004e03987170886111c6d8400780fa01dc015807f0886001c54e811d00fa01fc22184470056001c03a8e51002a060c033801306e5001e00383810aca001c00a807f03061d8c03e8443008200ac1c08115023a01d4033858f0b3e032407c80cd1ca6004c2118266819b005403f818300fa001c23440c980ea019c70b8df103f612c42908293157a37ea03fc02b000e0e0400a80c9030215942b1864b0f9e01fc03885a50b3e118c631402b81920e04295802b07fa00540c184568193001c3c3807c80ff01c411b402d808e1b12015c0150056060400383810f161b743c1807d0a5600bc00f841b1006097a015c00707021594015807d005e007c20c8071088e300c24b8a8f00e208dc3ac402b80fa129422384cd000e005408e80e300e200b404f804701ee00ac62e847f0466126c2fc85f1056e0a4c629828d00e2019c5568aab0f3500ae00a807d023a001c023802b046611ec07b844705260a340388c5300ea314404f8067189e0b740b4402b805e007c2458418800f01f400a811d0702001c06481b3019a1294266807500e201fc1308c5118fa1b7404a802b052631ca015c07100ea31440f6817f022a00ac08f816f0f823e9c17286ef18ee088c0e781d1104a310a08fc07100ea0394070852119062a542c5407f81920e0454a807e82330ec426d407f80fa005408e8381000e03240d980cd094a05fc08a807100fe317404a8119078e13540fd85210f820b8c30a4119870201f42958a6680ff005403e811d0702001c06481b3019a1b743f0852500fa005408e8381000e03240d980cd0a561b7403f40cd846205fc038802f003e106c2ad80cd023206ec6638c5f022a01c408f84ab012a0394070807105c610942908585199906ee118817f005e007c20d855b019a046408a80e501c201c40c48c0f180602542558293180e0b8c21285210b0a304a08cc07500e231fc0c48c04819b007c017841908f6106c27e811500ea01c402380cd044a3142066c09f003e00bc20c847b01ca03840388067019a317c62e84ab03760a4c629885f023207ec2c58c6283770b8c1788c530c2e319208cc067019a011c04f808f022a01c40158f9f02320db450a8c57014a073c4128a64819b011c047811503da03cc06687ea83670324017801f0832177c0d940cd8d6e28547d3811902de033421082648367)))) (q (q (ReplayFast.packedGroup 6 0x3f6c0df4ae18072106a0f2c15703c922d604b809b11690fb601f83ed15c12c5670081871b452c460c18d68961f0ef434346b5813a026c35a4b0b83a6088a584c25510892c1612a82d681c341440704b01888e2ca257fc44717b12bee07e80fb16fd2be67b5874895ef0fb454b42f185e20b8c5c44af5851a28fa579c49308292bc67b5871c95df124c3924a6581fa2992576caed17762e442248297148d2bb6220844f172a0a5c52541a983520a5c0d54aeb8c961452574c64b0ad12b9e408824d10952a4e446813d10b919260278a928c330ebc76583d3053618621c4c3850712081432481768f6703ec3d944cb87a20b942654adb8ab60c6a3b5c11503da1daa409c05310252b6602e876092330ef448c495b92b62b6456d46fd871a1bf2572c4e30931256e0eb8ada9253256c1de892895c714745334ae181e20212364c1ef02021b2256fc30105792b7625c827095b733e40e88cec95b307546e24713873a1c4a51aca350326061c6d5442780de109c21a4ad7807e028a56ac11b02dd2b4e12182b4959f13044c74acd8d1e0f7a03bc07703f92b2628e8554958f00fc04149318cae19544984769896e1da2562c20702411dc61d186bc8d2b040434a476f8ee21dba4fdc12d13f52b0e011808a8dab111436a4abf896a12a42cc437980d601b41bc4abd93420a6255cc5f705ad2ade0a982cc956b019412d4ab192aa00ec0a382f4955f055c78a4aad89820d8a2c0c5810181222e14d867c8bcf179c4454a718b6a29c42e04aab865e2aa634683de954b15b46e54aa383f6146c4ef49a38962268a54ec4a50a3a268a54bc4ab07d210b2122c2b9056a091417b41cd8b2607c40e64a95825a09823e3c0410f8d2a4e1f2844109fe1022548c10d0b3e247a547c109096e122405a8a8d804e0d8a1b6ce4906da3a1a545c34106ed2a2608a84f50a51288e6d68a23194d2a0e2f2835e94ff06dc8254a7d9c8629de2908e4a86eb0d041d7837494e31f3c123829b05ad299e0c08a66823b082408e436981ea0da218cc0f3063129be0358f9e94cf07b44ef4a65889a01140414a6180c63c0c0ae4a558c96158c5cf4a4d80aa022a524c063082d291619f88d4947b156c2d54a31812e027424e4813820a02da1c3c6450c720e1a405c65110151e1e1d988128d771aec3c34a2d89f23c8218fc06302c10b6e16d82dd063e0af21d4c2a30751289e5138c551462307a514c2c107a528867328e730586346a4f7c09d13dd280e5018e611a2a0b147154a0394060b041638d109407341c1618e2693ff093c7db800893f707fc0bb432d80960cb24fac23b057527c615188ae80e301c40f181e7013226e4093901100c600244f7c3f10075277e08a816e93b3176c15549b9807200d47908f5d01d225ae4b5800892670e24383838492171b744f9857d14091aee35d854d12151fbe06a87ee9017196c405492f89c61d82304c3b307a910ae304842a921724bc4998543126921ae435890a92130ecc484477f8082020a1e3c3c7034d1dee3bf877a936b26641d989728c930e24098c1310c9126c647682a31209262618e860b056926060a4803a92ff22fc2a188bc92ab0d241a5803a869f0d341a7456b80be15aa4a8c8c111ba1504463434f869e00ea48fc4bb09d5242e4af83bd125922ae4c685fd131522962688484911f055c1664845829a0b3234dc3b30d351e1e3c3893a90833a1c73983d11c1115ee2bd88450afe2102444c951077a247a435c3b70766246a432c1290256192241fc7030dd520962f9866d1dc914ce41f88250a9214cc4df48638d16217e27185ae9077151c2a9883a90a7091c1fe85c4907f278441e853d136d209641b852f1085202e32c89fc8fbf1f7c4ff442188fa1082401c3ef05510e5e1cb87508ffb1fac15744e5880e13923fdc70909b51fd632d865d127d1fbe06c858c89cb10144d844df89ca137c07647d988220c12314c3b10de90d4e1ac8353026e18a43ec83048fd7094412b803a8fcf0e6c3a847e38bea127a3f0c3d70d651cae0d8872a8fbf0eb42e847dd8aee1a1a2f5c52d0bd51f661fe85c28af715ec2be883e8faf09341a986290b811f3e2da85e089f700e427d47cb827a236a3e2c3fb1de91f060f1805b02c11e961cc87988f37130421546c38d8627723cac6890e510c3e187830d01811e2e09e88368f0f25142a089348f0727b443589ea8d7724e42a389328a2b1aec22b85150f05001e7698006802b1aec22b877f107a00544f046bb8f161aec3c3478b93be279429d89b48f0f271429789f68f07278429a89b6850b0f7414283de8eff154429b854d10651dee3bd853f0aa626e23bdc8350a7621023b8c7711d5e165c70847718b261644706476f9c1e3ab42ca8eb28edb195432b893c8ed7050c39b82228ed30fc41af422f8afa08ba3b3c14f03cd1d8e7698a048eab3b4c4f247478afe1a0a395c13703c1076e05081da8e3315f42cc47178caa199a38ac05b01651c3e2bd86868dff1d4c48246f9849a1b3a379c9430d2e236236ec57f0af627da057c0af0826127a367c3570b860ff409b83048d8b13bc27689f28d8710042a08a6a891716dc2fe848a8d8319741db8ffc8d7714c42a389b881930cd406440c5866e0312350c05d01751a5e126850e8cd314dc444462b8bfa27aa30ec32b05ad186618582d68c2b04fc2114609896e) (ReplayFast.packedGroup 6 0x24d4030888510c2270a030c68b1262259c49a84ef00c205aa277c4ef13850eb61d68aaa8e9f17bc55443c783ce00bc3e88ad910260f1c1ae41e582ae07943a7461d8bee18723eec7dd0b55247605881e282d720dc49a83bd02d51d3e3a7832289df0ef41a0865d138e26dc2778a6b0c5a13942da89cd123217c414d8aa887bb224c1ee8b3086e30dc448e8371077a253a121c24305752e9e7ff896682d705ac4df49319262199a4ddc9c70e2e26ea5cec15716c52e664d081e680c321fc0a7855b0b56047c0f04007800e018204dc00701351d3e003874e92af001c4ab43dd800e0f72062c00701890c960038324971f001c7d547bf800e1efa558c007156127be00389ee92ab001c4aa44df800e137a1a7c007069d1fae00387ea90e7001c43942ff800e0bfa36dc0070db509b6003826c81db001c076403b800e00ea43dc40710f52e2e1cd85629713193420e45e1854617825c3c32716e51cae395901a89f700d427d4b678a2a1992272c9b709ca271a0cdc00703351ff600387fc95272d9c5494b838be619e2169c4110611099e02482c5045a028c16982669303001c0aa8980826304c40bb4b818d1e16ba5bec3e50811219643282f496f71a3c1f04b77894a10b2514c0b703bd0ebe1d78a291d952dce0588a3496e307c4111436d86da36aa5b6c15716d70c1432382f496d317dc45448658c8e0c8a180c2f7063a0c0456940618c96219428580608173038c05c90128e130fbc06c8ef48793036c1e44431896610c2053c4a308fe135c38480a6962301bc2598fd88b7712a426e44e989d2188a159c5f30b760acc1a14a8396223272118c4c31505026e04d82308a27024428948bf8a8e150c45f4081808203e40c6808096cf1dec4e28539106d2d8e1c68f148e9f191c27b84f90fd61d3a549c77b108626fc2a789f6803f126c00f849890ef0da47d78ff090c306dc81045df87920be42ef479790ee1e5a2cec037004e058a268c59d0ddd01960328568836b13440da459d9f4e07ca268c3b3077a218209dc4d1152604ec09c88f889a320f4404813f10210bbe20084d10a82141c2ce81d709090bae17782eb1c7118d60e88608857b0864304417d8c7a18d43208647057904be097817c826704cc0e5452789e2149a36fc64b0dbd149e2bf852695ab07ac56a4b2382022c8a5b0c0fb206d29b62558a6c947b1a3c51e4b318d1e16aa58ac4a516612c3e0d08a4c96130e645844ae58bea2b92563c0f1158d2a8e1978ab8830b061455149a38a32268a577c10915dd2c2e004866d1e012b862f789888a6717dc16d43c380460f0a298c5310a652b5e1538ee3093501860308f1295ab03cc58541f383e62b52398c7310d620202559c2c315ad07e603581f90665297602f83f1091a106207ac0f51565255e10082fe8f7703d43dd80a286af0d5c4ab8449088a110465d435786ae2974227844b1981297675a8451196d0d5e1ab8eb692cb297474846258cca18944b24a8b8bee1cea543c57d161d1e8e1de902687bb1a3c3d183dc90ff156c3a6457389de21fc3958572920b0a9c05c48fb876617420b5c66302d62a2a479c5f90e751bfe32587588ba71bfc47d89050a7623ca2d9c5b30ba50d5e1ab8ebe8e671a3439949b380ca2b8412d483b882a106c02f849a90672c5464e4831811e01a40788a868a6314c429d883a8a6314c429f854b136514c64188531106529d60318a7496bf37bc6cc818718e92d7671c83a11c7d2d6e10a81d88ee3012c204877101492aa62d88625120e0d0a192c32515512d66104833896af07b4111418f831e17b24f8c4c113e11fb625787ec818715543a484391ed61bbc21680cb0186088a57cc4b10b2614642168af90aa91cde25b83628d2b063c34a87370bd91f1e08b87c68fe312b43f84b5380b602d25a8c68b0839248634d8920969f00e415a82bb0602019a3f2c04b01e6074c3f281c0969b0e64422441d8cda10725a5c41306092d2610a83d4968f095437e4a358bf20b724f8c3f10d3d12f601b802702b50f7634783dc86af255c2268cc285d30ba425e418b946a062a165c33f049a27c415182cb03aa0d5a5a2d02507912d0621b814284b309640ac83608c73191431c8384903f03fc5a047878f0e0edc1de881e8a0b12243b080270a091bee08086fa8fdb0f9c3f6495b808a11344ad460f8c22183a4acc2e112b12d0e223895a96830b9c7f045d9894a10fc2ec4b3b87de131a56fc5e515bd2cb60f88b2c967303e40c9808293b30bb44ec4b378762135a59ac0e904e12cc621f86d0857b090c15e417d840a05f2098c12f02612cb62538eea965707bc172843487f70fec1b24b0587ee0d923dfc3f50f7d256e07e80848c1b0c0426185e50c1925661608314897b024c25e4769890e1da24abc957197a111c75d4957887e110c66549298682219a493c5f706562c12477c95b11dd11de23b89a8922b245449383bd12b124561db83b31229245e49483b70766245a0c5ce0918aa062c6c74925924a0ef44ab4b27833e28fa591c4a50b2e111426e4b21822a29ba57fcaff17dd2c7602d81628f1f017c325878e8af307cc77986e7073a05bc2bc81c096371c2426c4ae980be2ba258cc3f108352c5e00c842c8f0f1e1c40a47b188061ec2489c3b3076e244a484c10d14990dc61db8908837f046c35b86b30d723e9c014839d06e2)) (q (ReplayFast.packedGroup 6 0x37546b88d1f03aa22442e88894831700c40a9875b10c905d678d891681bf085c10a89a6818b13e4435403180622a0c062810d0fde0d72018c1b5072e0f1444180990062062c3c387790ee6232c3c04031836a00c42fb88b4806306d40108031072e0f140ba80df02b906d61cb820f050e0f142988ed303690bde4f6886712e50ae6769886a853319b42e34287841e158a12ec6510aa61992107c20f072e1f8c062420f841e097443242759d5a32c42238ea884bb0314107814b04ea0c2412e864d0646062c5a88ed30a0509d6323865684bb10444c0420f872e14ac06f82cd05ea2dac123834b07fa05e41e2866b10d6218459540df8a1a0e5c062864d1da60f140bd886b10662024406806104ba037c266884b0f6220e206fc68b11362382062c397018a034406e8a831106037c06d8589041e20cc51187a90f6e1ee2107c7770f0a1de41e3878082eb220c04b8099144e1e1c43a8772818b0a1c0628175072e3b4c00a83c5036b21ac74341758abe03161cb80c5078a15940ba82cd05ea095c323864106760d2c4aa82d3041e02ec0bc853d04e905d62b28397078a0314769814b02b206d480980b31e6a035c0ba82b903161e1c4068809104e21244178851054608646fb41b5872e0a6448481b50c9a1a4214cc14b072e1594062829905ee05e45b4429982b20e5c2b280c5078a193415782990c8e190431e89551506042c12182d30b890bde7698827103a0d041074299829604dc1cb83c51da60abc19d820f10d6062c378876f130a28144d38b5b112d083e7698787101a209c4338850836b0f140ee8077046e083c0e981b4818b0314143c255117d09161b88e8683970a3c1ab41299dea131c15380eb048903160628129072e08cc00a8567078a0a3c0c5828904ee072a13ac2f50c7a191c3268a2715060a1c13a80d710820db45698a21114508ce1e181788253031414780c504a2095c4b88037072e05e4094420b8bde2b8417b41cb90820db440a4129878a14f42b2818b0f0e04a2062c66d072e193416682af0c8e18f432283c5018a1b6431380550bde0c040308567002a05ec153818b0f0e3a8c65884431d5104a62c1857b1d65031615782cd02520d2444281cb02b2191431e86470cda0e5c32685ef060211bc236817b0b06082c06285e301ae182c4b2834304660a622f1c0bb078a0ad42b285c580c214f4501884111662a4c31288b68a0721444238827109620e42f1880c880f1b142814173917217140b9879f080e27a2283c50713c222344f187dd12e515862b08b4d8b062d32374c46d0dd12da6147818a969b242c74e4a8380ae022c02a82cc90c32a0c6d143a79132281c4c38861128d08d61d3894c83fb07ac0f681fd1e9208d2530c50d14c12cc65a68b31088611347534b4d9d4232ac2238e9e935f11f44d7425d8fa22b9427182a704b92cc6656843f195d2cae2e2884a94d729ac63a4ad9908615fc4234a9391b222c446e88d114fe216229ec53d152525c64aa89708a7b1dec29e4abd813a11b401a4ab38d1a10724c4c5f100ce16e44c44a6b9c86111c723430386860c0c04e819a94a3018c20d4a299c4a34241628e38943f27b420089dc874f227c4c683a7141909fe4068911103909a607c822684bb09fc12e843f04d127de4fc857f140d259602b808b02b20b32470c96511c2287c651453d8a7a153c29a88428a7b212429e89f693031db43fe4971910a0bd2462c971054623124a4c2a3118d2386528843f193d1d8607589488c4f238416645bf8a02189c2df463590da1d843f785a88a67114c31a81c886630cc405a8532890b0ff4242497f853624621e4c3c9111d0cc62fb80d7066205f416b43af875e1e7a4a8c567173d22fe19585f7117d0a86150829891870404267412182421ed40bd80d514511d663268758917f0b5c16e82a11579226e35f85ac8fc717dc12a832b05ba1a2c37f83c5001229ac44d476d8c8e1db21cdc55b073505ae120816a89d31a2c27445bb820616ea293c65b0a4d1f660788ab28bcf04042f347c78d1e16ba37dc2011e6d15e627187e2825f0dfc09741f589ee1f6208dc11b0af106fe0fa81be837b010c0de419183221f1a36ac0ff165519a60f886fa8bcf129436a454d92a225fc45f854d1185150e2f385430cd1238603186d890a717dc37f43298bf202b4194481991c21aea07ac08f01e90f264298b6c81bb03741e448178c8e1f643b647eb910a1fac166476d869222145a58954806b0e644aa80348caf13dc3fe44f98cd6199c32a86570eda154440c4035956200d43fe432382f205ec27c83228a97152c2a18551102d24e6193876a84170f14105454b9036152c49c43cd9302095c12883cc93030abc166815512a90f364c0895505e90c9606b80d501b20f34192482392ee14fc41143ab836e0eaa504ca09076e164c1ea4aa98fde16b2535cb69124e42b400447a58ab6218a0b5c3990c9a1e940a68b4d0c8205aa4e3c0e7026127161c8897d864e2dea4aec4c90b59253e01c82b4848b091418145af8ab616ba49ac055060922160ac8884926308240764885829600ea3eec4f10afe25f21eec12702b90e6e1cd83dc8ed70e6c5bd44ef842a2572267c1810ed50f1e1de84ce80c324c403089c512ce24d432e8a87137d05ae1a583c680c324c43458967126a0ef432e80610a561f72030c93112ce) (q (ReplayFast.packedGroup 6 0x214205dc089072e009c769886b0732083a044c397006a3b4c4d6892d12be022445d897f124d0226435892d1252257a01ac027072e0e640628035124e0a6c1cb8089017626144a28ecb134d02ee1cb8027073200d4493829b011202ec3a980eb023614fc765893c82373b2c40d40eb804e0e6441140bb905a3b444cd4089804e022401a892705360e5c1cc80bb01d6083c765881d0a7224fa075c0eb039e083c788811b103903ae1078f11057a202205dc92d1232257a044c027073219ac2a88537011215442958f0f1412152c0f288048113009c1cc8397105100d61cb80350112244c492408990d6125405d4035806a009c1cc8089004e04841cb8035073203ac4c28945134e283c50883af11b903ae0e7815101d6083c08dc3410cba0f54342868707a6087410f8213157e0b9c3c6878901820ddc08d867a841f3c444134151925a1974496895f150e2672090c035004e0e643a980898a56079400a4035804e0e5c1cc8035011103ae496881d1e222512044c0611da621ac10780890702054201ac027073214f41cb8061046a21ac2f781210cda03ac01a415182a2213a01ac397004e01841e283990c9a00d42b382970d2209d211ac02700c20e6411a877b0bde04841cb866d02ea03ae1cb83c5004e193414682970d22090c0758360848709d43ab8b30846b00543a94233933e13a2044c84b135222640448b48841f27544438f0f132d05ce4e685fd1395037e41780df10f105ae14d827882af0a6c1d2415193562274277894a829b3b4c4d6892d117624444af408993520edc4a3401f81122aa400f412989c6127c58c801e82430a9c0948039024103ae1e288171da621ac3cb40ab90fa21ec4404035850e00d448a40898ed227c42d64031930e0a8c46f40278062009c326816b01121f4432082f502ae158c4314089804e00c43268b51015609540b5823313ea0e5c1e28ed310d602240ab82f503c22e6419d81b110c2209c42888c9101902ae1cb83c50062009c3268b511da605ac157888f0c8e190431e802f0fa2090c4358089882a01842b185310601019e07583ca804f00c40a88089072e0f14018864d00c208d40a680271da609142fa806707fa0fc41f7820f00121a4424d80ab02e60a84455896111c6286c488894a82e70a3c422801280cf09142fa8031007205341cb8089004e0aec769823500c20f143268b6d041e05cc162840517521a4424c83f71d3e2cc403385cf0506393a162c62b13d905ce7528e6b080a05ca122c031029a0e5c04480271da608d403083c50c9a09141f883ef082a00244478691051e0a841e48a170bfa2862150ceab1d62111c65a42459da62db4107834312c2019e4b48a1a804f009c01b803900ce17bc18182b501ae039c05b85a4846b0e5c15c417393da25244b94089806202240a8c8930799053612a8b09117d0226018808907de2db41cb83c51da621ac0b94089872e0f140448151001217d40a6420f930e251c0e5c2f711bd06d62dc818b969e1ba20a8c0310c9a05443cc86410c1d05460188397011202741e68ed307e22db443585f5078a159c00a8bb5029b18444544089872e02241e280090c9a183a090c5b9041502260188121108a053404e83cd07e2130c0c5815109d602240d7418b806202741e683f116da1572090c121006202741e6803915be249a0a8c1cb00c10486018809d079a009c0a881210072083c1f88b6d072e0f1400a81b50c26062a107c5e5057506d61e2824483170e5c1ab89a1052a0a0c147884106da280c4514151806202741e683f116da157a05dc921077a1a6c4a94035880a24544b08916806300d432680310f2619043e880ba806300d449181370062095455b8397078a01840c5839702a1062e76981738aba14542c1890b1d65054648a8287059a296205dc031006a09543c98349031602ec198413386860dc44f340bb806a09542f9832b124e0b7407182a0806b04cc1cb83c50062062c32680bb119a1f4427181510bea00d40048ed308d61c7c435901303b902ee1cb8031031604cc11a8061082a02ec1e283a71da6083c43583431a3a05cc1a18ba90c9a0abc7168647067618f412181b51cce0b144b688e4874f04cc1a5c64d16a1083e769886b041d054611a818b157a23ac0a8803504a226220b9c24702e50b364358547050d08d62ad8234850f22241d983b7121908d60a988648317095c42a41518cda0b3415781510c8e18f4322818a841f261c4a38a190682083a099c287048e0e5c0998061078621ac1a58235074e118c4f2893b13c60f1c4b943019d460c0473444018f3e1f5450d434b87860a1c12b825100620d2c55e820b0b722ac43d787ff0f860f1c3fc434b87860e5c4358133050e095c1288247078a00c41a585b10b722ac42e08800878719440998b6686971054336806104a2193410582a70d220a3c5984301943e0d0c1b888c4850f0a1c15783490c8a18f419d86410c8e00c41668137072e04cc030830110d60d2c0da8235041e29642a686bb0a8224444c24371880210144eb434b872e21ac0308151028e0f14105818b13de0e9c1a185151d450d0e2018405139d0c0632888190cc90bde4888a18850f04cc2ae420f930e219c46f41b585ee231a0c5c64d157a17c41804133872e0f140188153156e0bd4128834b031621ac3cb87eb03ea1a84099890b0b06) (ReplayFast.packedGroup 6 0x424684808f1bde03bc06d843503da044e7a48d9881b7035406b80d1096612bc7218e451dd2137c77c4007821e38ec173810d18ea01a40848d09007e023c6f780ef167a2cfc7718e430966036c724844916721a9c35486af0daa10d450a8f9b1c7e07ac0f68dcb1b32001c7128113058e0832003c10d000e06bc4fd4007825a043406a80d1044a04bc1c187bf07ea08fc11e800709f5036e7718e430966043c71d82e7021a31d403481091a1200fc0478def01de035406d838f14f2427c040823382fe2d7c110c4e71aad036e6f781f11c96167c77c40c7883229d423d825f1aad0036320863701b6031c5a283c5001a0a4c81641fd83fa08da08dc11b131507767ff824707a619f4185829b157105d62c5875e8237088408d89ab0766055444e811b0a6626aa08dc98b04fe084c4a581751416007c48181dd109e0f1c508811b0f9627aa0eeca0b04fe084c4a583c7127228420baca1b142e16d4109894b068207740ba89eb09da27f20eec7f50c5905d6109827f0d1a0cbc2fb8175085607741438a1083bb192c77280090ec23d4c063417584fe17dc197868d0426252c479863f077a0a1c50887a5046640ec107817500f60dbc0ee42878426252c1de865d0e1e282a13fca1711c6007c48182130d2e252a124c3910f39088600f890281831ae4256809501e60c64060822104920a7418782c884fb0f9c24087f10fc2029213dc4bb126109e6286831e84ef142420d409381261b8213ac2951952173c13e8c7483cb07944db425b8cce195412c41d98272076212cc9bd0ca626fa12bc9930766259a013c543004d09560c38a6484a708ec00f825a84a3093400f88e8848b053c56d4243901a0a8c4134241894611f423a42359ec23dac29084b1162e0c4210fcae71019066e31d819a843b3b4c485421b9da6216210bce430962392a109c3910ea10846769813a841f022c0098934841711dc2e841d9842e0762056c0ad022107963c588f483b712f40fa41cb90161a1a0cdc6430c8e0e220cbc20908c9062e1538ad70939060e34584e112ba188a019c66d170500860108033083628c20bac0e7201105a67999036824f02c43af812703c5055e0ab808a82b30c9c3a54127824e0c7a0abc10d1e39051e0a38bd882ab1cac0e44073832e01cc0f04153836e125a03bc1b700ed0546325829881d313dc169400d8cda2d140748f53001a09ec7a5807a82970404596414983d61f920a3c443178d04a680881e6824318bc0f1411b8c962092070c2e708f1029e07b80a681bf060c6c840dd87260f8206dc327018d031608582dc817703843714087939e02844634035908e117441c403184b20abc1298970804f225c446852d1121007e0188027003e3b4c1cb8035168e0e341208b630dfa04dc0aa814904a2046c0438015080e037a043c5f516c6052437e8241068e0e343ac82770c6e24ca018c151003f007c01a8b471da6009c06d8175026e031412b80dd0a2a00c404380ba81bb17d406e4087880e021a06ec147024204a206dc01f006a0e345a380271da6193433680c50fa2145406e8560803f05d4062825701b600d45a380270bea052c271868b0242007c24f414b82a600d41c68ed30a7a15945a640db806a2d1c0138347071a0e5c0ba814b02b2054c06d811b00721ff205dc88d11221e8444b408793c2278c53f89e4806325cc4bd87a11309009601280b2804f021c76981570176009c5a38241173a1bf412389f50061037e4da87828063105429880df0ac639b4200803082af021c05d8ed302ae0d2c013824116c61bf409b8247002a101c4f5879f13cd055e043815181762abc01a40ab885216ca043ced3010e031412380ab02d2202c0a8840313b6277424589d082a3202c0b9818a81bf04cc27240ab880205a2043c175026e021c1cb8ed317121a2c0ab890b0a2a037c2038133015613544f240df8a2a141a043c0bb004e2d1c33683971da605d409b81530bde1bfc485858302a2159429e80df010e388a0c5c9bf0e8e270a0bac0bb1e2a009a0abc879132e269c4cc82ef132500c60188a1882a320bc40688391012076c42440df917621e44cb80df12f105360218b42828f0cdc11941218166041c119411b81b6046a06ec25704a20e5c13b8f15028e2af408d820b01ba18e208dc19b031600ea075c4e30ab9036e06d80dd0d6a05dc1c340c58dfa00d205dc38d006902262718a68810f087410a8896806b0e5c01a802710d60e643c380610aa605d201ac035072e0f1401380890bee021a044c0271da6022401a8397078a193405d80c5039e2d4404385f501d624dc3d5891b0f5a251c453894d07aa084410d82a307a61f3c433872f061a180c1a2845d1ece0ea2075c0351da619345a880bb011203ac0e583d50422086c1a0865d07a61a1434382e7096a0dd41bc891901260ba41d788d681d700d4769864d16a219744558684810f021c3ac40c58176022476980c5169221a2062c0bb01123b4c0628b4910b222641d7889c818b2d2443840bb804e0e647698089104e2074425880d075e213a044c3971da624b44af83410112055c4934089806a0d2c1cb814c806b02241cb80351da621ac05d8a13130a251449488dd04aa17dc30c40bb81120e5c0138ed310d60e6405d80c5124e0a6c7888ecb1039031604483971da621ac7888027073200d476980bb04fe))))) (q (q (q (ReplayFast.packedGroup 6 0x372c089808501ce13f42868e41128201141f2801f02b612f402d8d0903a609f43b884831c8a11ec39b8e4681cf007c0af4085803e0814092807904f239044a08179070a193c3e08dcb042e392c0f184fd039e081471f80e71c8607c407c806900f203bc087810b07ca01141028e3f012207c407c8069026210bc0a586a90109052e11d8e2507ca38fc1c5840d0b7a1a042ea41318e523f5c1c58fe116fa0b9423d884d1c7503be721804501f203ba089c079041903be38d86d080ff01e403f8b5e814f01e40c98e49000e392c0c68d5716be049407c817f167a2cfc31e864501de342401f813106fe0d341a382791c82052c0a68e43042e271c053803f1c9607c407c81d304fa391404e81b11c7e00fc725806902260584087ce3905d6043a0b0c08f056a2b7c15f8e4d01460bcc82f414d93f6372c0e9827d047d052e09282791c8200fc03c8941089a0a9c723836513f6391425e8dcb039e09f2098c079031a355c0e28b5e825f007c0b041139b9638fc72581131c82018c286816106b6255471283e307e2099c2168e451c721ca42b6817d121e175c21d411387ca0fb421640ef80f2064c7248007031a355c5af80f900d205fc077817b03fe372c04882051c7e039c02d80971c9607c4092834d068e0d3c0ad816107c6073c286810b1c720bac1d0810f12ea15b472283f71c86085c4a0886e821f15fc1d0809103861b9c2c0410b8b920ad2077c6450c7a03ba082c1ef03da38fc0978d9881df2cf459f817f02622d7a06cc4a31c89035e3ed8e4c81ab1c046cc40018fde0002007cacf1c89001e6f7810f18e9000600080071c8e000e72585951bdd000672580011c86000c6848def011e01bc0038e47094e06cc07781f1001e19a47f0873d01aa135c63a847b08fe120c7228e4100b20a1a007c0d7000e391c25381b301b231d40858e3b05c238e400787410e7e3f5c4878a15020a39141f4847f152e1fc429081078226372a082c0071c8e04141b48e2504762b7a082c47b090608c41f88e40801f06cc003800f1c8d03660038e47094e06cc07780d901aa1d0426b847b08fe120c722898f1c81035603c81b301aa041206bce4d01ae38ec0858c751bde06cc0038e4701aa09943a0810594f2088206bc08f00de001c72381b305ce052c6f7407f82fe27ea001c0011c86392c0018e45020a31d40038e471c9606cc06b807f1c81035e2538045084101fe72280951bde041c71d806f000e391c0d9807f1c720b840a5407f80be04140038e4700fe035c168825281af31d40a68e248007000c03fc6b1076201fa001c0071c8e129c0d980ef0006137203fc1b3000e391c253800f81de1372001cdef020a31d403780071c8e129c0d980ef0e7a000c0838e3b01b20b9c1708e4d1c721794007835f00722b7a007c10518ea001c723848d01ad00067258001047e001c72384a70366035400787410e7e29e44878a1500fe38ec083810b1a1237bc63a847f04be08cc563407f800e391c1728e3f0532342403f87091c8101fe03f832d0ada073c37d8dca853306cc0828c751bde2d84040817f16be1a8c6ab40d792b63902007c1b3000e391c07784d708fe11f46848e41020e38ec173800e8003001c7238e4b036600046848105020e31d471d80d70b760a9c7268e451676090472040d798ea01a46f780071c8e129c0d980ef0e7a000e001851302fe2d7c053c9fb1b95000e03487410e7a29e43348003010500060008dee801f2cec7264001811e001c7238e4b094e06cc06b829907ae19a40348001001e31d40858e3b054e391423f80a708b60afc16382c30bae389439a8e38853306cc0038e4701de1cf426b847f047f0a9c72241b3800e391c06c81b31c92112c2228e411dc2390a0d9c1b30fb606cc06c8e4d047e3b84720427f83ae1884533423f84fe392c0038e47095203bc2268c750216041471d8d091bde120c11f85950ff509fe0038e47095206cc07780d901aa1a741538e411c8a3bd4226809508fa00dc63a810b020a27246f78e3b1a12366411f82e700d607b482f41b3800e391c0778a6b1c86042c082806f094a10fc71d8d091bde3904047827f142a06cc72682e720ba08f60f581ed1b9603946cc41b3821638ec03780071c8e12946f781051a12023c13f86b30daa38fc35e83b100b203bc14c82a31c9608f472281b30b1e3bb211ec10b1c760fc41508e39053a08f2157c19d1b310a8e0858e3b020a342402c80071c8e37bc13f82990d7a0ec425280ef0b2a136a150c5e5133d0a7638180d90f7a175c34f4299800e391c23d847f1c8a0a1e1f8841884ff016411f847f1c8a0fc4063423f86d208f61478e24846f113c2248e411676390a112ce41021b1a747214007800e04263098e4c81b709846e54007821a31d40848d09007e37bc0778007044a392c11b894101b6020c087c17f16be06348348d5681b708dc72184b3044a392c0878e3b05ce043463a8069021234240478def01de1a9c06d843503d6372a11bc2251c96001c720810f1c760b9c0868c7500d20424684803f1bde08dc1538e45095e12042508dcb01b61b8a112c007021e38ec173810d18ea01a40848d09007e023c6f780ef01aa12d40f8838f14f208944a0909f046f043406c80d502fe1b345af422598ea37bc110cac7041b05fc5af818d0441036e353810f1c760b9c0868c7500d2) (ReplayFast.packedGroup 6 0x3f401f8e49088a129407a858f00c6135c684847b0299032e721803f1c9211140a58258816f001c01f8e4908a22b1c35883b10d5a0e74078800501ea163c26b84a71c9609840928dca80c700145778e4700022d4c01f8e4901ea163c07e8451001d00fe065803f1c82018c2868568807f000407a8b0f18ea0354684803f01e2163c00380b71c8e167c6f78e4b03e2039c72280ef1b9604c41348005167a2cfc0b282011c7e0f4430d8e3a8263001c3778a790dc503be0e9827c816f032c0008b0f18ea02dc251823e81cf0a9c06540d5800203d40028b3d167e1c545a985f901aa0a2c72340d5899a00040028b530e2a032c48288030197000407a8b0f18ea163c72180cb1c8e29ac25280fd016e390428680d508f6135c06cc1710e81035605b8e4101fa001407a858f000e00043928a491a120fc45638e450d6211fc59b40cb9c86000407a8b0f0b3e37bc72580cb1c82143406a81991b321484073841481ab00145778d090a1a018c07a859f1c9637bc0038a6107ba121c6e58e4503a615b440340cb81ea37bc2cf8e4b03e200045878c7501f2085c721806f0b1e001c221804501061a9c3568a79046a0e746cc826903321a8c3be8e3f07723f8205bc00501ea163c003816114ca3ccc23a4005967e2cf407a80051a12000402d804b01ea2cf459f87d0809700bc05b400f88f6123406c84d6800b03d40e7858f013e012c720800518ea37bc06a8e47001e032c53584510cea0fbc724850d15ae2922007c0f1000e2b1c00786ad1c960e745b840d581aa372c6f7800518ea012c72080f5167a2cfc0778e490a1a0a2c248841481df026407881cf0b1e001c0008ee31c86112456386a90d5a28541ce8223039a07bc7258e3f0976255c1368e390fb238ea06ac09f0b09032e2d6869d14d500166f780051c8e03d40258e41019600040988e49013e073c2c780070b52078c10180ef1c86111425280d503da2d5c28e81930dd503be0318113029e022a002c04b1c8200f40a780050226390a002c04b1c8203bc6cc81cf000e03d42c780cb1bde2d5c3768a150dde3e9c0f6803d029e00040988e490a3a05bc00280a508f61052025c04b019703cc6f7404b809639240e7800700022cf459f8b0f18ea0bf43488e4680970ff459e8b3f0a56012c6cc80cb040a31d409781950646066c18442059b9603d42c78007089e2b1c356839d024b2b546f740cb8096366409281ff1e41012e065851d1c8603d402581cf0b1e001c10680a5040a1ae2106c481047d032e07a804b039e083439686b901960294721847b090239142f480f5167a2d42106c1cf01ea163c0038205873a2d5c6f740cb87ca1104025858f000e2a742168a971c8e032c2598e451c9a37bc1f586171c760b0c3068e38838b2b1c07886f68387049400f8b1c83670b7c07641939ed63d84216801902dd05f6080800700022d4c23d848d1c8a128c355400f8202001c01f8ac70d52285405287f308f6003a0b4c101000e05a2097c12500aa065409741778002207c1728e4d0db638fa0b8cc75000e15c20b0c00108f6120c0afcb531a1103d60af80f50ab9057e07a85151c9104c60d0801281cf31d400384931a12121c72280e709560fa407883ff08f604c421986e303da1a9c2138f6107ae05c422d86610b6e18042ea413198ea03c401f80070e61044e031856881eb001c0878e47022639240af8e4302c2366407a8177026206b441a413182be390c09883ef021e391c0898e4902f7164434c8e4a826305dc63a810f1c8e044c724815f1c863904098800702f3299435883b1048208fa0bbc10f1c8e044c724815f1c8605846cc80f500d637bc080859703da1f4c0bc8e4102ee0fdc07489af1c8905e60878e47022639240af8e4302c2366407a8def0b2e1f4c0f6810100d60fbc0bbc295098e38ec72685bb09520b9c35240f580d6000422584511c8231d4285828f052a2cec1078e251c7639340a78def020612a4173859703da03d4684872508f6123423c80951c8905860898e49021e391c0008161089611447208c750a1606541074161822639240878e4702be390c77b8e4b0b22001c41a814f054e391472589c1038e2a920afc1131c92043c723844504b214642c18e4a829714740a581951b3105360038ac70d620ec40a685191c9637bc2f3847f155a39120a6c007158e1ab41cf81310aa9052e28c851d1c9641a46cc41318b2e37ba089c13108f6044a098c10f1c8e1434720813109fa001c0a681a1029505360878e470a1a390409884fd000e0004526814b98ea011453286a907162df42048e4307ce08fa098c001089a2c3c63a41138a1a39040878e4709fa001c00081311c862c3c1538c751c8a11340228a6508fa0f9c08941318a1a39040878e4709fa000421f83e50aca053c0cc81a116a636646f78c751a12011412a848302272904354410f967a2cfc348410b858e02ea077c1950079039e57b8ac6814f147412c4007800e37ba02bc0f716360292003c17f0002001c63a80571b3206045268d5680ff120c3b8405782fe27ec0038c7502fe000403f8056810b000402bcac31aae00046e581d100ae26847128d09052a38ec26587071c7d01fe0bf800718ea0154000808a800f05fc03c818d16be355c0928007166a05da003c0a700f2064c72480071c9606346ab8b5f024a03e40bf8e4300fe)) (q (ReplayFast.packedGroup 6 0x11c00380031c9200b4720844b09fe0cb403f86b700322d02016c0031c92391c07b80051aae011c01683ef00ae391423f84a3014a1af41d8817b09b5015e153802d8006392472380051aae011c7218445094a015c23f8e4507e237bc25280051aae011c222805708fe391423d80f7000e165c5918743073a088c0f88aad1c95000e72380f7000a355c023802d1c860a9c722847f0946029435e83b109b6163c7238583000500b672380051aae011c252802d1c82120c21f8056805b391c06080051aae001c00080131bde06746cc811503da031c722847f005a148c2c78a38818f00146ab80c10002004c0ce8d99022a37bc02c8047000e0fc4063841b0d6e13f45a040c19c8e00146ab8047000e31d417e8e4101822b1c0e286b108f611fc1d88e45019a2b3c72540cd84ca37ba060ce47000e31d417e8e41100629aa047c487009637ba00ec0051aae001c6cc81ed003a023c23d825f005a1acc1eb904b14da2b74721408f9b3200740f680051aae001c0608e41090200b42c7808e81833664002803d1dc606ac7218a9114ed023e0008693123e29f200ec1ed000a355c08a806b03ae03cc0238095000e0004533827f0dae3e9c779858f142a1a24377825f0286050423d848109fa390402c8417123e0f8c72580c10039020623d8459090e12240788e411a121adc35c8a15011e03cc21b8fa7073a03346e58b050101033607980051aae075c07a8007022e2b540a4836b09fa3b1c0f98d99033a157a040c08104064182040ce4300de00146ab80070002392c10b81f1014e41744ef82df1b3207fc5c7404b9c8612dc0008b3d167e03340408c75152213ac72580d31a12014c0254081800a355c07c80810d5a0e7408c81cf03ae2a3c6844119896e000427580f5800e163c2cf822303e2392a040c0050102355a066ce43000a355c00380cd18ea010407c80f50dde29e40418edd128103d672180cd18ea03e40028d571b9607ac0e884b7000e0004111858f09d503366e584b7000a000454884eb1c960334684805303c202d2072c0051aae074408b80071c9217b407240f1800a355c23d848901df097c68440e980022e3c25b80051aae1b940dc80e91c7621cc17c8b5c81d307ac0008b8f01ce393406c81eb012201bc259881e81cf001c17d83071c76035471f40db800a355c06d8c7501f20644072cedd1c81036e002852b035636646ab8117000e00f472085ed0d963d8457180d9960a390a06ac0ff0641034e2c78def011e12c403780051aae001c00081f101e6075c303822305be1bbc5c78fa703fe366429089de819b00146ab8047011e12c4037858f000e07dc0ea8def01e62b541f586070dda0afc16f8f7903720a7c39b894f1c71032e4d187950bd9029e290805b13f6366203ccd99022a0c42031ce47052a00041478059011600c4721825900b6392c031858f094a389471d8103000213743a287431f360e744ac8055013638e2031c68b0c4617d420a405b8a3214841578e48806300c41f7805b00b2106a02dce4700620fbc1538e4500b631d407e80051aae01042c780071dda15bc3a0405b88f611fc20b805f1a1101560028d57000e081c1018d991bde372c0e88b56806300c4720858f1c8e001c6f78055000a0a9c02d8d9901ca0674042405b9c82391c722847d094604042c780051aae001c0f6802d1a1202e40e78b5702321bd202ac17918e900fe5328f33048100c60028d571c82391c72480551b3204546f785a903da131434a81d11b96080c2c6400581ea00fc0538e430062366400280558b52081c4694005814e390c25c8ef5014e390c031803f000a0fe418480ca806300c402a80a71c8603d401f85a9098a1b1a02ac031006e029c1b28e428063029c72180631c8200fc72480050062112c2278e4718ea015400f8163061213dc1b2403182ce029c7218063007e001407a8b3d167e03346e5803118ea015400f8163061218ec32383fb0b5213143e240319bde018c720803f1c92001407a858f000e000403c80b7035a1ab41ce8ad51a12025c02d871516a605740ad80e90eda00c2066c0cd1c9600fc724851b04b1033600280cc816f011459c40a780c6390401f8e49000a03d42c780070882029c27e8309025602dc6cc851d15921d247b0823503e6036c72540b781ea029c031803f061204ac27e8e4107ca392422080050b1e001c00081c71bde372c57c8e4b20ce065463a804501f2020c35486ad07160e745be8ad508f6057a053c005016e342405381c31b31029e01f8e4900c6390422080a6816f02dc07a8063013e15e205bc001000a2d4c684841f007e392407a858f000e034c6cc851d016e085c6f780d5019a372a06ac4d115a9034e01f8e4900c639042208005000e034c63a8ac70d4e3dac4d18e4b152a081205bc03f1c92018c720844101ea163c003851d0da21cb41cf8ed30aad018e031810f1c8d018e4018e43007e3924002800700021294222806301aa1d0439e8a79016e391406c8d09158e31d40978d991bde14740f6819281b312345a940d59006390c03180d5007e39246f785e708f6292206ac0050197007c2ce40b7807e3924222800501ea163c0038fd714f22a5c0a58c75158e37bc0be8d0880c700fc002800100c600dc1f880e91c8a1c94684847f016e032c63a406389fa390c01f8e49088a032c63a80fd01b2) (q (ReplayFast.packedGroup 6 0x146ab8e4b002631d402080f901061ac41d886a700523d8453c80190022391435f8e43095601bc04a8e470006342402f80251b3204540f6816d086a007410182091b9638fc1dd81b8804b392c00c80031a12017c04b8e4704b21afc72180111c8a12ac1f48007000a355c0098c75008203e404186a71ed610bc32f86b1076229e4037852b012a2cf459f8207003a07ac08281ef1b9638fc09687b507060fd401d822915120dea00ec09700223914255806f012a000421a82df02ee03b471d84c91c9a024c71c803709b1004e00c801d0b060004009855b00c5000e0028d5703ae000a00ec0010032004c0ce8d990022391435f8e43095600146ab84bb0b3e13ac23d84931a1203cc0eb801d005a06c40ef87908033160c72080111c8a1afc72184ab000a355c003858f0b3e391c080847d007e135c63a873f0e8628541ce825f1a1202e44d081cf033a2d5c6cc4011854e00646848def000a355c0eb8003004e39040278011000e012c23d808118ea25040e2401980ae37bc02e84891c8e11ec0028d57004e390400380751b96024408b81eb03a20064061808f016a027400082df01da082471f82f305d60b947268e3b0bca0b3c01282b68187001403a81e0803310fc25283e500de040402784351fc23d94365871d1fae050420580190bb101d6047805d091e004459e8b3f0cf2168403a408f80ba122472380271c8210fc2528def020211ec0028d57000e392c04781f10b2a088c26b81d10e8205a46e58fd718ea029c58a40b580ba122472380271c8210fc2528def020211ec0028d57000e1304725808f03e2165411184d7039e074439e8dcb046a071c6cc405d9bde009c720800700ba391c08080c3097e13047218e4b011e10fc0f885950446073c07180b518e9030e02b80c300222cf40638c751026032c2d080330f35032e0638c7501c6030c002807503c1031e02e8e47004e390406185771bde00146ab8459000e29943538f6b00522c54063858f00ea372c08b81eb03a226440e040c7800e017472380271c822994356839d018637bc08080550b19030e6f7805d1c8e04040138e41000e392c0f88595011e088c0e780e318ea113405ac16904c9023e02b86eb011e001c0138e410dde29e45328c751fae392c6f78005162a029c02d8235010b02146cc408f804e390421f805680ff00bc409405d9bde0044153804a806f11ec4154031852a38ea013c0051aae29746848027018e000a013c011054e023a008c0d91a1201fc0088e41091a3ba2008c027039e01fc1fb84bf0022372c01b8e4b03ee00146ab811701b23424724800709fe17b436586d300520f040e083630912391c22585910afe1552013c07f01b2342402e80530022372c72480051aae000405a8489091a0c6c01880c3004d01fe06c8d0900ba014c01b8e4b1c9200146ab80011c86146403f80b508f612242468e471c822c54578864880ff00dc7258e491c8614640028d570022372c08b8007039e032c7208edd1c8e01fc12c405d806e392c22c80e6806f00dc06c8d0900ba02c40028d571c92123472084ff0912391c225831b0022372c43e80051aae030e0e88dee80bb001406c8d09006e123418d8e410002355c0088dcb022e11ec2448e4700ba02cc0e780071c9217b436983a30c92015a02ec0051aae392427f804f0896001c029805d18ea389453286a907161a242078145049a22f201bc4c1151a00dc72080d91a12000405a81cf1bde00146ab8e490022372c08b80070bda10dc0f586951c8e03a410380da806f004406c8d09000a00040f08724802300447258203006e073c79b4037806e391c72480d91a12004472584c1132a39040028d5709fe013c7a48d991bde165c4614011806e391c06c8d091c9211640028d57000e164406680f11bde07c4061810104461bbc3758fa7087206146cc81ff025a0044720848d00fe034c04e800101da03941af40118202164400381f104461bbc21c84370dd6027422c80051aae0004225818f0016004406981b30cd103c606c8d0908b200dc72380cd1c92164425380051aae001c0e780e308f6123472084ff089603c426b874108723b4c2ac40f1806e391c0808dee819b31d407e80cc81cf31d406680f91bdd03962eb82df00a6204c01d82bf056208a41598e39055620fc07340c38b2600146ab800707c60fc41fb8e411c8613fc2208519018500de06c8d09006e392c24484b71c9200146ab8007132a3ba41b18e411c860f8c6f784ff08822be201bc48904062ab401b8f2081b339240028d57013e011c6f780f303ae03640018e4b01ca372c76e8e4109fe03c46cc84cf0b1e01d2078c1e7152903966f780d91c9600146ab81d70006392406d820701d210dc07240e98dde03a206cc0051aae392400380f303e2075c2c9800304463b743778e411fae268c06c40cd819a3912069cf6b0b22391400384bf0986390c72685190862172c3338556819b39240668e470b2231d42288007000a355c02080830d5a0e7c1538e431da614642ab40cd9c9231d400084b7019a13ac0028d570082001c23d8489090e3424720844f018e0712066cb3d167e1a2c33f40c783ae37ba060cee31c85029671282c71c76187c001407f888a015e1538e42805b01ac0028d57008e001c00080a5094206fc16f89311c7d0066125879e8007391c07b80051aae) (ReplayFast.packedGroup 6 0x106c02f8a3480b7048416a405793f2082c503405591fe29144234053848a1d9c43f814f0926078408f85a8809f166429581e70636027c242404b827a108a023d01b03a20722021c8270e2e208201fc3d31ffe0c2c123888b05ad00f612d88368077153c2a48754806f0fcc13b402d8bea00b201ac05f0c6900c6021909e805b1a2c044402b81a20c92014ced31201009e4c2866b130a258c29d8976804b235444a400f801e229a00bc5d7108e005c763401d803a316c0c08c38803b063406f4017806a2142009c339210e188a008c5fd0ba5003e12889468017196c2be84ed0a5a166c78b87190d061a1c0f7810109520bcc5908528800f203c38b8810800b16dc2fe85e0800300046f7400389923d4a000c0051aae001c000800b03e2043c72380030202165468480171c82004423d8725039e088c3778fa70026390c00780788027043c0018d09002e3904008847b00be0fbc20c4011802e3904008806f1006390a008c00b021e391c2ca81010022391425681f1012a11e408780031a12005c720800b1c8e165408080111c8a12b40f88007003a3664012800f1676393417382ed1c7638e401581cf09b618a4111400f821e000c6848e471c86004c5358445001e2682009c0111c8a0fa453c8fd7021e391c08080051aae001c5bb80130efe31d2012c10f0016391c2ca8101002239143a08eec803b00146ab8115002e3904087800b1c8e165408080111c8a12b40f8800709b61d043a18fa7073a05b4188822706ce390c1e783b51dc2019c71f4017821e000c684800b1c8e165408080111c8a12b40f88095000e11f401f8c751342005c225843f1c92390c0ce82951b3238ec03580e101ad005e1fe810109ae1d0c1ce8223039e02e2009c00b000a029c290805b0109003e0ce8e4880170044722800b0956390c25780d68017004c725800b001e0074723400f801e39340098e49001608dc63a8029004a38fc0f78e4b0022391404a80050002005c720803d0356081c34e809b1c8638e4175806f06663e6c14782951c4a06ec71d4017801e39340098e49001611043ed8e428017003c72680251c7e07bc0098e491c9600447228095000a355c000800b18ea010407c8b39006e1ab417282eb073a38ec04d801700aa080c68485971b960b3c72381d1032215ac720400b804a38fc014800b004e0b94018400b8026392472580111c8a00146ab806b001601bc6cc8e430076391c34e8e4109fe11f4016403b80de390c72480051aae1a741b28e41062613fc3e640279c96003c72684c9004a38fc0f780111c8a02540028d5700020ccc21a8f9b0dd6005c684809700a6009c0e781d10166372c15f820301da0bec05e8e3a804f07bc0088e45012a10d4375800701aa00c200bc1ef000a355c00381d70006035430b8e3a801f009471f81ef0026392472580111c8a02540028d57000e17ec17980171c82003c684804701e6075c01380370d3a390c03783e916221c9c13a86eb01aa38ea01bc069006d009e00b8e4100263924725802718ea11240864027801e34240028d5703ae03cc00b8e41004a38fc17981ef1c96004472280950d3a390c037905d142a0a3c0528318801f005c72080131c96000459e8b3f001e007401340379f062ce2007c0171c82009471f82f3002639247258001167a2cfc34e8e4300de003c013ce47097615ac24985f70b4613aa007c1ef0022391404a8007000204042cb86c90c0e0ec40e7800f0e49005e00b806f004d00b60088e4507ce00146ab804f000e1024391826b0286073c0e881c71b95005e0098e49002e1104013ce430d7e392a00bc0111c8a02540098e49004a38fc0f782f3004e31d400b802981fe00c200bc0111c8a02540f782f3004e31d41f380051aae13fc02780071fc2417439384370e42215c375840908f61204684805301c6204c0e782bf01aa17b471d80171056276471c402780d2113c07c8f83016d00960098e491c96004472280051aae0004104802509760bfc71c80271c82013c27f83e7005231d4034844f01f202dc3548a79071610242408d09012e1b6c726809303d607b40834029800a355c0098e49004e390427f8e4b0022391400380010052393408e86db1a1202642408523022e372a014c0051aae009c720804f1c960824000802509760bfc71c80111c8a0bb4014826d0132025c6e581df11de34243b28481094100a60088e451c72176c72080051aae000459e8b3f1c760a3c712822d0f7a0dcc3858d09011a1fb423d807f09d5009e7258025004e31d4104800109760bfc71c828f052a389471d810901fe00442e68e44804f00940098e49004e1124060402781f200146ab80411c960824000802509760bfc71c80131c922ce43548a15004e34240eb80a30fb228a41448e3a804f1aa434486a70e0600146ab80410412000425d82ff1c7200447228007012e15ac57786db04f609b415f81cf1c9a24ac16f8e3b13b20ab43de80170bb900960098e4b0eea160a00ece490896111411240139c9600447228095000a355c00386bf1c8601bc2558013021e391c0018a6b0202342411e89a1052a067471d8d99022a007471f811d1c9a0b9c53784250cc61a1a00ec0111c8a025400cc2630daa1c32009ce4b000a355c00380010032004c63a804101f2020c3548a15003a12ec2cf84eb08f6124c077401d800e)))) (q (q (ReplayFast.packedGroup 6 0x19dc01c849300be1e3c3118a530836031c57a80b9145e293c25180a714760054318867700762d3c51b831d12b2000c7cd8095148500ee00a80a70cee0afc19482d700c607a404d40398026192c20a847b014e28ec50e803914be0b9c43b8af5145d00e650e864b082a11ec0538a3b0cee184c24d83f10a220174517887705c60b84519807d146d008600a80a70ce619dc18b859f0071004e00980210075011635f80148077029c339867700731f6c311402195ba004e030864b00260064335813280330184325841500320192009c061002a192c00980650042113422180bd17a9008603080650c96006600a80bd0191004e23d8015014e192c326801917b22de4009859f0926159c53d817f01760afc16389b31651004e325855d014e19cc33b86230c9600840308015160e004c5e883f10f1e2944288811114f62a8406086db03ae02da009c015160e163c5ea80a70ce619dc5bc80fb08f601a42518eed0e7a024c5d582090025006632581230cee00840348061002a029c33984470076138c0418b0d008a20ec5f1803907c612ac00c8b2f010a05fc0c390671595006601c8b0d014e2dfc00a864d156a02b400c86db1761021658680a716fe2bec23d8069002a1ecc00c86a70d5e2ec41eb8f9b0db60c1c22d8959015a175c15b8b64808b2c340538b7f002a192c1f8878f14a214445408111154e2cbc36d818d03ae06f45d8403b8c960184223855d002a2fbc2718582802b192c06280a300c200ec00a804500ca1054271821c80cb2bb40a3404595ba031200ac64b002a03140758414802b0314042803b0146005418b80610c96138c018ced30265005600a8031095a0a9c5df4031960600c43098bcc806302d4560818703e2029c5ba80fb05ce00c41468b24802b2c0c0f880a716ea01a45dd861309622f340488fa7016a2b0400a8521030e068c4ef8a9e8077021405180c5008a2b4401d80b517e900ee0538b8500c2028c062864b089e11245e48bdd082a124c032847b09c62a1401d8b32808b2c4c0c381ed014e2e143098bf905ce03ec03080a517920114221808f17ba12bc1538be8814b029c5c282e70c961054243849317d202945424085814603143258061010a0c5c27184e1082a2e4422182711729021603080a30ce6192c5cf85ab089e11240428b91172a044c0d7403b8076042a051c6730c96032c52d80cd018a2894325855d019e292c29080a3147d033e030852b099a107c22a40cd8c960334067856314ad028e52584b100de029c51d864b09c610545158a4703e20f943098a5f01223f5c21982810145033e3258530819b28fc339864b033e032e52b85ab0a29031606280a70ce619dc31180610fb6033457f86730c96032a066c0c50ce6192c52b80cb8b5a1572064cbbb1786111c52340b985c602e451940c7814e2bec0818a3a818b19cc29585a715d5030e32584150cee2ba40c540c196022cba03ec5e500f902f62cf855c81730a0451f40b7814e2de45d58b07099629ea05ac64b033e158a059cb91092629ca053c295014d02ae7698006814f0a4c3258677147e187c5cd8061089a111c5c88b95082a0a9c574849a814b12bc41840a39466292c2e78a5e80c3096c03040a1934229340f3406180c2007c47a80a3118217dc4b380a501420724346832f0cda037439d81e4814b095c4c98967003e23d405181dd1181028e00f88f5137609345d340a1939a259c2fb8fff048e0cac16b811b02e605aa04ec987049a23b204cc12903c50176288805c812f3b4c08d40899da6266200cc0890031002e044800a806302240184095811207e2049c0890da90246044881e811f022484f408d81123d9203fc08906f9019e044905c80c7022446b404381123cfa01eca27034e001a00bc4650db6020a00ac64b0ac5001e01e885100ee212400b884b003e001c00a8091105e010c19f85f50d1a00f442885b500c618cc37c86cf101a091c5c34063807a214400f8007012220bc021833f10120b2c4068fff065e091c4238063019d005600f8015027601dc41e80931091005603f803d10a201dc1218043003e001c033883d115e211c2b680150ae501fe03f801f0162019c22c81270e2101fe425883900ee20f4046884880cf019c14d803d00fe2142033c091105e019c04782471545023e048882f00ce212c193803d10a220f400f8007031220e41ac82d90275019e00f821f003e019c003407f8e5e212a03bc03d011e025c048882f003e001c03b8b87101a02544254077808601dc00f81c9000d01de4048097012220bc347801f000e04dc09d884b0086233c40685f91dae23cc5a5884700fe01da04bc84b048e00f445c8850812b233c021403d812a00f44248091105e1a34336801f012e091c10f832f16e61b7c42380431012054c41e4097812220bc109881d003e143c003403d812220bc04a84e3109617bc064803d023619642fd80ab1085025608d883910960e0441b403f876600fa048c0910085024e3d088428123007c00380910a662022048c3b3003e0554003408f9086214441c884715b20a9200bc017108502362f58842811723dc42e80a11141022676987f7012202542ba84f10fd10216325851512a1020e2fa88e6804b009442340818d1a2a2a03fc9a1018a022a03cca99153619e203aced311a1019e7ff804280c70a6c1d5405d882a) (ReplayFast.packedGroup 6 0x14055801d072e004c045401d8f4a0e5c05580590f4a02ac271813703ea1a3c2d686990ea20e445628297012e029400e408b812604e404540518f8e0144843403d83ce0e6c4d081e113f600f205bc391010102d62be80a109a902ce046809a815b258404b406188a20182052c42900c1028629a806081071a2c041408d8ba2000a039c0850006003404383b30ba2026a02ec3b3010900fe01f80648027004c04b404d867e0cf4039401992d2001a006c75100320034034832f0d1a17dc31185fb053600143e78006801b2aac34685f70c26003402e4043809a010c0468027013e0294117408d82ea00a4029c4730135010e0218087009f05d404c404d8bee001c002804300a60134027808d0bee00fc013408d8bee08bc01f80a4809f00a42398084809b16d4050808f010e025404c865b0afa08bc0e4833f1ffe1a1c3028603026e0134316824b077e013c27a84f309a60232029c09b00d600fc04f400780a6001c796801f0ba6009429240a98fae0016769800480b33b4c02c409d9da6027201eced30079003e769800e814f3b4c4d840a59da622aa051ced30db9028676987c8813f3b4c4bd409b9da623f204cced312bd025676989a681273b4c47b40919da62742047ced3132d022e7698886810f3b4c47840859da623b2040ced311d101fe76988f880fb3b4c463407b9da622ea03cced312dd01de76988b080e73b4c48d406f9da625ca036ced310f10196769887080b73b4c45040579da6217200dced31121001e769801b000e227a00dced300ae284c34680610006014c00d8a8b00ca1b0c4f640079da6000c02b8a1300a60e5c2e9898d078e001c4a683930fbe1cca02bced300a60e5c2e9898d0006011444f81b7075a406a029ced3003e174c4728005049a1182003ced303b2001a024c5f1090e1d72021c01b010100d62ad82450ece014c01a401b803619bc14b879c80370124338832705ae415433782bf079e093c11c806d05c607f41ef8fe9200a006c02140498cde0564147807b07b619bc338866d057e0f3c04c83d904e601cc0fe80b105a2093c05f9017200a3fa45ac82910856010c256826e808b25f43478249064e2b3402280a900ad01161938acd0d1e09244be804912720114050802f0bee10ac39c836f0006082422f4057851a016a002c06f00ae261c002894713ee1e9a037c0571352283c0378986800b26a44e289a900d200144c3406f8426251c3d189f8800b286446f80050235015e1e7805680d73b4c4ce40018002183a019c001006501a60008ab2805f0004017406780022d42032c0011da9018e000861a80bf0004348405d800219e202cc8fd0272224202ad0470582161a028ca3d040e156c0d440498002209434785f90ebe3b54058891d1372404414282da808b0004412403991c20182012c3b303b900861d9815480073b4c0128061048e00842fb832b05ba027c00189d3140e100c01c88a5140900e60008a070d1610744b48a0c804b000c4e98a07115a018200ac40300c1000e50389830006005446c81750049005600a8982804b007c47f400380063b4c012811b140e1a2c030838110be274a001ced3004a000c503855b13c600e4030403b8a5e018201cc47113e5000e00180251da601da018c40500c1000e0308031000609744d282150c12260a018c25d1129009600180251da62692012c7631da6260c00f8025057a216a012ced30a662252001ced30006008449c8983112a007c02a4003803e23fc4c1833f004a0084001801f11fe22544c185f70d1a0e4c28f89e30b06242c5d1873a8043260c50388d9002b007c46788fe8007000c00a8ed313c622542348942802b3b4c0018a07002a1bca00cc28d1545005619785f7002a283453885fd02350056346815113a6046c009c38100c1000e00f8ed311fd000600c80610002004c00180a70c962e945b782e7002a2e6c0108b9508822e441478415163e11ec43b80b28043005456e8b9a802b0184000844508962e540618b908003000c00082970042067452a40018042000400980a70ce6192c33b80bd0c450006001829714aa000c1478297002a000458f4015800606845cf40018062000c01c801502fe0a0c14b8061035601140e7803b002619cc33b8ba515762e845c8807900022bf4173806b03f612d40288115045603fc048806700fe10dc2ff40458006004c33980a70c96038c041855c8073000c1478283052e079c33b80a705ba00ec01c8a728077029c5b740398026029c01c82e705e22d5201cc2c700920184325864d10ee1eec23d8ed3010e022c09986148063004c05386730cee188a010c003052e2e7a009c01300330a5c00140158c962bca009c0130c2600543ed8b94802b2e6c030864b088a15745cf40138c2619cc009889b1729004e053800300c22dbc5cd81030b1e192c33b806f094a10fc5c8841500b2106c23d835d15fa0fc426d849b0e7a04740498b8c8007011400a800300c2004c224844f08a200642718bd4802b2bac0014013800601843258013148e110452582a70a2a2b9401840138026000c325841509c61452009c00300c2029c33986770c46294c222844b14962cec52340038026295c00a864b0042292c0308003148e10fc05e8a528007004c52b80150c96048c0018a25164e419a001c64b082a004c52b8021149601bc0538a3b0ce6)) (q (ReplayFast.packedGroup 5 0x1c04c8005001e233c03d400f800e013a006c00d001e001c04b81cb07660294035400d801a003c0118031000e008403540318afe000a006c01f000e00340368099000e01ac3ee8002801b003403985f7007e00340398533001d003600280230fae003403a4025800e007c02e80868047007c006809a8033011c1ea400f813e00360528096801300140068096800f01a40048097000e19642fe821d0d05003605285b28017002c0068019001e01f401e806e801f0064007800b027a008a00cc0190016007c05b801f010a002c006803100b5003e00f801900160034007805b010a00941c98081006324440348006804b007c012800f005201fc05585450005003e00c800f00150096004800a80331d44005c01f00160064012802b8052014c042402580160064015802500620cfc7ff803300aa01f2019cfff067e00cc78280550a9900ce02a80748057002c00c803100de009c0258058804b0064018802b004a00cc0134025804a002a019c4570b7e0012015c03300150066005801f003201fc015807d00670094037402b8032007c03f80050062298a00cc031003e006404d84ed0075006600580190b1e00c4022804b00be04fc015803280bf145c0014045800a163c0e781c91ffe04f41268033867e182482384530b0e03fc0f582e1062a1c4c11140198062006402f80768033001434580330031002e0058005003e021c04c80890062012c0558063057219f414d808b0b861d3c022408b800a091c126861d00f5018e0028099003e021c04480310a3e07247ff806d026e093403d875f072a00bc20a8b928017007c0448099012a021c018804b001601aa02fca63000900c602f80310111017e00f803100de01fc012803d00f9002e3d1800a80b3016404f402b80ca00ac19f805480b31b04005403180620012026c04d004d014605185831d8500ae7ff802b06b1013610c8064808b1f540034011800e016c05380110f9d00f64678004807700ec280402b80ca04fc03740238fce02aa00bc135000d004e00f8072801f0e4400b40098426003400480230026003c1ac40138026008e19a801f0d1e10f4059401d8ba201d200bc04d06a9004e46d8009866a007c00980090ed60842004c13703c21a3c004833507c22b3400b805f0d1e0cd41f0801317162e0200bc20306dd0026034813703c201140f3835d125e1414011801700c63d74004401786ba04dc0f3804508ca204c034850513fe017a009c1370d1e003400e801303ce078400b835d0ad60c1431f8a2d00c608041ef4017826e0074009868f007a078444981e7001a047c182833507222b34015801710d900760288a3c8027) (q (ReplayFast.packedGroup 4 0x34000808f00d6019c00b800280030024005800f002200041d9806480230ecc04f4001801e002c00083b3016a009a007c001001b000c051800d000e01ac23387048017002400f80110006000400583d5001e013447d801a8023000400480070052015c04380b50135003e1ea80190099002e003806b00da1f7404c400189c6002c34585af001e00442fc80090016003400f81db00260cac016818312d60002009c00b10a62c2c5cb401189c61a2c2fc8007032e177a007c01f001e026c012808c801f02a402d800700f6002410d853300ed0026007800900ce0042004c009002500460048005003e004404b400f8012007c003802b010d0026001800b001e00740da82a9001200342c180a31d2a0084028853d029e1d3418d864300920a5c7608061198900860e7800b09fa15940bf814f1afe06940cf8cc51c3e36ec02080f9022a280200ec00f0be20024005800d0162062c00187670b06028c2b2853d1d85003e004800f06a2002c0218005001a007404f80270142149c001401d8766000c467801c8013003c0048021007a01d4823830b0cb60ecc48380828013002c0108035013e196c2fa84e3004602bc24c8157054e00e401685fb0011008e0058413000a008403b8351013a218c01b8352804302c401080b10af10086038802e801f) (ReplayFast.packedGroup 0 0x1405680030002001c0028015012223ec03c4007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37210 : (runProg 6 (evenMask 217) (s37210,get4 s37210 0) p37210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h100 h107 h109 h110 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u56 := (R u120 Z2878 120)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4688 u114 114) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R (R Z5818 u109 109) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z6715,Z1723,Z1723⟩,⟨Z2838,(R (R Z7444 u28 28) u80 80),Z2838,Z2838⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4996 u100 100) u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6082,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1931,Z6814,Z1931,Z1931⟩,⟨(R u63 Z3231 63),Z7715,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5401 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z6316 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6940 u80 80),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3505⟩,⟨⟨Z547,(R (R Z5562 u93 93) u109 109),Z547,Z547⟩,⟨Z1384,Z6516,Z1384,Z1384⟩,⟨(R u63 Z2418 63),Z7157,(R u63 Z2418 63),(R u63 Z2418 63)⟩,(R Z4020 u109 109)⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R Z4817 u93 93) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,Z5958,Z779,Z779⟩,⟨Z1767,Z6740,Z1767,Z1767⟩,⟨(R u120 Z2924 120),(R Z7474 u80 80),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z267,(R Z5206 u124 124),Z267,Z267⟩,⟨Z1027,Z6142,Z1027,Z1027⟩,⟨Z1977,(R Z6841 u28 28),Z1977,Z1977⟩,⟨Z3325,Z7771,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z404 1),(R Z5434 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1213 84),(R Z6364 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,Z7018,Z2207,Z2207⟩,Z3635⟩,⟨⟨Z587,(R (R Z5627 u109 109) u115 115),Z587,Z587⟩,⟨Z1461,(R Z6558 u28 28),Z1461,Z1461⟩,⟨Z2486,Z7243,Z2486,Z2486⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4869 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z5992 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z6764 u80 80),Z1820,Z1820⟩,⟨(R u121 Z2960 121),(R Z7589 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5256 u100 100) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z6202,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6864,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3384,Z7824,Z3384,Z3384⟩⟩,⟨⟨Z461,(R (R Z5483 u109 109) u115 115),Z461,Z461⟩,⟨(R u57 Z1248 57),Z6416,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,(R Z7071 u80 80),Z2253,Z2253⟩,Z3691⟩,⟨⟨Z621,(R (R Z5680 u100 100) u109 109),Z621,Z621⟩,⟨Z1574,Z6608,Z1574,Z1574⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7284,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4953,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z6028,Z932,Z932⟩,⟨Z1888,(R Z6789 u80 80),Z1888,Z1888⟩,⟨(R u57 Z3033 57),Z7639,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5303 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z6256 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2064 120),Z6895,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3441⟩,⟨⟨Z490,(R (R (R Z5524 u93 93) u100 100) u109 109),Z490,Z490⟩,⟨(R Z1337 u94 94),Z6468,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2291 u107 107) u124 124),Z7120,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3868⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5759 u107 107) u124 124),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6652,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7398 u80 80),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4749 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R Z5828 u109 109) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R Z6721 u28 28),Z1734,Z1734⟩,⟨(R Z2848 u56 56),(R (R Z7449 u28 28) u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u84 Z184 84),(R Z5012 u107 107),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6100,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1954,Z6822,Z1954,Z1954⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7741 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5419 u93 93) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,(R Z6324 u80 80),Z1177,Z1177⟩,⟨Z2164,(R Z6961 u28 28),Z2164,Z2164⟩,Z3524⟩,⟨⟨Z553,(R (R Z5577 u93 93) u115 115),Z553,Z553⟩,⟨Z1391,Z6530,Z1391,Z1391⟩,⟨(R (R Z2451 u109 109) u127 127),Z7166,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,(R Z4041 u124 124)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4829 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,Z5968,Z811,Z811⟩,⟨Z1773,Z6744,Z1773,Z1773⟩,⟨(R u57 Z2946 57),Z7517,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z287,(R Z5222 u93 93),Z287,Z287⟩,⟨Z1044,Z6152,Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z6847 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3352,Z7778,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R Z5438 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),Z6374,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2212 u171 171),Z7039,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3644⟩,⟨⟨(R Z594 u80 80),(R (R Z5641 u114 114) u124 124),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6572,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7252 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4887 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z869,Z6000,Z869,Z869⟩,⟨Z1827,Z6772,Z1827,Z1827⟩,⟨(R u121 Z2964 121),(R Z7593 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5277 u107 107) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6212,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),Z6871,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390⟩,⟨⟨Z472,(R Z5499 u115 115),Z472,Z472⟩,⟨(R u121 Z1270 121),Z6424,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2257,(R Z7075 u80 80),Z2257,Z2257⟩,Z3725⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5698 u100 100) u115 115),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6618,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2629,(R Z7300 u80 80),Z2629,Z2629⟩,(R Z4461 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4964 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R Z6044 u80 80),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,(R Z6796 u28 28),Z1897,Z1897⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7656,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5325 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z6268,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2076 120),Z6912,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3447⟩,⟨⟨Z500,(R (R Z5534 u93 93) u109 109),Z500,Z500⟩,⟨Z1352,Z6480,Z1352,Z1352⟩,⟨Z2306,(R Z7128 u28 28),Z2306,Z2306⟩,Z3931⟩,⟨⟨Z705,(R Z5779 u115 115),Z705,Z705⟩,⟨(R u1 Z1672 1),Z6662,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2767,(R Z7404 u80 80),Z2767,Z2767⟩,(R (R Z4615 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4797 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z764,(R (R Z5845 u115 115) u124 124),Z764,Z764⟩,⟨Z1743,Z6726,Z1743,Z1743⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7458 u80 80),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5027 u107 107) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),Z6116,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1962,(R Z6829 u28 28),Z1962,Z1962⟩,⟨Z3317,(R Z7749 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z5423 u93 93) u109 109),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1203 u20 20),(R Z6336 u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2185 u110 110),Z6978,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3547⟩,⟨⟨Z561,(R Z5591 u100 100),Z561,Z561⟩,⟨(R u84 Z1425 84),(R Z6538 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2459,(R Z7195 u80 80),Z2459,Z2459⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4839 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),Z5976,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,Z6750,Z1790,Z1790⟩,⟨(R u121 Z2951 121),Z7547,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,(R (R Z5233 u93 93) u124 124),Z293,Z293⟩,⟨Z1053,(R Z6176 u80 80),Z1053,Z1053⟩,⟨(R u7 Z1995 7),Z6852,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3359,Z7790,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5445 u100 100) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),Z6384,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2245,Z7045,Z2245,Z2245⟩,Z3651⟩,⟨⟨Z599,(R (R Z5661 u100 100) u124 124),Z599,Z599⟩,⟨Z1555,Z6582,Z1555,Z1555⟩,⟨Z2507,Z7267,Z2507,Z2507⟩,(R Z4369 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4899 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z892 84),Z6008,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1836,(R Z6780 u80 80),Z1836,Z1836⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7607,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5283 u107 107) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,Z6222,Z1108,Z1108⟩,⟨Z2041,Z6882,Z2041,Z2041⟩,Z3417⟩,⟨⟨Z480,(R Z5511 u93 93),Z480,Z480⟩,⟨Z1288,Z6438,Z1288,Z1288⟩,⟨Z2261,Z7084,Z2261,Z2261⟩,Z3756⟩,⟨⟨Z653,(R (R Z5723 u107 107) u124 124),Z653,Z653⟩,⟨Z1614,Z6630,Z1614,Z1614⟩,⟨Z2633,(R Z7353 u28 28),Z2633,Z2633⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4977 u93 93) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),Z6060,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1919 u109 109),Z6806,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z3197 126),(R Z7690 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5350 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z6284,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6925,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3472⟩,⟨⟨Z518,(R (R Z5545 u93 93) u114 114),Z518,Z518⟩,⟨Z1360,(R Z6496 u28 28),Z1360,Z1360⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7142,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3974⟩,⟨⟨(R u7 Z714 7),(R (R Z5792 u107 107) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z6680,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2806 126),(R Z7415 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4634 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4804 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,(R (R Z5858 u114 114) u124 124),Z774,Z774⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6733 u80 80),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7468 u80 80),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5045 u114 114) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),(R Z6130 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1971 u110 110),Z6834,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3321,(R Z7755 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z395 1),(R Z5427 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6352,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2194,(R Z6994 u28 28),Z2194,Z2194⟩,Z3610⟩,⟨⟨Z576,(R Z5615 u124 124),Z576,Z576⟩,⟨(R u84 Z1434 84),(R Z6548 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7217 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4857 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5984,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6757,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u121 Z2955 121),(R Z7568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z297,Z5243,Z297,Z297⟩,⟨(R Z1073 u93 93),Z6192,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2010 71),Z6857,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3376,Z7800,Z3376,Z3376⟩⟩,⟨⟨Z452,Z5466,Z452,Z452⟩,⟨(R u120 Z1228 120),Z6404,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2249,(R Z7058 u28 28),Z2249,Z2249⟩,Z3668⟩,⟨⟨Z612,(R (R Z5673 u100 100) u107 107),Z612,Z612⟩,⟨(R u63 Z1562 63),Z6600,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2550 121),Z7274,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4935 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,Z6016,Z907,Z907⟩,⟨Z1871,(R Z6785 u80 80),Z1871,Z1871⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7614,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5290 u109 109) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),Z6240,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2053 u56 56),Z6890,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3425⟩,⟨⟨Z486,(R (R Z5515 u93 93) u114 114),Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6452,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2268,Z7099,Z2268,Z2268⟩,Z3823⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5743 u115 115),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1637,Z6638,Z1637,Z1637⟩,⟨Z2731,Z7377,Z2731,Z2731⟩,Z4514⟩⟩,⟨⟨⟨Z141,(R Z4989 u124 124),Z141,Z141⟩,⟨(R u84 Z1001 84),Z6072,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1923 u109 109),Z6810,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7708,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5380 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z6304 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498⟩,⟨⟨(R Z543 u107 107),(R (R Z5555 u93 93) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6506,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2402,Z7152,Z2402,Z2402⟩,(R Z3996 u93 93)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z6706,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2818 126),(R (R Z7434 u28 28) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4644 u109 109) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4693 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z5819 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R Z6716 u80 80),Z1724,Z1724⟩,⟨(R u63 Z2839 63),(R (R Z7445 u28 28) u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z163,(R Z4998 u100 100),Z163,Z163⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6084,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1937,Z6815,Z1937,Z1937⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7718,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5410 u115 115) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z6318 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6941 u80 80),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨Z548,(R (R (R Z5564 u93 93) u109 109) u124 124),Z548,Z548⟩,⟨Z1386,Z6520,Z1386,Z1386⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z7158,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4819 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,Z5960,Z780,Z780⟩,⟨Z1768,Z6741,Z1768,Z1768⟩,⟨(R u120 Z2928 120),(R Z7483 u80 80),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨Z268,Z5209,Z268,Z268⟩,⟨Z1032,Z6144,Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z6843 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3326,Z7772,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z405 1),(R Z5435 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z6368,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2208,Z7019,Z2208,Z2208⟩,Z3637⟩,⟨⟨Z588,(R Z5628 u109 109),Z588,Z588⟩,⟨Z1464,(R Z6560 u28 28),Z1464,Z1464⟩,⟨Z2488,(R Z7248 u28 28),Z2488,Z2488⟩,Z4240⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4874 u107 107) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z5994,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z6766,Z1822,Z1822⟩,⟨(R u121 Z2961 121),(R Z7590 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),Z5270,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z6204,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6865,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3385,Z7827,Z3385,Z3385⟩⟩,⟨⟨Z462,(R (R Z5486 u109 109) u124 124),Z462,Z462⟩,⟨(R u57 Z1253 57),Z6418,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2254,(R (R Z7072 u28 28) u80 80),Z2254,Z2254⟩,Z3692⟩,⟨⟨Z623,(R (R (R Z5685 u100 100) u109 109) u124 124),Z623,Z623⟩,⟨(R Z1600 u93 93),Z6610,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7293 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4416 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4958 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z6032,Z935,Z935⟩,⟨Z1893,(R Z6790 u80 80),Z1893,Z1893⟩,⟨(R u57 Z3034 57),(R Z7644 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5305 u115 115) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z6260,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2070 120),Z6896,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3443⟩,⟨⟨Z491,(R (R Z5525 u93 93) u100 100),Z491,Z491⟩,⟨(R Z1339 u94 94),Z6472,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z7121,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,Z3895⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5766 u109 109) u124 124),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1659,Z6654,Z1659,Z1659⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7400 u80 80),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4770 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z754 u80 80),(R (R (R Z5830 u109 109) u115 115) u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1735,Z6723,Z1735,Z1735⟩,⟨(R u120 Z2855 120),(R (R Z7450 u28 28) u80 80),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z189 u100 100),Z5014,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1010 84),Z6104,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1956,Z6823,Z1956,Z1956⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7743 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5420 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z6328 u80 80),Z1182,Z1182⟩,⟨Z2171,Z6963,Z2171,Z2171⟩,Z3525⟩,⟨⟨Z555,(R (R (R Z5579 u93 93) u115 115) u124 124),Z555,Z555⟩,⟨Z1393,Z6532,Z1393,Z1393⟩,⟨(R (R Z2452 u107 107) u127 127),Z7167,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4830 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z5970 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z6745,Z1779,Z1779⟩,⟨(R u57 Z2947 57),Z7518,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z288,(R (R Z5227 u93 93) u109 109),Z288,Z288⟩,⟨Z1046,Z6160,Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z6848,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3353,Z7781,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),Z5439,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6376,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2242,Z7040,Z2242,Z2242⟩,Z3645⟩,⟨⟨(R Z595 u80 80),(R (R Z5645 u115 115) u124 124),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6574,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7253 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,(R Z4361 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4892 u114 114) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,Z6002,Z873,Z873⟩,⟨Z1829,Z6774,Z1829,Z1829⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5278 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6214,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2024,Z6874,Z2024,Z2024⟩,Z3412⟩,⟨⟨Z476,(R (R Z5501 u115 115) u124 124),Z476,Z476⟩,⟨(R u121 Z1271 121),Z6428,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2258,(R Z7077 u80 80),Z2258,Z2258⟩,Z3727⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5700 u100 100) u115 115) u124 124),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1604 u127 127),Z6620,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2630,(R Z7322 u28 28),Z2630,Z2630⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4966 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z6048,Z943,Z943⟩,⟨Z1898,Z6800,Z1898,Z1898⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7659,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5327 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z6272,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u100 100),Z6913,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3469⟩,⟨⟨Z503,(R (R Z5537 u93 93) u115 115),Z503,Z503⟩,⟨Z1353,Z6484,Z1353,Z1353⟩,⟨Z2308,(R Z7130 u28 28),Z2308,Z2308⟩,Z3935⟩,⟨⟨(R u7 Z707 7),(R (R Z5781 u115 115) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),Z6664,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2769,(R Z7406 u80 80),Z2769,Z2769⟩,(R Z4622 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4799 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z768,(R Z5848 u124 124),Z768,Z768⟩,⟨Z1756,Z6728,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7461 u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5031 u109 109) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6120,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1963,Z6831,Z1963,Z1963⟩,⟨Z3318,(R Z7750 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z387,(R Z5424 u93 93),Z387,Z387⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z6338 u80 80),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2186,Z6984,Z2186,Z2186⟩,Z3548⟩,⟨⟨Z564,(R (R Z5596 u100 100) u124 124),Z564,Z564⟩,⟨Z1426,(R Z6540 u28 28),Z1426,Z1426⟩,⟨Z2461,(R Z7197 u80 80),Z2461,Z2461⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4840 u100 100) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),Z5978,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,Z6753,Z1791,Z1791⟩,⟨(R u121 Z2952 121),Z7548,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,Z5236,Z294,Z294⟩,⟨Z1056,Z6180,Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z6853,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3372,Z7791,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R Z5447 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),Z6390,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2246,Z7046,Z2246,Z2246⟩,Z3661⟩,⟨⟨Z605,(R (R Z5663 u100 100) u107 107),Z605,Z605⟩,⟨(R u63 Z1557 63),Z6584,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2509 57),Z7268,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4928 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,Z6010,Z895,Z895⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6782 u80 80),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u57 Z3020 57),Z7609,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5286 u109 109) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z6224,Z1114,Z1114⟩,⟨Z2045,Z6884,Z2045,Z2045⟩,Z3420⟩,⟨⟨Z482,(R (R Z5512 u93 93) u107 107),Z482,Z482⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6440,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2262,Z7090,Z2262,Z2262⟩,Z3818⟩,⟨⟨Z654,(R (R Z5730 u109 109) u124 124),Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6632,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7355 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4979 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R Z6062 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1920,Z6807,Z1920,Z1920⟩,⟨(R u126 Z3200 126),(R Z7693 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5359 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z6292,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),(R Z6932 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3473⟩,⟨⟨Z519,(R (R Z5549 u93 93) u124 124),Z519,Z519⟩,⟨Z1361,Z6500,Z1361,Z1361⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7145,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3976⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5794 u107 107) u109 109) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z6688,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2807 126),(R Z7416 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4636 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z775,(R (R Z5864 u115 115) u124 124),Z775,Z775⟩,⟨(R (R Z1762 u100 100) u114 114),Z6735,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u120 Z2920 120),(R Z7469 u80 80),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5047 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z6132 u28 28),Z1023,Z1023⟩,⟨(R Z1974 u110 110),Z6835,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3322,(R Z7759 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5429 u93 93) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1208 u20 20) u56 56),Z6356,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2196,(R Z6997 u28 28),Z2196,Z2196⟩,Z3613⟩,⟨⟨Z580,(R Z5618 u107 107),Z580,Z580⟩,⟨(R u84 Z1437 84),(R Z6550 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7220,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4859 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z5986,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6759,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R u121 Z2956 121),(R Z7578 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R Z5245 u124 124),Z298,Z298⟩,⟨(R Z1074 u93 93),(R Z6194 u28 28),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2012 71),Z6858,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3378,Z7808,Z3378,Z3378⟩⟩,⟨⟨Z453,(R Z5471 u124 124),Z453,Z453⟩,⟨Z1235,Z6408,Z1235,Z1235⟩,⟨Z2250,Z7059,Z2250,Z2250⟩,Z3670⟩,⟨⟨Z615,(R (R (R Z5674 u100 100) u107 107) u114 114),Z615,Z615⟩,⟨Z1564,Z6602,Z1564,Z1564⟩,⟨(R u121 Z2551 121),Z7275,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4402 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4944 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z915 u114 114),Z6018,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1876,(R Z6786 u80 80),Z1876,Z1876⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7615,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5293 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),Z6244,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2054 u56 56),(R Z6891 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3427⟩,⟨⟨Z487,(R (R Z5516 u93 93) u115 115),Z487,Z487⟩,⟨Z1322,(R Z6456 u28 28),Z1322,Z1322⟩,⟨Z2281,Z7100,Z2281,Z2281⟩,Z3825⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5745 u115 115) u124 124),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1654 u94 94),Z6640,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2735,Z7378,Z2735,Z2735⟩,(R Z4530 u114 114)⟩⟩,⟨⟨⟨Z152,(R Z4991 u100 100),Z152,Z152⟩,⟨(R u84 Z1002 84),Z6074,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,Z6811,Z1924,Z1924⟩,⟨(R u63 Z3228 63),Z7709,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5386 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z6308 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6937 u80 80),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3500⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5557 u93 93) u107 107) u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1372,Z6508,Z1372,Z1372⟩,⟨(R u63 Z2404 63),Z7153,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z4002 u100 100)⟩,⟨⟨(R u7 Z723 7),(R (R Z5807 u107 107) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z6708,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,(R Z7436 u80 80),Z2825,Z2825⟩,(R Z4654 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4736,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R Z5821 u109 109) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,Z6718,Z1726,Z1726⟩,⟨(R u63 Z2840 63),(R (R Z7446 u28 28) u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z5000 u100 100) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),Z6090,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6817,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7723,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5413 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z6320 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6954,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨Z550,(R (R Z5570 u93 93) u124 124),Z550,Z550⟩,⟨Z1389,Z6522,Z1389,Z1389⟩,⟨(R (R Z2449 u107 107) u109 109),Z7163,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4822 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,Z5962,Z782,Z782⟩,⟨Z1770,Z6742,Z1770,Z1770⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z269,Z5218,Z269,Z269⟩,⟨Z1038,Z6148,Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R Z6844 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3328,Z7775,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z415 65),Z5436,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1217 120),Z6370,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2209,Z7028,Z2209,Z2209⟩,Z3641⟩,⟨⟨Z592,(R (R Z5630 u109 109) u124 124),Z592,Z592⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6566 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2497,(R Z7249 u28 28),Z2497,Z2497⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4876 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5996,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R Z6769 u28 28),Z1823,Z1823⟩,⟨(R u121 Z2962 121),(R Z7591 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5271 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,Z6206,Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6866,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3386⟩,⟨⟨Z464,(R Z5492 u124 124),Z464,Z464⟩,⟨(R u57 Z1254 57),Z6420,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2255,(R Z7073 u80 80),Z2255,Z2255⟩,Z3694⟩,⟨⟨Z625,(R (R Z5691 u100 100) u124 124),Z625,Z625⟩,⟨(R (R Z1601 u93 93) u127 127),Z6612,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7297 u28 28) u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4453⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4961 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z6036,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,(R Z6792 u80 80),Z1894,Z1894⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7648 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5308 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z6264,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,(R Z6907 u28 28),Z2071,Z2071⟩,Z3445⟩,⟨⟨Z492,(R (R (R Z5527 u93 93) u100 100) u115 115),Z492,Z492⟩,⟨(R Z1340 u94 94),Z6474,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z7122,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,Z3898⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5772 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z6656,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2761,(R Z7402 u80 80),Z2761,Z2761⟩,(R (R Z4603 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4782 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z761,(R (R Z5833 u109 109) u124 124),Z761,Z761⟩,⟨Z1736,Z6724,Z1736,Z1736⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7456 u80 80),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨Z194,(R Z5019 u124 124),Z194,Z194⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6108,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1957,Z6824,Z1957,Z1957⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7747 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5421 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1184,(R Z6330 u80 80),Z1184,Z1184⟩,⟨Z2177,Z6965,Z2177,Z2177⟩,Z3545⟩,⟨⟨Z557,(R (R Z5582 u93 93) u124 124),Z557,Z557⟩,⟨(R u84 Z1422 84),(R Z6534 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z7181,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,(R Z4043 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z5972 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z6747,Z1787,Z1787⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7531,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z289,(R (R Z5230 u93 93) u115 115),Z289,Z289⟩,⟨Z1047,Z6168,Z1047,Z1047⟩,⟨(R u7 Z1992 7),Z6849,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3355,Z7787,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R Z5441 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z6380,Z1222,Z1222⟩,⟨Z2243,Z7042,Z2243,Z2243⟩,Z3647⟩,⟨⟨(R Z597 u80 80),(R Z5648 u124 124),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1553,Z6576,Z1553,Z1553⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7254 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4894 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,Z6004,Z882,Z882⟩,⟨Z1831,Z6776,Z1831,Z1831⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5279 u107 107) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z6216,Z1103,Z1103⟩,⟨Z2030,Z6875,Z2030,Z2030⟩,Z3413⟩,⟨⟨Z478,(R Z5504 u124 124),Z478,Z478⟩,⟨(R u121 Z1276 121),Z6432,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R Z7078 u80 80),Z2259,Z2259⟩,Z3729⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5703 u100 100) u124 124),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6626,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2631,Z7325,Z2631,Z2631⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4968 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),Z6052,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1903,Z6801,Z1903,Z1903⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7663,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5338 u93 93) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z6276,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z6922 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3470⟩,⟨⟨Z514,(R Z5538 u93 93),Z514,Z514⟩,⟨Z1358,Z6492,Z1358,Z1358⟩,⟨Z2310,(R Z7132 u28 28),Z2310,Z2310⟩,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z5784 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),Z6672,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2770,(R Z7412 u80 80),Z2770,Z2770⟩,(R (R Z4630 u109 109) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4800,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z770,(R (R Z5853 u114 114) u115 115),Z770,Z770⟩,⟨(R (R Z1759 u100 100) u114 114),Z6730,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7463 u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5034 u109 109) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6124,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1966,Z6832,Z1966,Z1966⟩,⟨Z3319,(R Z7751 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5425 u93 93) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6340 u80 80),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2187 u110 110),Z6988,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3550⟩,⟨⟨Z574,Z5601,Z574,Z574⟩,⟨(R u84 Z1428 84),(R Z6542 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2463,(R Z7198 u80 80),Z2463,Z2463⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4842 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),Z5980,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6754 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2953 121),Z7549,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z295,(R Z5239 u109 109),Z295,Z295⟩,⟨(R Z1070 u93 93),Z6184,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1997 7),Z6855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3373,Z7798,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5452 u100 100) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6392,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2247,Z7048,Z2247,Z2247⟩,Z3663⟩,⟨⟨Z606,(R Z5665 u100 100),Z606,Z606⟩,⟨Z1558,Z6588,Z1558,Z1558⟩,⟨(R u57 Z2512 57),Z7269,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4929 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),Z6012,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1843 u52 52) u164 164),(R (R Z6783 u28 28) u80 80),(R (R Z1843 u52 52) u164 164),(R (R Z1843 u52 52) u164 164)⟩,⟨(R u57 Z3021 57),Z7611,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5287 u109 109) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z6232,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2048,(R Z6886 u80 80),Z2048,Z2048⟩,Z3422⟩,⟨⟨Z483,(R (R Z5513 u93 93) u109 109),Z483,Z483⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6446,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2264,Z7096,Z2264,Z2264⟩,Z3820⟩,⟨⟨Z657,(R Z5736 u124 124),Z657,Z657⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6634,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7367,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4983 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),(R Z6064 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1921 u109 109),(R Z6808 u28 28),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u126 Z3201 126),Z7705,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5361 u100 100) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z6296 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),(R Z6933 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3475⟩,⟨⟨Z540,(R (R (R Z5551 u93 93) u107 107) u109 109),Z540,Z540⟩,⟨(R (R Z1363 u28 28) u155 155),Z6502,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7147,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3982⟩,⟨⟨(R u7 Z719 7),(R Z5798 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z6690,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7418 u80 80),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R (R Z4642 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4811 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,Z5954,Z777,Z777⟩,⟨(R (R Z1764 u100 100) u114 114),Z6737,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7470 u80 80),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5049 u115 115) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1024,Z6136,Z1024,Z1024⟩,⟨(R Z1975 u110 110),(R Z6839 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3323,(R Z7763 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z401 1),(R Z5431 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1209 84),Z6360,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2198,Z7001,Z2198,Z2198⟩,Z3632⟩,⟨⟨Z581,(R (R Z5623 u107 107) u124 124),Z581,Z581⟩,⟨Z1458,(R Z6552 u28 28),Z1458,Z1458⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7222,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨Z35,(R Z4866 u124 124),Z35,Z35⟩,⟨(R u65 Z845 65),Z5988,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6760,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u121 Z2957 121),Z7580,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z5248 u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1075 u93 93),(R Z6196 u28 28),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2013 71),Z6859,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3380,Z7809,Z3380,Z3380⟩⟩,⟨⟨Z456,(R Z5474 u107 107),Z456,Z456⟩,⟨(R u57 Z1239 57),(R Z6410 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2251,(R Z7068 u80 80),Z2251,Z2251⟩,Z3689⟩,⟨⟨Z618,(R (R (R Z5675 u100 100) u107 107) u115 115),Z618,Z618⟩,⟨(R u63 Z1566 63),Z6604,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2570,Z7278,Z2570,Z2570⟩,(R Z4405 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4950 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z6020,Z917,Z917⟩,⟨Z1879,(R Z6787 u80 80),Z1879,Z1879⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7623,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5296 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),Z6248,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2055 u56 56),Z6892,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3428⟩,⟨⟨Z488,(R Z5517 u93 93),Z488,Z488⟩,⟨Z1328,Z6460,Z1328,Z1328⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7102,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3854⟩,⟨⟨Z683,(R Z5748 u124 124),Z683,Z683⟩,⟨(R (R Z1655 u80 80) u94 94),Z6642,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2738,Z7379,Z2738,Z2738⟩,(R Z4566 u114 114)⟩⟩,⟨⟨⟨Z156,(R Z4992 u100 100),Z156,Z156⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6076,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1925,Z6812,Z1925,Z1925⟩,⟨(R u63 Z3229 63),Z7713,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5388 u107 107) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z6310 u28 28) u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z6938 u80 80),Z2136,Z2136⟩,Z3501⟩,⟨⟨(R Z545 u107 107),(R (R Z5559 u93 93) u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1373,Z6512,Z1373,Z1373⟩,⟨(R u63 Z2407 63),Z7154,(R u63 Z2407 63),(R u63 Z2407 63)⟩,(R Z4003 u100 100)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z6713,Z1712,Z1712⟩,⟨(R u63 Z2836 63),(R Z7437 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4666 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4743 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z6720,Z1729,Z1729⟩,⟨(R u63 Z2842 63),(R (R Z7448 u28 28) u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z166 u20 20),(R Z5010 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),Z6092,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,Z6821,Z1951,Z1951⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7737 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5418 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z6322 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6955,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨Z551,(R (R (R Z5575 u93 93) u114 114) u124 124),Z551,Z551⟩,⟨Z1390,Z6524,Z1390,Z1390⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7164,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4824 u93 93) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,Z5964,Z783,Z783⟩,⟨Z1771,Z6743,Z1771,Z1771⟩,⟨(R u57 Z2945 57),Z7508,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R Z5220 u124 124),Z270,Z270⟩,⟨Z1041,Z6150,Z1041,Z1041⟩,⟨(R u7 Z1986 7),(R Z6845 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3351,Z7777,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R Z5437 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),Z6372,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2210 u171 171),(R Z7038 u80 80),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3642⟩,⟨⟨(R Z593 u80 80),(R Z5636 u124 124),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6568 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2501 u110 110),(R Z7250 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4881 u109 109) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z5998,Z864,Z864⟩,⟨Z1825,Z6771,Z1825,Z1825⟩,⟨(R u121 Z2963 121),(R Z7592 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z313 7),(R Z5275 u124 124),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1088,Z6208,Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6869,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3388⟩,⟨⟨Z469,(R (R Z5497 u114 114) u124 124),Z469,Z469⟩,⟨(R u121 Z1265 121),Z6422,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2256,(R Z7074 u80 80),Z2256,Z2256⟩,Z3696⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6614,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2626,(R Z7298 u80 80),Z2626,Z2626⟩,Z4455⟩⟩,⟨⟨⟨Z88,Z4962,Z88,Z88⟩,⟨(R Z940 u20 20),Z6040,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1895,Z6794,Z1895,Z1895⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7652,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z330 71),Z5323,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z6266,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2072 120),Z6910,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3446⟩,⟨⟨Z493,(R (R (R Z5530 u93 93) u100 100) u124 124),Z493,Z493⟩,⟨Z1341,Z6476,Z1341,Z1341⟩,⟨(R (R Z2294 u100 100) u124 124),Z7123,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3923⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5777 u114 114) u124 124),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1666 1),Z6660,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2766,(R Z7403 u80 80),Z2766,Z2766⟩,(R (R Z4614 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4790 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z762,(R (R Z5841 u114 114) u124 124),Z762,Z762⟩,⟨Z1738,Z6725,Z1738,Z1738⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7457 u80 80),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5022 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z6112 u80 80),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1960,Z6826,Z1960,Z1960⟩,⟨(R u126 Z3306 126),(R Z7748 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5422 u93 93) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1196,(R Z6332 u80 80),Z1196,Z1196⟩,⟨(R Z2183 u110 110),Z6968,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3546⟩,⟨⟨Z559,(R (R Z5589 u100 100) u107 107),Z559,Z559⟩,⟨Z1423,(R Z6536 u28 28),Z1423,Z1423⟩,⟨Z2454,(R (R Z7192 u28 28) u80 80),Z2454,Z2454⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4836 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z5974,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z6749 u80 80),Z1788,Z1788⟩,⟨(R u121 Z2950 121),Z7541,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,(R Z5231 u93 93),Z291,Z291⟩,⟨Z1049,Z6172,Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z6851,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3357,Z7788,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z427 65),(R Z5444 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1223 120),Z6382,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2244,(R Z7043 u28 28),Z2244,Z2244⟩,Z3649⟩,⟨⟨(R Z598 u80 80),(R Z5656 u100 100),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1554,Z6580,Z1554,Z1554⟩,⟨(R (R Z2506 u80 80) u110 110),Z7265,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4896 u115 115) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),Z6006,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,(R Z6779 u80 80),Z1833,Z1833⟩,⟨Z3018,Z7597,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R Z5281 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z6220,Z1105,Z1105⟩,⟨Z2035,Z6878,Z2035,Z2035⟩,Z3415⟩,⟨⟨Z479,(R (R Z5509 u93 93) u100 100),Z479,Z479⟩,⟨(R u121 Z1277 121),Z6436,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2260,Z7082,Z2260,Z2260⟩,Z3732⟩,⟨⟨Z652,(R Z5715 u124 124),Z652,Z652⟩,⟨Z1606,Z6628,Z1606,Z1606⟩,⟨Z2632,Z7346,Z2632,Z2632⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4971 u93 93) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u115 115),Z6056,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1909,Z6802,Z1909,Z1909⟩,⟨(R u126 Z3195 126),(R Z7689 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z334,Z5348,Z334,Z334⟩,⟨(R u7 Z1146 7),Z6280,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471⟩,⟨⟨Z515,(R (R Z5540 u93 93) u124 124),Z515,Z515⟩,⟨Z1359,(R Z6494 u28 28),Z1359,Z1359⟩,⟨Z2313,Z7140,Z2313,Z2313⟩,Z3947⟩,⟨⟨(R u7 Z713 7),(R (R Z5789 u107 107) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z6674,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z7413 u28 28) u80 80),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z4633 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,(R (R (R Z5855 u114 114) u115 115) u124 124),Z771,Z771⟩,⟨(R Z1760 u100 100),Z6731,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 Z2914 120),(R Z7465 u80 80),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5040 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6128,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1969,Z6833,Z1969,Z1969⟩,⟨Z3320,(R Z7753 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5426 u93 93) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u56 56),(R Z6348 u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2188 u110 110),Z6989,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3609⟩,⟨⟨Z575,(R Z5606 u124 124),Z575,Z575⟩,⟨(R u84 Z1431 84),(R Z6544 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2472,Z7210,Z2472,Z2472⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4847 u100 100) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z830 1),Z5982,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6756,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u121 Z2954 121),Z7557,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z296,(R Z5241 u114 114),Z296,Z296⟩,⟨Z1072,Z6188,Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z6856,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3375,Z7799,Z3375,Z3375⟩⟩,⟨⟨Z440,(R Z5462 u124 124),Z440,Z440⟩,⟨(R u120 (R u84 Z1227 84) 120),Z6400,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2248,Z7049,Z2248,Z2248⟩,Z3666⟩,⟨⟨Z609,(R (R Z5670 u100 100) u124 124),Z609,Z609⟩,⟨(R u63 Z1560 63),Z6592,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2518 57),Z7273,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4932 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z6014,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z6784 u80 80),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u57 Z3022 57),Z7613,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5288 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),(R Z6236 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2052,Z6888,Z2052,Z2052⟩,Z3424⟩,⟨⟨Z485,(R Z5514 u93 93),Z485,Z485⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6448,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2267,(R Z7097 u28 28),Z2267,Z2267⟩,Z3821⟩,⟨⟨Z663,(R (R Z5741 u114 114) u124 124),Z663,Z663⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6636,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2719,Z7370,Z2719,Z2719⟩,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4987,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6068,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1922 u109 109),Z6809,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u126 Z3204 126),Z7707,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5371 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z6300 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z6935 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3488⟩,⟨⟨(R Z541 u107 107),(R (R Z5552 u93 93) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6504,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2401,Z7149,Z2401,Z2401⟩,Z3992⟩,⟨⟨(R u7 Z720 7),(R (R Z5800 u107 107) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z6700,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7425 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4643 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4813 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,Z5956,Z778,Z778⟩,⟨Z1765,(R Z6738 u28 28),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7471 u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z247,(R Z5052 u124 124),Z247,Z247⟩,⟨Z1025,Z6138,Z1025,Z1025⟩,⟨(R Z1976 u110 110),(R Z6840 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3324,Z7769,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z402 1),Z5433,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1212 120),(R Z6362 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2204,Z7006,Z2204,Z2204⟩,Z3633⟩,⟨⟨Z582,(R Z5625 u109 109),Z582,Z582⟩,⟨Z1459,(R Z6554 u28 28),Z1459,Z1459⟩,⟨Z2485,Z7241,Z2485,Z2485⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4868 u107 107) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5990 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z6761,Z1819,Z1819⟩,⟨(R u121 Z2959 121),(R Z7588 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5251 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z6200,Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6860,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3382,Z7823,Z3382,Z3382⟩⟩,⟨⟨Z459,(R (R Z5479 u107 107) u124 124),Z459,Z459⟩,⟨(R u57 Z1242 57),(R Z6412 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2252,(R Z7069 u80 80),Z2252,Z2252⟩,Z3690⟩,⟨⟨Z620,(R (R (R Z5678 u100 100) u107 107) u124 124),Z620,Z620⟩,⟨(R u63 Z1569 63),Z6606,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7283,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4407 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4952 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,Z6026,Z928,Z928⟩,⟨Z1885,(R Z6788 u80 80),Z1885,Z1885⟩,⟨(R u57 Z3032 57),Z7624,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5301 u114 114) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z6252,Z1129,Z1129⟩,⟨Z2058,Z6894,Z2058,Z2058⟩,Z3430⟩,⟨⟨Z489,(R (R Z5519 u93 93) u124 124),Z489,Z489⟩,⟨(R Z1336 u94 94),Z6464,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2290 u100 100) u107 107),Z7106,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3866⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5754 u107 107),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6644,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7380,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4590 u107 107) u109 109)⟩⟩,⟨⟨⟨Z159,(R (R Z4994 u100 100) u109 109),Z159,Z159⟩,⟨(R u84 Z1004 84),Z6080,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,Z6813,Z1928,Z1928⟩,⟨(R u63 Z3230 63),Z7714,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5395 u109 109) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z6312 u28 28) u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,(R Z6939 u80 80),Z2151,Z2151⟩,Z3503⟩,⟨⟨Z546,(R (R (R Z5561 u93 93) u109 109) u115 115),Z546,Z546⟩,⟨Z1379,Z6514,Z1379,Z1379⟩,⟨(R u63 Z2413 63),Z7155,(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u71 Z742 71),(R (R Z5812 u107 107) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,Z6714,Z1714,Z1714⟩,⟨Z2837,(R Z7439 u80 80),Z2837,Z2837⟩,(R Z4668 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37210 ok37210)
