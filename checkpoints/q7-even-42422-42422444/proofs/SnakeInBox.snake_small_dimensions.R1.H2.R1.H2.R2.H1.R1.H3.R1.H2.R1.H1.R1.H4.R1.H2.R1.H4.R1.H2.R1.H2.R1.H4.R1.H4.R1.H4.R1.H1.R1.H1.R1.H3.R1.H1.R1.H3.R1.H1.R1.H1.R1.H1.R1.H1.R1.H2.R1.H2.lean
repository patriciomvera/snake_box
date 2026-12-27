import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s38962 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150287705672744402968) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 9150539922645040398388) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839556) (lf 131956428636256) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076801067) (lf 7231916385199915925512) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 352267) (lf 10201415704) (lf 352267) (lf 352267)) (node (lf 95669055742114) (lf 123152416636982) (lf 95669055742114) (lf 95669055742114)) (node (lf 1695943) (lf 1103490769752735756) (lf 1695943) (lf 1695943)) (node (lf 2007253) (lf 101165002719252) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283283) (lf 123155772080156) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080969475564880044) (lf 9150593972437638709312) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108007568218308758) (lf 1130507971080994852) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162391) (lf 972885284000301124) (lf 3162391) (lf 3162391))) (node (node (lf 120407194837147) (lf 8265123224305089069100) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 123158993305676) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821471) (lf 1130522266477199422) (lf 17248821471) (lf 17248821471)) (lf 3187075))) (node (node (node (lf 1597573) (lf 954846689523843096) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 125356405981236) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 131956831289446) (lf 57729259986953) (lf 57729259986953)) (node (lf 110620845065368920025317422) (lf 882780300735184904) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112161729912964) (lf 810733699665920028) (lf 112161729912964) (lf 112161729912964)) (node (lf 97318390243469) (lf 16643981366) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107962574) (lf 1130507970007253012) (lf 16107962574) (lf 16107962574)) (node (lf 1153058410315284696) (lf 7969885235038023893014) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7822230220957885309060) (lf 7527082324569524437036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557179412) (lf 1117004865827602504) (lf 3557179412) (lf 3557179412)) (node (lf 16711885013) (lf 1130514568285077542) (lf 16711885013) (lf 16711885013)) (node (lf 3211559) (lf 891817186803892286) (lf 3211559) (lf 3211559))) (node (node (lf 1946320908) (lf 1116987273641803820) (lf 1946320908) (lf 1946320908)) (node (lf 4362584112) (lf 8412724220483030745172) (lf 4362584112) (lf 4362584112)) (node (lf 57181383442500) (lf 1103500669249847366) (lf 57181383442500) (lf 57181383442500)) (lf 954862086109429812))) (node (node (node (lf 2483200005) (lf 1080947480969412632) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 105557948629046) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 1130494775062216712) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194349) (lf 7010429357724455305228) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957193) (lf 85769020948508) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 9150539925943575281722) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 134702523662358) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952545) (lf 828759099599880230) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945329673) (lf 94565113970732) (lf 48929945329673) (lf 48929945329673)) (node (lf 531458844581576742) (lf 1026943867054456904) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 51683154083866) (lf 134701583761450) (lf 51683154083866) (lf 51683154083866)) (node (lf 3244351) (lf 1071975465952804952) (lf 3244351) (lf 3244351))) (node (node (lf 1826975) (lf 7822257255745224917044) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 14227947604) (lf 5033730115) (lf 5033730115)) (node (lf 65427989127207) (lf 134706147213416) (lf 65427989127207) (lf 65427989127207)) (lf 126452897726536))) (node (node (node (lf 581639) (lf 119856968712216) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 1080976068271767606) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886871749) (lf 1103512759717183496) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007267) (lf 7969885229540465754124) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 918820093004709916) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 136351925076026) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967054535) (lf 138001058578458) (lf 14967054535) (lf 14967054535)) (node (lf 3293449) (lf 972878685991010346) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007061) (lf 1008900880974020652) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576115739) (lf 136347495776328) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321435) (lf 134702926594110) (lf 15101321435) (lf 15101321435)) (lf 3342667)) (node (node (lf 15101075609) (lf 1080962874132201524) (lf 15101075609) (lf 15101075609)) (node (lf 55531042086981) (lf 14630600794) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 7305586267904576503816) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 15301640203)))) (node (node (node (node (lf 286727) (lf 8264916047727113371672) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 981883681927544884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736542807803314182) (lf 9150621013826612281444) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 60480320978986) (lf 8781442887394336833544) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 42333143932933) (lf 6641602571436743295004) (lf 42333143932933) (lf 42333143932933)) (node (lf 1417261) (lf 125351439925302) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1130525561656688652) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 7969903248337021779988) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 125354795368476) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187619) (lf 125357211287616) (lf 3557187619) (lf 3557187619)) (node (lf 53332287332377) (lf 1130525563267301412) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293463) (lf 108864000032838) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 8486511174787770613804) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893667069982) (lf 125358016593996) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2105569) (lf 1130534361105285182) (lf 2105569) (lf 2105569)) (lf 810731504870522904))) (node (node (node (lf 1335443) (lf 837753098406936600) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 1080962874132480052) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745161) (lf 16643981418) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058031) (lf 891787499989942280) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385041) (lf 8264952078723155656732) (lf 385041) (lf 385041)) (node (lf 1062946280693907620) (lf 954865381221662778) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933443) (lf 1130514567077117972) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410180837560) (lf 8781623039076013375510) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10256524826167014998022) (lf 8412526040109193527340) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 99517816152213) (lf 1026937269984591944) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711884953) (lf 137999850209318) (lf 16711884953) (lf 16711884953)) (node (lf 3326247) (lf 891820485338775620) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 136350985551916) (lf 10537312397) (lf 10537312397)) (node (lf 106115691389105) (lf 9150593983432754987092) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 1103512763877933126) (lf 125909316706469) (lf 125909316706469)) (lf 9060286518))) (node (node (node (lf 11074084997) (lf 8486421091800106762264) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 119852807815222) (lf 11879637157) (lf 11879637157)) (node (lf 119860593524939) (lf 134702523547656) (lf 119860593524939) (lf 119860593524939)) (node (lf 16175177905) (lf 7969660049559096819724) (lf 16175177905) (lf 16175177905))) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 8412724206189379584058) (lf 11879702695) (lf 11879702695)) (node (lf 46734747664404) (lf 1130511268676403222) (lf 46734747664404) (lf 46734747664404)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507029) (lf 837764093523214380) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288703129) (lf 1117015860944044104) (lf 106115288703129) (lf 106115288703129)) (node (lf 120410684874907) (lf 138001058758704) (lf 120410684874907) (lf 120410684874907)) (lf 3195205)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 8412724223781565628506) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780423) (lf 6272523563778688778248) (lf 65428391780423) (lf 65428391780423)) (lf 13691314252))) (node (node (node (lf 1630343) (lf 9150593950447406153752) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1008922871206674486) (lf 1400875) (lf 1400875)) (node (lf 13758931085) (lf 1130485979237498892) (lf 13758931085) (lf 13758931085)) (node (lf 2023651) (lf 7453160227091591118868) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 8412670146501176623132) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 1080969471201968192) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564253847) (lf 1130514567479771162) (lf 14564253847) (lf 14564253847)) (node (lf 3244301) (lf 101166881767472) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007049) (lf 1116987273641525292) (lf 119309428007049) (lf 119309428007049)) (node (lf 34088820293658) (lf 16643981384) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101321375) (lf 138001998348358) (lf 15101321375) (lf 15101321375)) (lf 3211615)) (node (node (lf 123158188507288) (lf 8265060178308352278580) (lf 123158188507288) (lf 123158188507288)) (node (lf 117111747289283) (lf 8486529217773582450784) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 8781325793804024987656) (lf 62129454243941) (lf 62129454243941)) (lf 131948912394247)))) (node (node (node (node (lf 548875) (lf 94568200896536) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 8486511179185817124916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503777987) (lf 15301689444) (lf 15503777987) (lf 15503777987)) (node (lf 16175177933) (lf 972878683709308936) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000834017446539126980612) (lf 7822194192156302082076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 126450951569462) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1130488178797658132) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 6493992586751244533782) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670533) (lf 1080949679992946716) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 1116998268758081600) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 1130500274633703462) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 999917876880851032) (lf 3244315) (lf 3244315))) (node (node (lf 981886983952629915) (lf 123156845821996) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864796144299262110) (lf 1117004865827848268) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 1103500669115629636) (lf 7181492323) (lf 7181492323)) (lf 810733703893778460))) (node (node (node (lf 1089541) (lf 864774696171208728) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 131953475846196) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1103463281693196296) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436039342) (lf 1071931485487693832) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81605370723245044590002182) (lf 9150395794262824747036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 102261695512634) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 134700107366420) (lf 14295916691) (lf 14295916691)) (node (lf 2056429) (lf 972878684917268506) (lf 2056429) (lf 2056429))) (node (node (lf 10268893331) (lf 98967589650476) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 1117009263874179144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930329) (lf 1130500274902138922) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260715) (lf 7969903275824812474438) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 954862082686631988) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744817) (lf 8855464092651374805076) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099004218327990436) (lf 134703731245130) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 102263641948218))) (node (node (node (lf 13221601413) (lf 8412670144302153367576) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 7114129462) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 1103490769484300296) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 6051207673089068548108) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 1008892084880998428) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1130525562327777302) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 1071957877524906022) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 102266124582956) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614280857) (lf 1080989262411497544) (lf 136901614280857) (lf 136901614280857)) (node (lf 1126020317460381850) (lf 1130512369932877872) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227975)) (node (node (lf 12953313437) (lf 105565196386356) (lf 12953313437) (lf 12953313437)) (node (lf 15235342531) (lf 1026940568922259546) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 6272559592575707807752) (lf 131407143526567) (lf 131407143526567)) (lf 14228185172))) (node (node (node (lf 79791760533807327459983364) (lf 8855464059666025971736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 1117009263874179126) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1130494775330652172) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 828752501322055700) (lf 2056403) (lf 2056403))) (node (node (lf 83417800140907063963435012) (lf 9150539909450900865052) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 112163071557696) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966907031) (lf 1130534358689366042) (lf 14966907031) (lf 14966907031)) (node (lf 3211535) (lf 891809490222497840) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 112161729380396) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 8855392030659290234956) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 138003206307928) (lf 1843297) (lf 1843297)) (lf 3342687)) (node (node (lf 2885984291) (lf 9150503893848021368884) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 125359358771296) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243913) (lf 7305649318299359805448) (lf 62129454243913) (lf 62129454243913)) (lf 16644104312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264952076524132401176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 123157382692916) (lf 15369281699) (lf 15369281699)) (node (lf 57729259987013) (lf 1080990361923174502) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906480301) (lf 7969849198544423469064) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 774704904928591900) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 136347495776310) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079629) (lf 1103478675661520916) (lf 16175079629) (lf 16175079629)) (node (lf 8121139304) (lf 855785094336987158) (lf 8121139304) (lf 8121139304))) (node (node (lf 7822122132367603810436) (lf 131951865233436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 837768498751226002) (lf 1008918473160097864) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12691792317210304249880) (lf 1103489671985922086) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178789) (lf 7305793463174249873470) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 125355869110316) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935485086) (lf 136353133035596) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007363) (lf 138001863475268) (lf 15504007363) (lf 15504007363)) (lf 10469212171))) (node (node (node (lf 4630585349) (lf 1008889885857742872) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 981886979388424246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 1130488177992351752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584202856) (lf 6124985642184786214924) (lf 7584202856) (lf 7584202856))) (node (node (lf 1433759) (lf 954848888547098652) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 918836585679126586) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1130493676490096662) (lf 14698569923) (lf 14698569923)) (node (lf 140754267570412) (lf 972878685588357156) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1253401) (lf 981879282806997036) (lf 1253401) (lf 1253401)) (node (lf 34638307680279) (lf 119853881704520) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909905947) (lf 1130512369530224682) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244337) (lf 999907975907491910) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 1080962874132054068) (lf 6375858207) (lf 6375858207)) (node (lf 17248559281) (lf 8855473099850629562452) (lf 17248559281) (lf 17248559281)) (node (lf 61029942616163) (lf 134704670769240) (lf 61029942616163) (lf 61029942616163)) (lf 12885426187))) (node (node (node (lf 1105927) (lf 9150539907251877609496) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 954875276826345526) (lf 12416491657) (lf 12416491657)) (node (lf 5167939596) (lf 1130522262853320712) (lf 5167939596) (lf 5167939596)) (node (lf 679987) (lf 828755799320117260) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 1080949679992668188) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 1116994970223198266) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 1130493676758532122) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 891803992664358950) (lf 3178761) (lf 3178761))) (node (node (lf 12416393365) (lf 864785693569187884) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 1080990361923141704) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034719) (lf 1130525564072607792) (lf 53332690034719) (lf 53332690034719)) (lf 3162443)) (node (node (lf 15101075615) (lf 1008905279020531764) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 8855473103149164445786) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 8781316786604770230280) (lf 131407143297191) (lf 131407143297191)) (lf 1117015861950873696))) (node (node (node (lf 10268778629) (lf 9150620972045170425880) (lf 10268778629) (lf 10268778629)) (node (lf 102816082665643) (lf 1117012562409111606) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 1130500272888872972) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 828759098391920660) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190675) (lf 8486511165991677591580) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460909) (lf 9150539929242110165056) (lf 12953460909) (lf 12953460909)) (node (lf 999917878626533526) (lf 1103478676735262756) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3326223) (lf 104465953521726) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 954857686116761644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004372998013082) (lf 8486511192379956658252) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321433) (lf 138004682702958) (lf 15101321433) (lf 15101321433)) (lf 3285391)) (node (node (lf 11476967587) (lf 8412670159695316156468) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 126458870415456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738633) (lf 7969741112153366380552) (lf 66527500738633) (lf 66527500738633)) (lf 7822122132363240767512))))) (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 116560312827956) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 7305703361494888349704) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 9150666008041444212760) (lf 614411) (lf 614411)) (node (lf 102266259734699) (lf 1117015860944044086) (lf 102266259734699) (lf 102266259734699)) (node (lf 1827023) (lf 1130512367516958732) (lf 1827023) (lf 1827023)) (node (lf 2007221) (lf 1071957876316946452) (lf 2007221) (lf 2007221))) (node (node (lf 86321931657349) (lf 8486529180390187106332) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1103490771363348516) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 999906881764573252) (lf 3211543) (lf 3211543))) (node (node (lf 102814874558611) (lf 8412697176895033917484) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356211759) (lf 8486529206778466173004) (lf 35738356211759) (lf 35738356211759)) (node (lf 17248821465) (lf 1130525565012131902) (lf 17248821465) (lf 17248821465)) (lf 3219847))) (node (node (node (lf 1204359) (lf 1035911484024471576) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 1035926877456089140) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 136354877866086) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503521126143398363182) (lf 7453376393276635529224) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112161730035853) (lf 7527082315773431414812) (lf 112161730035853) (lf 112161730035853)) (node (lf 130304007577741) (lf 864793387868880954) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107962572) (lf 1103489670777962516) (lf 16107962572) (lf 16107962572)) (node (lf 1153058410315284664) (lf 891795196571336726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 7822230229749414133804) (lf 1237015) (lf 1237015)) (node (lf 29140413874196) (lf 13690830920) (lf 29140413874196) (lf 29140413874196)) (node (lf 14564368537) (lf 1130522264866586662) (lf 14564368537) (lf 14564368537)) (node (lf 3227943) (lf 972881980096708670) (lf 3227943) (lf 3227943))) (node (node (lf 10537361557) (lf 11543593004) (lf 10537361557) (lf 10537361557)) (node (lf 532542) (lf 8486511196778003169364) (lf 532542) (lf 532542)) (node (lf 57181383442468) (lf 1130525565549002822) (lf 57181383442468) (lf 57181383442468)) (lf 1116991672695062580))) (node (node (node (lf 4630683653) (lf 1116976278525247512) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 12885426230) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 1130496974085505032) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248952559) (lf 7231790286609372577804) (lf 17248952559) (lf 17248952559))) (node (node (lf 3288473613) (lf 1116978477548355612) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 116560715481146) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 138001058545686) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952513) (lf 855785095410728998) (lf 17248952513) (lf 17248952513))) (node (node (lf 10268893333) (lf 1080958476085542956) (lf 10268893333) (lf 10268893333)) (node (lf 531458844581576726) (lf 1035951066443415624) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 50033282596890) (lf 138000118644778) (lf 50033282596890) (lf 50033282596890)) (lf 3277119)) (node (node (lf 10671579287) (lf 8412553066105004310580) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 9150666041026793046100) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 138004682096744) (lf 57731273252903) (lf 57731273252903)) (lf 9060565064))) (node (node (node (lf 1122439) (lf 8412724187497681911832) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 1117004865827602486) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713566560397) (lf 1130534357481406472) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 891789699013197836) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 9150503880653881835548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 954868679756546112) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577716441) (lf 1130507970409906202) (lf 16577716441) (lf 16577716441)) (node (lf 3326217) (lf 101166479114282) (lf 3326217) (lf 3326217))) (node (node (lf 12416393353) (lf 1035922479140896812) (lf 12416393353) (lf 12416393353)) (node (lf 34638576050203) (lf 868424) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 138001461477438) (lf 123710025195727) (lf 123710025195727)) (lf 3178841)) (node (node (lf 105563720745112) (lf 1116991671688036404) (lf 105563720745112) (lf 105563720745112)) (node (lf 97926090784102505085681668) (lf 9150666044325327929434) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108012517094375590) (lf 7453160220494521352200) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1117019160485757030)))) (node (node (node (node (lf 548871) (lf 8486276976612030644248) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 9150566944242804670516) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 126459138850916) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 60480320782378) (lf 855785093397463048) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 42334217805837) (lf 774704901438930972) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 1080989262411497526) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 134699570495500) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 8781623037976501747732) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235077) (lf 1035913683316555804) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959873587) (lf 1035933474525855808) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 134701181108260) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 1071965575314260038) (lf 3326231) (lf 3326231))) (node (node (lf 120409073868947) (lf 1008900881645305900) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 1035940071595622476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 1103490773510832196) (lf 1859683) (lf 1859683)) (lf 954846692946640920))) (node (node (node (lf 1597587) (lf 8043618169236979400728) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 1116991671688314932) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 136355548954736) (lf 1663051) (lf 1663051)) (node (lf 131957436235982) (lf 7969903241739952013320) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647185) (lf 8412526031313100505116) (lf 647185) (lf 647185)) (node (lf 1062946280693907596) (lf 1008908577555415098) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1745107) (lf 1103500665894404116) (lf 1745107) (lf 1745107)) (node (lf 2056411) (lf 1071939182069088278) (lf 2056411) (lf 2056411))) (node (node (lf 10256632912558071889926) (lf 8486313016404165951532) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973625493) (lf 1035944469373550664) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930389) (lf 1103512761730449446) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162411) (lf 972885278631592004) (lf 3162411) (lf 3162411))) (node (node (lf 86321998758028) (lf 837768490630168628) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575609) (lf 123159530176596) (lf 12953575609) (lf 12953575609)) (node (lf 130307497435301) (lf 1130534361642156102) (lf 130307497435301) (lf 130307497435301)) (lf 119855827861558))) (node (node (node (lf 13221568645) (lf 112160387203096) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 123151745351734) (lf 12416508069) (lf 12416508069)) (node (lf 119860459299010) (lf 138001058430984) (lf 119860459299010) (lf 119860459299010)) (node (lf 17248952497) (lf 8191020978444014092300) (lf 17248952497) (lf 17248952497))) (node (node (lf 1812111379) (lf 864776895194464284) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (node (lf 48384216432660) (lf 1130512368188047382) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195139) (lf 972878685722574886) (lf 3195139) (lf 3195139))) (node (node (lf 10268893321) (lf 8043618180232095678508) (lf 10268893321) (lf 10268893321)) (node (lf 136902151184565) (lf 15033172040) (lf 136902151184565) (lf 136902151184565)) (node (lf 1126021967331868874) (lf 1130507971886301232) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3342661)) (node (node (lf 14966579351) (lf 864790089333997620) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 1008926170412744794) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780391) (lf 6493884492663606050824) (lf 65428391780391) (lf 65428391780391)) (lf 13690830859))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 1035944469373550646) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480269) (lf 1130488178260787212) (lf 15906480269) (lf 15906480269)) (node (lf 2023635) (lf 8781325800401094754324) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 8486457122796149047324) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 1116998268757803072) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14967005383) (lf 1130522264061280282) (lf 14967005383) (lf 14967005383)) (node (lf 3260685) (lf 7969876242132420296752) (lf 3260685) (lf 3260685))) (node (node (lf 7969822186296669536392) (lf 11543314476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34088820228122) (lf 8412670172889455689804) (lf 34088820228122) (lf 34088820228122)) (node (lf 14967070927) (lf 134703731900490) (lf 14967070927) (lf 14967070927)) (lf 3244383)) (node (node (lf 123158188490904) (lf 8412634130898297126964) (lf 123158188490904) (lf 123158188490904)) (node (lf 125907840311491) (lf 1026943867457142880) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 7305604282303086018568) (lf 66527500755045) (lf 66527500755045)) (lf 1106026)))) (node (node (node (node (lf 286739) (lf 810731500642664472) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 1008905279691817012) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503843527) (lf 9150666049822886068324) (lf 15503843527) (lf 15503843527)) (node (lf 16175177901) (lf 101164197412872) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017453136196747268) (lf 8264916049926136627228) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26391299309604) (lf 1080990361923141686) (lf 26391299309604) (lf 26391299309604)) (node (lf 15101190349) (lf 1103472078591655956) (lf 15101190349) (lf 15101190349)) (node (lf 2039929) (lf 828753600967917590) (lf 2039929) (lf 2039929))) (node (node (lf 117110136348821) (lf 1116978477548781596) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 12885770304) (lf 12148170899) (lf 12148170899)) (node (lf 53332287234073) (lf 134702523793446) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277083) (lf 118759604682840) (lf 3277083) (lf 3277083))) (node (node (lf 981886983818403986) (lf 8486529189186280128556) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105565935583406) (lf 13691076684) (lf 105565935583406) (lf 105565935583406)) (node (lf 15504023779) (lf 1130522266879852612) (lf 15504023779) (lf 15504023779)) (lf 85770967253020))) (node (node (node (lf 872488965) (lf 105563317338136) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 136351522422836) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 1130484879457419272) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 5534689831825006821388) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 98966515908636) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 1080966172667084858) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 137998642249748) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 828753601907441700) (lf 2105589) (lf 2105589))) (node (node (lf 10671562903) (lf 94562832269356) (lf 10671562903) (lf 10671562903)) (node (lf 1098977826827436180) (lf 14227767368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454554264) (lf 138001058709546) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309867) (lf 909835983359918150) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 981883680853508148) (lf 6375596059) (lf 6375596059)) (node (lf 17248559295) (lf 9150611997831264501844) (lf 17248559295) (lf 17248559295)) (node (lf 9003074083391570215076) (lf 138002266128458) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 12483354682))) (node (node (node (lf 11074183301) (lf 8486457120597125791768) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 131948912115766) (lf 12416508041) (lf 12416508041)) (node (lf 5167988804) (lf 1130512367248523272) (lf 5167988804) (lf 5167988804)) (node (lf 974899) (lf 6272568601973985820684) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 1026906483658915868) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 1035930175990972474) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070630109380) (lf 134700241584150) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3285391) (lf 7231979452087373643814) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507017) (lf 864785691287486508) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526425) (lf 1117018059967332424) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956382669815962) (lf 1130514568956166192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260743)) (node (node (lf 15100797085) (lf 918833285130944564) (lf 15100797085) (lf 15100797085)) (node (lf 14161633475) (lf 9150612001129799385178) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 6493920521460625080328) (lf 127008828350631) (lf 127008828350631)) (lf 119853881704455))) (node (node (node (lf 9740205138888510980100) (lf 9150611964845915668504) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 14227767350) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1103475376589717516) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 828753600833699860) (lf 2056371) (lf 2056371))) (node (node (lf 83418980732527781374738436) (lf 116558702215196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 8265096213702441074752) (lf 12953460911) (lf 12953460911)) (node (lf 16577716375) (lf 1130494776941264932) (lf 16577716375) (lf 16577716375)) (node (lf 3244303) (lf 882809992917844030) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 8265096202707324796972) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 9150539935839179931724) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510329944) (lf 138003608961118) (lf 6510329944) (lf 6510329944)) (lf 3342697)) (node (node (lf 2886000675) (lf 112162266251316) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1035951066711900256) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755017) (lf 7969732104954111623176) (lf 66527500755017) (lf 66527500755017)) (lf 16643981323)))) (node (node (node (node (lf 1106053) (lf 9150395792063801491480) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 8486529193584326639668) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 1117019159479009382) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994217999302828) (lf 855758702970912776) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552966797) (lf 9150359765465805717532) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 868406) (lf 130304007577771) (lf 130304007577771)) (node (lf 15034073292) (lf 1130500273425743892) (lf 15034073292) (lf 15034073292)) (node (lf 8121139288) (lf 972878684648833046) (lf 8121139288) (lf 8121139288))) (node (node (lf 7822230220957885309074) (lf 136349911810076) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 1035940071326974024) (lf 1482805) (lf 1482805)) (node (lf 12691900403601361141784) (lf 1130511269750145062) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195173) (lf 7969876249829001691198) (lf 3195173) (lf 3195173))) (node (node (lf 1946370068) (lf 8855473077860397006892) (lf 1946370068) (lf 1946370068)) (node (lf 105015844126878) (lf 981901274113589332) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007331) (lf 1103512763743715396) (lf 15504007331) (lf 15504007331)) (lf 837764092583575559))) (node (node (node (lf 1409392645) (lf 1026904284635660312) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 102261695397942) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385855918090) (lf 1103472077786349576) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129789796400) (lf 6272559594774731063308) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1695903) (lf 1008892084880850972) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 8265096210403906191418) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1130494776001740822) (lf 14698569875) (lf 14698569875)) (node (lf 17249018097) (lf 101166076461092) (lf 17249018097) (lf 17249018097))) (node (node (lf 13745439023113) (lf 1008900880973873196) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 1080983764853276744) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1130514568553513002) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 1071965570348154950) (lf 3309873) (lf 3309873))) (node (node (lf 1302683) (lf 1116991671687888948) (lf 1302683) (lf 1302683)) (node (lf 1153027620231119024) (lf 9150621005030519259220) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273482279) (lf 1130534362850115672) (lf 57731273482279) (lf 57731273482279)) (lf 116557292929096))) (node (node (node (lf 73735) (lf 116558433779736) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 1008918473160097846) (lf 12416589961) (lf 12416589961)) (node (lf 13758980293) (lf 1130525561388253192) (lf 13758980293) (lf 13758980293)) (node (lf 64877763379250) (lf 972878683977744396) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12013723795) (lf 1116978477548503068) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 12483117114) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070629994644) (lf 1130494776270176282) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211529) (lf 972868785957175334) (lf 3211529) (lf 3211529))) (node (node (lf 14563877013) (lf 9150449846254446313516) (lf 14563877013) (lf 14563877013)) (node (lf 1116998273120764056) (lf 1117019159478976584) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 12913153249393756454942) (lf 134701986414640) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195211)) (node (node (lf 12953297049) (lf 1026919677798449204) (lf 12953297049) (lf 12953297049)) (node (lf 46734412161093) (lf 126458467762266) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805189808295) (lf 6272568599774962565128) (lf 135805189808295) (lf 135805189808295)) (lf 15033491552))) (node (node (node (lf 83572078723204) (lf 126454038577176) (lf 83572078723204) (lf 83572078723204)) (node (lf 102815948431523) (lf 14630469686) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 134702523580428) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 855785094202769428) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108257235091) (lf 1008892085552283676) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686381) (lf 116561118134336) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568621060246) (lf 1130500274499485732) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3178773) (lf 1071961177267748926) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 8855392013067104190508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126002723126591642) (lf 1008918473831350348) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321433) (lf 1130511271360757822) (lf 15101321433) (lf 15101321433)) (lf 3309935)) (node (node (lf 12013838499) (lf 8486457135990288580660) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 1117015860944126048) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 6494019600652427411464) (lf 66528037642313) (lf 66528037642313)) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 286725) (lf 774702703623634968) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 8265123228703135580212) (lf 12013887651) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 1035953265735155812) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 58830516477995) (lf 7453277314084833198088) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 131951596797976) (lf 1155085) (lf 1155085)) (node (lf 102266125508770) (lf 15033172022) (lf 102266125508770) (lf 102266125508770)) (node (lf 1958095) (lf 1130514566540247052) (lf 1958095) (lf 1958095)) (node (lf 2023543) (lf 855765300040679444) (lf 2023543) (lf 2023543))) (node (node (lf 99516339658901) (lf 1026906484061798428) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 1026926275271098432) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 1130514568150859812) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 107764488405060) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 9150566939844758159404) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1026932872340865100) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843417) (lf 134702925938750) (lf 1843417) (lf 1843417)) (lf 83571943604235))) (node (node (node (lf 1335431) (lf 83569997692952) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 8855473082258443518004) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 1117024657037197418) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503516619794991923246) (lf 7969885227341442498568) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918828892453707908) (lf 7822230220953321111580) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130303739076749) (lf 8043645209526441345082) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1103490770289606676) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 7969903249436533407766) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 30238650343447) (lf 8043591158634331406380) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557064724) (lf 981901273039798344) (lf 3557064724) (lf 3557064724)) (node (lf 16711950553) (lf 1130525563401519142) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 1071961172301643838) (lf 3260711) (lf 3260711))) (node (node (lf 10537361549) (lf 9150666019036560490540) (lf 10537361549) (lf 10537361549)) (node (lf 4362584112) (lf 1008922871877861460) (lf 4362584112) (lf 4362584112)) (node (lf 55531914428452) (lf 134703462809670) (lf 55531914428452) (lf 55531914428452)) (lf 12080701492))) (node (node (node (lf 9463472261) (lf 10201137176) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 112155286896694) (lf 15503581351) (lf 15503581351)) (node (lf 981897982156300482) (lf 1103478674856214536) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 141303419363505) (lf 7305577262904345001996) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288473609) (lf 10469425180) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 981886980462428218) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547396) (lf 1130507970141470742) (lf 48384216547396) (lf 48384216547396)) (node (lf 17248821441) (lf 882806693175001126) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122774184073) (lf 1116987273641377836) (lf 84122774184073) (lf 84122774184073)) (node (lf 531454995955236886) (lf 123152416637000) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 122610245066907) (lf 1130534359763107882) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 12819095707) (lf 837768493851426868) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 131955623329876) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365639) (lf 5460866824533992112136) (lf 61029808365639) (lf 61029808365639)) (lf 136348502523976))) (node (node (node (lf 1237127) (lf 1008889886529028120) (lf 1237127) (lf 1237127)) (node (lf 101166882275464) (lf 13690830902) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886871693) (lf 1103463281961631756) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 6272568606372032331796) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 112160655638556) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 1008911876090298432) (lf 62126769446929) (lf 62126769446929)) (node (lf 14967054487) (lf 1130511268944838682) (lf 14967054487) (lf 14967054487)) (node (lf 3178765) (lf 7231979454286396899370) (lf 3178765) (lf 3178765))) (node (node (lf 14563877001) (lf 94565114118188) (lf 14563877001) (lf 14563877001)) (node (lf 32439015923739) (lf 1117024657037197384) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 134703329247300) (lf 123710025195679) (lf 123710025195679)) (lf 3277145)) (node (node (lf 123155906789528) (lf 12080185396) (lf 123155906789528) (lf 123155906789528)) (node (lf 97926681079912863791333380) (lf 131956025983066) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 7969669054559328321544) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 15436144742)))) (node (node (node (node (lf 155659) (lf 774702705905336344) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 119858847760436) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736546106338197510) (lf 1080989262411546724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830449360938) (lf 882806691161735176) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 80999653353768227677749252) (lf 774704902646890524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1117018059967332406) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1130534357749841932) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 1071938082557460500) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136316053) (lf 8855473069064303984668) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 126456722931776) (lf 3959840787) (lf 3959840787)) (node (lf 48933972287513) (lf 1130534359360454692) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162395) (lf 972888582535184458) (lf 3162395) (lf 3162395))) (node (node (lf 837756402579759250) (lf 8855446056262632734764) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691405487) (lf 8855473095452583051340) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913040483) (lf 1130512371275055172) (lf 6913040483) (lf 6913040483)) (lf 1035911486239457304))) (node (node (node (lf 1597603) (lf 9150422813661565763608) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 12080463924) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033081294923) (lf 1103458883646619656) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436235950) (lf 972852293282758664) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647199) (lf 8486313007608072929308) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 1026922976333332538) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 1130522263658627092) (lf 14698586323) (lf 14698586323)) (node (lf 2056379) (lf 828753601236353050) (lf 2056379) (lf 2056379))) (node (node (lf 10256632915856673923078) (lf 810742498040643628) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1098979476296319140) (lf 116555346772040) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622493337) (lf 1130534359494672422) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195179) (lf 8781623064364780814404) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 98960878780468) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 8486529211176512684116) (lf 141300197744825) (lf 141300197744825)) (node (lf 1099008066820260036) (lf 1130522267282505802) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 442379))) (node (node (node (lf 10000375941) (lf 8043735262827291246616) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 125351037042742) (lf 11208532105) (lf 11208532105)) (node (lf 119860593516738) (lf 1130507969201946632) (lf 119860593516738) (lf 119860593516738)) (node (lf 1153054011731837104) (lf 666609717644263436) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 1026922976736215098) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 1130514567211335702) (lf 119311307530437) (lf 119311307530437)) (node (lf 3219847) (lf 999900283486847014) (lf 3219847) (lf 3219847))) (node (node (lf 12416393367) (lf 837764095804915756) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 1035953265466703944) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868826) (lf 1130511270421233712) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162439)) (node (node (lf 14966841503) (lf 8855301945472603127860) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 123159932829786) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 7305541231908302716936) (lf 61029808136231) (lf 61029808136231)) (lf 1008922873824018516))) (node (node (node (lf 40133852274697) (lf 8486529178191163850776) (lf 40133852274697) (lf 40133852274697)) (node (lf 58826892337187) (lf 116555346772022) (lf 58826892337187) (lf 58826892337187)) (node (lf 130305886822541) (lf 1103472078054785036) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 6272631656766815633428) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 954848890023739420) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678096) (lf 12885491776) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14161600663) (lf 1130525562596212762) (lf 14161600663) (lf 14161600663)) (node (lf 3293453) (lf 882802290967740464) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 8265060173910305767468) (lf 1269787) (lf 1269787)) (node (lf 32438948806682) (lf 8486457149184428113996) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967070879) (lf 138002266783818) (lf 14967070879) (lf 14967070879)) (lf 3277151)) (node (node (lf 1335331) (lf 8486421107193269551156) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 8855464099248444571744) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498697) (lf 6272631650169745866760) (lf 57731273498697) (lf 57731273498697)) (lf 868363)))) (node (node (node (node (lf 548883) (lf 7822230218754297856024) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 8855446060660679245876) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 131956697071716) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 7231979435594699227144) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 8412490002516081475612) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741830492172) (lf 15435874358) (lf 24741830492172) (lf 24741830492172)) (node (lf 16174932173) (lf 1130494775867523092) (lf 16174932173) (lf 16174932173)) (node (lf 66528440295513) (lf 6494019608349008805910) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117110136283269) (lf 10469851164) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 9150666030031676768320) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 138001058676774) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293467) (lf 1071975470918910040) (lf 3293467) (lf 3293467))) (node (node (lf 981886983952621714) (lf 1026915280154820652) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105565935583390) (lf 9150666036628746534988) (lf 105565935583390) (lf 105565935583390)) (node (lf 15369789635) (lf 1130525565414785092) (lf 15369789635) (lf 15369789635)) (lf 954848891969896476))) (node (node (node (lf 1409359877) (lf 954846689523990552) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 102259413696566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 1103464381204840456) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974385) (lf 5682263784414951669772) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 837755296490635292) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 1116994970222919738) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 1130534358286712852) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 828755800930730020) (lf 2105581) (lf 2105581))) (node (node (lf 10671546515) (lf 918828887084285996) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296204436) (lf 1008926169741606984) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1794139) (lf 1130507971483648042) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 8191327255104513048646) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 1035926877187260468) (lf 4228112407) (lf 4228112407)) (node (lf 12953526449) (lf 125358553464916) (lf 12953526449) (lf 12953526449)) (node (lf 1099008066820014244) (lf 1130534361910591562) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 12482723851))) (node (node (node (lf 13221666949) (lf 954846691000483864) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 136347495497782) (lf 12416589989) (lf 12416589989)) (node (lf 5167988748) (lf 1130514566271811592) (lf 5167988748) (lf 5167988748)) (node (lf 811091) (lf 6493929530858903093260) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 1035913683047874588) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 8855473085556978401338) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070630109332) (lf 137998776467478) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3318163) (lf 882796793409601574) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007063) (lf 8043645201829859950636) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711688377) (lf 15301640264) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1103500667773452336) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 12953313433) (lf 954862082686779444) (lf 12953313433) (lf 12953313433)) (node (lf 15235375299) (lf 125358956118106) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 828743704423596040) (lf 135805726941383) (lf 135805726941383)) (lf 1117012563415990362))) (node (node (node (lf 9740205143286557491204) (lf 125354526933016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884532267569981440010) (lf 1008926169741606966) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1130496974353940492) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 6494019607249497178132) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840614172431630340) (lf 981870487788011548) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16174686383) (lf 8412670166292385923136) (lf 16174686383) (lf 16174686383)) (node (lf 16577519767) (lf 1103475378200330276) (lf 16577519767) (lf 16577519767)) (node (lf 3260687) (lf 891817192172601406) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 8412670155297269645356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998078634) (lf 116561923440716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794718) (lf 16443179112) (lf 794718) (lf 794718)) (lf 3244399)) (node (node (lf 6644097059) (lf 8043735278220454035508) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 8855473106447699329120) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 828753600028393480) (lf 66528037642341) (lf 66528037642341)) (lf 6641530511643681980440)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 1026919678201331764) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 15435907174) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 94568470126724) (lf 94568469331996) (lf 94568470126724) (lf 94568470126724)) (node (lf 95119232770189) (lf 1117024657037197366) (lf 95119232770189) (lf 95119232770189)) (node (lf 16107815116) (lf 134702523645972) (lf 16107815116) (lf 16107815116)) (node (lf 8121024600) (lf 101165136936982) (lf 8121024600) (lf 8121024600))) (node (node (lf 7822230218758660702340) (lf 810742494550982700) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 112157300195400) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987383320) (lf 1103490771497566246) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227941) (lf 882809987549134910) (lf 3227941) (lf 3227941))) (node (node (lf 1946370060) (lf 126455380754476) (lf 1946370060) (lf 1946370060)) (node (lf 1581121) (lf 9150566961834990714964) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130534361507938372) (lf 1876069) (lf 1876069)) (lf 1116987274648551468))) (node (node (node (lf 2483134469) (lf 1035911484024619032) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 1116994970222805046) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 1130493675550572552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584202800) (lf 6493920523659648335884) (lf 7584202800) (lf 7584202800))) (node (node (lf 1695919) (lf 1026906483658768412) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8486457139288823463994) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1130496975025029142) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 7231979450987862016036) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945346069) (lf 1026915279751790636) (lf 48929945346069) (lf 48929945346069)) (node (lf 65425170161703) (lf 1117012562409111624) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033349713947) (lf 1130522265135022122) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162431) (lf 972888577166475338) (lf 3162431) (lf 3162431))) (node (node (lf 1302679) (lf 12080037940) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 126458065109076) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 138003608305758) (lf 61029942616135) (lf 61029942616135)) (lf 119855827861576))) (node (node (node (lf 188423) (lf 8265123213309972791320) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 1035940071326974006) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906480331) (lf 134699302060040) (lf 15906480331) (lf 15906480331)) (node (lf 2023669) (lf 101164465848332) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 10469572636) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 9150666026733141884986) (lf 1450033) (lf 1450033)) (node (lf 14967054547) (lf 1130496975293464602) (lf 14967054547) (lf 14967054547)) (node (lf 3227913) (lf 828759099868315690) (lf 3227913) (lf 3227913))) (node (node (lf 101715094446217) (lf 105564659515436) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 15435874376) (lf 1531963) (lf 1531963)) (node (lf 1576312652513787934) (lf 138000521297968) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3260747)) (node (node (lf 15100780697) (lf 1035926877187407924) (lf 15100780697) (lf 15100780697)) (node (lf 55530505183301) (lf 1080983764853407834) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846534) (lf 6493929528659879837704) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1117018060974129252))) (node (node (node (lf 106507) (lf 1080947480969691160) (lf 106507) (lf 106507)) (node (lf 102816082649251) (lf 1026943867054456886) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 138001058463756) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 882806691967041556) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626131) (lf 8855446047466539712540) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 981890278997311552) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108004269683425430) (lf 134702523777060) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3195157) (lf 891820490707484740) (lf 3195157) (lf 3195157))) (node (node (lf 87421711769747) (lf 9150539918246993887276) (lf 87421711769747) (lf 87421711769747)) (node (lf 9224227823600260169882) (lf 8855446073854818779212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821471) (lf 1130512370872401982) (lf 17248821471) (lf 17248821471)) (lf 3342703)) (node (node (lf 15235063971) (lf 954862084163272756) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 15033253984) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860044900) (lf 7305676339897124077576) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 8412417942723020161048))))) (node (node (node (node (node (lf 548869) (lf 7822194189957278826520) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 8412697181293080428596) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 8855473108646722584676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 60480320979018) (lf 7969786148149640167432) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 24740152582149) (lf 136349643374616) (lf 24740152582149) (lf 24740152582149)) (node (lf 102266259726498) (lf 1035953265466703926) (lf 102266259726498) (lf 102266259726498)) (node (lf 13893198023) (lf 1103500665357533196) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 882786897804951572) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525703317) (lf 9150611967044938924060) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 9150611986836148224064) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 1103500666968145956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 972886383511928902) (lf 3277079) (lf 3277079))) (node (node (lf 120409073885339) (lf 119858310889516) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893935505438) (lf 9150611993433217990732) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 17248821465) (lf 138001460822078) (lf 17248821465) (lf 17248821465)) (lf 702645113813434392))) (node (node (node (lf 1597575) (lf 10200989720) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 126455917625396) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 16107044970) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192058063) (lf 8191246156226359771144) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253969) (lf 8043591149838238384156) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 864793390150582330) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 1130512368053829652) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 972859989864153110) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84022336846697872777953286) (lf 8264952087519248678956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 1008922871206674504) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272217) (lf 134701315325990) (lf 15101272217) (lf 15101272217)) (node (lf 3309863) (lf 7969885260326791331908) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 131952938975276) (lf 86322065875085) (lf 86322065875085)) (node (lf 532528) (lf 8855446078252865290324) (lf 532528) (lf 532528)) (node (lf 57181383196708) (lf 138001997692998) (lf 57181383196708) (lf 57181383196708)) (lf 102258474139655))) (node (node (node (lf 10000343173) (lf 8265060162915189489688) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 116553870278710) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263389532354) (lf 1130500272620437512) (lf 113263389532354) (lf 113263389532354)) (node (lf 16175194289) (lf 7453151215494289850380) (lf 16175194289) (lf 16175194289))) (node (node (lf 1204243) (lf 9150422815860589019164) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547348) (lf 1103489670912180246) (lf 48384216547348) (lf 48384216547348)) (node (lf 1157561459784024256) (lf 891813892429758502) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 101715094462613) (lf 11543167020) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 1080987063388209224) (lf 12953526453) (lf 12953526453)) (node (lf 122610245001371) (lf 134702523875376) (lf 122610245001371) (lf 122610245001371)) (lf 3178821)) (node (node (lf 14966579355) (lf 9150422829054728552500) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 136353669906516) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 6051162634893771505672) (lf 61029808365607) (lf 61029808365607)) (lf 1105992))) (node (node (node (lf 1368199) (lf 8855446045267516456984) (lf 1368199) (lf 1368199)) (node (lf 101166882259080) (lf 981901273039798326) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906480325) (lf 1130484879725854732) (lf 15906480325) (lf 15906480325)) (node (lf 2056439) (lf 828744804740546580) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122323) (lf 8043735265026314502172) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 1035933474257174592) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577667271) (lf 1130512368456482842) (lf 16577667271) (lf 16577667271)) (node (lf 3195149) (lf 8781505956480817807402) (lf 3195149) (lf 3195149))) (node (node (lf 14564139161) (lf 1080958476085690412) (lf 14564139161) (lf 14564139161)) (node (lf 34088820293674) (lf 16107044936) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101321423) (lf 134703463465030) (lf 15101321423) (lf 15101321423)) (lf 3342681)) (node (node (lf 123158188507292) (lf 7822338320538517733428) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115941660810297348) (lf 136354072559706) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 675614717875765256) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 15435874315)))) (node (node (node (node (lf 286731) (lf 9150359763266782461976) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 8412724202890844700724) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893165251) (lf 1117018059967381604) (lf 13893165251) (lf 13893165251)) (node (lf 16175177957) (lf 891813890416492552) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000833945388945089052676) (lf 7527046286976412385308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 15301640246) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1130485979774369812) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 6272631657866327261206) (lf 2040055) (lf 2040055))) (node (node (lf 99516339626117) (lf 126454307012636) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550840499) (lf 1080969471202246720) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 1130496976098770982) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195163) (lf 111063023288394) (lf 3195163) (lf 3195163))) (node (node (lf 981871590655615122) (lf 9150593961442522431532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691405471) (lf 126457528238156) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181475939) (lf 1130514570298343492) (lf 7181475939) (lf 7181475939)) (lf 1116976279532273688))) (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 9150666023434607001652) (lf 125906229502117) (lf 125906229502117)) (node (lf 50032947060803) (lf 1130480481410842632) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080995317645164718) (lf 8781623031379431981064) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647215) (lf 810733701947621404) (lf 647215) (lf 647215)) (node (lf 1062946280693858444) (lf 1035930175722291258) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 1130525562193559572) (lf 14295916739) (lf 14295916739)) (node (lf 2105595) (lf 882806692369694746) (lf 2105595) (lf 2105595))) (node (node (lf 10256632915856606773254) (lf 9150395803058917769260) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098979476296319124) (lf 1080980466318344264) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136903762026649) (lf 1103478677137915946) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244331) (lf 1071964470836527172) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 918833285130797108) (lf 2080595991) (lf 2080595991)) (node (lf 12953575601) (lf 1026937270387376212) (lf 12953575601) (lf 12953575601)) (node (lf 1099008066820260004) (lf 1130525565817438282) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 981886982408585274))) (node (node (node (lf 11074117765) (lf 8265096191712208519192) (lf 11074117765) (lf 11074117765)) (node (lf 12416589991) (lf 126450682888246) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 1103489669972656136) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 8781316788803793485836) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 954848888547246108) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 9150611983537613340730) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 1103500666028621846) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 101166210678822) (lf 3252619) (lf 3252619))) (node (node (lf 14563877015) (lf 9150422824656682041388) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 125351439925320) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967331803290) (lf 1103490772168654896) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211591)) (node (node (lf 10671595673) (lf 9150449850652492824628) (lf 10671595673) (lf 10671595673)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 7969624018563054534664) (lf 131407143526599) (lf 131407143526599)) (lf 1117009264881107028))) (node (node (node (lf 9739988966106397196292) (lf 1026904285038542872) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 1080980466318344246) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 1130493675819008012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056419) (lf 6493992585651732906004) (lf 2056419) (lf 2056419))) (node (node (lf 46732801187861) (lf 8855392004271011168284) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 9150503900445091135552) (lf 11879702701) (lf 11879702701)) (node (lf 16577716423) (lf 137999044902938) (lf 16577716423) (lf 16577716423)) (node (lf 3162383) (lf 7969885249331675054128) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 9150503889449974857772) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276715) (lf 954875278302806092) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 134704671424600) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3318163)) (node (node (lf 2617548835) (lf 918833287144243252) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 9150612004428334268512) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 6493992579054663139336) (lf 66528037642343) (lf 66528037642343)) (lf 16643981319)))) (node (node (node (node (lf 548899) (lf 8043591147639215128600) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 9150593965840568942644) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 136354743648356) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 7305766411889671651336) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 8486276978811053899804) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 131948912394294) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079631) (lf 1130496974890811412) (lf 16175079631) (lf 16175079631)) (node (lf 66528373178456) (lf 7969759134248457289750) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 6641530511650192507012) (lf 9150666010240467468316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824083) (lf 136352327729216) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 1130507971215212582) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326235) (lf 130854232637544) (lf 3326235) (lf 3326235))) (node (node (lf 1286173) (lf 9150611975841031946284) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 131955086458956) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 134703328591940) (lf 15369789603) (lf 15369789603)) (lf 10470088732))) (node (node (node (lf 2483101701) (lf 981868287690866712) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 954865381221548086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 1130485978969063432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913457) (lf 6051198665889813790732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695879) (lf 85766739247132) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 12482838586) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 1130488178931875862) (lf 1728659) (lf 1728659)) (node (lf 2007277) (lf 855785095276511268) (lf 2007277) (lf 2007277))) (node (node (lf 711652314142883974) (lf 954857684640120876) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307680295) (lf 1035947767908483144) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905995) (lf 1130511270018580522) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211569) (lf 972886378143219782) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 98963160481844) (lf 6375596055) (lf 6375596055)) (node (lf 17248559289) (lf 1035944469642133588) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 1130525566756962392) (lf 1892455) (lf 1892455)) (lf 1116998269764829248))) (node (node (node (lf 13221798021) (lf 8855392002071987912728) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 589878) (lf 11879620745) (lf 11879620745)) (node (lf 42336164282380) (lf 1103500665089097736) (lf 42336164282380) (lf 42336164282380)) (node (lf 811059) (lf 828753600296828940) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 85769021095964) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 126456320278586) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 1130534358420930582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 7969885243834116915238) (lf 3350935) (lf 3350935))) (node (node (lf 10268876937) (lf 8412580083304722071596) (lf 10268876937) (lf 10268876937)) (node (lf 136902151184537) (lf 126450951569480) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690034767) (lf 1130522265537675312) (lf 53332690034767) (lf 53332690034767)) (lf 3342663)) (node (node (lf 15100797081) (lf 981883680853655604) (lf 15100797081) (lf 15100797081)) (node (lf 8338874188302428700867) (lf 1035947768177016922) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 7453151213295266594824) (lf 135805726941351) (lf 135805726941351)) (lf 14630838362))) (node (node (node (lf 9740205143287027277830) (lf 8855473066865280729112) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 96218878664867) (lf 1035947767908483126) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 1103478675124649996) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7969759133148945661972) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657363) (lf 8412724189696705167388) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607919) (lf 8486457142587358347328) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568621060294) (lf 1130496975964553252) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3293455) (lf 972881985465417790) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 8486457131592242069548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004372998078618) (lf 9150566957436944203852) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794712) (lf 134706147819630) (lf 794712) (lf 794712)) (lf 3260783)) (node (node (lf 11208532131) (lf 8265096207105371308084) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 9150621011627589025888) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129454227529) (lf 7305658325498614562824) (lf 62129454227529) (lf 62129454227529)) (lf 702645109585575960)))) (node (node (node (node (lf 1335429) (lf 83567715991576) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 9150611980239078457396) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 9150666050922397696102) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 7969876220142187741192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112160656171140) (lf 810733698457960476) (lf 112160656171140) (lf 112160656171140)) (node (lf 130303739125901) (lf 16107044918) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429406412) (lf 138001058529300) (lf 131956429406412) (lf 131956429406412)) (node (lf 141303956054201) (lf 882787997316579350) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7822230220957683957892) (lf 810742495758942252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557179428) (lf 1080976068271767624) (lf 3557179428) (lf 3557179428)) (node (lf 15101272277) (lf 1130512369261789222) (lf 15101272277) (lf 15101272277)) (node (lf 3162407) (lf 7969885257028256448574) (lf 3162407) (lf 3162407))) (node (node (lf 15944663597068) (lf 1080958476085968940) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584112) (lf 119860995244116) (lf 4362584112) (lf 4362584112)) (node (lf 57731139018789) (lf 1130514570432561222) (lf 57731139018789) (lf 57731139018789)) (lf 98965106786356))) (node (node (node (lf 4630618117) (lf 83569997840408) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 12482723894) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 1103473177297993736) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584153648) (lf 828743704692031500) (lf 7584153648) (lf 7584153648))) (node (node (lf 113261375897734) (lf 1035913683047727132) (lf 113261375897734) (lf 113261375897734)) (node (lf 7449468971) (lf 954865382698156090) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369429) (lf 1130500273559961622) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018049) (lf 828755801064947750) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945346057) (lf 1035922479140749356) (lf 48929945346057) (lf 48929945346057)) (node (lf 65425170161687) (lf 14630469704) (lf 65425170161687) (lf 65425170161687)) (node (lf 51683154083914) (lf 1130525563669954602) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211583) (lf 999917871512141912) (lf 3211583) (lf 3211583))) (node (node (lf 1564831) (lf 837768491569725492) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 1117009263874359380) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 1130534363252768862) (lf 61029942616103) (lf 61029942616103)) (lf 123154362794056))) (node (node (node (lf 319495) (lf 9150566928849641881624) (lf 319495) (lf 319495)) (node (lf 101166882275492) (lf 112157300195382) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758980237) (lf 137997836943368) (lf 13758980237) (lf 13758980237)) (node (lf 2056437) (lf 7231979437793722482700) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 8412634117704157593628) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 131953878499386) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564352199) (lf 1130500273828397082) (lf 14564352199) (lf 14564352199)) (node (lf 3260681) (lf 855785095679164458) (lf 3260681) (lf 3260681))) (node (node (lf 119307280490633) (lf 954857684640268332) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576115755) (lf 131948912394312) (lf 34638576115755) (lf 34638576115755)) (node (lf 1576312102422429726) (lf 1130534360165761072) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3293515)) (node (node (lf 15101075613) (lf 98963160629300) (lf 15101075613) (lf 15101075613)) (node (lf 55531042054213) (lf 1117012562409242714) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 828744803935240200) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15301927012))) (node (node (node (lf 221195) (lf 1116976278525526040) (lf 221195) (lf 221195)) (node (lf 837765199746654370) (lf 1035951066443415606) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695947) (lf 1130507969470382092) (lf 1695947) (lf 1695947)) (node (lf 2007269) (lf 972878684514615316) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670547) (lf 9150593952646429409308) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174817457) (lf 119859653066816) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568620961942) (lf 138001058660388) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3227925) (lf 909834889216999492) (lf 3227925) (lf 3227925))) (node (node (lf 102815008792731) (lf 116559775957036) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1130514569895690302) (lf 1843423) (lf 1843423)) (lf 3252619)) (node (node (lf 11476983971) (lf 8855392017465150701620) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 9150666047623862812768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040712) (lf 7969759126551875895304) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 8486204919017992585240))))))
set_option maxRecDepth 524288 in
private def p38962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a24ced0610cde199c2f3903b133a42ec1378c1c933b413c81d808120c2428c0e48ff71ffa422415c899d19b607cc84d87210d9a1cb41398603212e33a24cec6b1207609a44ce82a90416089482790612146199c33785e703923fdc7fe90890572425c8368b8b218a2f6485c90b4a18b18dc6d94b8b8d5a1aac3018b5715a62f5c60c8c0502e218dc2d3890b07ba026c5c550b59a42315484d80c51f69267683086670cde179c4ce504f8d5619c43338f6b218a13da81dd06121463ff484482b9209e42bc6878d39188611ec062903b18ea42d420f8d3d218b07247fb8065029e16140f2901f0355430e058808f21671bbc3c086e4a07740ec82790af188634e4859841b1a6e430623490a780a2028281dd04f215e310c69c903b2166107c20d8d3d1a6e11a485380bd20ab161424d504f83921ab482790610cce19bc2f381c91fee3ff484486b10d5e337485c90550c9a2f6285fc0c305220ba285ec0450139225e44b88ad041e240a85dc6ad15ad2f6635686ab17b22b540b8890ca173019484c90b7808a011c0d550b580661b5403982390db2005c364874d080d425e23f9096a0cb11dc23d8d9e8daf1d5c05886d70df11b5638f87270d921b5436c875520c942ce83090af21463ff484482b91a1e34e4621847b018a429c05e90971a760f0c203874d0eaa1b2436a86d90e4e01cc0028238a1631bcc05850af83924242856c0b10dde1bcc36486cf0db21d44832d06500e542ae3bf8750a1530b4469950a783924032852c7270ede1d52851c05f00c2347a850c239213f07b4143509d9ff635ca84dc1f3047142660a5807aa12f1aac809509584de2b52849c3c308194246356904ea11f00a4143508d83be15ba845c5bf1ab94226356839307563522843c6ab08ee11ec842cd531f763542841c603078614ec21e50818b9a102a83fc081051a030c004507d9f76368a83dc6ab08fa3dac69f507999ce3eec674507780de000c09342eb85d602c283ac6e720e71e0c39b507188fe02fa837c77f0e0941b635886af0c9941ae38290698efe1bca175c6f705d61cee36a873aa0cf419c67681b7196d419e0d781b319a14196003840680130ae435582e71fea1cd4004805d00c21b2465e8ccb0e563eec13986031999418e03f808119b9418616a905f8d5a41760df839aa0b706a47f750598eb610e282bc7810e01409e02e90269fe301bc0588ff10db1415631b8d42a0a71de438950518b6e1032816c6ad2059413e168839aa09b0ad402f86ad20973fd41ce8392a0930b541cd5019a0321c7a823c6ab1fea3fb47ff5045835e049a821c1a5205d41063c0871ea07f40cc81d503d8f061c3a81dc6b10d5a0aac15782d1206d40e6157903783f20a1a81ac7810e991d7605886d38e1e1e0c378400b82ee1c3c38986cd0da61bc43ae80b1001610da819c1bf0d5a40c616583af072d40be35686ab032140b61d48392a0571b2436c806ea0531ab40df83ab072d409e066902581621bcc36790238e0a04a2810c1c51fc9407e0688136a03b1c1c3bc8724a037049c037870120331e0436c50178f061bf280ac44f086d404e22f8448a02336fc807c6ab1ed54036356839aa0171c240f9823720131b5439350078b1e181a802cfbb0a01400e39380b10daa1bda800c6ad07253fde35686ab1fed3ffe7b58dbe9ffb35e47fdc6ad07560e4a7fcc1f3046d3fde06c81949feb0b9c7f9c0b10e6a3fc63c086ee9fdf013404e4fed8d5611e423a8feb9b563eec6da4fe989a204727f3c2291f713f9635686ab03293f8e338866709f90e5633786670bbd0e4e1ca80b907253f862fd869684071a0429086a484030804101867a9fbf1a1c2f986969fbb19f435d86a28d4319f435d86a09fb707f40174fd98cfa12ac2908fd88a83129c2a04351820a0d427ecc11309a90d4633e830f06a20cba7ebc6810956148c08384d49fab0d347e9c681061e04341974fd18cfa1a827e7c6ad06ee0de418a828085ef0bdc05f4fcd840e3f2e16982809f9319bc33086b89f8f0b3c1404fc58cfe134a7e1c01d00560fe20fdc1fb03f20dea7e0c37706f607e47dfc2d105013ef627884eb01c53e061e68f809f77121c1e6844c9f731a0c1a3832c9f6f050c06881168d531af43544fb585d23ece38f8fb18f021cd21bdc6ad06f51cf63c0873c9f5f02ec0f24fad80d21a4420a4fab80c6055c03d4fa98ea63e9e3bc87069f4b0c3c1964fa3838215ba7d0c0b7005d07f60fd81fd0cf53e7e244844c9f3b1a3c3504f9b837a052c0f14f99892202fa7cbc6690cea13ea7cac6bf0d513e4e34686a69f2306f40a581e49f1f018c0b2807a9f1b14d47b58f789f17056c2994f898166079a7c3c67d0d513e162bf8f7a9f071ab456d4f81890e111227fc66709f513e627f866b09f13dfe2c486b89efb15f435c4f7b890612827bccc550a76316a7bbc683045216d27bac6c50d713dce27d84f90d223dc27b1c3c71ec53dc62408f6f80d20f1420a4f6d890212827b5c1c10afe3da6241856e9ecf018c24084149ecb018c03d4f6388b611fc2224f618466087c0174f5f8d12145434d4f5d8cc61ae27adc4310a7d3d6616982829eaf19c43318f558c321ae27a9c4310a853d46070818e9e9f1a2434d4f4d895e12c40174f4b8d36194c18f4f4985c218fa7a3c30b07020d9a7a2c1ff059e091a7a1c2e10525) (ReplayFast.packedGroup 6 0xb9a86ec6af12b22c2c6718aa707760d1c1348f83145a427e183836c954f1ab455350898d62268c154824b19c12c3e02f86ad1ff208dc84f8cdc954f267c5534b0ba1ae417a582c723046d25660788959211203c44ac86ad07260ea467049599f062564870899f95360e045894959a1be0b746c383a10cde197c12a86b10b5e267c127866712b22c1417d82ef161e17a486e8b0a933f0be41aa82ff133e26542fa89a0a1bf437c870c2f91345437e5898f831ac60e0454d50dd8bbe178c247863081e303c47c150d19afe11dc6c4430d8d5a0c327fdc1f9050931f60e2839a861b0a14141802901723f92078c0f1061a0db41858a9a861b0c3454d435f884e00e4039430d861a0a2432f866f0d620e043f58b1306be33841258255068e0d4c66d8cdf145a220419d828d196e31ac0de8137009e416c01480a1192208d407685ad07de2f021afc65f0ce619bc3588cd91f7228b410785af18210c361af8a9b07022c4c1868c7d037609a41da904318de31e41478cfa98fb06ec8218c7d051e33fa186c6ab0cbe19cc33386af0d5a082c7fb81bb0d4606540c88c2901a6076c0ef832f11022ff41868a2c9fef082c7fd430d8a2a3d2a135c5eb0d3103c61b4836b061a0c2c183826b01e23fdc8448c3919c2096c12c8cdf051633627fbc28919c631347fb8c7f034a42f27fbc28f051a340412b8d4a81e31aac35690d119c61bf466281bb032a410c0698c7f1942030409d80f08dfb070c7fb40f1a1b6016c144806f0db21b6c3c087830e3e1bf47fc8d1701e231fc147828d1a0209246a540f18d561ab486c8ca101e2065c0c9801d0139436635586ad21b1436e35586ad006600d463f8ca121b3034c0d38192a1a31ab486b908921a206fc1cb50d199c20d1c4db5089a1ae1ab40e290d121120e5a86bc2d921ab0b2c1b25089838a1ab484482f30735434e16c900ca1a3071435682dd06ca0b641cd50cf8dfa1e0c36d50cd99ba180c6744f799ef230e2865c66f0cce43262f18632a18f121405f50c5892215ba85dc2dd06ca42d616c905ea09b11e423a904ca15f01940e48136a1530b741b250598f021caa637d05918de31d2851c57909f942363558d3b1f7634e2839c77f0e4541b665e8c97188641a609d8126a0cf03140618c2ea0b30a441468cf68dbb1dfc36e47e980be1fa2826cd211f76347a367c05d0d9d4086183831e9a5316140f443658d5a0d941c94625817611321b2d0210c4a0d948268d28a09f02ec1cd504d875642a43558fbb0d5a19c4333904b873607342804d299a5234ea810c625075635b41b283ab20be02f41ce8ffd21121aac226802b20421aac7dd8269212e3dac833904b1906368c23e907ea09709a423d907f18f9320e3558fbb0892117c6414ffb868e0c7c51646259ff61892367c0b10de61b3c382812e9a530b4482f46cd8e5a41cc174462586ca330c82f80bd037e1ab41c986cd035e06dc3558ce10c4a35ca366c36520be0b44356866707260e740df8d291ffa11dc041908905721aac3388d3320fe31f48218ce1019a3dac6b9853b0d9a0314625903b808a3fce7c784fa8d9b017c82680b105120a2c3788cff0d9a013c387809d032e05da637c28b18dd3eae0238faa9a5341847fd8d148fd300d40374625a11a40ba1b2d0af06c9172669085cd1b3d0d96312906106ca17243f48d2097b31e0c3734b8b9fe60ba23f4d0611ffa1aac7dd8d1f0b7a34a2364d09718e117267fe862506ca1aac2df85c91f7636ca2e4cffd0b9a16fc6d345c58d56336c67485cd1f76339a1b2c1c91fee18948308ffd06ca336c2df8cee86cb3ff4364862520c22e2c30187e91a4a13c468f85c90b8a180c1b24b8b9ffa1b2430186250b96171c1b2cb8b0a7a196c1b28f8297171aac5f047e98d5614ec5f046c983923fdc83186251ffa422415c90610d5a1aac6878cdd00be173469c8fbb09e21fa469d8d3f08ee06cc29d80b10dde1b2439a8393073a0bb430f8be0933b013c04e462583923fdc7fe908905724184355899d1f7613c431290af1a1e34fc66e8d3b08fa020c3f4805f09e234fc35681b31716412a3f4c065018a030c62187e918e92e2e0e484f11a7e14ec0d9808300be3fdc1448b8b016203140618c4318ea42e485e4b8b8512020c02f86f10de61b34367870f0eb61c8c11c8013002e05dc21b8197089e022c0518c748c4b07244ce84f11fee3ff484482b920c218945c586032076336c5ec8d24a077020402f81f3213609cc3908d098f061cb25eccffd20c242244ce81c90c4a2e2c30186ab0cde199c29d85df17ad2e2e04081c909e21aac7dd8ff700ca33a46908daf036611f482680c50186315464287e982961f4e022807a8c4b020427886ab1f763fdc15c828905160a343f4863705c618946748d211b5e06cc02f909b08fa400a3bad0690e45189635584770c062e2c312805f17b21f4a312c4770c0618943678723213634a2312c7750c492e2e0408c891a123494027805f0142426c22784690e42365436683c120b11fa62788ff705722e2c23b86030c421dd436787230fd234945eec05f21351fa635886af0c9a1aac3f48bdd21362f6629d8cda97170a341458289010213c43558fbb057232146908d051b5e017c84d804f08fa1c8439186cd0d9e1c3c3ba862104de1aac7dd8ff719d2027427881971b5e06cc0ba80cb20b6)) (q (ReplayFast.packedGroup 6 0xf1c2e68cc90072106c203874d0e9e1d443c087830efe1d1c36586f307c6006405884bd019603046478c69198605640d48118873f16fc66a438981721ab40f681f3050e32f2175c2eb073e25545878388954b06b4899438986760e2406682c1035a016c55281ef22792c3e175839f12aa0cec1c482c100b603145878fb3038236fc03f82c10d5a3fdc69f8363147d3fde0d680bb01721aac3568287050600b4144844d1fea11dc6d74fb380b60b0419d80c5161e0e2403f81bb035a02e48978fb308fa44327d9c6ad208e44041448282961f02ec05c86330c6216dc31a8fb304790e2616081bb035a02e458787230efe1d041c44afd817602e47d84aa5817244bc1b19037154a0ed45214aa59a6643d467f49558376400467182eb1fee048c05c81c1221e0e7c02d913b1ac641fc8718d8912aa4414062905e92ab02ec05c86310c661aac33786670d5a178c7dd8d7f0a762a9457e82fb050625541378d34a1c706ec671807f1fee048c0d680b900b61aac161847d21c6441489f82390e4e1dbc37b87550162450c0608d7f18fe14ec87c8afd0c0634d2871c2c300b6031405886ef0de61e043bf87350e460bb411c861f162541fe0dd8ce300fe3fdc0d680b900b61ab40e883b5220a031415a905f1b1211f47fa8289050634d483f828b18fe2674680505f856a02ec05c86330c6216dc31a82391f673ecc17650018172417a1cfc1bb0172438c0e0839f20be338a1cfc0b90246438c887839d05d602ec356900122760e7c15a82bb058644e4882439f9fee016c8a082390e4e1dbc3aa91431afe11d41cf514381761aac7dd844d1afa0ef423c840ca28302ec05c85b70c66362489fc5bf1b0d0e7e03f81ad00b61bdc05880c5073d44ee7fb80cd035a016c89d913da26608da89dc0bb01721ab415a82bb0586352c89ccd351b120a0c17d8630a2671c9c3b78709025d443e82f8d82a1c70bac0dd81ad01721ac435682c10676443c89991370382438c6ac80c5203604ec6578a3f06c605c469f88c5050e0a0c0d481f9055d438e19d86ad147e01fc16080b900b61ab41b181711a7e0a1c14190f903da0a246448237018200cc04690e30e4d44de0e08ceca267267c19d82c122661eb42aa8123037606b402d86ab0cce19c427d85011f7633a423a913701621b3c3798013160b1dfc58251378d563eec0dd80bb017203140608cdf18d643e42c290cd0942191c6785133a21e06b403f80cd225e05c446281cf03a6209c54285570d9e01b452b512f8d5a28fa175c123037602e435586670ce2336c82f81c11a2e3494175912f225b1aac356910f07022b1a175c1c11a4a413405c905f1a2e06ec66d807f035a02ec02d86ab0d5a44b469686310c6a44cc6878287050600b4144844d1a4214ec89a82fd1a22031415b82eaa26b1aac57f51338382349405c812320be345c0dd8cdb0d56199c356867106c644cc8978aa4a26702e482f8d17057a02ec8968d2d0c6218d40e08d25209a07448998d11076a3452899c1bb19b601fc0d6805b018a0bac898c289051a0a2c638899d19e544b60e08d250172048c82f8d170cce06ec66d86ab0d5a19c48968d0f06c62b1c897c53b200a3482896c1c11a4a02e482f8d17058a41340dd8cdb00fe06b405d805b0d561ab41438283005a0a242268d210a762bfc68a83b51a2203147fa512b80b644aa1c2c36307093fde05c86ad03da07cc7fb407780b601da895c03700dd44a62db8632a24f351487a8d0ca24b18cc6af5123a00a34ea890c05b1fe1447e15e82b31a9540ae02d902aa23b02ec05c847308ee368c6df911b8bb218ca86cc033006a31c486c8c94a233016c01c842700e14136355904ca22f0b146a25115a1ce34cc1258cf6a0a302ec05c80b30d5635fc7dd844d1afa00b41de9051048d35e6686824b1af1444e05d80b90166016c3558fbb089a332c01683bd078e091c66485b720ef106c203501b80b61b843b78727046e004c002901a8dc3016c370870920ed444623e8fec8eeb1dd411e510f8d5629ea886c0b107121bd4885c7790e8540ae81586eea21343e463451078d5611d423c8ccd1f76332a882cd4b067632fa881c6ad059631f2399c6f704e21dbc39950378d5a33ec81b8d30a203440467850f583f243d2880c3631a8943fe2268d52a1fb07e415550fb858e343a857c0d1215d1d5e3a28756a1f31ab414c8282a16742cc05846d386c602c43698174a1ef34c41b18d4aa1eb1ab414b8284a1e71b7437450f1819a049a5e7cbcf08622e0a877c08104e143b6313866f0cce43ae24085dca1d30b1c14350e78d5a4382872c73321c71dbc37650e183fe0b3c14350df88363392844c501029e13da7d8c6470c612c2e253850f098d2a9e37b80b092b3338c37e8cc48e570c1c19040f181e225645858fb1154e1bf4662805d1a961aac35681bb032a064482180290056034c0cb8c7f194201f4061803b011a1b9c37287830f021bc43959089050e02f415882d3089a36246bf8477016243767b581b71b05422663f807d1a9634d4159827303e607c468b8d010496358a7fbc2871a692a9e35786b1133e268c55383bb068e06ec82182af1f0628b41838ff69f632c2c6718fb1133f0e744cf8f829f6303c45858ce31346256466f82b70d5e1ac455383bb21ba337483190890552336c12c81f3187209cc062872b1f62) (q (ReplayFast.packedGroup 6 0x240dd815921ce418c0d680bb0172016c57e81bd037e0704891911d01621bc437a87830ef21c3c396875b0eda450488d86ab22823eec7fb913f227a03340bd8363228725546bf513f99ae44fc6c44ff79fee42328a0cccb1a7235f489fc0cd06c605ea89eccc5199a25264a49112a15b1aac3568d6986c62b1a37cc6f901612bf66ae8009037605648739063035a02ec05c805b0d5606f40df81c1221a448c7f6911d01621bd43bc874315fa35a47dd912f22760d8c5878daf0a723e0c856838a961f0d8c3568b0ea277334429d8ccca25f36fc29d8fea9ad3093c6b45123a2460af415f8d7d22363622891d0e71a6a34e488d90fea10743fc841511d817602e43558fb12222368c88e910e9fd71aac7f5510d8d5635f46c18fbb0a7635fa7f6d08d0a7634fa6aec1bb02b2439c83181ad00b62bf47f68d5d19e2337489182bf016135766ae912ea10734d415f8d889abb35747f68afd037605648739063035a016c09181c9221a34d46c482bf01621bc43c1875b2276420c6bf513b8376056487390631fda06b402d8d5d15fa362469a82bf016202ec355844d200a0f1c6bd5139837a44be0e09086a24b02c437787810db201ca891cafd037602ec3559117089a40141e38ce4a203113c22450ad8c020ce2828c13b0251357657e9051222e1ab48808363215a35740e08b0f1b5d445e0ac90e70376445607890cd19e1444e301843ca20341440dd815921ce418c7f681ad00b62bf487f80b10dea1de43b68cdd1a7606b40e08ff79fee34fa87fc2bd222d41467f68afd037605648739063035a02ec02d86ab0892116c8288d451a6e0b1480280b0a0a34144856c1bd0aaa421e201907b8cce19c428050058dde1e0436c805b200941460dd815921ce418c7f681ad00b60af405886ef0f021b640e08d95200b00e420d80729fdb2bf423d84791abb07046df4afd95fa002219fc44d1a750026004833f037e352a19fc159001202ec05c833f210e357c88d8d5108f207046ac433f82b2439c0048d310376337c1b180bb01721aac356833f1aa23eec6a9911b1abe2c3e3018ada92930af41b18015002e05ec21a8274867f06ec0ac90e720c6002469882bd035a016c05886f30efe1d4405d86ab1aba108419f8407077a0f0c87f433f817602e42db85bd224900260dd815921ce418c0d680bb0172016c35580090c6618c42db85d90c6a0cfc15b81bd0382252405886f30efe1d445878d79212636cc20683bd089935e621086d6961f06ec0ac90e720c60adc0d6805b01621bc43c1870f0176339c6d18d3919960d8c066817b171614ec1468c831b3d2526358815921ce06ec05d86ab0d5a2c3c6738da31a72369c23a83631b3e320c84b8f63051a0aac6c6842712912c3e358815921ce06ec356847908e644dc69f8dbd1b5e0d8c210909719120aac14689488daf016c856433f838200240ac80bb017218cc2ec85b70376439c83181ad00b606fc8718d871afa360c21084790dae102a004c1bb02b2439c831805b0d5641848718b0f067e0564873906121c635e40048477200900260dd815921ce418c83090e3035a016c05886f50ef21d0c0de833f070e002465e8363196d00260dd815921ce418c83090e3035a016c05886f50ef21d0c19f83870dde1e0439a86d9037a35e435880091a664454125803705520b9c0378c6f0276416c64b4009837605648739063035a0d8c078826f001135e60dd815921ce418c0d6805b1a8a07046df8fed01621bbc3c087351af20a2c173433f82b2439c83090e30376418c0d680bb00b61aac828833f19e244040de81c119ae36fc0668fed01621bc437987830efe1c3c3a8817b0a7636d47dd844d1b560ef41e3899f880a106c6ce433f80b606ec0ac906121ce438c8289063035a02ec355899f20f6180c300900501621bcc3bf8751067e33a47dd844d19ce437e1de83c721be1012802c6ab08fa44ba19fc3630d5a1aac56381bb02b2439c83181ad00b6199c33880b10de61bd43bf87790ea21d0c1c581bd03820cfc19c8539200a36ba19fc1592226333219cc33f0672196a83dd063035a1aac333867119ba41ec0de81c1016234fc37a87790eda3fdc891512f88f60704801510f9f7636ba828d0e720c61aac587c1c119c6362469a8d83161e06b483e80b10de61dfc3a89050a0cb41946d584731b6944366c181cb1989442637780b0a20f425c6bf50e3a23e0adc69a4159837a056283fd06319ba07cc66a50798d5611d423c9078a0fb1aac23a84791afe41de7dd8d7ca0bf0bec1415047a08e0b0c1628d16a08f34b41608d88a06f425c6465003a0fa36ba800c53b1aa53fde29d855e9f671aac69d853b17b533262e6909a873f173483b4389866e196a175c603158905660e082eb037606b405c805b196e32ec668807f0712441c0ac8cbd1992335c161839f19aa03140609109197d332617581bb196e070466880bb0d5a02e40ac8cbd19760a0c883838900fe06b402d86330c6216dc6648cd5056a0bec65f4cd5a00608e20acc2eb038233448838cbb071206ec65b807f035a02ec05c805b0576056466b86330c6216dc11c87270ede1bdc0588cc9818a191c65f415985d632ec15d81c119a2441c0dd8cb70d5605646668b0f8a7625563018be082b30e240dd8cb700fe06b405d805b0d563eec224844d1996113c0158021077a) (ReplayFast.packedGroup 6 0x44f219cc0090d5a0ce42dd90e7209234d22ddc33f067218040fa9111036601fc35585c10b7602f415882d1058e11348868d171a960f1c2e680c5228e35ea2ddc5c103ea1aac35685ba8c033ff46c445c1867234d46c6833f1a8a343c16181f50d5602f422683c70b810ce619c80bd016a18023b5d0971b1d180633386ab03ea3eec226802b001219c428084f7029e04da19cc1f5067e44440d9807f00b61aac1b0833921ce3fb487f80b11ec6401469b436180121ab40608ff7050e00948384339867e0dfc82386ab03ea44440d9807f00b61ab405886ef0f021b9419c83610b770a1c016855d88fe113229cc03301210d8619f911100fe06cc1bf904700b602c437787810dca199c35581f51f7619bc2f386ad1fda343c2e68ad702e23fdc23f80332202023a19cc07f0d561ab46a28283050e0a2401681f908963434227845f006e024464641f58a7616ec8a0853b03ea34ec2dd82b1067e36d429c9111036601fc004805b0d5a0d8c56d860106c20b246a980c501621bd43bc87430eda0e2c1c3839d1ada0ce489d814d03d215c42ae4361867e14ec0fa8d3b06c616ec15880b5036600243568d211b4e07cc1b0833b227635b40a6882f026e13a40688dad028232a21b0c05b07162c143a041f58b760ac405a833f0a7644440d9807f0012016c16890e7058e35fc6908d53018a02c437886f50f061de4387874303ea0e2c1c3833b073a44ec6b6814d03c604dc0cb80c702e907d619f911100fe06cc2dd82b100b614ec1638d53018a439c6908db505a235fc29c836103ea0cf62df8db283eb02c4379877f0e46335411e81f5067a196a2ddc53b00121ab42dd91390ed634ec35683630f6602fa89cc33f0a7636d42dd8d3b057e44440d9807f00b612048a480b1018a354c8198d7f06c644e42408d9f0d5a43b46d985bd15ad452619f853b0b7634ec00486ad0ed61bdc3b7877b1b6a0afc88883630902367c6da91390c6a188c2de8db2a2731ab456d866f0cce2b7c30f85dd15ad369e6da866f0cce1ab489c45bb867e14ec6da9111036601fc8a485bb1b4d452606280c11aa643e46425141a1ae35fa89cc5e70b922b5a6d3c05b0d5a439c1438d21004a00b40f682c319aa16dc20a85c88b7702dc19f853b1b6a44440d9807f0012016c35690e7050e348401481ed03f20b0c68280b1006e1bbc37987810efe1b64391806f046e04e409b839b22760cec6bf433f80fe002402d86ab067e16ec6d38fbb0916408c2268da31a7e0f1c6ca80390836425c64480c11f060ac416682d71ab2349414681f304e201cc36e872e9f07122c8a24da78b760cfc03f805b1b5e369c15882cd05ae0b641698d591a4a360c69f80c503e606c489c8da3228210cc7c1514180b602c466a86ef0b6e1e047b886d91b2a0d7c6de513988e633542e18dbc9b4f12142dd8daf067e01fc00486ad0c62191c6ac91231b7a34fc6d382b3018a18cc2db805b201a368c88d8d2503e6426c66a872308661dfc3978274a01b03142398d789b4f06c489c4d99875235ca6c6c009201916ee03f81b3227e0ac416682d705b216ec8868d4b1a2e45346c345bba27e02f429c853b03660cfc03f86ab0b763eec224845b228236646c684271b4d3666210841b1b31363e06280c118f1170629d81b300fe016c7fb908d1a6e03040198479229116ee16982d7059a0ac405e805b1a76354c69080c503e6452c3148db3229a367c7b88d8f0072109c03986d90f021c7c84d82370b8216ec1c4514d818a11e42e18d78a29707cc356862b0b6e08e4391877f15be1cbc3a0827105c20e1a8a4c41b2249451e20d86d6a28b1aac89e51418d5a2ada89fc009090a02fc03380692195448e3568287004a02fa859c02708990cfe19f90b3016a0b648918d82a167002435690b322730e6c6c150b38d5a0d8c8918d3f004a0a1a19fc17102e601fc02d833f22720ac416682d905a6400469a907d1a960304019828d2166023289cc48500121aac89c913d889a009c05f5139867e14ec00486ad0ed70e6c6bf433f8a761aac35683630ed6009401380b5016e0a1c19f512380120d8c69f911d85a6431a3b5c53b00120d8c3b58fed05a6408c6cf9117890202fa811c6ad05a60a1c01686ab091611326aec5b719a91dae1b1853b02e205cc03f800900b61aac2018479090a13fc69d8ff70892030401980bf089e023c15890b289ff1214337866721ce0b4c864415985a60a1a004c0b9017606ec00480c50182056466f8c6b212e3ec488b415989fe1aac3568ac7038206f4333867109f606fc05c80bb02b2002406291391aba1dac1b18d890182320c6bf860318fe13fc35585851672126c2348d7b084e361a3b5c1590012439c0e08d3f037a32f406684ff015606b402d86ab0abe1dac59f877f00da408a6aec6312236191c6a844ff838206f4333867109f644e40e080bb02b2002406081bf221a320c27f8c8521ce3fb41b186ad0b0a2adc24d84691b1e109c6d944ffa272070405c80bb02b2002406280c11aba44bc8738fed037e44341b181bd0ce214ec30184ff001207040608c8901761ab42c28ab1093611a46ca84271b7935766ae8630a20f425c64450019b0631fc29d91069fef34fc63a853b212e34ea6aec64718f2356484b900095fb191c698400982b206ec05d80b90d5635740048ce71f76446c88b40099aba)))) (q (q (ReplayFast.packedGroup 6 0x5bc00486ab0366320c19f860121f235f40348fbb1afe02fc16389551a6943e63008d1721431aac3378667080617342f38bda9907172c68b807f00b611fc24084851afe35f482386010786173405886f30efe1d4420384211b0d172e0b780090b96403c6414d3d867629ea641c4710d56320c8888dbf08f611dc8879080990711c419f45cba01e172a2e4c6ab001215bc02d8d3d0af2320c2e445cb82de002435586ad2142172c56387d7017e0d8c87d45cb836201fc02d90a1067e411c05886f50ef21db40b786ab0d5a172c6b48069001243e48308d3ea1f306c486ac16f0abd172e0b780090d5619bc33385e7210243242e550a1890a411c8508481200142860d8807f00b602c437a87790eda05bc33786670806179c81b816f0d564284864c5cd17b542860d8807f00b602c42e5c16f0d561ab46b485caa13b1d3c848c7830eb5420635586ad158e1f5c1b18d3920c30b1c05f505f80b602c437787810db201cc0028cd4a06f157c692500580a2027a800c0bd02de1aac33786670d5a36ac2f38ac717c22f6c1b1861f1a72417c5f24c719a1e0e2463845c98806101420583bd07863ec42e48db49fef31fc1c48d349b1b0b646c64fe98806432a69bc66f0cce0ac486447b388f6100c35580090ade016c3d983bd07863ec42e48d3708153ec6355844c8f6711ec35580090ade016c202840d083e17343d94f838676180c51d4dad80ce0b2405f4d999a8a0e246464cf38cde199c6794d9385ae3e0a6c4c41f0836364a6aec2d7223534f602d8dab1a7a13840668129027e36ea6a6c05b1ab934f66d584f119ad0ce60d8807f067134de20f85791b59348e02780a49a370b5c89f4cf3859a4322641c41f1b752c1669c84f1197a03342708129027e34f257ec05b1a3e13c465d80cd09c204a409f8d2295bf016c8828d57197e04fc096499f827204da3d9c5791a451b5e37887830d961bbc3c087190db201fc02d86ad05060a1c144801f005207b40fc8cf3006e0064037821100e6032c09c831b083e106c64a8d231fd2346a29ec05b0a7905be807816e8b971bcc3bf87230dde1e0436c8d4521ce34b41bf90470012016c3569127058e07bc8958287046e04e40128029067604dc66b45c7836201fc02d84910dae439c16b911b0c6234e42e385cb0ea21dfc37980b1056e2bf236bc009092206c42dd87430dae171c27884e10dee343c69e8cbd0f6304fc3b5c33b2035171e2e384ff1a71171e20184730b8d1d0e15b82c11a211b5e0048491036201fc02d80b10de61dfc3a887230b961d0c69c86d705a644a23a1c491036201fc27886f71a1e0ce465e46f785a6448a36bc05b0d5a347c69c82d32141172e3558009092215bc02d85cb0786103420285b7083e18cc16985791a79172e20185c789fe34ea2ddc491067f0b347d84339819a07d619d86ce82df0cfc0fa816f06720d8484e8d828a7b173466a43618a7a01fc0d883608a7b030488343619b7e0afc3558fbb1b4611ec02d80b10dde1e0437283611ab2425c23f86c919110d863558fbb0a7a36fc6d1847b057e016c05886f30efe1d4437b8dbf1b4611ec02d90811a490ce619f81f51b7e1aac0b78fbb1b4611ec03f8d3f21ce349416185cd06c20ce46c181b10b750d860fa8d3f02de03141b082c71ab116ee29e86ab1f761b5c6d1453d8d563eec6d1841b1ec636520b7c33f03ea36fc03f80090cde199c3568daf02de03140608d59191240cc6c183891a7e180c1b187b10a7a0b2405f84811b4617746de85bd15a514f60628d59018232241c48d3f015236fc69281f304ea1cbc3bf87230a7a16fc6de453d8152016c84d442f9a4a36fc33786670d5a368c2f3839f8b9a2b4a1c4c2c721f105be0fa8daf02de360c19f81f506ca002435682cb1b320e5a19cc009212105be19f81f51b7e05bc8738b0f1a7d05be19f81f51b7e11dc03f81b100b60b1405886f10f061cb4692816f1a7e180c1b181f304e905be0fa8d25067e36fc23b807f0362016c16280b10a7a05bc6ac83390c6e36f219cc2c501621bcc3bf87230d5a2e2c144828503da335411b85cb0b8e0e220b7c6f10f061b2c37787810dca07d403f805b0d5a0b1c87c8283050e322414481ed006614e4046842f02de00620fac33f03ea0ce41cf85bb0e86030483090008e870ce419f81f5073e16ec30082bf222206cc03f805b0d5602c437787810dca1d0c8308d4b0f664002364c28d0d911d0e0fa839f0def002416485c08b7706cc03f83630b760b243b586ab0b7602f422683c7077a0b2415e82691f76444402d86b10d5a02c44cf86f30dea1bdc3bf87790ede1d443a1877b070e425c155895115be188c58282e11aa12b7e35686b115b61abc30f864d15bd2c1602d8623080e0b8420d8d4c933f444415e805b01621bbc3c086e51abe1aac81b87b3851a11fc364d1010a710e7e19c81f5067e1ecc364839f01824004165876a873f0cfc0fa83390f661b2435580bd089a0f1c1de82b1222206cc03f805b01621bcc3bf875121aa0cfc300805b221a345c1cf8d7a8d931aac05e844d078e0ef415886671f7619bc2f38269222206cc03f805b0d5a0dfc1b182db133e02c40608c83206e2b5c2e686c8933f199c33785e70d5a267c56b8adb0c3e0bd456f499f8de61dfc3a8911100b6267c6d547b38b7607d22e0c47f228916ee355800908fe) (q (ReplayFast.packedGroup 6 0x180484b9142872b345c30086ab0cde199c2f38d7d0b9a2f5a1b0c6ad0d5605bc6b4817982de028c062806d0d5605e46af8d3121ce34441b0908b17b50d8605180c502f201b469890e7072905e6004816f01460304036866f0cce36648078ff702f2019c87382c91a7e170405f84812202350c2ee85bd1f6505e605180c118e201b46cc800902de1aac337866702f24284840806917c202fc17a8be50c3e448a0bcc16f00da1aac33786670902179c864900080db028c062816f00121aac35786ad090a0cfc0bc8d4b06c61ebc05f82d71a2201b46a882eb14720eec8828353105604dc27480d11aae050464d406d890a0cfc05180c50012363c35686ab02de05e46a583630f5e02fc16b8d11212e354c05580a700fe016c35783c305d628e41dd910506a620ac09b806d018e10140bd82dba07a1d3a051c5cb01460d946c680a381460b6c83e8c8285b734dc16d435f851a252a175d12d22690b6e05186ab05b64444808847b08ee3dac355900285b7028c00482db1a6a0bac846842b08ea171c69f42eb88f2403c69f42db88e21bda0bcc6f71a61028e2e580a306ca3634051c9490b9605bc03f805b0d56441c0bc90e721c602c437887830e1e1cb43ad82db05d60d7c85686011afa3eec6bf8603222610ec00a8017089e05dc139819705120a340518c7e86bf0bac16d910700fe016c4a485cb02f2439c87180b10de21e0c3ad86ef0f021b940b786ab06be18048688d7f212e11fc3648c7e86bf34dc175c2db220e01fc02d89490b9605e487390e301621bd43bc876d0de61dfc3828d3506be05bc582855f05d50d7e0bc90e71a6a0b6c883807f00b625242e590e301621bd43bc876d0de21e0c3ad816f0d563dac2af836085b7346c0bcd10702de01fc02d86ab02f2411c05886f10de61e0c3bf875b0e460d7c16d8d371afa345c3008fbb1afe426c88985b707823dc46bd42db86be441c03f805b02f2411c05886f50ef21db437887830eb61bbc3c086d902de1aac16d8d7d21f63eec6bf83951ee235ec01c83c100e610dc212844f1b02126c27085710ab6360a16dc35f220e01fc02d8179208e02c437a87790eda1bcc3bf870502de0b6c57e903685b70d7c883807f00b605e482389490b9605bc35586af0d620b6c2e485b70dae2f8430f864d17c91b5e4a4807f00b602c437787810db23fac6d5913d1ee201cc6ce84251b750b6e1af81790b9605bc00482db1a72440403480be8b9302c437787810e6a1ab466a81ed225a0a1414482e686bf441c03f805b02f2411c05886f30efe1c8c1af85c906c6345c66486008b9305bc35586ad158d0d7e33381790cde100c2f3816f0d560d7c68b90c90c0113fe142828917150d7e0b78179220e01fc02d904701621bd43bc876d0de61dfc3a8835f1a5a343c27f87b3206d13fe05e847f0dae0f0c690435f82f2441c823835f0cce19bc20185e702de1aac864807f00b602c4379877f0e0a1d444a485c91b7e45346e1435f82f2199c33784030bce441c03f805b208e02c437887830eb6252435680bd090611fc1af8adf05050d7e6a283610b9a3eca0bcd1070b9601fc02d817909fe447c05886ef0f021b6469b8d7d1a2e07cc6a68f711af60d7c6c34d3782de42b227fc485001213fc37b8d3489ff441c0bc8485129205bc03f805b056e02c437787810e6a44a48468d0f224e01fc02d80b10de21e0c3ad848502de18ac6a6849d002e40520bcc4ff0b96447c4a4816f00fe016c05886f10f061c3c3968d371a2e0d8c0bd81790026065c89882709a6f1bcc3bf87230dde1e0439a848500b6426c2db85c30c5618d4176912d1b0d13fe2018949090a13fc69b8d350362446c2108d4295bf0a2489c49498b9625241b28d8d1293172c0b7807f00b6352c0d890f71abe0b1405886f10de61bd43c1877f0ef21c3c396875b0e0a1db46d18d51210a2b7c87389491a612b7e6a581b102de344456f855f1ab1448e2ef8bda9b47172c87b816f2246439c6d18d30a1ef172c242816f00121aac35686f721ee2b1a89fc363067628e2842c6ab210936ee6dd84e90672335a89ec07f00b602c437887830eb61c3c0b78031000e000c019843702ee44e4646844f032e0a24052513980fe016c0b7912d1fe92b7e27884e115bd44a600486f6a24f18d489682eca247100c333866f0bce1aac68890c91abd446e03f805b01621bcc3bf87230de21e0c38786ef0f021cd436c816f1a1e34d482f80730b6e000c002862b02f608dc31a838105d9443e3558be49b4742b46a5474d80e61b643c0874d0809172e00485cb00ce0b246d1910d88e202fa6d1cda32066441e80790309b47172c16480090d5a0e6c6d185cb0592439c033816f001202fc880d0d5215a43ee2408d7ca1f312142408daaa1ab120469c4da38b960b2400486ad0736368a841c0b121221bc26d1c5cb0592368c0339077801202fa6d1c5cb21ce01fc02d8da3090a420c05890770906360a83bc6f10f061d6c24285cb21ce120c1b04da38b96439c242908300fe016c83b80b0960b016c58242eb8d561ab46d18d3f1b7e3eec1b182eb1b5d0d860b7807f1b7e34fc1b08daf21a30f0c88950778dea1de43b690d4a06306c40d98d828b97002435690310b951dd63ba80b092ab0aec7fc45cb82de1aac2e5895508e20cfc86890f920ed25562e589551907403c6c149558b96) (ReplayFast.packedGroup 6 0x65406987b30dfa346c19b904702de05e419e84ff053a11d423b9010853b0c3404186ab0d5a00240ca80d3018e1ecc37e805b01621bbc37987810efe1b643828bd70c0a0a7486c8cbb0b8e325214ec08300b602c4379877f0e461bbc3c087350dca0a2403680f105d23fd430f912d19aa08f4218800503de0cec0488cb9053a31a2302c05b197e326c56f8d1089ff1aac3568009032a034c06386fd0fca20aa19ec06d19e21ebc66f8ce919ce336c0418477067a06d405184f1196d0cf6062806d01e2016c35680b10dde1bcc3c0877f0db21cd4391833d196e0cec3ba82370c3e07b427f433d818a01b400486ad067a00a4068828519220a243f482e7027205041ce8d2919d50cf6034806d00b60cf4895806f19b200c401c81f9005e0f14672433d801201a44cf4179866e05bc03680f102f2439c3d786fd0f662c1487f87af0d561ab4004819501a6031c37e840320ca01b4078805b067a020c05886f30efe1c1429b86050c06414465a460580b6414464b453795fa335a19ec05b1a7633346548081027640920bcc403066e05bc0369047067a1bf40bc80a3090631fa0bcc16f066e411c19e86ab0d5a00240ca80d3018e00a433386fd0f66100c338817918e20cdc0b7904712920cf20bcc6ad017a0a1c0bc433d8806419403686ab19e233a466d875b0b9a020c0368cdf018a35e467743378012121419b80671a6d0cde03686ab0eb6403c0b78485067a0cdc37e80090f661aac35681950046034c83b82d30e86016c29b8d0f21b232ec64a8d25010204ec8268ff08a6f05bc242833d066e1bf400487b30d561ab40ca802301a641dc169802b0e8614dc2e58415199207cc040805b0b6e353484d84750e4e3344657876f067604ec37045cb9996323c6534537992e323c65e43378e8601b466f8ce919ce336c062833709e2138465b8ceb036a1ec219bc06d00121bdc66e81f301e218140418cdf018a016c35586ad014633b483c8cd501623534379862b0efe18d43918b8b1ff209bc3458337158e14dc32d433d890a002435586ad0b960654011833d1a6f0b5c05f433d890a100c2e586fd18fe05bc3d986ab0d5a00240ca80d30e863fa4169833d1a373484664cccd1952323e19d813b203531fe03680090d56199c33880a318e3428c2b747b38012410c6c7433d878611cc04187430d561ab4004819501a6031c37e805b01621bbc37886f30f021e0c3bf86d90d961c14391833d0f6632ec8288c948f671aac3568009032a034c06386fd00b607cc00c8035191e0cec7fc433d8d561ab4004819501a61bf464b8cbd067a343a2e5c48502de01b43558cdf19d20adc04185cb05ae18cc2db8cef201a1d6e7b580a28b9705bc0368cdf201e01b466d8083056e028c676914d19dd14f688f90e31a610cf609d87e882df01b407880090d561ab419f833d19c618040ca802b02de180c1c4c55d1afd05be19e816f058e34d219ec33f00120e2419e90e70592172c29e433d871201b400486ab0d5a1d6c19e8fbb089a339c0158194867b1d6c19f9047071201b4078800900b61aac35687b30dfa06542e580c701a60b1c4158c710c0634846668ca903e60cec09d812b0e0e1de4392833d047d31c637e8d3b197a06d43f2482b80b6335c6a28d2d036a0cec8058bd68fcb1aac3568009032a034c06386fd00da03c402d808308ee180c6878c97197a04ec19d81270e0e1de437a80b10182410c63a47b380da002467387af00d241823adc33f208e0e24036800900b61aac356875b08561134016802b077a3f946788cdb0b8a11ec20687550ede1c9c874806d00b6426c66e475b87121aac004875b0ade100c19f90470cce19c43d986fd21451ece201906500da016c6788cdb19d21ebc2e683c321ea103466c875503de1dbc39382388eb7199c19f866f0806179c823838900da002402d86ab01461d6c215844d00560ef41e38fe519ca33c42e2841b08f6101c3f387510efe1bcc05880c1212e31aa3adc667067e100c1c486710eb6199c33784030bce01b40048cf119b61ebc2e682c70fca02fa2e5c6ab0d5a172a3d7c06d22290e2603680f1001202f41c490e70f661ebc87c47b3817a02dc19f90e70a7a1aac3568009032a00a4123866f0cce100c2ee45c181021b3a29ec06d01e2002467885c121990e260368483017a03c400486ab0d5a0e2487c853d032a00a414387afa1aa180c2e084811b3d14f62408ce6871302f400485c100da028c19f9047017a03c400486ab0d5a0e2437e81950052031c069828702f2030429e882b0c06410c642453d8cce19bc20185e70f661eba1c4c471017a01b407886ad19e2336c67490cd01060e241438c6b03da030429e417988e201b4078805b02f2020405886f30efe1c145eb86031a42333456f8ca897af016c66b8cb515be34b20bcc471017a016c03581791a1e32f4041833b016241ac8364b05836a335c6668afd8c0632f256fc33b20d1252637e90869057410c64647b39a8a173468747af9a1e32f419d8a948eb71bf428046d78582343a364c5c319dd172e0ca8023017d172601a85c7827601ba1b0d0350db10cfe242833e82df01b400486ab0d5a338c0b78d3482f301b400486ab0d5a33a469d816fa11e0652051c1b50372334437e8cec80db002403680a321a60d92051d03300db05e40b780a3018201b4355836118fe))) (q (ReplayFast.packedGroup 6 0x18cc2db80871a4234ec0de83371999021e0b780bb017218cc03686670ce206f40e0808704e240ec1de4271837a16dc3a18d0f197a017c066833b154a08f2043c06d010e0cf42e440878d620aac00486ab188634c46878d3f197a14ec19d808712720964637416f80da05bc69d836304e2002462a80451eca058c6b642719a76354c35886ad05563214146895082df01b43558f6b0b8e172419e827100c601141c480450b920d8c3558f6b0e8606c403f86b10d5a14ec692805f02de1e0c378873f05d602c41af82df0a7a35ca1afc0630d563dac0d88385213210d2175c0451f1e1aac7b58db70cbe1ab43388433085a2ae42348fab1b2a136465784c3157d05be03f870f0e5a0e540b742718d563dac0368743001231041de8f7903e6021c0a682eb00ca0d8c0d8807f0012197c33786b1026e00a400e80c702f61c4c3bc873104e20a2414580a1187a11a41a385ad04690cf61b1806d0e8606c403f86ab0d621ab4155835f067a0a34061894b0f36253429d84331a4a02c40f9873286bf002435586ad1ef20d7c61745c986c61aac7b580090d621ab46238d5900c614ec043816304b20aa467d894b051e1f4c63c45c78d563dac3a181b10012310c6988d0f1a7e018c02f84750a76021c0b187d30012310c0b186ab1ed634fc03f8c75018602c437786f10dea1e043c187790dca1c3c3b685c703ca15c42ad45c7818601fc0cb817704b2000c637808c8a7b254412c82a88a6f1bd40584395851242f482d8197195e032c0ba4389810e058c03d433d8d620aac35586ad18f2322429d894b18de0964043c6af07760baa036c0090cce1ab4338806d0172021c61c833f222a0a1c00f91370aaa06f47f940878712021c0048c5504b635b2043c06d0382199c043833f067a100c03680b90cde1ab41ca8287005a14dc2ef8f668a6f00243558c41186e3de469e43958a7a0d8c29b83948a7b343c65e833b0b8d0e5635586ad147628e4301912e866f0cec06682c100be07cc19b4389801214f219ec06d038241ec043c1bd00db1ab403682c7050e009488b86ad00da0b1c143802502e641ec356806d058e0a1c012808702e7120c05f4087867e1ab403682c7050e021c333866f0bce00243558c4118c6314c7bc90c8810f00a401286670ce204dc0a984f680db19bc33386ad010e01b488a81b1035e40c46bf8d171a6a180466284f10c06179c6be83950b9a05cc569406d867a338c0da80a300da32da19ec1b1035e40c4662806d89e201b2043d06300120cf41c491150b9214f43568363010e3484666833b147d0cde899823e810f0cdc1b185cb010e18145878d2c8c0b0cec12d8cc28a6f42b421ac53b22760cec692408786c61aac35687a7147228ec21985370c0610d40668d2d03e60ce409787070e0a1de43bf86d10e621c4400c827102ea00c40438289032e0274646453d8a7a31322e5c0090d5a310461b8f8318c517261c49115067a0cdc0048c431a6a343c65e805f019a0cec09787070ef21c9412b8cf703de08da2e3c6ab1fda29ea1c4c33d07121716034848f059a02fa29ec25b1ac50ef600486ab0d5a310461b8c4d1ef244fa1cfc48f017d0e26333867100da140219ec33d067e44541cf83bd0712019427fc2f3017d10be17a80be877b0cf419f848309020ef46bf83631b4d0ef61de8d831b7e0d8c301842e877b14ec85683950c0618021cfc0090d5619bc33386ad1882313462a8c6306c6180c5628f7909e2179c1cf8c52871342e47cd433d8012310c12d8d32866f0cdc15e82bb1a2d0cde36b8d34853b14ec6b941798a760baa0b7c271002607cc0bd8d210a763492036c49119e5002603690d70d5a00241cd806d80da002435586ad02f2338c0ca802b071201b40bc895919c61aac3568009032a034c650813b02de1ecc86d80f101060a7468b90e71a6a14f43018601066e4374890433788e211cc6ae8d7c853b01b40bc8959053a06dc641429d82de05e4036895919c61aac3568009032a034c650813b0f661fa436c87810e02031c02d812882f305bc03680090d5605e414e90e70a7a364c19b80a3091215fc2b743378d563eec03680090cce1ab43388337067a339a19bc6ab1f76002433386ad0ce213fc19b806d00b60ef227fc06d00b61bf41deccdf20c633c4062847b01621bcc3bf875108fe437c7d8429d8d5605e47dd806d00b60a7405380ad014612247d88c7f077a0f1c37e84e519ca339c6c480390e990a760b787430d5605e47dd842b00da0024356829d210a339c68f80c50dfa065406985ca853b05bc0bc86ab1f76002433386ad0ce20a7419ec6fd066f0654015844d0912140214ec743053a10ac036805b19e2337c66d85c508f6031423f8fb1078e339420d905f0daa003c11c429d8d563eec036800900b6122c8118fb100560f1c7f28ce519be339c66d8cdd0072106c06280730db21e0438f86c9213505e603680f1066e05e487387af0dfa2c1419b817921ce1ebc35586ad00120654069816f0f661bf487f805b053a33346548d3b006a04ec040902b016244447b58dae853b0cdc0bc90e70f5e1aac3568009032a034c0b787b30dfa43fc02d8083053a02c423a84771ffd0a7603680f121ce14dc02d86ef0f021b6414e86030b92325a14ec6ef0f021b6402d85c9196905e603686ab0eb605bc19b8179208e0cf435586ad0012) (q (ReplayFast.packedGroup 6 0x1dbe1ed84c48edb1c947d3812e8ecf08f485284068ecb0334097400b8106002a3b0c05f19a91d6e02f87748eb3011c7b24751810640323a6c2b522991b5603086d48e97020c868455f88fa157a19cc2c106711d2623a90928e8b19f47ce47438d5a3f023a0c069222d14e603e85388e7f00247bc407380b601ca037c05b00dd01d602d807480e3016c038417580fe05d211bc05f046d024603e8090812701f40494273810209ca0bbc07f02ed05ee03f817a88130184204440780c2101a046c07d011910e60418438880b0184202440d80c21032205c061081508ee02f823a847f017c11f423d80be08f2097c05d025d04a602e812882570174095412d80ba04b2093c05d024d10de04184368877020c21d408f80fa023a13ac08104e910f6041843c8e3b1dfc38e46ff8efe1bfa39ac78122111cce3c087588e631d143be472d8e8a1dca393c7450ee11c8e3a287668e3f1d143a5471b8ede1dea389c7790ed91c3e3bc87648d971e0c365470d8f061d22368c7830e35006636880188d971b2c00c470780be2552382c0cd00ba4112101c68f04051aa633e86a88e0319f47c946fd8cfa3e522d7c67f0b5d0cc6341833086671a0c199424780ce091a1bbc6ad06ed135634084d48a9b1aac2a6454f8d56153a2a8c6ab0aa1152e355854a882b01a420a413780ca04da2d6c67f0b5916d633f85b48b6319fc2d845b38cfe16ca26dc68109b5135e34084d689a71a0426944d98d021362197c683065d0cd63418334865b1a0c19646a38cfa1a8a353c67d0d4d1a9633e86a486fb1ab41be43798d5a0de21bac6ad06e9154e3558552814710ac05146f78d1a1a8237ac6831f491bce0258f8e8de3019c7a246ef8012318a376c00918b51b9e0048c588dc3002462a46d78012314a364c009188d18160048c368c03002461945cb801231322e4c00918bd171e16c90c68a7b1a2c32d443580ca06f40a68136885b06f40328143203d0ef606287e8872b11ac7bf438980ca06f40a58136870b1864154435f8d8a3d5219fc1b100be0cec878433d82720cde0228f64861b161425042e5838215ec0f2429da0de1d02078c56f09661542051c06d22061aac0518be101460a7407840a380da40b4670806d05961ab41cd80bb07261aac3378667053a0bfc31880a2853b01b416586ad07360734816829c81631d143b040a38bbe3ff419b910e80f71e04386406d80f635b4036807b1ac501b603686670dfa028c05886ab0d5a06ec0ca801d0ce20b9203dc0a300da1bf4004807b18aa35fc6a98ccd04a609643a1805d1a42341419d81ef046e1c9c3b786ed0376410c8178c85032e0b8e03e80c3052200f4046407b8d561ab417180630376058c0ca801d00f50b8e0048c4d0163020c0dd902f0346065c82186fd00121aac6238c3720ce30bc61982b700ba06d401d82e3011a1b9c3c186f1016211d47b58c5a85c70024144828d061a310a051c06d0d561ab40dd819500520b8c00e816d01e21bf4333867101460b7c172cf6b1fe5028e12d80a285c71ab487442df8012312a051c00918aa310c301833f18c5021e069802e80db002403680871872094c670408780da0024043806d21ce1ac405182e305be094c12682a91ada403c1b186ab0d5a35246b9853b12960a2c67f42df85c60d8c051806d21ce002417282df0496312a16fc009188e1aac35886ad187a0aa416f42e580123e32171c06d21ce002462182531a65028e0368251014509c60de80be814700241278c4a810f31341298d6280db1aac7b5808719d2020c03680a319c233c466f80091872197c33786af0d62058c12c82eb19b2193467785af19ca18dc2cf8c148147338c1af8ce119b6337c2428ced20f2028c0048c3900c61d0c32f866f0d62058c12c82eb19b233bc2d78ce50b3e09c417180c307090b8e0f7805f19aa2e2c2db828b067a18ca138ccdf090a1ac431a82710c620b9417182d30552255a1afccdb19be33b483c8ce30146002461c805f00c61d0c357839d0776058c12c8cd906be0e163e98c6a867b0b4c66e427180be1214318862b05a616dc83f408780da1aac0438d7f1ed609c48078d830a76358c0048c4d00c6197c33786b10d5a058c12c82eb1af616cc19e82d3050e007c03d433d9a02352c35586b11a6a0aa414589830b3e361a175c04b1ec909c66c1853b0c02352c35786b10c9a361c31b910e82f30b4c31940878d563dac043806d02f236d46a98d210cde199c35786b1070905e6138808700da05e4175833d1a4a19bc33386af0d6219342ef8388867b19bc33386af0d620cf20bcc1791b7d09c6043806d0cde199c35786b104e234846a98db5070b19342ef83851b6509c6357806d0776021c33786670d6209c41ca8d25067b19342ef833c872b09c4175866f0cce1abc358864d0bbe0cf41c4cdbd070b18dc2df8c2086bf0a440618ff4867b1aac29d910f17c20cde30f8bda84e30bac1ce8743036201fc0048c631b7e058c12c911104e2323402280091eca318a138cd0d01860a4413842eb9ab214ec6af8d110d5619bc333908b22450b7e145894a84e334b402f8ff48473017c11c416f8d621ab481c8282810f1ab404382d3050e0094863806d010e0b4c356828703da007c3a186670ce202ec0de81c10c6616dc7f981bd0012310461b805f0472033419d8aa4810f06c40b780b90176) (ReplayFast.packedGroup 6 0xc14752c0e906413a5e18283209d17147c67b4e8988ee188c38d8aa69cef163c2d14e6b8a0e339a734c4310c0d39962848db69c5710c43064e09894e142407684c69c0b0d5c7c34e01806632be2398cae86d30c2c1b44dff8d061ae21b4c17106d137a625985509bc70c2c1904ddb8a0e3d3a6ecc68f0a521afc3524dd784de0d9a102c205040e19ea6e9c6b30d5e0c546d9c67b040e0dea21ec4730786103484e843c9b5f11dc1e185cd081931a666f844c9837020c23a873490f30b040dc90b090ab0d243c1c1090669118623086b8852f0b1c14b827f83f209fa3bdcdaf037e07a40f1877b037e0e4c2bf8ce106b636fc6d9819706fe0e6405a80bd05aa0b2c168837b034606940c18333086a082c12c8227042e0884114802f096a376c6eb86c10c9a18441fb84490b0a13ec342885518d230245dd8b5b10f2306c1ef850d0f063baa634c3f7182e221c5b48bc70a1a17b41ef8f2a90ab0fdc42a826b18d217cc5aa4c6987ee2d545da8b890a160f6c795485598d221542fc8dd31779215641e885516ad31a64368c0510ab1e0c63488549baf37646f18dd696b317e42fa8b589baf2d745de8c0b1bae30826f1c68716a21a626eec6870d312d462f785f30bd62d426edc6910b32177a6eccc2b135236d458b4dd78bee374e1ef85a69ba317bc34c4dc380ca369a6dfc51f197312ac65c477b837e1dea6dec5171e9d36ee2c785a49b6f129c2634db585c20e826d9c30f072536be0df81e91adb1a3c6b6478398d21e0c6eb8e2b027a378a3c1cc691b5e1e0c6e886031bb11e0e09e87829b5f376c3018de898d331a46d7813b02823aa43018e969b5f36bc09f8e650c0639aa6d7ce770c063a2a6d5ce49027e38ca3c1cdcf1bf238bc6ff8e2b018600ec14686030f0521566ee8dfb1c12374c7038e051c02180c09e84c310a9369e03484f89b47329c2054d9f8a7610da6cec053023936662ec82469adb14946b64c39818200cc5c5857f0936065c61c4951808625426cac2d1017d364e2128d8f898614626c4c425098636240384d8d8192033471a4d89a19e03ca6c3c0df0329360e0df80be9b0301748124d7f819206643c0c1af0f021c440ba4d7d80ae00ba6b9c1f1051e43ba6b6c6bd1fa135a623d85bd080d34fe2438d3e872f07141b883969abf022c22c4d5d8a3e0fe2151c2a30141356629886a89aaf0d3c19746fd86aa1bf26a9c105065d3546110832c9a9b04341a4832e9a971afc35c412181a6063208dc121003a046a6a4c2d10731351625684d29a8714846964d3f879a105269ec6ab0d7134ee35d86b89a73141426544018cae16921fbc3f70042100269bc05108c634d61e383f89a670c1418f4d318cee16ca696c4ad09a9349632b85a09a4312b426c4d1f845e0cca68dc1870355345e1f784d89a23144434d4d0f8d860bfc3264d0d8a0e1a6a682c22906693406287869a99ff1b0435c4cfb8cea16bc2d6805707920fe267bc4ab09a933ce1f785b299e316542d64cef830e1532676c303064133ae2cb802e872f0b441cb4ce98d861ae2673c4c70ca21a6a672c11109b11dc62cb877099c712b42a54ce1830e337e259854c99bb0bc405f4cdb8cba1ae266cc1d3017d335e281869a99ab044c1994cd1820e1352666c0ef033d332e114832c99931a0435c4cc583f20a02661c08300fa115265fc2f9077532f603f807d033932ee2c7860c9973044c26a4cb7894e150a63ec2d106e231f265ac05f0eaa42ac80490b1001e08e2657c3c3084232a62038ca786c201ca650c1c102e5326e02e87491f5204ba64bc039018a109c0394c95808a027a648c0d90711323e2b58c8d8966152a644c1c301b20632641c61908dd15162a28f508ee719ec0fe8772824f06d419d812698ff12cc2b0854a98f3034c0dd81a303191e0e15d81f30f0509ce14581f104e531ae635905b0352013415182a103d62b4c63ac6811efd31c62c186b898df173c2ea867a98d70ed482d81a9009a0a8c1508ad30d023162634cc69027605047524c699cd204fc7444c6385960c021e8c3d1079e19ea369c081057a1b4a62fd01904710cfe19d833f203a08da383c33b01921c1c80e812698b71dfc1fc4c5987721ae262ac4810829314e25584d2987b06a461e47d385461f4a626c57f03d1312e879808e988f072c09b4c43829a078a620c3a9072130f60a181e284e301941384c39889e023a324c64b0c921ae261bc0c1006601ba619c0bd093530be24d849d0c923dfa5ebc53502f52e2e2bf81e6961f0d8c0d88174960b0e3c05f4afd859607340b94adf8c221ae251fc1cd147d2b4e08c812101aa0cb2563c3bf0809171e0e480650b8d2ae63bf83fc954b0ad42df86370c4128fe16c8f9894771b6482b86cc947304a400ccfa70031267e240849a854b0a9435c4983805a0fea4acc42900ed255e185836892ab0ad42df86371f6a08e24a8c4c301e51dd63ba86fa929b0d741c8494b83fa08d24a4c48f1edd20ae341867d06b51fa60248f648fcb027c1ca81e68fa711ac05047b381a204da366c1af019a04a21cfc2d9073d09ce15986cd04e51ec616c83968f5f0dfc1d147a7878a0fea3cdc3c507f91e0e04690e504e51e0683781288eff0f2c1e4867a8efb013c152846d01411dee16c83988ef31b643bad05702511cbe35d8f868e3b084438e872e8ee708d43b8c595005d))))) (q (q (q (ReplayFast.packedGroup 6 0xdc601d806300d201946f080c900ce37dc0598023031e06540cb80f30df61bfc82b86e9024e04a470b80a706e202347018dfc8f9f140c03480651a5a13e42aa85610dda1f363e685110f9d1e3601d819901e51e1637f87108c0316b42bec67509b105862be90d70f0a3b54300878d02c23a7a706d0d10a6518063c2860100d2018c7068e0e9c070a341478e0304aa37c23c7c06900ce1a442f1478d8aaa01a4032907a82c3018c011801b0d061a04618816102391e163c784270f0a435c872878d0b0600240348da50d711e36872878f084e1e1400490d7016e01a4250878d1b4a42e287ac6910a011e36300878ca1df1b6403750e59dda435a854c29101213bb62c290688ef70eac3bd478f80d218043c28efd21ae362c00480b70f1e3b562c290d69d0f183c7fe4785a1ae16143c281390842106c004860121ae1e3474390e51d3f02dc3c7c4a120d242e23c6c06921411e1630080692142435c300841b08421e140b08e868f0b15f4300841b08423a7c0db84790f1e1e14034806700b23b548548eed0c8e17843c68f2e8f1f108405b90d70942140c292878e9d3f019474f4601a1ea435c87790f121ae018c300910121ea435c031860121e202dc716910fa1721282393c6f90e4e156a884c1ef046d43be2be8555004e008c00d84d121de05841fe811d0656441e88185aea20b09bc7a3510380d2019433a86690a0143fe86b90ff00d2018c36b90f1220338b463850ff9c5a43d487890d7016e128403480630dae42e287ad0f121ae02dc033806305be38b487a90fba136128287ac06305be31c286fc66d0a01435e2be90d38aaa370a854c0c5056a1cd46c086d9000601ba814c41d0846387279bc0b7016a009c7d88f2ba05201b2794d0a90d913c9e7958f2708523ca2795c42521ad387e20d8421083e3caa2bece1f1e6e434c86f857ca12707cc3b04f3f841e0c922bec41b083e3f8c2be8f3e9fc743c46c84f3f883e108420d80090d7238b47954f37a1a6437c70f857d001201a47f18da11e6e109c79f8f2697bb0aec5ee4fe39c3e10a421290d321be15f400480691e52369479fc6b91c5b02dc2339093093915f60348e2d0afa3cd42148f389c5b108420f857d1e7d38a60da876a8f1b17343c64e1fa1a6437c6e18fe3016e01a403190f5093a387c714841d084631447168e1c9c53387c7148fe321e202dc24e8e2da1263df2714c06900c6388671484171c41387e05b849d1fc615f40318c5700d2389435c8e2d2126106470f50f78c261ae287ad0df00d2018c87a90f721f3436c71250f7a1ea01a403190f71c3a108c71450f780c6105c20e8e20a1eb434c86f8dc31fc6119c8788f7c9fc701a40328fe2a1e3009c00d86810cfe0ff2877c4d121b94396011801b0d061a0408e50e381461b8286fc58521a54376013801b07fa18541fc4e0d9c26106470650db9c3e106471650d988421a7286bc4271e6d43563298320a1a715d43ed50d1895613622f2c6810bc9433e2c985aea11719d433484fc9e7b02dc20d841f1e563cfc24d844f08b6422c79e50cd99d207a2864c6c3203d42e6674908ca1170f0c23980b7016616dc2b78535211610322f2c6430d7117862f286690bc14236059908c9fe300cc7f850ada15a10a4784c41f1e1142b678384211e254286850842708363c22850cefd08423c1284ec0110819426e32482649a2f12ac68b478f8d3a1e3a84cc5470add425e0f7904ca127009c00d86110c1e0fea847c16109a214ca846c16703d1422e84e8436a04f0f0c21b47dd835e409a3d1c4a709891e763ce87a3041e1f72843c20f0b4d421630884469953005c0028ca8a1030c147d9507f8c1e16b283ec6d9206a101283cc6170d7141de3478ffea0db01a4032906d09f1419634790769b4f01a40318e2f0b9a3892376cda70d1e1bb405b80b300d20194832856ea0ef01a403284ab09f9369e03286ed1b4d41b605b80b300d201942b7868f20cb12cc27e46eda0ca1bb23b6c76d047d419605b80b30ade138c33e90650d3e1aac835c6b920d302dc25090678c22126a376c68f0dda419605b86a320c71aec25046ed80c61bb43c8c67d016e1a7c2508adf09351e1e3c887869a6334c4196505b80d2019c828c5930bc5413615a87608dab1b5411c50478cea19e41045045877e105c202504383de40ee1618238a073134c08e50379f421052818c48f082940be05d814f03d140b623183c708891d7e065819902ed188621c86210e361d7a815c53b02f50e2e0dc82c507151d960d78764a04b01740db8aa68f4312d41ea867a8f2b0aec11f478b836a04ba3c4c441191d1e1e3c3878b01de1e223c8c7a10f2203b43ca47a181d603a43d050238116068280fc6ad0d71406e3438696a03312bc1fd50158cae0c8a808c3df201b163c2d0500b87ba17e42d05003837e3652800c655098216927ffc3551f313ff62c985ac9ff317b47fbc58d0b4134d62d785ad00ae34d2692cd2506413fd6189810106653fce30f85910c0d3fb630c809b05553fae6fa8ec508363b1a7f4cebf1d92180c7684fe584420a9a7e0c2210669317e62f80729f6b3b8c72e828d1dd13ece34585910cb539661488e589f4b1afc1014f9d8d7e3e6e34786a29f331afc3514f958a4a3e1a7c9c3e109893e3630786b89f070f642d84f7981da0c827a2c0ef06413bae34486989d53) (ReplayFast.packedGroup 6 0x16ba86cc6550c19435e11282ae94531a1451489df1fc228aa3c9c0090f25434e07784ca8f7700243dd50cd8bee404285cc2d30c9942b600f801d050e02e40c650a9a05628b2850c1bb03cd42665078cbb142541ee13c8189017d41b684f8ac2a0d727e465d89fca0d3131c832c659064140ee84f88c8a05b0b4c318502b8c1a195c2c7836d13853ffe7a789bc9fc7141428389e28c4311dc31046d383621b4a7e3c48b18d137762f58ddc9f2b0f747fc487980be21e264dc1b719351c1e0da8706867f0b0419f478d81961e32793c03d2151387e70f8f269f1306cc8154b598bd62d6279ec2cb1b051e0606687808e9711cc3a5455f8372157a3a4c0610e911f360e387cc877b071c1de47878b0e1e1a79cc1c92091366616b8d989c0b14a47024b8b83822e2a682c3471a0914e606085389e6f1aac35681930056064405d844d038a01b279ac30f06e93cce29090649bb31af47ca435786ae37622a2c1c70a893cc677680a09e3f112422384ad1e1f0f1c26c4ef18892111c01683d319de0a12777c3fb09a53bb600f80211db70a0405e84469db3173436a4ed78caa150a76ac1870a9d3a9e23f84469d47061c750c54d0cf20dea74fc49105a602fa74ec5910c19398e0c38cc69cc317d434e4e2f885a3dca716c68d1ffd3896068801d005633dc1fe4e23861e0dda654c3bf08111b5665486d49c3b1244707c1cd0add1e560f987949c0f3c3c78b86031dc537f61f08dba9bf33d2c4594df781de204c285881a9be71fe43fb850b100137c62fb85f10bf630226f5cb5d0c3e2d8a6f3c5930bb9379642185ef1079373e4ed8b2901de234a5adc5e90bee17d45ad4b5196a62d445a6412da03a04b20a9c153066d373602380d1028a04626d3c88f112a0f844484cc7895a1532090c1c7024130f633d877f1873166c01747e386f60e6a0ffc1ff1f8d1f660de8c3c8f9b122484c47918d8243da316c6910bb918ae0e483988c0b07dc12341618c5602f43164059860a196a00dc5cd20750026032801b001201640b0841f08423a9a0b0c06500c6379420e8de680b3019403180090c0a016400d8161186a37da0b0c41b02c2019403186051bed058603290f1198d049e2c286810cfa14ca004c7cd024e00240b080590b0a1e423e7c1a5013d1e460728e0d1e6e1e423e6d0f10012016479b8df68f0f0edc846477581ca3a2a1dec547031d0dc6331865d0a01049e004816700b100266fe90d300360dc409386ed083e106c7f18421001202dc033906909421ae476d8f3d0c861f8c2e68f4086e3006c093841f21b1049e0b0812701ca37f4034806509f233dc2aa86ed0f9a141428587d8824f018c62b86e7016e37f425081270d8641aa093c0b702c2006c1de8dfd0936113c250806700c637e406480590166079c0cb83711b9e00ec09387030e122f64804808f0186381c3238e2f1b4e09548218df2824f018c0338df9016a02cc09383991c310dc60318c570dce0dc486d43bd80c6315c373805902c202cc09c83bd0eea37f40f4477581ca0edc83584db0f0d0ef609c806318ae1b9c6fe8e2d016e02cc1de405982c2018c02c87750f9e04ec09e8e108f9f1dd400d806500c6377c20f8e9a8eeb016409c806305be01943e78cc10ee91f3e031805902c204ec16f813918921dd605b80b31dda16141ded0cd09410166031805900ce312416f80b721f616146fe43719c5a02dc23483bc812333fc24e4059803602dc034842100b2030485090ad1cba11a482a405982c200d4037801b0842058401a80b7016a01a4033806500b2009436d8bd9214242b47678e9d0b0a032424d844f08b611a47878e5d078602441b8828905023b8a36bc0c9025103ce0db8128803701a4079801b21fe428200dc0f300d23734707801b1dde10a4778401b9c1e1dd4878816101e6006c03480630dae02dc3e78deb077b3dfc24d401b9c3a032409d80c501ca02dc059806900ce0164712801b1be210a476c8f33056a0ef436c86db20ae2f640938f21075630e47118f389be304ec06280b7016601a403380591dae37c479882b5077a0eac36c86db17b230e47118f348037009c00d8e2988b63d8c713cd2d07f1389673184291cc1388e0db8c1a9c3b01a40328ea108523a8a707c77521e201a403186d71bed1dd6079806900c61b5c3ba8df71e4d380e17083a69bfb15fc6e1478783c2077c1a387869bef02dc7768585221d37c6062806900ce01947508ed71e3e0ad47144dcd9be21dd46e64df19dda37ae0348e2d1e4d378612a85ae9b9b01a403186d7016e3dfc32484a08f9f11a4793477580d243c43ba477d884e362a3bacd8b084e3692079c06900c605840798e0e86e302040f986ca81e701a403180f31c4a314436b8e9f00d2018c07985851c4903ce07984bd00d2018c2618e1d21ba142c282850300c601a462886d70d72434c03480631c4e160483687d881e7018c03480651bc204f407280b300461f3c1b88dcd01e637ac37fc1a5031d03ce031806900ca378409e80e50f9e0dc46e6850318a21b5c00d80f3013e027430c806900ca13e435c83b70b023e22079c06300d201946f0813d019206bc0948703202e40f41b88dcd016e065c07981770086010470e8df1205a388c29d8e270efa018c0348c510dae02dc05986b90b0215ba1b8c06300d201946f080c906e237ac0d787750f19)) (q (ReplayFast.packedGroup 6 0x21127abc60d10c2193c68049c38856270c65d8b0b0f2e21d40ee912697972b3443e8ab1013609a42158bcb21ae09a487b4bcba2f210ac4e18cbb1616076c43a4acd90fa09a42158bcb1eae43dc5668bc69eaf1ab46a58bc6979721f4558826908562f2c7ab915f159a077444380ed22593d5e43e8ab1013609a421589c30c1a195c76b816d22e12f2e43e809b04d2435c3568d4b20752ce6182832290fb2f045588b391eae21f48af81dd17c22c2c440487d95622ce404d8fbb08562f845e58bfd10fa30442fa869d0a1e0774440487d9616077443e517d9e9e2a2254bcf4f152d3d5e5e0809b21ae3d5a8bcc09b21ad3d5e0ef8be11eae2c2c8bc515f84f6026c8af4acd8d5a09ec04d914322f62b328a1c027228545e60ed88649eaf141c6138e6118212ce63568b3917821ab47dd842b22f23d5c614917b8cfa1af435c4f57894e026c7dd842b17f632dc0b681ab01ca1a3c263850309ee11fc7ab517981362f2e2538cb702da06ac0728e65098e2204281814309f12e6e25a802e96732e6c5ef867d0d721af45e585770a0a2ce28bac269197545ce27b86750c592c2e0768b0aa1673d3c547503b885640ea47ac8f5092a42ca8b8c1ab01ca0c828b3c16d196d45967a78a9aa2230bec1574acd959a36da7f0c1cf017d2ac613d82790d5a3eec134842b156219fc35c916522ee28b488886bd14663f845015111940644448b38a331432141c51889e50bf618343278696a223444451851658d5a19fc35c809b19d21b048afcdb707d62b348a1c0b7089936de23f85ad07aa1132566c3eb07e6113401780bb030606ac07b81e8956309a4215917091eb12548a1817f017d21be1b6886f04d210ac47a8ab11b6e2b328a4c69109ed2b3665d91731dae05c45684ab184d210ac6db89c399762f5247ac36d10de270c47a891504d236dc5584ac58a4a2afe34784f695632b1455f8acd094e03bc26483df156123d61b6886f11ea270a562c171213d23d656288f5173642e6077872a9daf3b5c30649c386da21bc4e18db7938a0a1c05e844d14130f546db4a07858e42e24e2c20703f216ba4e1c269085641ac4e28cbb2056270c5038171115527164e28a09115e05c465b4f51850e00b4226486f9792457c134842b10de2f145e38bc11ba318343278b330bf61a6248cc52709ed21be8b2827917920db48af886f22ee09a42158f5112323744306858b0caa195c8a4850b1e8a23725a2c5070a162d126e8cfbb1ba245d460e4dd18d0e374286cc5070a162d1a48cc91901de3a5c54f4f5184d210ac7a8860d1236162c32a865701de43627a8cf51122545d62c9862ca2cb280c21582691792457c5198a2d1fc328c4306864f13ca142c7f05149898a44be1ec85aca1cb140c26350d98646132410583d90b653d5e25a844c9ea303bc8b54db7878e16b25e8cf4f136d21be8af827906da3eec134842b1b6e3d5c362886f226a43dc897917290df36dc5168bc121b243948a48bd11ea22c2c336886f0a4e13e409981310732063c1bb50e5a2ca0f7c5b14f5197a22c2c437852709f213dc0998f50a1b3303c5ef8913094e03bc26483df16c13d5e13486ad1eae1ae432e917122ea43dc32e917301de439486c5177891618c28bacbc1122a3d5c0778be1094e443e87284c69b6f45c46db90f7224e443c8b9ccbb1211443e077910f207536de5e08bfd122a03bc61485071b6e2f828b8d135145945be65d860d120e193c686516da1aa1a628b5ce97153145a66ed889ea2bf11fc8af51678b2645628b2cbe1122a03bc8b1c4a70991435e17c90d6a2c3129c02c453d860a14f28afcbc922b61af4250515d8de2097a8adc67d203d456634685dca2af1a3c33d480381de03b4401515587a600ac3479153826e14025e4c4951791454665d8b08a29f00bc18b914b896e19ea7a8c6791ea2452a8a6c50109ee04c4299514b87320dda8a4c0ef12092f261b6844d17920f4c0138fbb228f09e405f9003037a437c1bb50e58a0613da5e4c2fb06da05b4356845f055e4394112849904d210ac69d8cbb176a451c65b8bc8a28f43c42bb50e582da1ab424c842b1a762f048728cb71795439687285769a7719f469d514584f212542268027005644ec8a1c6ad19d219945828376a27706ec0c7436da2760db28a0c1f9046244c289fccbb159d44ee22184410136338489d81ab0a9a12ec89f82af03f2014c898513fa27a0b1c1439061003e073c08e513b99c2110422181850302026c89d82af20c244f601280b5050d44ee0fc82232261352e33e8d4aa27302e40f4436d86da337a89bc61f177944d665d8a20a2670be41575131850e41b605a802ea07732ec60b48bd9e9e22f23e8c0ef1d2d1e965f887979bb62a3a1b6c269085605b43cb836d0f4a41b4897903a8f4b09a44e4436d885609a41b68a2c8f2f1e94220842b20f609a43cb47c380121f0a3cbc7eb0f2e1f44897c0ef225b183432b83208f4b11043d2907a95b7272465d909f15a1272684f8ada8fbf1f7c3f5436d8c1a195c1b689c8a25306ec05f512799762fc2891ccbb0c1a2e8447b86571e89447e30e864ca23717cc5f45115a13e2b22889c0ef064944467f98a26a21f141c86cd0d9098d1e7e004879ea2031a1c34d50ff844a16d287bccbb176943c6282850716a54396282850716c11f7e65d87dea1bb0f7c6dd50db844a) (q (ReplayFast.packedGroup 6 0x45e447b88df233a280c57d91b196f60c0c18f91af84160aa48d6c2dd074d46a616e82a8a037141c8804ea18bd6406a47bd13122f2237c8ce91a911ee461475086650312451a47bd13122f2237c8ce919311ed46a605e82f1088e0aac010809ea33b0bf48d55195841616d28c9c2fb22e12dee1bd837502da0dfc0ce83a5010a0b7415548f791be44c48c091790856467447b8beb11f62dec50983e1231523de47b8bef23262dfa47bd1a911ee22a48cc85031bba465447c51a9a35203bc192832104160c0c156837b010a05b466651a9941e464c4f4519da26245e4215919d2352303c8c88b90a353141c8d49199115d46a628391a717a1467646f913122f210ac8ce91a9120e464c47151a9a3522c1c8c98aeea35346b4077819b034205b4042837905560dfc8d451ad943e27c48c9c3e108ae464c6dd51ab85520aac111809ea3530b741d2519d8a0e44c48bc8bbb234e466634d86510d3a3d2c262859f1211464e10580850559436e17d820b05512eee2838ffe91bf44c413d88df2326436c33f918504d2297c8cc8bbb177e2e945db8b2d0a223f7a5ddc42b233a3a745dd519d88563a743068ba30c9e344459551938d76467417d9192a34f03bc73550dba262436c5169179234b468448a51a384160c7a8d0ccdf02da03bc0cd519f84ce3254157519da33200ac753519b82da337a8ccc5930b5e16b411883c71f42111a8c2c6c1203d436e46f8269085618342c590da94bf12ec0c5854c91bf297c46f8bc104d2447e2158cba94bf237c8c28269226245e42158cbb232223840778e9714bd237e8c2913122f2237c5d7890501de3a5c54448df91be09a488f51978a06465288fc2fd0d8610ac88f5195896645228c9c64d08fe05e28c8c3e108a5447e88f860aa31f3774511518d8d5a34ea562ca1d1d3a286a46fc2692262460421584b311be2b1465d8b6f165a461e1ee8452958b2ebc74e8bad0c1a182c348858b0c9e187427b91590a061a6c5d948df896646141349131230245e421588df19762b1428184f70cba1a3c80f86c1230e0f848c589130a0e23ea8c5c0ef20cb419426451879722141c5bd4ac5958a2fa665d8be907c2132c077891497d32e448c488e091bf12cc8c28269226246048bc842b11be140c27b865d0d1e1a4480f86c117d2303c2838bea97d3461c74e80ef181239ac5f448df91be2b163478ac509ee14a40f548df91be462c60791891209462e3068655098a131c1ed8dce91bf2e1c46f918981de339a8c3d16f11ed4616215913104d2460451691838c16183465d861d0b1616443168a1aa3030f342438446a2ff287c65d8a2aa2f31ab40c3854d1d42198c25d83d304f633a480f84470d8202ec7d080950356040c0f45171844a0aa28afca7b1e9e2f9a86fd13122be02ec22683d306da3eec8b881c50392437c1bd5171817611341e98fbb06ea0de433681c30a01457e1b6915f06f6199489a515f86da44c489f818f00560c5c2268375017a0e6289fc6ad0d860bf415482ab092a0a94226866500560dec1ba913d838a063a89ac6ad227944c61b68ea1031244c489a80b5227e451e1cc8374a2830bec155513f9d4201a4032854921bd44f622f8649055544d61b684411d4206240c5844319ba0aa41558099042a00ba898c2fd08be0aaa896c42d09f13d5e23f84a0840f081c7a8911516163d5c8a184ab0a463c3c08b81f921a2118c888512785f2097c13083531ec944562558a289ea3081c86b8f50a1ef3d3426984d5078e43a607f802ea1af09ec8a18f571e9a09e47dd847f017e05fc8a350ad878e1344017907b830606aa7a8c27b040e3d448a18f571e9a0fbc83d84d2a15317d42fc89e09ea309ec10391431eae3d347dd8f5120f7148c83d8f0ea13309dc34e507b80561572815c81d1ebe26f27abc0210ab93c3e01781171e1d3d4626984f907e20f1c712802e9ba333945a0851710c53396288851510752b6e24a844c955b02ec1cc408789a613541e380869453116c26949c98a46045a3efc01d00421896312818e84ef17d42fb8b60840f12b422184410a9a1f7c89e8207030a06044db913104ee02fa4dbc3f119c9081e256854d0fbe110c85689b707de136406991312282081c2d949b7936e12b42a687df02da09a42158ada936f26dc256854d0fbe42b40b684430d5609a421589c9145242a41f784d309b214b45564a29a15a10ac514913101a613542818fff146528a63408269040e07e41028cf3213244d451589df0a2228a2556c0d3022d2726256854d215a110c34784ad0a9a1aac34082052262034c6a149b7895a15344db80d308b613624dbc6ab0d0212b42a687df215a05b42218269085644c410381f9040a33cc3428bcb0d821aec4db89c91976445465d8dd11a222ab26e8d09f227d26de215902b136d2f2e3408d3c955b427c55649b79456284c4ef89b7179314447a747df888209a4215907b095a3ccc3ef83ef09a6140c3e28009159b3d3c3d447c580121f1243ec0bb026d21be09984f886db0db47dd886f013621f45668b0b032a06ac5e4814302b613e25e4cd9d023a0abc00f90e8961700a40158287017a1132566c0b901763d424e1c02b0042047243ec86f06da09a42158bc910fa2b344e18dd117892ac628b869a93872f2c566887d156209a421589c322be07747ab860d0c9e2c2c34d903b8a16) (ReplayFast.packedGroup 6 0x17722a4c18f0a91223e044888f144222465048ada911f112c1e383d50b5a28822a4c39906f10226447854919c2022444a860f11d2184c448820f1125225644785490c261844044860f0856225445288ed041e184452c48a58c2625fa44ac97511da2daa447c5490c26184467080891246279c452808b0c1e27e430889e70856115c1ee89d48e3b0c1453140898a9218448c0860f0c2610ac67080890e3a241445788992036238238ec6110c1e184c38e892d01de3cfc776471d970a287476d8994811310ac38e8089151215243078ce11212022438e808b111310ac22a40898a923384044861111c90226044871d0a92184430780ef17e51c7638e888908564642444c5490c2618446708089111e03bc74b89348e3b15243098ce10112183c44a80ef0e3902262a480890856237c544888891bf18444f948898c1e2882044cce10a92184c215835d0c1e1844444892901122482449cd331171152644985491b4e237c52f86ad0cfe110c3dd912319d545a67a78a6ca247116c2d686750cee19a4115877299d716d42d783f319d5369e2a4849911be224c6d34f31841e34cc5364ea385fe0eea6fcc51113a9369e5018bc112fe2ed45d5820f1cee36ec59988a9884615da449c5490932463446f85491126339c4548da691a3141c4684da79202237448d85051e62433c1058df899cf11040c38ea30a9a19e41bb82d1050200948014ccd8cee1d0a454c549093222a25ddc20b0b5d1d16294874491534684454490b8a061d12455c68f0d4122a635691b3112619fc8648bbb01de22a47358ae50a16131c265865907b2465419148a991be10ac5dd80ef234e339c2858b4512c233b466648939126369c46f88a9236e338445788991226083c48583df11ad22a66d388df085622ac89188b3113a083c6998dbb07be22da3fbc0ed0fed224e6d385491152224c24c8ce111f6141c8cc48939152369c2a488df093210ac4558893224745d47514893a332141c4498f5d117522ae67089089153369c8918da70a9210ac45584990b1e18341348ea322d222a2455cce1115546ee1079112a36f1ab469d8c0e9b4f237c2a48da701de46dc79f91b981de3a5c4a351b781de3a5c5474ccd81de0c9419086570c1a09a4147828b199a0e840b6837f06f945e624c91788ca70c9419086590ca613242cf8698a2f303bc67385071d2e29f26d3ca2d22f2369c51051b58d5a46ce69d8a32a2b70b4c1ba4da79b4e456c5194da7a0d626b47a785070932369a750cea10a0e24f2750cea1233b3d3c4da519b8cf20df28cbc50b1e9d45e636086bb22df28cc5ddcbbb143141ae2fc90109b4f369c2fc89d89b4f40444ec493d89322862451ca711eba25f2135c68b04d51c7674b893c8a931524751871d11e61c7446f842b1145296618f830514b1228e5ba88ed12fd1c762a48ea32302237c38e88a31b4e238444c901b16de241280dc20f07c2406c489890b8b4a19542c684c51216140c37b501b8b4e17ac2d2890b0caa465c2624da796de369a798c90f203624026d3c8df0a923a8c38e8da708563cc44724da78856223c6d384529ebb083c6994f319512242266dc4c31b75228e4448b6f085622bc45188ab15130f8465d8457051e37f238ecb6f11be1c7466d842b01de3bb4798808b1d2e115c1f08a889e633cfc5c24eed81de3a5c4a04cdb88562dbc496471d96de1c725d7c20b219d1c7638e88df08562ebc2158cda9db7022c8cd8ccc99b703bc4768bf39e7e2e225d7c999232225c238ec71d16df28247534af59e9e26ba044c08919751c7646f871c93d71874687471d88562bd41ae89eb13e602261f09007057e115c6fe808b011207c438e8d7293d710ac4f54af5997627ae4f5892911db022c22a460b9eba15322a4c8df1db63bb42a4860b15ea33844764af584d210ac57a86c317d632ec4744af584d210ac65d88e915ea3bc40c380bd07460dfc7e7460b8a92237c76d8eed04d22ebc5b781ff04d24604215860a975f10ac46f82691db63bb42a4906a96df25e45b78bf3175d182e65d8e9d0c162eb430e85e098132264482820f1a6623025f5c187203e198c2a64be98a9a05b40cd454991be3b6c7768f3103fe09a48c0842b233a2fac2a48be912262e44607818703560f842a680e5094a13225f4ccbb0c1a182c483858b0b2218740c38cdb18112b160ee811c8a932fac46f919d1db63bb40ff8269230210ac5628ce10a9224145f48ddd232e242a2a4c42b04d246748b7854923312b168c0842b158a448e67088ae958b182c3068cbb0c3a162c4558ac5030e336e2f3866b0a992fae46f8beb233a3b6c7768269230210ac66d912322f1467635d847f088e00b4503ca07050145e64d08b9117e6303a891c0ef04d21ab42158d3b1976265c8118b8699b745fc4968cbb0c161834562861d0b1645625f9c20f01160a525f5c42b11be46041348edb1dda45e40cb8cdb01de339c2a4c50304d24604356842b19be152489184f70cba1a4435c86c117d637745f95123a2461b0435c865d09ed336e215918104d245e40ff86ad125a32ec305860d141e2b1430e858b0d82336c2f34edb805200ac76d5179a34e45e4496c92d143a27bc1f091838116115a776ceed1412111c4e28fa0a2f3469c8c15131925a27bc045819c91bf1ab469d88de91ef0c148d148dfa26245e447b88f32262)))) (q (q (ReplayFast.packedGroup 6 0x112422580bd017600ac2a482690c19230e04486810c224614044871d010e18442c78681085618341349135118628a4215858f0c1a09a40cb83a306fe18944908ea08c4b19e425784b10c4a0df2776c4d3170b136428188ed81ca249a461d0db200d1c76043871c9153140c62948898c22118c8a0471d811224a42558b84810f0224340842b095a398c2a6816d010e4324309861111521c7445889f11dda24ba38ec8a9011212b404386812192183c3098e630e3a226c483820f0b1e2fa418288c28e3b22a4044808711121c7434090c90c2618444b7842b230e25a238ec089010e22a434090c90c222224215820f11da163c256871d17d30c8c76d85a491131a0486486110c1e184c4cb8b87011622245c348a98112398c5f488a91165369e26983d920192fa6043808911522fa25f9ccd709a52fa634090c90c1e184c731890917e617e446e48a9810e0224256854d0d024324308860f0c2605b42158be90b1e10ac45488ed201625aa5f4cb891dda26625bfc5f907ba4032454cb89164629942fc8eea810f021c1d380891152021c731891b07de12b426c80e517d125e62cb890f843216ba454c0871152022425683ef09b203942698503121e249e86a869a921f02241f78e87095a136407284d30a06398c2a6816d033622847ef88ac91c71a1c5c748a9810e0e9e3078b6e833b165c10e85ae810f0224731890f095a1534043819d124e238c24c83a711fe226c46d820f1b4e22a46dd43a7895a153424c816d1d42263c10784ad074d238e49380891cc6243c256854d010e06744bc88e31136083c6dd83dd11b525e604484ad1cc6297c2a68f31124e243c043842b1f2a263c5bf808b08ae0f745a449278112398c48784ad0a9a021c493819c927b03a40cd49279cc6241c256854d02da066c07280e912f213520cec16d085624bc4588a1f22fe066c0ce80e5051e225e26c83d91b751e4e348867a874f36ec76d8324810f243c0448927127a0e9c0448e63095a15342158793117a227465d8ddd0a0609a426983d907e236ec043820b112e0c54121859b041122f645e90db8a0644521d3c3a7161228a64ae89230bf22bb21d3c4ad08560e9c32785031451193e7a5869d041e17e44b543a7895a15340b6819b01ca1354281869b1332193c0ce860d051a0e9a49ec0891cc6243c493893d12122274281906a913b3d2c107889c927b0224256854d02da24f2835c4ad09a634b41e3901b80aa0fea803cf4b041e264249ec19b01ca11fc78f49278112398c459890f0112398c256854d14be249c49e8f95895a15340b68ea0924f05b42158f311d42249a798c47f088e00b401380211e1e14b40434927924e27a4776c08b08ae067c76dc3d901ca1362487c90f0c26022473182070c261a0489a490f8c2602243409185095a15340b68e63121e12b4601891b1d43066c07284d51487140c2bb49798a4621ca487c979121e10ac3098a4322a20c1413490db063d33b60728cec921f46043098089095a398c2158b85200e32ec6ee861d04d246c4462890f0d123a825c2ca8f16f73a5c7a780e50a0613524bcc0891cc625e259ac4ad163b015c504c05309b125e68c08613085628cc4e888b31442401c65d861d04d22dec33686770bba26f41358a2681cf3cc44bc408981ce02245e048e18c1e2822044c8e1011223d63568a22857f0d5417f825e81130afc04488e08eef199480f4089811218443bb80e7228610ac23f844d219200b433288f5071a0dd41bb826902da3b5c5cf48f5817e0a041c783748eef18443bb9145227d1dde17e861111e90afe0448929170a039c0448b1d15f62f1c5cf842b1f760afc59a4557817a02ec21f802f073214fe18b8374857f163c3069007057e2eac31a835d0c3a16dc75086510eee14fc2ab86229d431a4434d850322e51dde3bb910b0ca21a2429f838b07452dae2888b32966b37745de4b1d81ce2ed250eca1d231e28aa494c60f1251288e3088d3a93bf0f4c4ef49ef87c21e8a073c0e70112184444a40e7a31a039a4efd1550a5213da4bac3e107be2c721b6ca1d13de288c7ca89de81cf02245b580e701120db44ba8b3518211006200831e966b28b44d18c29166a2ff2073d18d01cd369e44d8923120d2fce48489231139039e0738b8581122dae24c889494f3015c1fe40e7811225d4073488f8a16141c5a547a58d0e1a2454a471587b6194e28287a281cf0db4447808901cd05d61078d3314f1039e215916f16d6039c60b89a9041e34cc55040e7894e18d41ae87a5200e32ec32982bf01ce14fc65b847d036605d438a871b1bba188a5b5cbcd17ce2f544c38b358a0e29661078f4a93f3141c59a49e787323f3a47acfed04f223d24cac50b16810db6044889521be0db417d8fec911f022444789759412113424a844a911f25d44478a2d01de304479f89a292eb02240cb90df112924b60cc8456925328242ae492182da0de2472cb69041e4372448c28106e9223e4708089112223940cb88e121be223c0778089124203bc8dc820f1b760c8c1ef830514ad248e1078e7692433eec60b8bd508fe129c22683d30d1e443a474ce9715412396044888f01de2384329889122f12386044889491bf03ac40e488fa36a02247dd842b112a223c65d900704d218748358ea11126275c8b3837a914b19fc864489588fe1122449c66d0cee) (q (ReplayFast.packedGroup 6 0x61c2a88e6309121f5c26c84d309c62724676871c8faf0fbc32cc3c7088d15262a487d70fd6287432c88e311d22f9c61483d91e6119662a487d70fd628742aa8b8113222f346018bfd08623d6c6db86550cb20f643068457051e0c7a50ec7cd07ea0fb425585550d1e1bb429084d501fe00bc4e4c67f0d5a0c542cb867a8fd70fbc4e48f7a8faf34e447188e90fd62f9c3eb8a1c8fd70fbc1ec87eb1e62262c1f787c914393cc64c58b988fd71fac50e8c2891d3238c3e684ab09b203944744f0f84961a8a471cf0f1b6e0f641f78f3111c63cc47ca8be51ea22cfa7cacf3107de0f644c58b9716463d462fd869c9e6314542888baf9fae2112471c69311da238c8af843108ae02140d5816d0d3619442a148e38c1e238c5d78f4a91c7238c34d4f0f9ba24592776c5130aed374628a85111fae20fa4e4c60f139134e65fe8bcd1a720f641f7898b1701350e7a78a849a7336dc3e68c02999b183c69d4c0d8b2a43a426c4a1d87ea0fb433f86ad095628742908cf701fe2fcc347802f062a19ea5f9c5970b2640da4e4c46f139228a62d68ccd0b69262e21884528f9b12ac6e845498a9212243e6856f12eb02e40e68fce8a930c6c2a448898cfe185480f45499cc63eec50e854912ea398c7dd80870856262c7f988890892112c05d802b07a60f1c26c80e5020e04dc74b90f51529262e54f8c2b1ebe3f5c4424975810e398c7dd8a1d1806300454286890d3217ec5a549158cae0c7a1d2c37f07492446294870091f725d460845498a923c3a47ac37706f60b44315489991ea262a2a4c91111320f642a488fb17820f6448a8b6301de34e247dcba5231623ea488c899078e116c670844a913322644888549234a2f024efc5930b6124466708899810e3eec44c89110892112c05d8c290d1e277a488c67f0d5a185435c89110d7e30a2488cffd184e268c5898c1d16c624162f88f48913b0b8431e48998a922ff44908d0d1781152644e8e63095a15340b6808717e6152460683d91132350c51448999132244448288d70bee421a6e8c52109a515265f9889d095a10ac60683d907de460422985491721303644e8e63095a15345f9816d09b2134c072819b0a42244a5f9c087113a12b45f98eed07b222bc608908713452fce44e842b17e630341ec84531725303644e84ad1dd92fce25683ef1dd928a661289a1181e083c13b85a6913b22747dd84ab14512a5e1e3844a945315246144a1d89561522457c8af0bea17ec5a748af981a17e45af489d810e2ff444e88ae92431a2454d48af8d263eec25588af152e42648be48af8a0645246e8489d913a222630a8a288f870fbc1b6867517e50db61f782078c2a16b2043c08711121f0c103844b07aa11242458fbb11c222bc515915906d922be44480870f86081c22588e108920f542458fbb0d2618b450e48898f86081c22583d31f76021c04488890a92112c1e383d3115d222610387c31111081e0438207145922be26c80e522d5081e04488af0c22248445e8087040e2c4c8d88914924322bc3e18920915f22bc0438f0f98223a864d18c09841e34cc54d48f5841e34cc54048af92521f0e04487c3095a153452f8e6309323cc23e1c0890d021f0c35d8b85095a23d42a6816d1cc6021c1d38c09226222ba604c4ad0a9a05b46a18c0891eb23d43e14d43833603946a14b858c26407a3e1c0870f860e9c5c28bfc9ba314445a78ddd16ad30f64d08be99eba2a625c2cc2918222d8c2fc85110d391f0e04484ad010e398c2a68a5f095a116c26c88bd0f8611040c480bf222a148c08b8b35008e0d6c17a8266957f165c2d64087957e02240438b8508960f4c7dd8548970b1aec3408adb8c22407a55fc089010e2afc29086f6957f022404384ad1a7e1522312c20f1b7515262908abe810f021c2a488948aaf083c5f445498c4a28cc2a48557010e248604486110d022e122abc0890c4a021c2558929182e163c2ab8be91187083c4d44557860a2a822a4c089010e2b6c45e842b197609a42ab84af096215242264557885622f465d8269228624841f883c7089a02f405d88c30aad248626984d908fe24842264adb8c4a021c4948c168c4b021c31288948a9302ec05e85488c4b021c312802d15b527260d38d168c4b022404386110d0227243128b85a1ae44d24e4c089117a021c356862512521a0423f8f630c92113401083d3046a1364083835b0fbf3d94133471d86f63efc1bb462581121c740439143085624a45108cbb04d2272433c84af0c4a3d3422687df017a02ec3f149c9811211fc7b19115089a1364490c02b0042272238ec08701121c7445e844b005a0f1c1e98021228624845c290f6924322f4225802d078e0f4c010802b22863c3c26c815b09a522f6340861121911c76043871d1111227622583c707a63bb2444c44b078e0f4c77680888e3b22f404480870e3a22248a1842b197609a444e89b71dda0f1c2318921089a02f405d88c2913b12bc56d48898112184444e8f5111123bb433c84b10c4a44f41bd489d8112436c44e48bd811222f43088681230918060838600917b021c38e88bd0112450c34086ad1d4212ac7eb8eed136e37445aa846312421a6c7ef8029062a1a1461e8c0a9d430fbc6dbc4ab1dd922f60448929117928a61f78db6924342b487b48c3862a451a38ec0870856065c38e858f1186) (ReplayFast.packedGroup 6 0x1e8c34d83d90d0e3a1c5ae45ab8c2a2da43f885050b5507ee2a481fb175607ec05b9098843f405c3a741fb8a9202dc5b580b703f62f9c59f8511227d07ee2a480b701120c3c51491030306087c307816d03f6141438a87c90b57402c89787a2843f0c3c881816d043e2f845c9871503f5087e187910302da1ab43d585930cfe1a443c7867b096a2bc20fdc63f164502de0fd86ad20ee02dc7f98ccd0b560fac10f8a1920ee02dc7f986ad199a16ac1f5821f03f615245019077016e3fcc3568ccd0b560fac10f83d903f6283432981fb13c9087e30a8f95061e3cd41bd81c50306087c5c08cea843f087c54d40b78fb607ec4f99077016d1f6e83b81fb0a92113c3ed80b7861e28a42a4910302fe060c05b8a8115e22e060128a9a95e30fe47b085b0950312d45404a9b805e36dc05a83991e6918fe86f863e950319fc356868f016e19ea514c10f04660cca482c34f0d451f6e50c8a0d0edf280c253876f13c91e1e2238021023a43d231fc71516c507ee18d915520ee07ea31ed0f50b7301440d541fba2aa15242dc818719c22bcc2aa89750dda07ec6a486790cda0c5c2a884891702111c35a8021078e1a8c7e88167150243d22dcc7db22aa15242dc863f0b261a3431e878714f62e7c1828d330642082c07685af10c21ad4474c3590d451e1e2c987870862114c1ec85b1041634cc52b83db14e51e1e5328b75164634cc253850504163e0c262463f8c7e1e1c25147ab8f562cfc5f28bdb130e241457f47ab91d2381457890df171e25c44828b228f0f18fc2dc87db0a923fcc51485ab07b22a6c1f5818302fe18543c3867710fa16bc47b87aa8f0f18547f98f9506ea0e6405a878695372a6c25387a30a0a295c8408b5c95372ef457d897f178a241459945ab9fe618542d548e9977a2f1459985f11b8518fe8b591548b731f6c8aa85490b72454431ed1550d1a164c30a8ff311d116e68b5854917822c4c4d18c27183a2f8454d82e10d16129c31f863d0b720162514c615145145ae3568ccca2a32f045c98b630e2a2f828a2c1bf1a912bc657890df15fd38165cb90df17c9370e6e1897e9a930dec6a483769b872ef457d8bc50c3e339e170863a97770a3c22b4a819b3a16c23edd15520ee1f6c58189911502380c6004b8195e64512540caf30c1e42b42d78303234528a651481fb07d602cc05a83991b85219667385550dda07ee30a8a2907e607ea3edd1550a92061c3ed86bf111221945d5816d1701219635f8ba515020c147028f7910c91f6e0c3816d0a921f6c5fe8bab17032e0486f8bcc921f0b1c1ba47dba2aa1ab430a8d3b22a22ff460081871fe618540b68b030fb626445e682e1201632dc31e860317763d0a474c90f1ff91e1e3c388e8a2ab0224670855522aa15d46015155811233842aa857522a22a148aa8f4ea2bf122422351599e9e29ba8aac50b169545462a48baaa28b34d467d8550a28709a430449b99e9e26e28a0c2430bc544fe7a78a7aa27b183c86751358c1e16d2898cf4f1359442e7a789b08113022488551158c1e2eea3b7c5050edd443e1ed90d4a2171524885910f222a448e5f38b990e2a2da288ac5071e9e29ec2838f4f0f4629941ed8a56a21f15248859099a132300a885cbab16d72f1c5b591079e9e29ca881caf30e861c7400f802d07f216c287ac0a10355437e2538f52a1b7007c01683f8a1af012c13050d58d36194426250ad95e61d0c2d7509996962f3482d850b0f45421e11585b4a0b72e041ed8b4aa017165c2ca88e8921f0fac48741fb95e618542d685af07d607ec474490fa0b6243c4744fe39fc61dca803c5070a16143c41c4cf18a222e8a2d5c5ab157e33c44744f69894e3eca1d6c6890d0e29aa044c0890cfe185486483ad0f1212821d6c089200e3fcc1d643b19f7613da1d6caf3111218542d685af07d61d0c6e1887d075a0ec47b450078cfe185404490c9030e060c7f980b70b5e16b41f582191f4212827f9c6150042025c1f9855c9fc714242868b489cc72dac5d547bd9506141452a40b7830605fc0c385970b2a3e8473188e88113222430a86c701120fac1f980b71b862bcc2d787430cf219b41f983eb0f792bce33b85970e392b8e5718af29b870ddc1bc83151b6d1ef633f86ad0cf621f405980b5073102de44486c701120fcc1f583d90a92061c0bf8183016e3f8c10c88e91b8600243dd85030f461ef27f1c615220e33aa05bc6150ade02dc3c38fa09bf337e44f18a170a0a28026fccff31fc637e27f9c9d90a1627da571c51115c53f7e534850b14953da6031806704c91dce43488430a0a2162044c615145215240c3817f1ed2060c30a867f0d5a022423780970b5a16d433a86770cd2440c3b94ce799ce3b527cac9c51b6d3cce43e83749b6f36dc4744787843233aa2d5c0b7094115267ca854907da0fd42558f330d1e272447445499f2a0fd41f6867f0d5a15241878113065e0ccc2d5821f0d7223a43c38cf69eb7145428888128a9315247eb8f5a93673d3c4d94fcf8b22187c3044fbf8bc6177412286309f2b1f342a484ab1fae13640898f5b946640ac50c4f518166398e2b791029b6f02d41404d3983d206fc1bb4ced8bf6277250ac9d90bf6285250ec87d06ed23a643e802f11c7060c38e487d862a0c5c01747eb9f76112443e85008abb157423747d7858e0a022a4c549095a))) (q (ReplayFast.packedGroup 6 0x155a534c027061e0d2c5194a0d895625842fc900d1db60c82472c6910cf60a4e2cc8c38804f0a4c01388e486a3083c1a848e593223d7454247d58b3645023d7c4af0fa90a4e3d7802705262864412c50319710a4e3d78293004e2eac50c850f0ca621aa3d7c293004e350a327c3e909b10a4e013834b142e009c1a5814317f6044c3d78332804f2834472864f0a2a009c149880d1eba3f5c4124a0d91ca193c28a8027052628347eb8810941b140c44bc20f064a36ec0728896901b3f5c40649419e9e2502327c0270c9e2392013c8e5141a1454288802714d23f5c4094a69941a009c1a58df8941b23940138f4f135a17e434e4a058d863a8a3f7c1870fde33824f9c4ab13cf083c32b48e582860d2c0138a330956230c32bc325063e039432b8db309b1225e1ec84da8fdf15b46a44027804e0a4a3eac217044e2a6a3dbccd709a9009e0898333004e1ebc67b850322c91ebe10584ab112d009e089832f068e0d2c614858f0faa044c1998227042e0d2c47180270dda3d3426c83d907d23cc2013c0270f6e36dc3d783748fab0d2c08983330e86061c10588e30faa16941ec84d9095e1bb610b8227005d15ae7ae8a568ab33d3c4a342938526050a2a0ce61146110ce7ff8f4f13b2251a149c2930a0e1a741c1c5f9052b3d3c52b429392fe370c5398f5f0ca6216a0a1c34b0112305c1a589a906960a4c4c0834b13e60a4c4728a32812f061c33c866d19de15442b5856d13ce02d40f48097088e460401090f502b6050a149c34b180627cc149829506962f9c1878a69068e0cba14ac30f14090a4e1a589a9069627cc5508c290dda28347118f3502da09a418781970fde1fcc58b8be71f2a3b5c21985410ab225d41c18a690666082c14a82931b76030c01f90c294d303940828e65110d28361bf897587462c5a376c30f030e388c1bd8d4906fe09a44ba854f085632ec3764a05830e1d0c7dc49f386962f1a4f4c8a3140127661078f3f19b63d2a4d9c5071e961e8c2cf869c92733d3c49c49a794b226ca432c865134926065f48a2a92e33d7453146e58e661b924b6c3e1173d1e1e3c385f715d525761058dba90cb2194808896890cb17dc4b44787a0222baa376c3a316210d5e113833286a336ec261832486970d2c1ab808917e10d2e1a5835717f90d2e1a8834b0dda0d5c3c389910f9a0f644ae8dba8f0f26443c388651bfa3e541078a0490cb27a47ae8a5a8f0f1e1c4fb435186961bb41ab83511fb221944c0896d101225cc4f7850d12c121965e68bab1f2a211c58c83df0a1a1e8a1a5c35713220d2c1ab895d150a34cc50c434b8dda0d5c1a589911fb20c3c3568a230d1e2f344b88ba7094e0d3c19788650d4d25c65e68fd913b20c3c73b85f715ca22747a1826906f6459c5d548e38052238a4aec20f14311e1e4b9876f9eba29a2376c18719c215542b5856d0dda1e1c35f876e812f061c221809710f90d5e83b8356920b148467b476f817e0e341bc906106aa0eea1a5c68f06963e6238ac3170e390d5e0448787171e0d5c5ea8b8916aa1c547768bb51fae21d21abc3570ede3a84516476f971e25741ab890512e21dbc4d386bb0f5625ac38a897e8edf24145c7895d06ae1e1c4b8843115122bfc35d87ab0ede2ccc10783dd1b7525c64f98b93172e25c410786bb1b761eac59183df16e924163c3835714191eae34785211fa10d5e4ae8b8f0f563f643478351120a3e0c1ab885a9f073f647c18fd91dda2d8c5998f9588622a22482c905172d3026089832e8f570d443c38fd90f552e7e2658dfd01ca082c19947ab90c21eac5cf49058d76241253dcc09145928364c38a0d041e34cc53d4f8392fe14244f74b8f81121ab45118b8f182a2e3c0448b091c0626625c7c6ad14461e1c4ae8aff97ca269c57f8a31041e34cc54f4aff861e0d447ec8885171e2f124aec68f15fe2572702c5290d1e274244ecf430c0622726e1ca031627083c6998a7292bb25744088eed12d52576701868f12ba2bfe29489d186b21a9a4aec78715fe2c4c4ae8dc313a2248c2fb8aec9b8720cc1878fd915f62e3e5c78e6493b3082c4ec4db387b216926abc1070a5e13523c3c67d030e355c3478ce1096615ac2a881032302111c187831700420f1c87a87cd0f0d050e0a184fc9aaf061c33e868f19c212cc2b685550aa21bb4221810310fa025c0f441038d5a36cc38e40978206025c0d54c27936e0fa443e4c1d8bee248a5edc58f0c112e3e0728d569703083c18f4b6b87be1e8a579c0ed1d2d2bc61078dfc95030f8480649d9869e1bd2432c0e521c9212e27d84fd091a15ba2a4c04d02390d5e425871510890226044818713b2455443289d9011245540c3854919c225d41ab8d490cf219b418b855123021224223802121ea1e1e08e852909fa051c35343578a9233848aa818715e619fc356868f06ae12cc2b5867b0aa20c5c3c349d981120c3c0c387431c460dec16886f5075633844ba83989113144c59847f18176126a3edc50d13b11f262878f4e8f5714242bb4653869a354a31fc3491aa516ae244844883f70f6405bc2290b61022605b8089061e3f9c2d580b703f602243d58b4a8b5716ac05b81fb011215243dd86528b5702dc0fd88890d8e02242d587ab167d16ae1878a290b56141c31f87ab8012194e1878615215a060c514900b0b5a16bc1f58f608c7f) (q (ReplayFast.packedGroup 6 0x20e641c88350a2a2c9a41cc50f0a0e20e2492c2d7048d248e08988ec921707040f44889938a242a3b9cfe30ee622245d4490b98660a1a476cff506660c4401748c382260cd244cc9c5050d225e7a6802f01fe1352447c1ab039e06523f7c7ef1103223c731482f96d20f6c5e3481d95c2427c5194811820a0cd23dec7bd14e120364068aeb15f21414580480d95c6142c2838ae48fdf2da45e3850518051fae1c0882e8c4b035406b867a8a8702ec0f4454189761532219c38d1609041e01381df020d0d2e1aa8dd8820f009c24c8089020e0d2c219854112ca145c40645418c4a150a219c0890a06041c1a5854108662d8c28b8fd71101150e28184ab1b4d10ce281889713ca145c7eb881c8697041c219834b0a86268c2c7897f1262251c4c3868922c10d2e2198107011229ec1a587eb0bea142c49189e48fd7142c1a889e086970d2c2fa8bc48ca7205428b89d48ab325fc287881088670c3c08380890ca610cc285850f108910ce599851710b5041e21985590fd6041c519456588ba1ae22acc0270d7a242c0444433861e02242198565178e194c18ac8870a1a2da20a1c6910bbd02260ba8088820f2da44d48c1d185502260a18315118619e43f784d511da156446181430cf21fbc26a8111020e134c18b866d01120fec1e2879d89fa311c27b40898f3e02223cbc689153d18962fc85f512cd0c562ac81430d02009c3f788990d822b6c46186790cda0c5426a84d3020e04441ec8fd1046a0d6c75c879d0f2e43dc78688fb0c4a26841078a2a8c4b10c45058625130923ee0c385509187050c01388e31d1522662ac88990fde230c0a148e383a6068c6a448c38fd612ac2698a3307b2230c6dd489d885a13f244cc0270d5a45ec30d814308ce1f323f7c1430a3e009a3f5c98113411ebe4e7820f12b51e5e4b7820f13e11dbe24b80be8d2f09943f4825e8c1b17b460f45598866050a2a0c30f02260ccc3a1817f11c61ebc26a44339b7e009a170c7a50d2d050e01381df02860b84187843306061fac5e8443388660b8418786650286009c2a086c115b615643068f4b041e24e43d18f4f07c224d2306caf507c218343d189248c1b3e544d34559804e19943608adb0edd1506170830f0286150452c8f4f1cc2250a219c2e1061e050c219860c85c315640a182e122d21e5c01386c10d062b6c3f78be111f61e8a170c5590286226444e82e112721e8c1ef896a913b050c2ac8899113a25043d183df13b244c24a0c1430ab2226417089a7113b009c360868315b625b47a78a649133441c0a1443394b2442a170c18705c20dec2198d4890cb0b2c1cc4797945a29644d145598286150c2ac8796900b1bb419645599cc215645f247979cc24562306cf4f126d150e41280268287050c30687970a850e961f083a48f2f009c33286c115b60c3c3b789e90f2e30f440289a90f460f844b84805930a2bc45bb4543828618342a1479793e228ac4978f951415150e0138825178e150c013882510091dbe18783170cf2009c0c38cef0aa2158c2238021158a43d2306c0270d7a19b43b7434b9246280a0a1c02702861e5c412860d10ca2f7c253834a90cb050c3cb860d004e209443289ef16d62c82432c98516ee37f4107896d141518360a18797004e25f45b98bbf104a2e74218858f16620f743068bbb1b7520962b08ce082871e5c0a14805900a2dac5b44787934a083c5174143828605d60ef802682871fbc5e38543028612640134143978e21943f78bc70f0e05d4253814282eb1fbc0ba8a0a8f0f1e1c4d4480597c6433459e47878f0e2f9c25384c507be131c072833304161d0c0b68cb7113a2d923c3c78716291e5e6b680268edf14947e84565804e0d3c6ec454397be2dac5b04433804e02ec2b28ef11da90b8630880270d82061c17080250e390b860c38beb06ee0dec2b185651b29050e4d48b1718560b842198be7098e03940a1816d0a862274105820f066628ca219c027030e0ddc1bd826905a210cc2b2911f1da915665b58b668867009c0c3871d004a02fc22085631da90e961ef8b2086972efc7c98b9082870e941bb4097892602fa044c679184d009e21980270112025c1a58bef028620945078a7d0aaf12ac5bd41438866009c044809706962fbc4ca8ba0812f025c013808902863f5c67284338112025c01390b28287025c01380890f2e2ed2073c0e509a9025e04480270696305a013c097004e0c3c07388991425039e0a18a6901ce163c04b8027060619e42ab8a0c81cf050c07380970866025c4c8443386a21dba0a1c097004e0c3c50c40e78286350c04bc0270cf20d2c04b80e70866140c26a81071ba221fc2898b608867009c04b84330ab20c0c3f5c31f041e25022acc433012e0d2c4d080e7004e19e44f34433812e009c187834b17a228aa073c097004e0c3c0a184330a0e039c4fe4433812e45940a14097804e0c0c33c8a69012e10cc04b8a690ab2141c589897e8ab3025c534802706062e042ac4097812e076c5348027061e40aa2d5c5ab0fd510ce54d8fd71009025e53480270cf2025c7eb843313ce20162ac85110a2a2012219c30f1ffe3f5c7ad4097804e025c53484331622261c4d9897e962310cc0138303170110ce013830f14d210cc2838a02886710cc5014a6994d2050c01383030cf20d2c54d89a895ff10442ee4a9b8b1e) (ReplayFast.packedGroup 6 0x113c3078979032e16740588e870b5a16541428c550a66422c01780d101b2031c1ad83930fde3c047898ee11e0e3ac473f8ef7077e1064587804307ca1c7c38b40e19c3e43e2058c009016a20741f9860f12f202c42c985a906b6038417a87de81c3091c55f40b1816202d4307897907e60fac01784bb030a116c2a840b18c1e16bc1058009004e18043078979016a0fcc40e800907d600bc299867f016212dc34880e101b60d6c0e740e1896e13ec0e0884a8163009c3078979050a038405a83f3103a00241f5802f018e14cc22781970cfe12dc15e80d101b622241ad839300da3c347588ee11dee19ec58784f309ea1c5c7888f07016211d429d9026857b031c3078979050a18d41ad83931d623b8474d8ef7057a2c3c388906f0f160cec76582471252315416b862081c3183c2d7820b0012009c07086019bf21dcc1d3d02109c50386013860f12f202d41f9800907d6038401741cf9ae219ea070c0e101b205f40b68533074e212a004c0b50c1e00241f786008013073c3e280090f762b320e7c0b507e6183c4bc81cf0b5a19d433b859514f6183c0e785ad0b2a19dc33a8979016a0fcc01780f71302183c2d683f302fa1654743849518aa273a0e7c0b507e6183c4bc83eb0d0a19d433b81cf14f700bc07b81851301073e05a868507d6164c1f984951ee2073c4e7c56f139d276620986270c591a1605a83f30c1e25e41f5802f01ee1a1425d81850aa2222669b81aa905f19ac33680e28d0b02d41f9860f12f20fac013881d0cfe24a40178131096e03dc1c9806d08d212540e781ab0ade05b406f8f730cf6140c1d3c6850d360e9a1f9c60f07e6421a40ec60f0cfe1b0c6878fc90d7216b422d87a9a16a01b205ac60f12f219fc05a822505f6464c2da85af055e19bc33b86690b2a014440e8cff18b6276401187a9111119162ca83ed0b5907de2da85af0b2a0fe205ac60f0cfe07dc3228b13016a20bc360864d0c4e18a453d81dd1eca33fc79582de816b07dc58986450c1e25e441786c10c9a125c05a85ad0cea165426c863301fe41b205ac82f0c8a183c36084970c9a07dc589897907da2e0431980b5112d2e06417851f03ed1f1e00487c6905f19140fb860f105e2dae7eb8b269627183c515c3f5210d20be0ef8b768c8b183c41790cf04ae095416f82490b2619fc35c86450285223e819806c905f2c4c12b825505be183c33f8cff16260864115820b03ee183c3cf882f0b5a19d4606482f9626082c17f879f04aa092412b821904562dac14182f503ee0fb4417888f0a06225a447c79f0142223c07f84d1206e2954515488f8f3e02842a1888e96270bd417f81f70c1e16d42d783f50b2e091c4178abf86b62aa67b28262905f3f5c0fb481d8d8633fc49a41f78c1e07dc84385b50b5a1654337820b157e19fc67f89950f3e2c4c41743a789ba20720fbc3a70d82183c5c084970c9a2dac5548fc319f619fc5c782eb03be0e4c1ad806d04ca099c0fb82d70b520c643198b918bae19ea5c7c1dd074d2e061d3860f0cfe2e042d48257049234d48718cfe97030e9c307867f0b5e19bc67f482f905e3d2c7ff4a2b9e263c1c7708e5b1c223c3476584730842170c06082bb0da9223e05f81bb03550e9e4478b8104162654307888f16d62e042d48d3519f619fc5bb839300da3f0c10c83190cf61a145158931074d2e0633f860f219e16bc33786770cd2165c62d804b04c230cc1234b778d8624d2447cfc30c1e33ec5b5867f05ea223c105822b0b52086412b8255132a0fe469a831905be1dfc342879f14562dd62a58551191e071c05f488f96d6429c17f82f51f86183c67d867f219e16bc33786770cd2165c62d824700960154131888f1262152c23f849a911f223c1ad4a2b8d3628aa5b5c60f0cfe268e8c280268f5321f44d1479f8f3e002469987a8932b37e469987bd932a1ef2491c3f51245268e7a689a3005d2cf60dd8194964f150c24d4b1980aa0472589c9a7005d27a64f48b16962311240364b0589ce0f42580c02f0306287257ac4b507ad260609880e28f7f0ab415782f1050d08ce11989808f771eec00485070f7d2bc62b08cde8d9342ec3644a27944e17cc4f24aeb87da12bc26c4ae58d22452a571c60f0b5d2b1676e8e591d692aee0e68376955324a4470915f074f183c67d83a70a95273e2cb89ce953f1b2485d806c953704140f44541830a1502141c2c7050529ee4708446905f20bc5e387a317cd29c6187832e94d3070c06c813694b309bc84f4a55878e00ba271c4e31556142c55d44e38a0e138a515cbc72246300a509c2fd055d20be4178b98941b3ec403649959fbe14444ca4a0b893202824fec2d90c6527be246841489bb13744d449e995c20e0455049cf8cd219d48a689ce93b33e8424d49cf9f423d4401749c5896e038a4d3c4bb030a269c4d9d15f0aa1269e2a5854d088e06147d04181830215324d1c89701fe060c071814f1a7126565238a4b0a0e295249ac9350c9926067b089411301261e16485de930b132c5e3498181fa0cba310cf151e263b847838f0d078616f4301862092ff0f144a044e38a222aa226ecc2904de2b820fec4dd09c607f24b8c5af0cee0cb24b6c5af0cee16542cb833312cb03f4017494392c2141c4af494186220c4c017492387da248a49cc969131e14144be4935890a126a498c4830935)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c03c870709861f14076903b0ff10d8603a836117251fe633e867f10e6403443f47f588be11fc24e47c59daa1a0c285850f1025194e329867d0d021f14289851516611f1638386530cfa1a043e288588ca7194c34087070cfa2ea442785171071194e383868110b6194c38380e5027a05043fc83370fe91fe633e868303be06ac1ad8a6919811fd633e8683184e31223e2c5111069194e38386810cfa194c3fc87c501de37ca3e2c7f90d0619f43e287f48ff319f4341850f01da03ac45846538e0e1a0434188f10ff2208432947f991e21a043fc8517119d208638388f10d0201e40748eeb10412eee2128d968e0f2eec38385030cba198c0a68f8509f52eee03c8d74893f15c424f4bb188d240125a3c24704b928be0da86d6943f1e9434c4907810e152a383c0790a0604e435986b713c60bd4483864d02960b4c16b82d919a6350469387071b09278e75c8ea30cba198c5dd80be920f04e435986b705ea193416982d705b2350469382651b0a1c1c0a68cd290a31a0c33e86811bf219fc49c820f176643c45f7407980f2287a41dcb290bd62caa03cc83b120e140c03c842310a101e641d8079120e140c751867f0d0221442618b290bd62cac24b86b30d6e075c5a348518cfe1974340866309320fdc6b2857f029a13ea41dc0790d02214441c807910a2241c281867f0d021a0c41d84c3106a2ca44ea85eb01d22cac46784971d461acc35b8eb91d4228bc66c483b80f2214448385030cfe1a0424c83f71aca20ec2878b290bd6278c595483b80f21a0433f890709320fdc6b288510a0620ec2f5883d13c73a8c330865d0d661adc75c8ea1183a1932428c67f0d02142c4284079920e140c751867f0d6619f434086b713c61074214842300f21dcc24b849907ee362c6278f650042315475c8b4682a3012c3cd40798a062ec403c81511d12058c6b24e898cfe1a043cd41518a06197433184fd02a2359a5d8cea30d661adc7588c4f18a212047b88b47817e18a4517c2f50c99278e33e86810d062cc44f180ef01da236c5178842920f19f43418ed7168e2ec448389e301de236c517c1dd143f19f434087ee920f2d1c5d88ed70cfe19f43418505145e287c5f780ef03ba241a517cbb10cfa1a0c2fb8a2f17fe03bc0ee8916976319fc33e86811db52d1e33f8681168e3b642fc85fb17612d1e76b81390a16141c7448683215217d407788d903ba2d1a76bc67f1dae3b74285850f108217d441d4edd8cfe1a0476c88518a2e17e44284ed98cfe1a0459485f5165d3b5e33f867d0d023b5c76c8edb97662f0c2fb8b309db303b476a4ed78cfe19f443988830bee210a76ac67d0d06206c28689e29d73197433181c1037a13ea478c67d0d021a0c500885901d223c275ac8f101da22c2758c65d0cc604cc0e084fa9d471974331806500d213f2750c629218d3a6e314864c9d1319fc340868310762d040ee8dce9ccb0d1c5024cbf86aa32fa731c3811e8e0e8413491a894f70b7453d41218aa204842a54e6184f60dea4c1c01f1305396e30b822f219d39661128e118c2e16ba6fec3ef09a52aee0e38aba804b00b4012801f1e6537de02280a09ba328341e3806c9b873a2c28f8db780aa134a300c6170c0136ce2488d349b4f18542da4d89858208f26b8d0a519511d9e2e182c10ecd1f5634887d517e600ba6a1c47b1db134e635e852b1fa134d616c8630811b00cc04640cd819a05da623c147188d0b9e14682b305cd33ce1e18473080d33be019807099cb02ec24e4ce188fe196266fc01d19bd06360e3818c99bf00ac1fd4cdb805a00ac18c877e99af11a464a4cb78c2e16b262dc1bd03d117fe2df90430e521cb42ff4c3d996a101c008c011002e1d8261cc60f1a1d0d1635a82a88683184c1544019868a0d0402e80189867043419a4c2783be0d6a60fc0570469307617a824f017e189c2ef46a3869e08a4196866d0cee1a8c35a85ae97d70d345f54c0d928200bc07c832e97e7166420885e297d7183c11489791eee16bc19883cb00aa03e4017434186820d140da812897d31aac69d48078cf219b427d47698ed22024283880697cb25f44c78509101d1da628a850f12e5156e2ad8177207a1da253dc58f14f6168a5f1c6ab1bfd0ec67cf83b097c3015c52a4bd58c2643225e8c065143a03640174bbb9942120427b4ba5837641c25d0c05b22492e7e35490631f0d2e760db86d6972f11e482240f58e06405c07a4b9388e60f0c2024b8f813e00842234b81806a36225a2c3b30d712cb60db812e959b15e449844c7818a01ca067c0cf0192131a55fc30b07020d0253dcbdb041609a415449cf8c261b0c17e864c9303027c15749298c2e15f42d948898136320a40ec61519e51f7e0618f26833b185c0ce47dd81063a223e2c0eb1bed1eee39286df00de001411c479f80fe1f7238bc499088d1a1617d822104cd188602a8fc30231180611290ce8a6314c435244f380aa0fe21f2c313065d0af629684d4839f2d145968511174902d673f8e1102763a6a058c0b9017618c2004c67f0c1e00247bb822912e216bc1a686750cde19dc334859519fe28a4199908f01fa2fcc3ce40098c1e02d4004809b044a4442004c0b5093202d41f9860f12f200241f786450b6a16b4105867509b203fc3cf802e8013002405a881d016202cc0f440b1801202d4013881d07e6) (ReplayFast.packedGroup 6 0x1282009c1c30e5a38e40d680131c8a170c2108c3d0582072a009c72d1c72070472581c3035a08f47238083006215ec0df8e4110f241cc00984e91c65004e160833b046e004c3674031847a391c041872d1c72070472581c3035a02cc6338c650476393c3828e490e6a4464895806f1c8638dc0188005078a3dc434884df0b6e173c33d8761209a21f415d8e3d052e38ea39ac0830e5a38e436e887903951c163968e390382392c21480770db21b7482b88790e0a3902398c2c31a5508f61e6872d1c72070405d80b918ce319469f8fad0b6e08f47218039084e01cc36c904117ba38ec7dd8c690966062438bc205050d08f622d9180838702ec0e08e4b08f211d47228e47079a070c2138e4308b61fc438b849c838702ac0e08e4b08f239140e186d908ea391c1e6807700e615ec01880391c86116c6ae87f08387410403d80af0e5a38e439885b717ba08e411e8e3b03da004c0e18e330676072e0df8e40838706b405d80b90386072c71a8e4b08ea391c1e68287089a0d745eb47318e620704725473188ea34fc723472d835a018c0dd81c1037e371471a8e4b1c820b1403f8e4f1c7e093c1258e4d1c7a38dc06282b7006e1cb45d0847908ea391472385d91a7d1cb621384211c8639142ec8f708e370314389c0631b891c160d681c9038a38cc6c68128847f0ae411f462380ea109c2108e431ee239122ffc1bd037638cc3828e348bfb1c4c3a9457b837a36aa162ce4d058a38e416185bf037a38cc0dd81c1037e36347258e41067608f43928fa716590b1616281bd1c650e7e23d847d1c8a138472542c5837e084c162807f037638d2162cdc51c820b140d68e3f049e092c0e08e3d1c9a38dc72580c50c6e00dc23e902517421c6c21084270c46391472185b71ee10bb671e8271849e38fa11fc63705d908ee02d82c30b7e1d8439a800521dd003e03480bf1b2a0ac416a82cb1c7638e471e81f3001e08e406287290e622a9430189551c8d018e031821384a638fa031ce4d1c7217f41388e4902ca1bcc0318e45073e3e3c3f48e3b004200c471b8ceb03e6084a031c2711c9215ec72586f31c8617f471c8e4d00c6170c20c83bf08f2101c3aa900917ba38ec169823b1c6606f4863423b9c7239342e182711c921bcc7218419077e15ec7258479080e1d548048bdd1c761d4c7d385fd04760cec72081bf047d08ee11d8013165909c62fe8e391c9a018c2ff8e43084612143968e45077e34ec71d900305a6390465082711c9638cc23c833b0ecd34ee71c8e4d0e5a39142e185ff1c86108c6b88bdc8e5b38e42fe839f1c7607cc72685ff1e2a1fa47b28e3719d600840188213a06216dc5ee87210da238fc109825b1a7517f62fe85ff9e2a0baa2fece4d1c72393c7218f110bfa39242118e910bfd17f67278f111c9a38e42df81651f2638dc67590430e521cb42c285fd0d2638327c9c1650fd13c4672686371e2117fe71b8ceb0bfd1db62138765882a0f14721439f891e018c80182d31c8202fc13882c1037638cc71a833b0eca1c2480491091ea108fe031911c801f170c2df8e45073e393a006c1b500ba0cec00690b10d9e41cc009823e801b0034007876c9f0f0ac416482cb1c7239040f9833b047e40743b24f839c9e11ec23e84771c8a392c72384e11c9213847dd8cf70ac23dec37b87ee9883310471f4f5b8b7e39327a8ce911c6d3d0e00a80170252407411c4f3f8ea61d547d390090252004c11c4f33883e15e4724414d829a38fa6bec2b5057638f48308e3a959b1dfc6be457b98ce0594379857b159a3dec5118e0c9e6313947244f2b8b863932793c3b51c7d3c560b18e3e9e2338f412d8e3e85d30a2c1744f0f8b7a180c21e4f0d8102424a783c5cd08f642ac8398407002e006a670c45b19c134ae2df80011a55255624380690b7e365471d81f317ba2554820828b0db238dc8c0845b1c86325c6e28e9184b238fa62fce3309e2392a000c001001e317a3b5ce331b561daa72ac4351c7d2c361258e3e96131394724841d1c9910d621a814d01b238d40d8877b1c81213e2e683bf08f6103241cd0a30a011dce3b98839200e145c288884e8f8b184c17d87c4952b2c3456b838115292b465478b0907022b42419c4e709be19ea3f5c8270fd620ca728c60504cd2f965f2828f051639525f2ce51051a3a423b4c76917c93bc6401885a9dc304cc0b54edd9a0e01e46494edb9b8236942e68d269db313a409d8cc087ff015c1ff4ed7809a047a6d4c055023d34ae161905e9a3b34742df85c31b51347669585bd1a393b5603c8c309d73117c8c048df80a23a22459c37b038a0dd2401c80311be22ca758c4c3082e20d2561ca7315860e0457d43318dda0cc2751c02d07f939a62c88e689cf712ac3c94e6f8c1e08a44b84dfba346433a6f9c3811bad37be114913c924f03a44934ded84de2f6a6e5c28f051a39ba6e4c6bb1f35371e09d8e7a984f309c6e48dc70516372a6e4c28d051e37ba6a0c5930d1a178c78790ce9a770a2c71e4ceb9c6e167c72142db8e920b6c7c44c279b9237b41488dfa983b1a3c3534ba98c2a33aa478c66d065922c6016802b063120863098d3a8afb0fbc2be881c831b00ac25c8551031a152a3fcc597043a20723e2c22105511d8e87985388e0f19fc341870713b617ac4ee47078cfe1a0c2fc85f31435194e81a876280f3)) (q (ReplayFast.packedGroup 6 0x70c71e82cd0af500462e6801083871c6c00d8e33036e0494722823b00bf3cac008ccb50022103200bc1c31c82005c71e805f0046001400d816d005600741cd887d1389070e00b81c31c79005e00b8e4f0046001416680bf002e121472741c380be1c6c0e18e39003638cc2fe833880bf1c6c00b8e4f038638e400d816d105e38cc0d781251c8a08ec063800505b20b4c7208e3b06760d8c02f821302f611e429a8e4b218a12dc8514017838638e400d8e33035e0494722823b0b9a11ec00b82db1c7a1c6c19f833b0576390216dc017024a39140e18e390b9a006c71982c71f0e38ea00bc1251c8a070c71c85cd003638cc0638023000a005c38d82c1017e38f419d848308fe390471f8e4b1c8e0ea44a682da802f0494722847b038638e42e6801b1c6606bc03f805d04762a9c37c90090eae005a19fc1251c8a11ec00d8e33035e08ec03f81c31c7217343ad42c1824a391400d8e33018e008c00280bf090611fc7258c9b1c8d070e01481c305821c6c71e82ed8592091a160c1c30582006c71981af00fe0494722823b05da393c71f82531c9a37142de8d7885db070c014892485830494722802908f624947274213803638cc03f81af018e08ec36741c3803604940b681c305ae15ea0e1c82f1126177433a80e2824b0cfc0928e39048a008c095c005222d04960318dc5067e16dc095801b1c660cec0e18e411c7e029c0db81af024a392c71a83ab072e38ec5ee90410db201dc27082ed1c99070e00d8e3302560cec720823b067e16dc10981c305770b2c1688e3d1c761c6c786421385763714095801b1c660b04720833b042638e2160c471067e008c00280bf05b23e0a15dc33f0256006c719802b003a008c014800518ce319415d8dab073e38fc7278d990baa173c71c833b1c820b641d5914f07210aee15d80ab015a0cfc2db801b1c6608ec063807702523e9c3dd8e390bb2393c726839f05d90aee056801b1c66031c3bc423f803638cc0118005047d09d67d386df00e908fe57e8e411b5a0cec71c423784761bc471d8081174104ae2408713046e38f401584b7082a006c71980c7000a319c632812b09c2392c0db812f1f4e08fc09c8e3f0b0a34a4250849b076e2b7a11fc71b0b6e006c719823b18ce31943dd8e39058a176406f8e4f1c6a11f43cf412b846e38f438d802b096e3eb400d8e4909f636ac0958fa70dbe2564726412b803638cc06384e11b5604aa000c0010eb508de00d8e33018e00ac0e182c905960b1c71c8e411c7610542db878b03e740743ca41c3800a1d0206ec2711c71017e388907303e60cec11b401b8476031c01580d91c6a01fc06e82bb0036393c16682d905a60b5c71e8e411c7638e438d836300be070c72284f11c963f1c7238f8908ea1d720e1c0dd0036393c16b8e3905a638ec0f9823b03863cac11c41c381ba006c72782d71c72017c06c8e3505b239041698e3b06c60b3471e871b057602f403f823b018e00ac3909073207a1c14858401b81ba006c71e82c7059238ec71c81c30e4208fc2db8bdc847f037400d8e3d059238e406c8e35059639041638e3b06c6036c1be8e4d0b7e2b5a0e1c0d91c6a037400d8e3d059639041638e3b06c60b2471c81f3057602f411d80c70056342481e827502f6180c311401b8386391400d8e3901ba02f401582450829070e00d8e3900c6371402d80d91c6a037416a8e41059e38ec38d82bb00fe08ec063800508f62a9c369873b032e070c1ce8c431c7d070e38d823f1c99006e38d82bb01b238d403f81c31c9611f400d8dc51eb61c6c84b8f5080370aec02f80d91c6a01fc11d90b121562a9c80482c11c8a173400bc01700350b0615d82c11c9a13a4176c4291c910b063988e4c83870bb438d87130576017c06c8e3500fe08ec85884f11c8a070c78342bb81ba036471a823b0046029c0d981b11c96390451f806305aa393c6e28e3909e239146a181c3883e3cc206ec023000a037405f4017802e103206ec0dd058238ec238855f1c820aec71c80d91c6a08ec24085c7090639147278e4b0b9a06cc78640dd8abe390415d8e3901b238d406e80050af6393c240848308fe391472585531c8e173429d80631b8a031471e83af025a392420f81c3166d0b0672a847f01b238d403f823b08e20aec71c805f0a6e414c1608e4f216242ac06380291c8e0a1c1ae8f891c96123472285cd07862c2420342c1818e00a4248848b1c960b04723470582f611cc311c535089a391a2ffc54d0899157e2bd855e8bfb008c002910c8af7008c00290c68abf036471a82bb1c72008c0028e4f017e1204241847f1c8a392c723853b1b5e17f42af433f80563152176c0db01b211f423d8e4b1f7a391215dc0dd01b600a46338c65048e0aec72282c58ba6176c33d42bb98ca319c06e80db0052091c11e8e4f0b6e036471a82bb0426371423d80c7005211fc2418e471c9639341e1853b0842101c787874f1c7640f4160cf8906ba0a1a11dc23b0582393c15c82ec8583121415882bb8046001405f423d8ba22e4211dce3900460b0c7278005090a35f20e5c2cd218d070e30e84030bc104b60a78d2881670cec0968d88802740243ca40058e2639343968e39037a06ec0df8e331c6a390419d80130bfe0cfc3848fa7000a402436f86230b6e3622009c013018a38f405d82c50af6393c2c280318c8e) (q (ReplayFast.packedGroup 6 0x18e2039c4ab1bf9019e2918cf680cb185c2d940638d8637fa02fc2af07b2257201bc22d022a0cca011c02f1e9a193a00dc6b5002f027423740118d5a3322007c2d91b05003616686470601001e5a88b5916b62d92002c05114a9000e18783328003001c0018e4500d2000400b8e39056a018c6e2871b00b60014240800d1c9a02fc1698e3b0102003c8588f0d0dba16dc64b8f711c85003e00680031c8a01a42408005017e0b64008400d9c9a00347238e4f0006391424080070002005c71c82b500c6371438d805b000a18dc2df800f0fba004672081b50372317a006c0031c8a34fc2db8017000639140008e4f002239040038e39056a018c6e2871b001a38cc27484f11c92392c0dc8e4d085234aa008c0031c8a120400380631b8a00140078e4c800f000c72280690002005c71c82b500c6371438d800508e204bc00380a91b5639046ca8e3b0022006c7278f711c8600e403786d91c9a41042df8bdc80373e0c008c0111c96000400b8e39056a1c6c0318dc5025e001c0548e41000639140348a3e8023000400b8e39056a1c6c0318dc5025e001c0548e4100063914034800508fa11d47278e4705b241c2003c471000639140348005073e393c0038e4b08ea391c8388d3f0c520c32003c0ab0007001c0568002800f018c6e280010e36005c71c82b51e5607cc726400380060194008847308f2391c0038e4a8023000400b8e39056a1c6c02f40078906018c6e2800520e2001c20d8f330045001e00080171c720ad40318dc50e36350c7278e4d05a6170c71d8bdd0e5241043ab86d90812001c26340038806000400b8e39056a018c6e2871b1c6638fc00d85b70022393c726842103e611e4725857f0006390451f83ab211a422c3c740038676362439290411f4e1b643c58003098d004600080171c720ad438d80108037000400b8e39056a1c6c00d8e4f002311ec008401b8002005c71c82b500c637140028e4d090a170c21087e70ea21d347238e4b0afe006c71d8bdd20821b6464b80239c86116c24d401b8f82447200bc017059e38ec16b8e4f00021c6c0318dc51c9a18dc5868e3704e6006c30187391c8e1b746708c971c85005e033800520e2391c01180171c89008e033812a802f019c002801702e6392a00bc0671c9a00040318dc5000a02fc2428e4f0b7a0ae43a880171c7d006e15982e8802f10d40db8e328003000471e4013893a0d7c25040019c9a037400080050b7e170c72785c51c8900060318dc5000201940338069003638e472284211c7e095471b81ef006e01cc36c9035208208e4057840a8003053472780631b8a00140fa80131c72178416181c320c202fc71d8023059602045ee8e4120e6410436c801700ee04e40928e331b5606d419d839f0001005e0318dc508523924270839f10f2392a009c1f5029a393c0318dc5002600146d684131c8a108423f8e470786005c3ab86e3049238dc01b821300ea061400d41f583ea0372109c0631b8a108401b84711b4507d60a68e4f00c6371400282c30386418405f8e3b00462f7482086d903ea391423d81f283eb018c6e2876d00c6371403980390ec9070e16180631b8a001405e8471038607cc3a08e4483e7108436a41c380c63714097801a830b04e409b414d800a072a055c4e11c8902a671981b50ed5006e0a68e33000a01ac01187411c8a108405580a70152006c725817300ce38e42e18f431e7e101a00dc14d1c66001403580230e82391421080ab030a006c20580670b8638e20c2c4210ea61d5c7d386e301e6000c03a414d8e3638f400281391b563c9c69440239b8a008c097c14d024b004c002813680471c6c71e80051c6638fc1da8023027234a46d540238e3638f41648e39059639041668e4f0b7e029c059401b800a1c6c71e81cb1c9e1d0405f8e4508fe005c1e18e46802f10846b44013824a391400b8e35002611e42398e4b1c8e151c7b540138386392c01181851c720494722801b1c6608ec0f9801303ea393c2e6800d1c820b4471d8bdd0e521d5c6d7884f1c8e3d8c7214013817a061471c81c31c960494722801b1c66031c053871b1c7a08fc16682c7025e393c71d87090b9a004a0fac1851c72006c719823b018e0b641698e411c7606d419d85c083e7061471c81c31c96005c71a801b1c6608ec06385471c8e020c0f982131c9e0b6472081b503e9084e0f980171c6a070c72585471c8e14d40c28e39024a391400d8e3304761734006843d1c82180c1688e3a83e702f40e18e4b003638cc06380a70e3638f411f82cd058e04bc7278e3b0e06424400b8e35024a391429a85470e96391a0c2c0631b8a07cc1648e3d0e36006c71982d51c8206d41678e3b0102070c72580171c6a08ec0638d81027236ac17281851ed507ce0e18e4b0047008c65041c3838638e400d8e33036e0494722823b04e238f471f871b04a6092c0f98dc51c6e00dc03986e3046e2e843ab85b7213907ce1298e4d084237120e1c1c31c7a049472282131c9e17340f9801b1c66001414e82c10676310472041f3803638cc06382c7059638ec720833b03e62cb214ec2131c9e070c71e80171c6a006c71980c706ba060c15d82cb1c820cec1c5829d16590aee0e18e3d024a39141098e4f0b9a006c71981b7002e38d411d8023000a0b0419d8ba51c8238fc72383a90e92078c09c8f3e8427) (ReplayFast.packedGroup 6 0x3a011c7c700451dc63e3877099ff1f1c8a744ff8f8e13fa3eac7c70fa933be3e38ea099d71f1c88e4cdd8f8e431a5f5c7c717d530363e38c0c96031f1c5804cd98f8e3f823b2c7c70ec925b63e3896c94ab1f1c52a42338f8e08ca219c7c70865225e3e3889692831f1c4a049238f8e248a04bc7c7012d1dbe3e3876e91db1f1c47646ed8f8e1bb243ec7c710f928763e38a1c97531f1c5d44cd78f8e400a66ac7c720c133463e38d94996b1f1c79e4ca78f8e3372650c7c719b1326e3e38ca0947f1f1c51f4afd8f8e2bf217bc7c705ed319e3e38f60817f1f1c05f402f8f8e00ba632c7c71e99317e3c88088989b03bc0758812988f0c3c1a68d50988734cc10591ad165909ae1358342974b1f1c04d8889174a06aa620cc431881138e2718ab4988743c45a04c419e9e293261ec683042530961078406957f0d1c17c8221184929ee3418f548c77186404d82ac86cf29ec31d434386160e043448abf1e9e0d0c2878366984b3f047d5826697ff0d3437a4b538416039400143a596620e945a94bf38972152a5f2c5231a592f5e07c88058f8e20125e5c3e909a525963e3810f12c92e861df83e292e308bc30b8970973718446644b9182262a9c66a40638c22018a5bac11309b12d96360870896b3185c6644b5181da4192596c09b02e52c3605380709613044c26c8679065d2bfe3078f768b7301542dc4ad78a462b5a56fcb490bee2ffa56ec5c71e492b5e0868d4d154f19e426a4aa5892a02fa509c67f0d5a27248a74a018d021894267873a93fb1adc359864c93ef438415448af95ba17dc55a4277915e303c13b8c2493eb0ff41fc89c58c2a433a4e0cf4d09b126fe3df84d687cf130c02183e68cf71aac33d84bb897612e401749b79b8e382a4d5cf970285232605d84a0909b213446449a7810e338a466c8cd1f2d2586285850712c125fe25984fa92bb001c78949599b96000240cc39310fa352240ac679095e12c43768cd48fb7026c30c855c8a1304bc78f45058a0a14243ed89f68a0b204c40c850510291426289850913a906460e3819092ab1f7c83a90be929b1214250493d8c0226d2492c22505f644d448acbb1055d23ce479850b11b9200e4018ef111e603a450149119382142c4df48e78056008408f48cd93de422a45ac9ab116a03bc51b4879842a088c017484d90f22332100c20106320b1240bcf6b103504ae095884d01de205a458c1711279206e2558f7309a520064008eb501d603a4500480190b22004077881a8fbb1f7474548a78cee050a059c1b5016521e61c088c4909f14142bb482f860e3de23f3c22522691f7663c8af086cf255c1b386cd203a2f723e0c6770cda19cc33c820521c205642ef47bf81f6042c01747bb8d0239ea0c6c44303190b9e06182e680ef031403b479f838231323aec0290eb9041e2ce810681131674044479588e6409a15ac6c305691e3e1ac8910830b1a440c2412d837a04b23c6c0c119dd0d0617e83408f171a445f94785827a2e723bcc61314251db60d4827084e7068c139476b8956370a3b3c6670cde05842f1848f0d563eec69a806c8ecb12cc5ba47618c261efa3aec01d134d1d6e0628cae8eab185c8c94751878a0f3c26c474d890241523a5ce5104c91d263af87850f191cee0298fda8e7305743ac408d851a023239ac051078e118c1fd473180960bac66b8469218208941fd83f707923342396c5471f3d1ca608880ff05251c9608680668e4317ac5ab42038a421024101471b8c263322389c6a7004d1c4630a83ef0c8a41fc33a859709b226dc874457b8af6273a384c67f1f191c162c990510bba0b5c1d4452b8a56135237cc61919911b562c9881c8da717dc7a446cf8d1a3f42353c619203d188e33f90788c1b121400746039c5e134a2fec4850c5917d63408cfe8bab185c17c9170815f1b0c05745cf887a1bc41ba45cd80ae3a8c11a45c7984630ac30f8c288b8b185422183eb08dd170603e805b01823fc2018c485006106062b681808af712140078a048abf13441c5437d86fa2f94729455399c231fa29bc8b107a1131e27e80d10f39047602a84d11f86047225bc5290d4d11ee12e843d85aa091a21ac1c50731102e124864c881312ac67b84d300aa0fec01583c509ee311c27e4407922a168a1dac3df09950ebe2eb823d04020c621d4c4910c610e7e2fb85f516d10e4624889fc80d301a44bf438b80aa270c1fe437d810a2f9474782911d290d7e00f802902310cfe014802d21b62ea41fe433b821e03f4149433980aa2ae2198c6c5203d0c361c08aec85d3032c5c042e588ea367a16dc053009e06aa167cca717250b2e06b8b9a8593159c24084f885830d3408684d50cf212bc2588330857705e44fe837485731aec10142b58c262f2a159c771045e019214ec0d3031d09ce069913a84e3013404f423b8d12295a003c0071be208ec2fc85f3180d08ee6f8823b182508fe32e866706bd08ee2ce8df10c1908e60168284846f057c3ac422d869a2042109c61119fd0536087814c83eb184c111911083e7043c00141ef8b6219dc19941c387e213620c2c59915fd05ce30c82ae829b08b4001412f8056008408b412b8256239c07489f4825703ac07688a6824b11fc80940dd8d6a0eea05ac0b501ba399c0a08dde81bb04fc09e8dd4815f0bf41dd40ab8c26186424e40a98bd2)))) (q (q (ReplayFast.packedGroup 6 0x444c6fc41718c1e25e4356913d1d0e015c2c9867f0d22149c67f84b5078a061427b856919dd037e1c1913d0416037c3608171073f0e0c743831987b2435206fc38301be0e4c74385930d2239546e8870881bf0e0c89e820b01be0c641148a471a66275218cc3830c1e19fc864838305fe44f4114820b063219ec0b8c69302e1037e1c186010706183c33f90c9070644f411482ff01be0e0c349913d041619ec0b8c3a71bf1037e1c1913d073e08a4307897907063a1c6708693001244f402b85930d22037c7a78a67146e26c449b88b914da05c452c439f8a160c661c1913d1d0e015c34980090c1e164c33f86910632067417e89cf0af618a45d8824b05561e2c44c816f19fd0c661c1860f0cfe43241c1913d1d0e0f643498009045230e430e8f4f06320e7a33dc5930d22395489e8e8700ae19fc24c83f90f16336c12686c91ba10e7e51690d311810c6618c839f123a434c445439f84de131432a8608863322d426540df8cfe12cc33d831901be15421c1c6930f922ed41c18e3b0a1e142c71c8f3d073d0e0e5da86830f921a44349895f04420e0c5aa85fb182a184c17d87c5055e0cdc130824321c2439c1878003009a0b2c11e82c50c9a131c36085329e7b1a0c1108c47069a1f143e0832c976b257c71d8a211c722ed45798a8e976b17e45798a5692bf1f243498e3b12be1fbc285839f0c260bec360864d0c4e18a40eb80be8f932ed471d8e390a1e42cc2fc87c914ad3cce37680029e57091434b4bb59e561a4c798819b0bf22a3c8cb8bb49e630d3434186ad061e1bd45388217044e03e414987929e5738ec510895f06a3142c5aa8b6306a225aa4afc383216522366f28f5d12be1f444464f278526177a6f2c9ad116e293452391bb12652b5631384130bc12ace56a85f3156527364e585fb1399259e2f985ef12cd21066f2884092ef257c2f9897699db0fac1034ba98c4a0462512c615175127864f085ef19d927864f085f3144907be11481ee8b6316c426984af0962086278fc4bb0a9508ae30b8f74843308ac10c802e9e2b433c4bc822b005d16c62d8867509a507be2d881ef0b2a165c71a42bd8f7e0af2788c91f13a6357c4504e3f8c8a19fc2d686750cde19a471f4e539ca601b2787cf4b14053c365a188d51656469c4ee4cf18a1633c2783d15f010d3bc63f881e6937f19142d686750b2e26fa777c5b50b5e0fd43b84eb58d861c22751c02f0ee20fac83f4ba98b6a0fac5d44ea18c8a0fbc68b85ad0b2e1efa74fc52300e523362ca88cc987b1ab461e4a8995123e542158c7f166d039e34391010cb60c8428184a501cd3a6e2fc911a980b03942654bcf979e301274ac42f04c13a4625585009d1f2d5473dc5f31815060625981809cd71b0c06e864c9ccf12b40904e558c4e43aa17bc6c305ee3a6c05f4e53a1c61b22728c27b0551393e33a85991c9b135471ac1151c69392e72584d509a60fa43df4e4b895e31943df83f109b5392633a85991b6e3bba723c6750ba61402721c76b1c8536de6db84d49c8b1dac28f8e4387f6314a720c2eb04c138fe39d84d89c7b015c86b4a2193ca17e45104e3b966617e45da4e3990ea17e44224bed895a2fb20c9c0d3032538d6080802e97db1a043558b3512952d065a085fb17d9378e1a38a71061e3ee410b82271bc61a0c35682cb0f26239419d810101f238d23c9c2cb0f2538de25a88e49c6b0c3c7dc8347044e1d0c5388e3381a60462717c09507f5378e18783471aa1373e2089148964b066c5b449f993f22c925d7d0671a1d255e28f8c528c0712ac745851f0c05066e52b86891b96378c1358ab716aa255c0cd8b4b0d3614544228ad706a627942bd8f5d12d5066e46e8ab71d162ebc072819a92af1a246e78b3316aa255c28781e11089255e46e8b3312ae0dfc73289e521a60f8424c8b2292af255c46e4df18ac225fa4abcbaf12ad378e18683a315d9234646888ce975f05b40b88af1167d09ae1358de3175e0a526eaca4b0a2a37525d7cbaf1695378e1358a570d12373e3f7869a84d7077c52b8dcf04d5377e7af88289b9f373c5a58f4f175f14545d74dcf956e36fc7458dcf13c909ae52b8ab716aa2ccc1358aec9bab3f5c40f4dcf81ca378a6e5cb6904770e7c11d4dc7948e143c40f4dc583be1ef21cfcb55073e2d9a11dc23b0d310c366e18a411b860c345514dc3956e0e0452b45098a12457a6d7c20505092e463408c5f0a062e426d5c9dd1eba258a6d1c3530af5367e38d8026858314b41604d95895623926c6cc6509a9362607181c3005d360e17780be9afb0b5c7b28260843702ec0f1414d967a06aa011c09b0356060c0a680030436008a5c8c1131722136c26a8057203135e60898a709ae315dc5254d6999b60fea6aec243208d353617582628fef31343fb4d4386be0cca5a9cb411b9e39aa500c4cb16a616923e3c7c7140127063e389c09a771f1c74f4d2b8f8e44a2552c7c7154919ee3e3867a89771f1c25d49bf8f8e26fa509c7c714251cee3e3873a902b1f1c40a48798f8e21e23dfc7c70f7d20663e388188e531f1c394460d8f8e1832388c7c70e2115ee3e3857a885f1f1c21742c18f8e0b02159c7c705650cfe3e3833e85971f1c16542938f8e0a4a472c7c711c90cee3e3833a9a131f1c83840058f8e0012566c7c715992f863e38be083971f1c0e5400f8f8e) (q (ReplayFast.packedGroup 6 0x67e14a812104461a4c05b823b06da067c344869b0a0604843498223047602dc43388088f2f04843cb89e490cf1ab42c9869109561eec7e289c9062e0fd41f6802e90c724cc5298db5148120c649189de902702dc0908693044608ec3f1881303be20c2409c863016e20c4090822309563f5c5bd88131ebe2852431c12114ad20c605b81210d26088c11d87e3052b048411180b7052a1a24349823b0d36140c2d88121044602dc349823b06da0f6478887978aae02da14ac0b702421a4c111823b06da067e5288933116e291404584551abe10ac21883d914923484256855101ca05b40cf4223844644f411486930446002409080b706da44f41058e8707b20a5469989e4852b24cc45b8d5f1489088e14a80b70446140c24c8e4902421a4c0cd86ad0f2e0c3c3dd479782422d5405b81210f2e2934418893290af3a2c0978e42906327cc4d6429582421a4c0cd86ad016e088c281829516aa20c4423c30f0f76166c727483182421e5e4b58f5d14410a56349819b149a24cc52585150956207c7ea89e71359088e14a8121824202dc2fc85fb04461e5c2818517182a22142d883ed07ea0db474580fb0f7e090c3ea882988261272404c593045207bc1fa83ed11da250471a824304123d640a147058b261a44255851f0ed6314c1f68a1286db164c1b642238446180411180b70b260db409085fb0f2e108c28b85110e0a219a3fec229124607ba116c22904591f8e0f78d051fce1f761f683111c691e5e09085fb0f2e1a6a382c98d16fa3f5c6af88fc844704842fc8b410bf62f245454121816e048411186c10c260bec32686270c5202fc1cfc5690c05088e09086010242088c1108121044602dc7fa839f0d5a0c3c01b85e58d0236521cfc1210446184c17d87c51e7a0abc870833704c1088e3828121073e02dc1118121016e1ab430985e484471a442048223042a12ac35682fb0d021a4c0c2887910fa33fc033835b0fba0fec3f884d901a635223eecf2b0d222a9434b81351576391a204c2fb0c261a4c15482af04f61f747eb85230ef2325420482668fbb0d6c19b82668f5334cc51047058bf204841cf82fb0c2602dc3498705041642cc2888a0f20422b223bcc5231c95019e3df80668e0b0aa4870825f04c20d6c33dc16902ba33da1cfc1210af6273c05b81930496189c36182b50f1611343d4871a8327273c31383410ef2126c45e809921c2449a090c0b702420e7c0c98e8707ea183c322913d0b261a442558e8b1caa1f1c50983931ba1064e05b839f0242183c89e869300121a041988ffb0d02183c1988e870c8a44f42c986911d16180c3ee8c391caa1f1c0c985690c5219cc3f18dd0873f048474383d9016e164c1b6869300120e7c33d85170a2220244238d5f120119ee7a78121016e3a1c1ec859306da1a4c004867a873f0e7c090467b94ca23146af8946873f02dc89e84ab0a461354307864501f60862090c0b702420e7c0ee81710a06126434884ab0a133a2c7218411098d0e7e09080b706870d0c0b84121816e048428485f905820e7a284c1210bf219ec28481708cf71c9405b439f82e2108c28b84990cf61ff2090c39f024217e424c8f4f0846242433dc5f91332357c5c445098a2e1444431439f816e17e454781710a22155c5074383895a331c2a885630a110d0e28885170bf23f5c43141719e9e04862fc8a8e816f0e0c3008121016e2cca06fc7730d3502de1c1812101be17ec0b8822914de1a244bd80b7045a2ac442b40b78bf608a4867861516e2164c05b83d91abe23ba0b8c12101be17ec53789ff11ee0e0c06f81210bf629bc4bd817113be433c1ec861516e2357c4778f4f0a2e077442b417197922e9a090c383073e08a409081710cf60e7c1c185930cfe16dc4ef90cf07b21ac430a870521aa143c1168dc710520d0c4184705a1b6000c18781f30f2504861cf8383045205c41cf838313be433c1ec861521b63f0c090870521aa143c1a688448e0b0e0c4ef80df065a0cd4478867900aa2b4c03487051231048634983d9024243541a687728cf70e7c1c182290cf60e7c1c189df07b2077c1a38811066a401c602488b9556377c51a467b873e0e0c114839f02e20d1c1c189df219e185486d8fc30cf604861ec86f5065a0cd433c80e500aa295409084cb22c627e2440c0eb00011f265af918321aa10ac21890d918fe2cea0b8c39f070608a41c1850b02e119ee4ef833500aa078408c463d845227121cfc63d0a1e0e0c1cf867b0f9216dc44081dd1089220634987bd101a009c1a184e28c7b19ec31e91308f9327941d7820b13be0f648c588dc8cf719ec06f85fb0a1626e233dc50b0c7b0e0c7a5820b02e10e9e08d8000873f0e7c1c18693074e19ec31e81df1bf118f647b89df219e18541ec850b20ca039431e816d03be250c34981cf004e2964271467b8d2637121d3c39f0a160e0c4f2850b074e082c1d7d1131a6622da1d3c9df07b2462c479439f852a037c2fd83830b2643541ec83db040e3d3c53041718632277a06fc383227a08a434880df0a060e0c89e8e8700ae183c33f888109320fe47e18cfb078a06143c5817109ee403c1d740df870644f41148383227a037c1058f0e81bf0e0c6f78383227a082c74380570d26002430780df073e140c1d3849907f23f0c67d81719d0e0f1434881710f390e9e285869311a2) (ReplayFast.packedGroup 6 0x17cc2fc8bad109e3a6a0c9c49903261a24308817901ce1a4c1f989791d460c4c06fcbeb01bd064e30881790be6039c05b86930f7a29ac18c8f7682f317cc2fc80b7075d038e0c18b0106f6038c2c383b3205e335a090c8410a0605e2073c1210326039c05b82230aae2782073c0e7016e289a073c193024202dc34981cf00120a5415e830516ba164407342bd949a17ac52741cf839e0d440c980b716ba0aee2f58b54852b02dc3908b4e839f0aec182819302420c843078645016e073c46b8ea5162625e47a7883f005e140c0988d33119a44520e7c2bb060a048414a81ce8577064c15d81210642183c32281cf0d0e1a045288933116e29145898979011602940178c6506861b0415e881f01d2000406983831492112c2188c850d710d0e30789790326291452881210c8a292c34d85030a2a207c3df8be5137e0d0c52442bb8642073c34382ba8643073c2f5819302422d3c5268305052b3ecc2528b7a839f064c09080b7149e2d5c4b188d5060a182430781cf16360a54281832101ca03a4696883d166e26fc1a1c43107b2460a14ac193016e3d3c52741cf816e064c3048a4f0d120aea0c9c0b70d2617e42f9819313c2286c00485f90be6286c1a885f3115a24ac0e789ed01160a542118458852b17cc8ce41cf8be626d43448499039d064e2f985fb024202dc14a8a930d12064c34d85171fae21da0c9c0b70be617ec14a8a930bf2301c09081931cb219d45bd4193816e17cc2fd8295121a17e460381211336064c28184230b62357c1f78b8c832717ec2f98295016e064a14ac2950d26002414a834303ba17cc2fc80b7150e11566de886c8687048414a80b70686183c3228a2b0e2211542818979112d115651586450be625e401780ff0eba27041ec8f4f152229744c58a76852b048414a83510be617e405b8557150d0ebe5438bc91d350a5609080b702e2183c14a8499075e28ac32285f30846145c4bc8c65057a1ffc4248d5f10150ebe05b812102e20a547a7860f145619142f988bf12f2319415e88230a2e249a14ac1710be6048405b82950d120aec1d784230a2223e44c48d5f16f10ebe0908171016e3d3c14a42bb8f86048214ac60f0c8a17cc45f8a7f152224fc2888b1312f2249c017882301f63a8452e808b1abe11541ec84311a4229da0b8c5f30bf202dc4c98a8712061a246888e9b02e2108c24c8d5f1705048614a812103ee17bc5b341f7816e2d720cfc61703ed05e609888cc82430a5409080b70d2605e415d819f165617ac0048b288577184c05b86930d8200240cd918505f6199432684970575067e3498009016e1a4c3d2819f0bd631020cfcd0d168505e60908295016e05e459585eb06a22ca20bcc12102f2067a1a8c613124905e63608613016e0bec24c864d092e05e48d5419f8242184c14a80b71e1a17ac17d819f16a50a5605b85fb0be60a545dc850b03250a5609080b70d260ebc14a8350875f184c2f985f90d2a0ebc4928bac8d2b184c2f985f9124a286a1d7c613124a142c2f985f92312240a1a8c6130be617e45d682fb044a07de59682af012a07da14ac0090a1605c20cfd0ff044a2452090c0b7033e04841d78027052a1c1c4f089dd230a17ac30789da852b067c1d78027024202dc14a822308120c145ae85ef16be20947b48b3a852b067c1d7802702421ab405b86c10e1220ec0cf86ad075e009c360870906a20a52304ca4f1b562d321d7c0b7144e048405b83af044610243e88796875f048414a869516660ebc6f2888d0fa2234a14ac121016e0a5488089dc852b048405b84e3033e1ab405b8295004e022436087091d1d0a5609080b72202293c59587d111a904860cf80b70bf217ec2f981210a16108c2888bad12ee2ee45d1867f0c1e12644d18b6d1abe23aa090c5f3016e04848ce41cf9a222842090c0b7024217ec2f981939e9e2a4a090c5f30bf2067c35680b702421b043848192824317cc0cf80b702423d3c53541219e9e009c090419f816e073c0cf82950c1228b44f089dd123e244424c826f13a63a74215843118fe275a304c0b70e0a088c11d830508123d143cb81df0f5217bc4b38b5f0c122ba23d4cb5712c61824573479791aa17bc46c47058d2a1a4c0cd800916660ebe1d7820b226a2b8c1ec858b20ca12fc18e865a89c73d3c1114295833e0a5211dcab30bde2aba111ca4f0bde294a0cfc1cf016e17ec2f9819f0a16108c28b89fb12ee2af45358bb9176e214c24c8b6d1abe23ac30481db15ed073e05b86930446066c38289431bf21ef42718773039e08ec30481db101918261828df2847709bc3498df90f7a0c144688f0d1bae3d142f7859107022cbc304823b10191c1611182959e9e0a52204cb2b0bde2cba14ac0b72202293a11dc61d1871088e05b85f319e2067e2f980b7033e46742f985fb016e3d3c5358a931e96435410583d92269067e2f985f903273d3c5434121a31222fa05bc193033e02dc09086931cb6066c18780370d5a08847fa85e48327067c30080b70242067c52b86930476066c0c98691044610220c9c121033e1a4c11d8613016e066c35685f50326088e10587a8833f048405b8693044608ec0cf8295045220c214ac0b70242088c14a88130f2e1a4c11d88630e0a0c3214ac1210446204c0cf8027016e12ac7eb888b052a2dec516891f220a273214acdd51ae1))) (q (ReplayFast.packedGroup 6 0x18ec1638716806f17cc2f7803701161a74539850b14ad0b060458a1e839f027c3b04037806e209c16085ef011600dc4de877522d900de01b85ef039d00de41380371d3e17bc413808b0b62102453e900d07b2219a204c51114ad00de2f78037039f073c2d840378c8a17bc413808b1fae102408680370d3a140c34344098116209c2f78fd708121a74281886d01ca1a1e69684db07b21a1c43b88bb127629d4218918290db45b44d7889f20462472204c08b104e17bc3228fd70b6221b4204868794b6144452244098a0634b434c86870ca2136c1ec8877117629d4218840890ef14444c58a4890db0394343c69922da1a1c49e46458bde022c34e8a570a2219145bf8a5a8aa7154c4ab48678a46314a01bc10d006d218e1148bfe90332c0440c802e845f0fbc6904037845e00dc68f8aeb07ea250242ac02d05f621e43098e5090a7070c197484f895a26cc66348278bde209c2d885ef0a2e295a424c3931ac5211e2c987ba9083104441fc5330f3920f658483ed039120ee7cf80869063044407f87709033060c0df8818904b1804112861722ba0aa2411c22915c616543078f77187a13cc00145098d2212ac28f85088fef31343fb88a0903f183c514896c903720545ba42b38416353201bcff50566019433b8036838719e40e14455861e1152409c593119920363568d9e8047044c011480b8cd2391a404c51f10351f0633287c0811b030404647ff8d7e32fa3aec02b0eb91f8e2ca8cec8c9f12bc32747c9a16e007479b86ad0d560114023814c84071a3c101455b8366156a19fc01f067d0ba60a082e88f7f05045c042338f7e24e20e4c23303911f0e3608b848f7f250c4b0851112e51ede02a8ad28beb184c2fa47a9848a0bbc12e47a58a663e5a2f2c1150bc90eb607e833b0d5a1e4c1d688e48f2f22cc8a347839e42386c20d8f1c8e2b0abc38a82ac8e4318ec596871585de0a1a22ccc7f23021162388c2270f051c1e25a850086af1a0c2558e8b0ed6040447243398d060ce41ab8ab885070a0c12f47058d5a211a378c4110bcd1a6e341806911c91a561138055066919167758a7c83ef00ac20881f68c1310440f741c3862238d40e189408be7022c49086988a0f0d344a085068bdf022c775443f887e3efa2f5c4af100916c6045869c8aaf091428ac0b10752454a287c2430f25141e60680291009138e2cc8af488b315840c042a18542028222ac34d17ae29c221ac22710a910264968f52875f31941d6c27b1ab90e7e74c813f1c150e0e242863084771cb411d434386761e4a0fac09503e90c660c482bd0a9e19e455d42bd8312154214ac9f704c109ae00f8215130108ee55d8d488447062c38a41fb85fe099c132860505ae0b5473541798392089c10b817883030604259854122a507de25a879c83df19e4189879c839f2a142838a7283930cb419a810f1281066e4b2833282f325944a0832e82e307340e484f882430c3c37a80e7086a1d0a073c30f0dea33141ba40b781720a0405b40df8622350a05bc38f1e69022e34980b701ce037c00381710116185c0ce89711cb23ddc1a686770b2a0f644208d1f01ca38d4204850f0995022e05b80df02e2039c3498007011608b442087fd0812143c271408b81be05c405b879702f217bc4b380df02e202dc0738121163e022c5af82230d26001c114819b15d2441411d800301ca06820cdc17101ce02dc34980df000e3f9c3f18677081207ec3e4412184461a243498007045218546d38a2507de16bc2048f4f1a0204820bcc1f702e302dc06f8693000e039c2fd85f3152605c44b8834d033505c605b80df0bf617cc54980e70d26001c0b8822d033505c62fd80df0be602dc4cd8a930d26001c073890d02f22fd40b88bb90582066e6de887682e317ec06f85f3016e039c349800702e22e34285910e82f317ec2f98171171a213c6af8bb907b207ba0b8c5fb0be62a4c1148da707de465c5dc40df81ce1a0c05b8693032605c406f8179039e00240cd81dd07061ab43498009169a20f45c880890a1e2caa0e7c0df02e202dc07381930d26009c18c826a82f31a4c30889a3001209aa06fc0b701ce05c406f82950c1e25e41148ae30cea165433b8beb02f21a1c7bb81cf1c6a1eda0e7c5950cee13cc1994179949e20f47a7850f0a06393459540df8932039c14a81cf02e202dc34981790d0e08a4571867701bd05e6527817916850a560b880b701ce064c14a82bd06860eb41c1869303360c3c5a6896316362a245958f4f0a06314c745839f0aa6260c14e871c875b0af4349819b07062d345a18b1b0b1e3d7c41e8fd516560f842838a008687039c0b88693033602dc15e849906860e0e2f58e8e86872d0c7af883d1faa05e66ed8b2a82e302dc073819302e205e418cc60f045225b45718677145105e62fc80b70be6039c0c98a8702e205e40ee84548327184c3e2822105f61bc4157826104be0d3419b41718326039c18c81710c1e19144bc8e351d150c660c980e702f208a43078ff51ddd073e30883ef1a2e44d40808e3e832717cc07380b70326183c1148f7715c60f6433b8beb0632073a190c08b11010c66285851710a5073e34d90d50759064e0e781930be617e405b8bad1206264c5c183db1706460c2158c7f179d073e05b81cf01ce08a457186770d262fac3b985f31e9e29ac4278a7e839f) (q (ReplayFast.packedGroup 6 0x201c2b4879d091a27bc3d480be84372b4c026889f0be629a43d98af1017602ac2ae849c816b1d04364821b065e19b405a86bd0d4902d6007821b065e0c0c3a083e5016a1a5210dc00f0386227c3a0839304360f945c58a0d0fbb1a0c4038f9709f220145728c548fab2efc6eb8ac08ecb3c6c70c84271e450f960de83e48e9700dc4f447418b0a1b22370c9e90b8e3bea2fdc5fb0bf221c20e1c717038617ae553832e83871c5c08085eb09a6070c3a0842d0dc2205a3a0c7dd199517ae33c85ea83870fa40e147178a3e1b22370d06b1ccd182633686088d93003c0f54695806e1fac407882d1bae21fa31fc6730d0623022eecdc90a65174e34784c68b570c3477b4567952a17b4568455781720c0223dc18f1a9110d653490af06ed103e1808b468693063401743479e720b5482542a1835211ba0f7c61f1815072685786871c1e1402078c2cb0faa1a44073c5570309012640588d6801f0124007834703c22332024c3470091018e38b82a68093018c02481db119a003a031c00f1f5623341a483348093003c031804901ce0cbc33c866d1eda3e447c784fc81cf003c3ac815f028a3db47bd84f880c722d4007c06303be0d1c031800f0ce618fc19781131f3a14cc2d5400f957e003c3518063068e003c0e4883d03a2076c1f2853304523f9c682888d0cda201c0f781a3091a460407840b780561a4442040a3859a05841d48dce801f018c1a380b701461b0c1dd80270d0e003c833864c8147018c1a380a3065e044c7ce84a11f0a120442740a380c6076c189866d0cf20d1c0738f9d0145039e031834716121fe425140b785fe039c15080b700c60d1c197810f01fa18fc34181791c6e3e743b9853312b902de07382a1016d0b864db8e98816f0c4c3368063068e3e640ed80b68543018c1a38113161235e419786950ff20fec1e382f306260a843b2814c81cf0bfc1a38063065a19b44618811066a03f47cc80b78cda19e4051cf6d107d018e1a380e70ce60cb4114834700c61b140738673065a214c05180e7068e018c6ec80b70d563eec337866705e645dc2e485dd000d039e1708063068e103c0f081d907ca039c19786790cda0c4c18888390d8a0d1c376841110d9039e031840f05c2014c1a381e10d8a07641f28217059621b434880e6881f10d41a38063065e0bcc17083130dda19b433c81e103b202fc1f2840f107110d61798063085a076405f85670e82161427c42e180c60d1c170832d0cda19e419a86c508f610b4073c0e710710e6e6eb8369932e17dc4d242e185e60d1c19a832d00c619b433c842d03b220e405f841311d5018e1a382df00c502de17f86c91cc9028e03686e10d9209240514063868e3e741cd8063016d0a5e1b48a9881cf1a0c13380530652085c46b85d304c902de7b6839b11da02dc361861117c60d1c73281bf052e29c419786790cda0c4c41f80e711b10a5e42784951f45039e343856e816f23b4449839b068e10d4197832d1fce014c10b8007113a141c46d80b704ca1d2c2e780bd031a3e8c46c40b7868e10d4196832f00a63f9c003889d0a0e085c1658d5105e60a5c07380b70f1210ca14bc2f30cd2001c1a38b25052e23240188d0907ae0f6441380e50a060b8470388a091b70d1c1cd88ed112610d4196832f00a63f9c003889d042e0b2c7bd8148913b14cc3b98f12886b0d1c33c866d06260c3c41f84350a0e063446d874b017202f444e48db8cda19e446d8229000e0d1c7bd803109ee140c17085c71e2d236e1a388ef11b5224e1a3889305fe39946f181bf2092099244ec56f11b1224e4768347113a085c11388f1065e253444948f18d221a0c19482cb11ca03e429984c6913b1a441a38335065a19e444e48ef85e623aa476cad70736018c322439b8736128a469c9ef082a234c27d414982921402475c32d04c60c4412348db868e099a44ecf8b113905260a484f687370bfc1cd48d9909e0cbc33c866d2111213e2168f8b09f10e6e361834707360eec42786870935213e538815b085a1b9e4cf893109f10e6e3618347077606fc44c86e707350f9621683e5026d1b9e1a38de303f516ae65c87730dcd116600183330cda11646c343b19f761e7401583b0889716ac015844a90871344310432191b62c845988843064225a2070c0e11c3e40a442748d795ca38dc01740f5819203d436b45598ab223564be850d101d234e05d87b291a300ac1fe48cd8fd222d23fcc1130ff1231630683ba9183192413340b7861e1c7405b829c917f166c2f0820905a60e0a413c8271e2522ee82e80dc8ec31a541e387609107220c2fb88728ec325043b0413f9d9604fc74948b9917216fc2e18f0a91733b1c2de8ed0916f12746728741090a178245acfab066922b602a83fc86930d24361825702ae07841dd8a7103aa18345d780bd073511ee196831108f50da64898ad906d22f7a450c4cb177d227e01580210231226605c81e4911b18541f58d309117171c0b08f40910b25f48088996910300d4019800090ef37ac5b3486d84ca10f41dd447b88f60eea429c6c90775213e70f8e20904f3c2470947f987d2214a0e1c1c310091ede1f784a28ec338d4197469da12a266a343c0bd209d19167d784a08be71edc19a45ef87be131432a85a08afb15f41f7861515d6157402789c10ff20272204c4ad109e0f1c2a842c7965a) (ReplayFast.packedGroup 6 0x2b0c54a83df0ace3fda051c877014a169c2f7820b0a06028a0f7c1ef182108461108720838f2b447fb8a94831b00f40c241498cda354a05bc5e906cd028e19a88110ba500f60078393003600f4051806d031a05e40a480b6831b267c01e40b788220582051c3cd02f100f60078393007a028c03680b7029318443218dfe820b132c80084c4816f006c05b81610d1a05840bc84850b323efa05bc00f0726028c036801b007a1b1c6ff8161029211b405b8d53020a19e43368677062605342a584911f7d02de00d803d0ff205e41e480b68293006c2718178814700f405181491446199c7ee41498036003c01e8179006e00b40ac80a30f8a27a41c984dd1dbd028e00d800f02f2110c015848b0c62058405882d701460524346830a8293003c36387671bfd028e2328a9b029900f601e8dc9014502d65658b0307022a12051c03d0d46028c00d80b502f2138c0b040b59fb20fda01ec01b007a08b46a980a3016a19dc33c810987ae05e205acfd707ed00f6007801b016a128c65c8773001200f41fb88cd01c102d600d8179016a08844618532816b008400d800f0a66044c40a832f07ca43d43368501038e07a2051c48b093500f61c985aa803700f418786ad0d0602d422a801b07a20f3c051802b188e003c09080b908f613bc2a5406396ba0aec5b4401b814600f405a845500560c3c0078063003502965e291371781018e2938c7f014a11ea00dc03d016a1c4453884550146018c0728fd3188e006c334868f15ea0f643f780371309029655d886e8147018c01e80b508aa00ac623830f001e110c09080b908f5006e538802d05960c3c35686830f421dfc0a4801b0d7218447bd4063814602d401e84550056003c03183cd061e31fc0eb847a80c702d401e88631fa60fdc22a8a71061e003c0848063028a00ac84584f915ea2aec1de8d4880c700f405a8455005a0c3c62380a50146018c2e786ad0d06125c617826480c7003c03185e1048a0482084c0b50a4e028a052c0b5007a1154015830f001e339424e847b08fe120c5f940a3814600f453880b5028a057c37340a3807a02d422a802d061e128c79885cf001e311c13282f50241018e3148120807b02946a886771cb202d40528d510cda12dc0528d510ce6003c1c98683021200f4109803713d2018c2e38161000e3c92031c0b5014a088434181091aa219cc01e82130e22141c1888527030a186433c815901460aa201ec0a5044200f417d8613233d00f60528fc101ca02d41108c33001e0e4c1fb8b25021a00dc07c803d000e171c0b08f2e807b3544188866d0ce619e4110871102721a0c18d85b700c600f475e4063a33e08440c68062842302f4055403d85120bbc04f82871cbe3b9401e81f104221c6436890410db62f7461b8ed304a238520c6cc9504cd04260528fc1016a08846a883110cda19e43888109031a09dc17d87c521c20a1c12e80b902be05144254277814a35443398109001e1b1c53d41cf800e2b72086cad115860d241da4109816a02941108d5106221c440e784a281f31a541ed8bb2814b02d407c80a51ab239bc05280f90932003c05a80f9021a0a5c1fb8b25001e00dc4f480b50e2203e408683930d2a141c01682851dca00dc26e40a5816a1c44052810904522234283410981f202d46ac800f016a00dc07c89e90212043401b89e9164a09dc1058c291cee43742fb8bc484ef0cd419680e5060618fc1ef84c90caa168413b839b115d029605a80f9021a003c1c980a50d4608a419a832d0cda19dc1888037050a27a421f81610b8e1374773443f93be13cc1e28de7090a3efa052c0f9016a356400780a5052f2b4401b8108814b02d407c810d052e0294354803718522f1c0038a8117310d264f4850b1585029614b80b50e22029407c810d001e1c0401b89e907262c941fb86951cbe0d24105840f8b4e36ec13b43499af61a0c19a832d1d7a039433c83030cda36bc31f8ee509920a3c32a83690b410436296810d0bd50a5e05a852701f303e414b8c1c861716647dd843e85db099c1768262852f03e429480b4846700dc6114109959e2a34607830b0d0903e607c82270452085c105800f0be602d4592803713d20424119818d831a3032119c297182e43745e34109801e3bc207cc40f065a0c4433b8303016a0cd408480f901ca003c2f983930bf62b8c592803713d20a1431f823306920a5c34287ef076908ce1fb80a507b63af472f8f1b04663b921edc3db07be2e1a34ac3dd07be2dca2fdc32d06220c0c05a8335021217cc01b85fb0946223460645fb801e27a42fd4233851e08ca342cacf1bae265a31fc7d512f9103e19680b5066a057c31f80b5066a057c19683110cda19e408480f9001e1a1425183490c7a2234207903702911a162f9832d006e003c4f483030bf72c946158c29182e17dc44290110fa917ce39280b4873f0e7c77b440f8be615bc05e840e8be702e420740b5919a02d210dc5fb110502d605a830f14e210d437a82270d5a003c10d85f30232227c0698d4915761f722f9c0b50dea085c1878d51001e17cc09082f5038517ce05a8a7102021bd410b830f0d92086c1138c6509a638d43b08bcb001e339463f847a843702d41878a710dea089c6a887170232034c3a141c384ca3cac2e740b58d92070c3a080b51aa208847e086850cf219b4189889f0436))))) (q (q (q (ReplayFast.packedGroup 6 0x6c1a7803d000e0d34007803702c203ac2e380f11c6209643ac800281e3003c01e801b069e03ac18786ad069a00dc5b485c702c2001c34180f11e5e043c0e1811500063a341108743110e0716534813b1d55045626881c6821f107c7b88f3a81e300dc2e38161084a106c0e18f3b160a3152034cd3f18aa31fc13b403d8212006c1a68683007a0cdc12c80690eb2000c0d5833303a6324433c86730cda0c4c0ca845905da37c2073c33b028501a6007801b069a00f412c825300d20ccc45380b103c501a600d8739007b042400d834d0d0600f408a8069044203c400183330cf219cc33682c70a120fda034c109007a36fc0788115007a006c1a7800f006e07144f483930b9601a4348833880d31a0c084803d022a03c4007801b069e071401b89e90726172c1fb834d0cf219b4189810f039e250403480e70f15073e028814d0b0e118463f410f862619b430483fd0b7201445348df1029903c608a803d00360d341958113021e03f4456833f01e1045601e801b069e003c341811504420824001833307262c9433c86730cda00dc16389e91052073a104c115044200f400d834f001e1a0c193810f006e08b41c98b2513d2172c19d81cf09021e4c1218209205a050a116c01b007a0454110810f064e1a0c1d64115807a206c084801b069a0d3c0078037022a07141c98b2513d20b2c142830a838b003c34186ad061e000c10b82270e8620640c18e36822b00f400780371036006c1a6834f0d060c9c08780fd022a0e4c59289e90b960b2c0e782850eca137c4724115807a043c00d83270656003c34186ad067604542878260822b318c4878300807b006c0e28bb1045a0884156803d00061f04199403d803607145d8822d055a088401e8ff5006e0d3c0078327022a133c14b839313d20a6c2e5869a855b08841568fe508ce093c17788b68537438413088bf05361c5214bc03d00360c9c08486ad06ad08b60e28037007a042400d834d069e003c3488e8b0a3e12ac3b584c706560c9c080822c852702f40528890845b08b41c989e90b960d5a116c3c5001e1a0c35682bb058a0a4c104827d0602098210dc24304c108461be813b184d07160848957007b00dc00d834d069e003c0e2821b07ee2ec4233803d04420cfc38a403d9b960f6401e82110459086e00781c50726006c1a7834d006e372c01e810904360a5c185c5850ec90a1646a850d17662f0c3698af8842308441b4421b84360a1478e42cb84360b2a0e2c10900360d340078683061e071400182170442089c3a18a690d5a235c2c2830a842308446098db5160d0c2e5c58f96838b0c3c007801b069e0d346e581090d06227c0e38691038a0c2c2c186a704ba3394753837718fe0a72185c691086a0d7c44f86ad01c237c4209844d06160ddc719829d009a320c672430b84ba02ac6418f7d009a3e5c3c941c586be1ab438e80d3061631c430d845d18fe11ec05c81c511210c2e21a8df104e508462fb821085db31c42bc845d0a950b2e43f8873050a403214bc50d178d0a1643983df10b10976052849c8213006c1a78109001e0a1407541c3806e222a084c01b069a003c084825904a61ce419988a7016207a20c0c7390005042600d834f02120b2c01b81c3064e2c9460b90d1030209720e1c00f0726006c1a7803713d2172c59287bb0b16166c2cc8e350666082c11082970386168a165c30f0d5a042400d834f0596140c3dd859b0b3200dc71a800304160bb486883d9081d0bb62bb8bee85971c1408442bb9c6a3cca084c01b069e003c1a6828507262c9401b8c1713d230ac2fb8108850b006c1a7834d0946003c36386830e2607aa13bc02b08f509761ec8239806e08b660b900d185108461d18b14839f073c3c141ef8a5e1cba0e7c1cf1c2a108478c41cf884e106470b41c7913e22b2086c037135200dc6148ae1162e441455040eb82c200dc1c980ea807b2134561803d0219070e2fc81818bee30aa0bccacf04de265a090cf5708dd042629987731e4503ae4f481ce807b03ac3f5401b801e1a0c00d803d030204243e18121061e1bd417a821703ba23340e14109807a060424c800f007a37640848229164a006c01b89e91b7e0e4c1fb80f91de50526050814c8213006c01e81810d820cb433987090cda1a0c109867903ba0524225832d0cf20c4433b88c307ee071c084841102f106060c0830f14e2006c00788e30079060601e8dd903020584007803707261b820e3c8cd05d9063605e8d3522b5060600d8181065a354c1978217044e03f40bc80f1882203c20c0c03d0036077400d81790d2219e4189818508221e2c16b8514829331fc2b08179079a24640c0403d807a0c3c00d8d51004d029605e8aac814712d48ab403d803605e400d80a3014a0024592803d006e05241ec8185182e3fe461140a59fba02943368c088293003c01b839316122bfc0528b2513d2305c0c28bc707be308c2f68f1c814b1cbc7ee81490bb9028e01e800f0726006c2518037031a1f8c05283d90ff20f141e481c7039e09740f78877014617dc2f68c20838f2a5456881c70bda0c320f7c1ef1829029601e84a3003608b40c6800f07261f8c0528c1503de3bea052cb09005a084411c800f072609dc43b80a507be3c7477285ed0bee1a7460c4277801e09761c98efa845b006c58484a30fc60634007830d15a2) (ReplayFast.packedGroup 6 0x47a1edcec507af109c76743d19bea3b1c1dec4211d9d0ed62148ece875f1394749410f821e2b8a1d6ccb319621ae2140ce2d05021ffc0b0814887530e041d143a58bbe178c247902c87371fdc41a88cf01d22752193c13b02290c4609c8114829b0534193809b0c2e08940ce83110e2a03dc83d432787d6165465b414d8136185c33f832700060e6c015802107d617144448f7f0b0a0f4c356903902990e6e193809b0c2e19fc2498f7f207e2832193c39b064e0caa1cdc009066a20821bec42b08a50da658886b886cf09e4155435f806e20021abc3c108a20b94372808e859702ec24d879119c9084626683fc807b0844165803c869f00dc54e434d8ee2081a1a4c6bd0a610d0e25585210d1e1f3426a83ed11a6131a140c3550af508c61ac8280843b08c410e802e86772204038401b9a5a135426d84b100350ce6332837a866b19bc72c40b78c3e02da199c4ab07da0fd4509415d841e0572194c39300d90a5643e8d4882bb000c4dd40eb99ee03940018a1702ba23fc075820b0529057619984ab09a60f640398bef03c6000c50b815d06522b7c8068bfa81d7065c075429586460c1454140eb8956000c50b84d307b201cc5f780eb02bb263c1078dbb17f503ae2558db700060ccc67b811703c600bc26983d900e62fbc30c8bfb201a2b7c07582fb050a090c14a815d04bd0cce0018a1719ee03ec07f886911fe3aa4541432985f621e459640a38c4a3674633832901450a9601a8cae82130a94084432d803a2342195c54309410a0e7fd8282864f0be41128b2c864300a400e8234862b3b1c23c8ecc862712d457a8501091215ba188c19d005e08c4512430d8a3e01ca185c60f12f20fcc3f1802e85db08d460f8a08859b04042f241218242128a165c00112b20a4473a42c5913603a4407412f825e193a15dc2ff16ed0ab608885b909b10a6e2f685ee852f25ac10789e485272e641f08bc6850b215401742818a5e1c02075c0eb169108b6107822c804b09ec0124277817202ec319423d9cee28b211dc64b04cd08be0c1837a845b40542d1422999d6273a113c98319be0012110c38f071a1dba10bcf5d12a508268068bfc8403000c4f241f38a3e215a031c69300c617e473d40a38cfa028a0f7c35903dd078e2578bca839f1aac7dd888e838f000c10041c58c9e36220e1c2cd1af9069e001894a83371b0c406419387c20f74599418d94aa3c7a095c12b0ff506064098ae282f3076405f417185f22092071c87d112e319401784d101c5052617c836480cb01944188928822b1d8c61b410f8cee16542cb819a821b1b0469e410985b643d2081c22f0af9006e00d814c81fb03e41d240f182f2303a075c5ed17ed01267f7855c807b2564736401b80a20522001c01b069e000c01b803d0386012413487c509b9039e01b8b1680932b847a38aa08007012401e800303250126187803d0092039c114881e81cf01240138dbf00360d3c01e8049004e1a0c35680df18be0d3401b8315178d037e01b8c1680d335240b883768093000c187803d0036003c02480690452183c4bc80e680d3006c01e80490006003c1a6830f069e03ac61e80df04160cac10b8d23022a01a4745803706420fdc07080f90a0600dc5e38105182d037e01e8c3d00060c3c00d834d001e039c06f898312ad03ae00d834f006e0d345b48037110e3bb460140e78b9e0a4c08a8e94809309640c04003861e1ab401e86830092039c11081f5038a0d0c00140e7809200f434189a30c82003c18780eb0092006c073832b0f16043a073c0e70005012601e830f0d5a006c1a68683009203c411082fb0c260abc0018337009a09842eb823d0ba20ebc5d440f1801e0c3c01e80490c521e5c00d834d0d5a33141408fcd0f76037a024c00f007a006c1a6830f02121ab434180f104420bec30987c5038a000c1578279066e01341388261154a2aec02440f1861e1ab407e835700360d3c0078037007a03f461e8823061e03ac078834d0d061a440a18c7f0cea166c081810d0a06045414e847b00060074505820b064203e401b8bc7020a1e8c5e9411581720a04459410d861e003c075801b069a04245c589aa81fb03f400d834f001e0c3c07580370d5a1e2c0a184ab108e162c2cd8e350006082c26c83d90b4a305a07ec00f00360d341a7803d061e03ac0848533061e1a0c3488ad50f16050c4d586750b362aec081842f0ade062c376802f0006011c13040f1807a1784007801b069a0c3c084834f23023eec0a183cd187a166c11d87a514be0aea01ec01b069e00dc615800f00360d3c01b80f1007a08a40868617022903c607881c3006e006c1a780fd0b8e308c0c68c2881fb00f4114800301fa1ff40f9830f0d5a1a0c0d389de81e3070c00d834f006e30a407885c7184606362c88e031352450c0c641c584f60632078c03d0452000c187801b069a003c31e859313be180431080eb1fea03c40a141c3801e00dc00d834f162d069e71b89f4831b0884001830f001e1e5c1bd82ef070a0a9c0d38270822b2b8458b8e631541043e0018227042e0c3c00786ed1602060c8a2410994d223d2078c18d016245dc1d48ce308f503ae12281ff0f2d00f600d834d069e003c01e8007006e058407585c7061e03c40018e8d04b208843a18887038a38c2078c00f007a006c1a780eb061e03c4471810881e3)) (q (ReplayFast.packedGroup 6 0x16c2b8800b0d9a1c2c7d387230dbe146425e805d1bea055c1f9405d807e016c0058d150f1a395c2c48fef04e229ec76b404d80ba050476681b7007e31e4066810904e6351408c81571bea016c0f0835d0a6a06ec09f8ec70016344c68a84810b1234ac158804d0fca395c3c680c10db2306c76483cd0aca111a026c2b100b615c4005804d00a6395c759807d0f1a030436c872720b211f46b982a31da1047e0238957023d05062bf805a8233046c08c80530de904fe201805b027e15fc18a413f82123b2c0668ec5082e016c2b8800b158e1d4c38780370a3903360848ecb007e002c0668ec71762395c6708ec91f56065208ec13f1d95043e00188e6819b043c6fa80551eca0514066803f023a016c6898d15028220242338f7c821f043c72b80cd00aa042401f800b1a2634540358f710d2204742678141089e37f408a8289034e098a0a0c48100aa016c68a87a716ca1272087c03f1761033601f80a31762395a051c0d11d26034c75681af018e0424765800b02523e9c36f8fab1bea0ed43c6403f807e06a472b408d9d7e0234760403f807e3b140cb805b03463ab4051800b035e15fc76686cd0e0640f406685350a763d8c764403f807e03047d58df4807f00fc76581098b0a016a01fc0a300b600fc0cb810f0ea61bac084808f1d8e113c22891811d91043e0058fa70d9a068c7564109972e15fc76640f78f1a030462540759bea002c03a4015a06a415c20280150251028e2168e9280b7043c02d80f702b6028c76282371bea00e46898d1502f63b1c0a086d9206a2b1c5c98471062a3b2424d81090ac905060058d15028105ee24085dd0941043e07b8237021d057e88c8ece821f37d405183da81ef039402d8c1d1d96000c6fc8e970f79028e0bd805b050e057c07b83f7014614a425180090239028e02d828702be03dc27983cb07ee05ec6898d1510862c64299868f0146043c251415f82be0fd207bc0f71d8e002c6fa846908b6395c764813b877a04ea143c0f71d8e3b2c7d58df5050e002c234845b1cae04f4764428781ee3b1c02d800b09e60f1c764813d0eda395a0bdc0f700b6035c068817b1d9613f434787ee82f7016c1968f8b1a263454294868f0eb218942d4826281ef015402d8d131a2a1e6c1e283f9089e0a8475680f7023a00a406380d501a23a4c0bd859315c905ee0d783c5001634fc20a89ef12923b2405e84711d9a1b3429d8703207a42440bd843b06ba0a1c7f4411d800636a207bc05b00aa1e6c1e28d131a2a047407b85a90c4a12047d640f781ee1d64131411d80b6015408e879a8543016c02a879b01a604761e283f90c2a3c5462a405b8016016c08e899f126244b411b8feb0a46211213fc6530a35047602d899f09a2128c24d84851d9e1cbc2f088b90116308a02dcd1500b6047462984671991065609e8df4823b016c22784bd0016345411b84d11bea3b1401c8523023a3b1c7f58ba10e3e1b8c0a0c78d00e2395c0628c6b1d8104762408b9b0941016e02d815b00b6219c765805b08d2116c7648157023904fe20e8ece823b395c0058d131a2a37d408e8ec7027b107c09dc3c308e641f43c6411d890243ea02dc00b00b6134422d8ecb1d920424267854b1d9a09cc756853b10ba20dc288885f05723e9419541098f3e1b0c7c2405b8eb21ad46898d1521f611fc1508fae8017016c6fa800b1d9604fc0a083e48017016c6fa81390b0a04240f281bf03d622640058e571a2634543f888c9089e18440578c5921923b0408e85390fbe0a34759827f1d7d047609c85850212079468981eb1a2a016c6fa81bd1d2604ec739800f11921fc43088c591d82046c2688ec50dd21b7464b8ece8213065c2c2805b0272344c68a810903463ab408e8ec52136002c72b805b1bea00cc0608f7b09423b3423f8356823b000c2c284d10abe04747c585dd0c2a352c19541098b0a016c6fa8d131a2a39cc09d8e93025a042424d84a10c2233a2084c05b1bea002c72b80330182120423f8ec71d920ef416740d98b0a383409e80d90355016e00581391a260bac02d82370b0a3e3c3f4801d0212383409ec585027a0cac7bd84a11192128c35f847f03561c4c6468194827b17747ee866b09b104262c281e503d6232415f8e0c80b704e4175813d00b6136c02380030211016e09e805b1d9604e43ac8e7300060e6c28b8dd9100104f602d8ecb0272074c19e8e73027a3a4c7b2801d026d0cf609c875880b704e402d87591ce50a8e1698ebe8213046c08b80d709a5016e09c80e51d9604f47498f91001629a40d5400b8272002c19b8df48017042422f8ec908d6113c02d81a51d5a06a473980cb032e344c68a813b02823a4c765812d087e13945a28c591d9a3b0c76084750a760adc062800a8213042402d81a91ce6344c68a833d1bea050401a8ecb0e9a3b1c24d84a308fe12143248ec91da23b3c76085bd0eb5042602d81a91ce606946898d150b0a16241ca8f7f1d9604240a08df5008a0a8c12f405b82720cf46fa805b03ca1614765813f0282103c739405b867a37d402d8bb11d8a04e468a81ad037607040df81bd1d5a3b347618e9300fe04ec7398c6b0eda3b04227845f018a0adc76483c108ea420c172443f83661394766440f809a06a43ec800f1f6d0fd60258aa904ae1a5a1f9c00302350d5e1ab8ec887cb10b4739411f8006) (q (ReplayFast.packedGroup 6 0xac7398035009a3b24763800b06c100ee00a8ec7009a3b240158e73001600ec2b885850afe3b2c7668043029637d409e841f1cae2e4c5d887531d8a1c3c6c74043837a0134764802b1ce6002c09b8a6919ee31fc06d8ead065e14ec095403b802a06f40268ec91d8e00ac739800b1f2207946fa814f1d9604f420f8e5717262ec43a98ec50e1e130c01b851a802b010c00a802b1ce63a4c064804d1d923b1c1e1847300c2020c0388b9300ea1c0c8488bd90f2a10e429a80451d9a14ec756807d032e069472b803b011e030c04986cb1d820a240f6826d0fae3afa03ec1bb031e00747c7811c808b3b1c0268ec9078611cc749801500e2103403a870321221e5429a8bd9207a16dc02181c100fa34ec75f808d17160e4476180451d5a063c29f8190808b16dc0158e7300160d8c6bf8e57008a02742bd8160811b070469d8ebf005639cc064819701223ab4587808d1d86077c70e4091832e00ac73981a50b76395c760803b0186023a046c1c11a763afc0158e730192002c3c08b0f06ba1ec4761407d9d8e013476483c308e63a4c00a8071019a103203ac04d1d923b1c749801500e20f0c239840d005639cc064800b01e628bc7668ec3147e0332038c02b1ce603240268ec9078611cc005874f0ea642447d3843901e61b345178ecd1d5a3b0c51f8c7d1fd1010e7498ec7009a3b240158e73001637d401a83d100ea2e4a00ac02b1ce63a4c0268ec91d8e11cc005844f00e23b142288e57002a37d47f58043158e01d63a987571f4e1b8c58686d6802b00ac73980c9009a3b24239800b008a32543e78f8f032e3ab476581af082e254400a86fa80e3113c76380711cae01d46fa86f309f201ee2bf893080eb0134764800b027501c6749844f009a3b247638473005639cc0058d131a2a2ec40d28ead035e01d4760807b1bea00d406280711d96161484d84a280e3107c03880150db101ee379873104bd01d602887d30c923dfc251405d89020174048899e80bb11ac05580a080b710a42108ecb09d23b1a026c04d00b6395c23f845f20a9016e02d804d005601740b2847f0b0a1284037d0d10bb90176042805b1d8a01340058df5018201742708ecd007e3e9c36f815e80bb37d402d8ec5009a00ac739800b1d8e3fac19d86d9206a415c56380ad062a1b5c1d7405b81a60136015805d1cae016c022804d00de3b1423180d680df01bc0cb804d079a121c03a8ead00fa3b340d9802b1ce6032c02e8e571d96002c4a886fb00f605dc29a845f088901be02e8e5700b60114037404d80ba395c02d8045009a01be22f809e809b01f47668ecb1d8e00ac73980751d5a032c02e8e570016065c02680d51d89016e03e8ecd00ea3ab402e8e571d9610ac6898d151bea01bc0628ec108fe117c0848ec7083e02340cb805b0c92127a046c02b1ce6002c5d880371d8a130c13f8b9680fb017472b845f00fa00848af407d80fa3b14244802b1ce601d475680cb00ba395c765800b013e065c4a886fb00f611243ae853502ee029c0d787bf1d260e246fa407d80ba035472b407580ba395c22f847f171e01740d28e5680bb3b2c0158e73001601d46fa80c100fa3b1c20f878d01ea3ab40cc82e9011a017476240f580ea37d40058ecb00fa3b1c20f878d0dbe1c3c36d870d0db240d4215811f1d9a00ac73985471ec63b1426183bf1952146c6ee83e680eb01d403ec0f71f7501d601580751d8e3b2c07a8e93082e01f476740f59d9600ac739800b02963d940258ec509b63ac203ecec7077e00ac73984c300c200ec03e800b0192043c76681c10232411465480ad117203d451c8d3b06123afc0f8831e8233130c3a9870f0aea1462087c7851f522e5a07bc02b1ce63b2c68a8d1301ee116c76284c308ba0f342438fad1a7e043c4bf81191efe128208fcdf5018201ba08cc02b1ce63b2c76284c319ee126437b8773006e2cc4212814b1be9043e29a802b1ce6002c27885471d263ab40d7874881ef0f342438f8101ee1272084cd1308be3e041e684870fea03de24d9085021901be7648ecb1bea11fc037849b08fe00ac73980350016344c68a844f08be116c22e8e571d8a109403880f70db2065c0cc873d20ae3ab43c28d2b21423a4c158839d168a3224761835d03720e1a037c5711d9600ac7398df5006a002c03786df0e1e33846c98ec481af0f1c7138f80807f00ac739800b09d200fa06ac0d5005633dc69b40d588c6401469b82270a4200243fa40d388fe116c82a40cd91723b3a051c07d005639cc00580c9036e36041588d2a811b00ac739819901961b6436d807b17b205dc0158e73033206cc0d88ecd1d86122466b8cb5011901d676283c7009638a202ec5351ec5016e0158e73019611e4005855b0a6a3d8c762804d972e087c4a8403f973a3a4a01cc53b0ebd00ae09f8ec7090200ac74980d1019a00fc02d8d131a2a01347d6895709da373401c404d827e3b1c0668109007e0f3c269810e80731cec131402b819a3b14005804d01a63ab402e802b1bea00e451d80748057016c084804d01ae00fc02e80d5005600740148123027e3b1c6898d1509023d9c7d680a31bb2235c6378ecf09f6395c75c808b16c2164c7f485691fde09c404b8279164901760668ec502123b2c2118ece809b033476281091d9600fc02d804d084a047c6fa404d809a3ab40848ecb007e) (ReplayFast.packedGroup 6 0x38bc26c4025804a009a022c253008a094436183bb05aa06fc2bd80bf092e3ebc0ba8686808b03ac7d582530006093437e8045048a0bac4ef84db01b6077c1af8e7f1ce239f4740859f08462d5206dc645174a074405f8175066e3d940d5801d0f122cf2022c109049a03ac07a803704a2094c0018fab048603746fb86fd01ee036c1af80451cf239fc73882910ed103de07582431f56094c00186fd0d8a03dc086cc9d193e1ae207ac24d04a2094c0018fab01d6090c06e861b05d6277a06ec0f501ba04260ef84a281bb1bf48cf8c9501ba0a9c06d8cd706be39e42428e830c6e28c474b834e81eb1bf474080f501ef036c1af40f59e261bf40ef80db0ee503ce34881f681d703ac00f8f6481d70944129824d0dfa10f41dd80dd140a1b147b2804b0b6a02ac4ae40db89b6012c6c640d988660dda06bc3f707fa01440b940d5895a348439a855081a725a42f68996819b12ac26340cb8006272a064cff7182d0126001835a808f011c097810307de0122047c08f1e0d031e1e482108187164c70840ad8bb6071a055c8a90ee5029e0ea8cee81470bc41b340a18b0a0caa04fc2fd126902766d2841b1b2d0266407892f01da25f2046c08d1289024e3618cc8811f011c41d401b82ea006a03eccdb203501c617587e90b6901be4f4806e809f183c24c8b6f0c1e19fc3608f7f009e42d4447864c80df3bdc77a841f1c1501862ca85b280bb44d41758266809f19fc307810d0d82126424b8368808f011c03086bb0006017436080270126184401b807100de0c64237864b154a42f4027826103fe0b5403e837480df0184360807100ba023c0238003004e0c2c04380210e5a1aec361801f0e3a0c0c215809906fe0de41348037182e32ec0374099806e25d2038c00300e1011e00180610126348436186bb00e2042c0238b3506b608ea038c0610d82024c02e80270c2201c400b40938126018436083e907e2000c43e89a715760174047802f0d761acc355864b154a090404c826104be19ec7204099806e15540fe809e8127018435d80030d821acc3558ce10632024c00f8649154a38f412280370b9e01f633c807d0aaa241a049c0610d820174047830b0d760ff401680370139023e014822280e3018436180870ada110c396829480c30174308806100e21aac0c386b90cca1d0a038c0990126018402e86ab0c2237fc047803b0e5a01c40fc8a06812702642aa805d011e018435586111bfe00ec24c80930d0212b45f682ed03fa1a3c01b809f8aea03aa04cc06100ba1aac3088dff011e00ec04389a70127184453c899d08dd023e355870880eb1ae4332837480c301d403082f506322a92030c05d0c22018404780750932193404980991bd22a940c582d704be098439c90bd08de012c720835902d200dc696833f013b01f42aa818c813306248cd82bc812728fc16c854f03122a92047c1870672268a046c15d151901f660187ef0ae501d603086ab0c2237fc043854700e30ce435c406f922628b47a28bbe80c31844030806f0d56151c35c8683010d01be02e861100de281c13e856d154901be355860a80c3184435586b90cc6152c15e849519aa34ec308864c80bb01c430886ab00c21ae418c805d00de0bec332861106ea28fc326406180e20c643598061013201d40c5807d011a329c1c2808f0fc60872047c6b300e2018418c805d011a02fc04d809900ea15140c586ab011e2394314818510f9023e001807d0d6601c40308319011a329c1c2809900ea062c3558a2310f2026c6538385042a0244360820b011d02463bc812e811f265401b8c23182e2f1c14d8b68811b01c4647407d80e20c6413c8c8f017d01d62a886791cc212ea038c05d0c221aac2a3844100ea01c435c40758cca2aec1bb8cd106f501c617d80710886184443c82af068a026413d802e80e301742a3831715760dec037c2791549017602e8a5f0a96198c25c806101320a12030c3190c221aac324836715490176001808680b7183c452404d9f5e4152022c801074d00fe33f822a807700b40108234807318d42514035866a3ad2015c60505ae102a00ac4070479002e01d8df500723b141eb80451d9a00ac739803b1bea00d400a800b009a09d401f404d80723b1401d8015005639cc0058ecb09b6130c41a816b09ea0134227899f069200dc598404d801600ac01c84db1ce63b1476584c3106a00ec0b581311dc2013476480451d9a11d41e08df5006a0f8c3a3871f0e661b8c21b82e50f1a14d475686ff1cad011601c8ec5007637d400a802b1ce6002c27884e109d605ac76584d70986109441a4039807637d400a804d1d9200ac7398d131a2a3b3c24080451d26016c72b80c100ba10a476584e11d9a11d40db803f01461c0c756903d007101760158e73019200ec6fa800b0f1a1b6482b8129145e06dc7618ecd15fa099202dc46900a20172022c0151d9e00ec6fa84e900b63074021c03716d100ee00a802b007616140b286f300de3db201dc0150056344c68a803b1ee2012c17583c50d22052c67b83f90f36119c40985df12f2235c40381c119de3e1201dc02b1ce63b2c76284c3002a12047678b9f0846136c0458b30802b0134764802b1ce6002c6898ec708e6005401d81970086052c1758ec5008a3b2c822874f202e25440638388808b052c175815301b1010e7638df5077a)))) (q (q (ReplayFast.packedGroup 6 0x140a68a2316aa04ec5b34005860a04ac021867d1d2e016418f80e5094a082c6ab8e6316662adc25384c1097e03545f4901f030e346c47d875d0d1e14a40b088771ba60014796414195da010c35683931b860d646b1413f95da04c4422813f0d5a0e4c6e185cb0f923d9209fc11914ae000c4f2830515da2d8c0958043027e1aec5b38fcf063e09a48d7413f808604ac8bd8b4b0cfa34f466480d5027b3824599413191ba295c0988b5502762d9c021800313ca3aa43e8884503de2cca09dcb63023204ac05b413184022d8c021802b14ae1a2c46e8591060a3a5c32d8f4501ca129459981030a56128a08cc043026200ac5b3813d023104c65aa813b0401046608c8aec825708040958aed00861ac40988b55199a2d9c35a8623027b380c4b54131826204ee2b5896a8263167430c8b230d6a010c1018745108a2ccc0c98b508257010c1aa86b51f36010a08cd0770085036e28580da81af29e406b4071809e126a015c60f00561aec7cd8de10cde3332015c6bb0c1e00ac3a28070805700ac33f88ab0c1e1aec4bc864d1b32098408c87e318aa164c7fe845b1ca620cc181804f0416140c18f8003025315dc50c41198c1e1aec027893480571aec307864d11563504015835506b2046208fc5771755046613b8d2880571aec132802b04cd014608c805115761d5413c8483017d046633b8e5880a3067401a86170c021f9c17d8e59044a19d4334859505520abc62a827900a214043158bd0822746ac1358158821f1fc406c41098cf2352207ec6bb0c260bec49a40f787da0182078c5ad0f8e16ba06dc5111755036666e89ce80df01bc890401980de0062064c0c91add035659f80d917ce035489f40d99ada2f342bb80d581aa218428b851317ce35b45e640d5806e38145f340d381a60a3c1488d2e81a733d41468cf8819301e464e408380120d42040c6670cde17243b3808b0bbe171c377406f80de020403786890f590206045869900dd01ce470808e80df32f43cc87f300de35b4039407f81da2eaa039c073004e1ed403f808106d61ee43da83810f5901ce039814d010602043f08cbb0fd901ce66187ca80df41dc3f9405b83a202fa022c139008a01bc502838f071a07940cd805b154a17741fb86fd0ee63c0401b80fc80df01141108a0480bb1a0429987731add011602e82ff0d8604e4022864d1e5622ea022c05d05fe04e43138629017e1a5c037813905d63724022823703b23832037c05d05fe099412288bb1a1e1834502405d83f6372409c82330fd204e419b857b00de372417f839d00ba097c02280730116034c56280f10bda2ad41378b6080e704e47748e5d1dc63ed4173873717b23aec01b89970fbe0b8c4978969089e065c07483dd1d02210c782406f83fe0a0a034c0d50a3e032403989570aa600dc02783ed0ed63a2c0098ce5101201a414e87b3028e036412e8a1d00de2da206cc6011ee10356064851f00e6255c2a98a970186185c3408f7c819300fc4ab845b018600fc30c8c7481871ab4194403f807e004c21680c309a201f45c584f88187004c4ab8ef080fb0f1480d40698eb20514164849c807f004c7458cf70a4607aa009c4ab1fae042406180131d16135426c81ab0de6026c01f869100d2012462d890b05be140407b83c501b501a603481710212004c0e8803f0d2206ac04d8fd70956136474580db19be03543a881371d2243140c24069801e00fc3488109002606ac04d84ab09b20ab47eb86810ef60edc300873500da33246b4829f06f100fe08480130356026c7eb84ab09b23a2c2048a97007e01a43bd83b700da1c6c2514069802612ac08481ab013600fc26a84d90de63a2c16f80dd094500fe255801309b204240d5809b1fae135437983d91d16030c024803703d244e416f8c2304ee03dc06d89830ea2091c064401380d204647eb8fab0186004c0248037110e0e4c4f4842d073d004e08f81191fae043c07f8681007e078c1658013094604dc164403f823201a408484ab09a6043c08980ff055a1a04017803f0e76081416385d500f900fe08780d9007e08fc72240d9885a12ac08c84d31ee6047c7bd40698956046426980ff02120ab47eb806901d612ac2698fd701fe0f143ce866d086a036424184f880d303ac1e2879d0cda01a208fc4ab0232134c7eb8109055a3eac08780ff018603742fa8049006e2da408f80eb03c60f143ce866d0fe2352208fc39313d23bdc70584291df104667eb811309a2046408f810f01ba147c59388890f3e021a08fc4d10a3e047c30c811c823f147c2514119821e1a0408c83930d0e037400941198a3e043c08c80dd023e1864251411f8a3e043c06e84d10946047604d81208233134428f8fd7021212ac7d5810f0226030c3408049006e27a47798e0b16d2106c77a899f0902139c27085370bfe2222087c0c31fae12ac356810f0a3e134408c8049006e27a442441198d5619bc33386ad02320724036844b0fb60744216831282331aac7dd8889133d043e3558667098e0ec403690af0eb213ec0e78a3f1e51030e06186af0f55030e3e68fd7120a12ac3478521098e0f1407f8fd902120ab4340802f01d61cec102863b00fa030c1a141098346241474584ab09aa140c2d88577180503de4828e8b16b2002436340c99172032207ad0fd055d03ae017887d1cc10376361871a81b7) (q (ReplayFast.packedGroup 6 0x1a041fb8040801b0014020844f0032002c33f867d0d021a0c0068da11a9e15e42348533190204e408a828905221734681400d80ae126433e86810d6e00142108db90a6604e400c84e500ae002c359845b08d201643268d5b001a334c6d88a3f006611cc6c282b7036a01ba00cc65d0cc6018c27b8063000a006402b867f0d0200ec24c83f7007100ee00c800500c601d401cc03b007101d603a806300ae18d4005867f0d020fdc23483c5089e22b453c80d71dba01dc64389550562278a03ac063000a00640058d550852356a031c07500ae00640608063025a35bc002841f085201546b3406380161acc35b80630c99030600280190182109c6ba40c186e20064005867f0d661a0435b8cc11a8e359446f83c507ee29e463d88ad089e33f408680b385220c9a00cc65d0cc6006427d808d80ea312200cc67d0d0202340508c5709d214cc02b867f0d02126400283f700323172050c00b188a19f434086b70d0601e461880d10a92367461682af18760a442ac8004811b31240aa81471daa315a02bc09d011a015c005800504c202cc06280c108d20282062c423084e315a060cc4f08523642059c67f000a027434083f701c2120424e40a18d6e002c157808b03fe0284058c00b01a631dc636828b18e5023602b809d18ba342c6dc80550119028633f867d0d0226844d2897d219a265a04ec67d0d02161404e814f0a6502767c28585094212041b8408d800a002c33f867d0d021adc212841f1b16353c1fb8469089e0abc6408291022a04e42ac4077800a1a0406d885080ab1acc35b800500763a2402a806b80f20eb202cc00b018a030463b405780b201ac125865d0cc2015c74485e30cfa01dc61181611a3a3b6a03bc05900d6092c32e866100ae3a242f182c080d70164002806b18ba00ec03a803880d701ac02c8005084e108c62b807582ce049a035c059000a19f43408c4f0076364403583530b0a14ca035c0050076364405080050076059c6c8405980d631246b2805700ea35d47448d6700b216dc2de8d77090a0b5c31740599aca015c7448d670842002c6a380c50cfe1acc34086b70d0601641ff83c71ad60a94679810d0eae270c371813900ed01660058d47018a359422d80591c0235aa03ac00b04c901ae6248d75084e0012031c00b0d66231202ccd6508d231ea020c06b0032027201dc429177500e66c884271b71006600c877d18a1006620c8421189d00366458c81084230b2005c019001600ec179800d008236b401c81d91ed900e6006824f1aea00e46248d6708420012020c66108260e0c316400d8016198432e800d003213fc005803b0cc202c40a14039803200ec00586610cba19f4128825b0bc6104c27f80410072077c02e404183c2232201cc6b30cfa1a0435b8683023600e201dc2ff0033002c330803b0032093c0204019806e002c01d82fb05ea19844ec80bf00b233f416e80630cfa1a0c00c87ae80b3002c01d8661049201063238142803319f42db867f0d02016406480750272075c099800519820e841ef87ef0166041483284c5019e0104046820d063a1944254801880eb19f403a8886819319f434088a280eb001433f86b30d021adc34180ed07be04341c58d6480b319f43418a32807700ec00585570cc219740e58987060100ee01d81bf05de0e6201dc03b0016198432e824f0286178c20980b11b0500ee0058d610512199432f86b30cfa1adc01b89e906ee01d414c8c7b00b2018c01d80c9189219f4251805d089e0c42064c6610cba09441d240638cfe19f460b40598cfa1a045e3403b8cfe1acc33e86810d6e1a0c00283df1aca0fdc196803b1b5203240868527100100ee177817f012d003620985e2801700ec005800d0cfa05842e38dc08077287c006c00b0cfe19f4003400b8076096c006800a80730d7c086400d9aea19fc031400b807200ec12d82ff0cfa308c17d800b1aea16fc0068d76807700e433e803b05fe032c611888700b20bec074882b0cfe1acc34086b70d06098c624800b0642170c6ce8d6701923b6408640cb8196022c074cd0b04aa35d2065c2ff007600e402cc20b1056098a01dc64700720bec17a803b04aa00ec002813900b2349c62e8dc10586032c6cb842502ce36e2065c67f0d020fdc22d8469154a36c464581ad08ee170202cc0050cfa032c02c8f711a3a08ca065c67f0cfa108c2138c3b187e31842cf85bf150e3d3c61140598cfa366c68c85bf046500ee002867f0d021a0c1318d75189200ec213842118aa29e477e404380aa1e6a01cc251049e00146248d75084e10846b28f711acd00160028d6d0085001602180051c5a0014021878f007201644658a41108a3aa4065405980720014021868d0256000c4e5805915f603a45aa8ffd219e164c105902106662a8a074c03900b22bec00189cb1482004c10b40598072000c4e58a41000a010c579878f108900e6001804300722d9c0158b5513ca295c1828059063e03f414b405980861aec52b867d15b60ea455b403993ca295c182831f000a279402c88dd007203a45aa8a5718860a5a074ca57060a00140958dfa80b3295c18280431e8a3a5c59980e904622112002cb5d0232010c098800503b6211414080430cfa04ac35f8d3d01aa003c4f2917b199204f45a540058232295c345813116c616442db804315da000c4f2813f0282) (ReplayFast.packedGroup 6 0x1ab4255808319be0fec03781850c8619043bb40118106116c1f7846709320fa40088bb100061a4400d824504862a94033802f026a052417581eb0d86011417f8d0f140e0c8454f85d100b200f4065401b81061a441f780df08b6035c2c783e900363c9c321802901862e6a014c0830d2200441f783e901be035c2c7801b1e4e191c02280a708b60fbc00182eb022e394c0468cf68037037c001802900ce006c02282ff0642390200dc3d900920acc2d2401199c200441f8808300361dac5b5401b83ea012c08883f1003a0bfc0ed81df00362a7c71e81d1004e13343488079026e01ec748401181061a44041803104860914057800300263f5c0a482eb00220fec0178499154a04d407f8027037e0744024874b05c100460c284850c8619040088063216a3742018c4ab015e020c0a08481078a3eb43d380131fae116c24c82eb1ca600e41308031085e050c4538f270b361ca409a817d0389050604185e1090a18a4321864121963322048c0db02820242070cdbb01ad020e0a580e101061edc09840838006052c064823307b2020c05780df0b1a004c0a780ca8107052c09880dd07b20fbc04181051abe032a0a7c20f0b49052e7b885211c0a241434780cc81c335b411981310066013c1f7812507b2035c67080b39316031407080b2826308cc06980de825f15fc301412782563094098411b817a0352002c50d0009044e2118004821f14d422440d58a9a0352076c55101a903a62b180d481c3158406a40d9830e035205ec4b301a902be01580088147184c05140ad800604aa04fc00301910266183830501d9024606d8e9701d1023e07e90df0209021618b822e80db0e8c57d405f8746049a02ed00d01ad015617d8055008a0e4a02ac04500aa02640df8399014a0b447f6849a80ab02640df81e7008b184c02281df05fa273c24c91ab092e0b4c0bc40458d86184c02280ad008101160078da3006a1dcc29986c30c260d7c08d8cad008100d605e82b5001e0bf430980350bea01740f0804506ca1264089404580da225423f812f141900ee2558523229100d66d1800f0292011401d8269006a037c4e7861d17b6035a01dc03b056a035405e82fd0d86184c1a082ab04b2273c04f845f1c3a1be479b873e807702f4057803b06a6226406c403b817200ec45e810e807707540a480bd056a0354007803b019222c406e403b801e04640768ea901c100b6041801301ae037c02a803b011e00b40484055810a2ec486880e50342037201dc6ad0c2611bc02a805e806f00dc01d4149806e221a0a3c0370525051601b8786828300dc162413f806e2b7a09ec037115d04ee01b85c6827300dc5b94133806e298a098c03712dd04ae01b89f0824f00dc5774125806e2e52091c037122d046601b89c6822b00dc4d2410d806e256a085c0371855041601b8b98820700dc57040fd806e2f1a07cc037129d03b601b8a3c81d300dc4a240e1806e231a06ec0371235036e01b892e81af00dc61440d38bda0012067c0371541032e01b89a8819300dc51940618c2a0fac03040c78a820352062c4ad01a903062a780d4817b02b406e40a187d20282059c54b01a902c666380d4815b076c05686b105f20aa48738b2d04be1aac33386710756112c03640ad8d5e02b412b8259077618340a440ad85be1aac1d5806d024a0be40e8806d0d561ac435681df01ea0aac0b78b0b017a2f842248229023902861f880e2813b3c0c77f853b1d5d023671e8261018e0232000c0011ad1026600087c2811b00040d3408b80021e4203cc001015901de000871280eb0004109407380020cc2037c00111c901ae0008acc80c7000466d405d80022f5202cc0010c49015e0008b8480ab0004324404780023162021c0011efd010600086b880772b843958a328073000458e81a6806717c4002401f8a26001200cc3dd0009005e2fb8004801b0f7c002400b80a201cc307804707de040c0858016800f1a9c000c019003e0004006867f0cc2197433e800b0066001a005c01f001a1ce400586b30d6e01aa019c2530bbd007e002800b003e359c20e8d74803f001400580391aca108c6ba400b8002002c35986b70c9a0274000800d0cfe198432e867d1b72001c2ef82531add006600c8001806e00cc006800b0cfa1a0435b868302c609647d58f65066e007c02582af000202647e580b080031adc00582af0cfe1acc33e83ad1926326465180010b3e0a444cb40339aea001400680331ace107420c8d6f0de63592019c0330cfa0174002800d0072359421181651add00e6006867f0d020542019c00d006600146ba80391aca012c7448d67083a02746b740398cfa00cc33f8d75000e001400584190846359c6b785d90a4e1a5a019c67f0cfa1a0424c80051aea0fdc6b2808b01f1006600589fc801b003400c803900ae1264019400d801a001402080388033197400685030cc600640028039083e00ec27e80418852015201dc0790d0219f43b984f1194a051c6b34039801a00e461a80a100f230c40a38c48807300140068503024600e462780c518b900e600685030cfe1974340866300f213f40218c30801b00340468c56801b0064005867f0d02003401c803b1aaa36441fb88df078a13c42278c87115a29e46678cab0166341a01dc4e1003100e60068005084e00642708db8801b0034019c0050cfe))) (q (ReplayFast.packedGroup 6 0xc06580df01ae36ec10780c8807b037c00c859f0266000c699812a8077004400a84ab0002134a01bc14501c100960128114805f004400480df002a006c01e813e802b00440048015041600ea005c01100921d2c1c98d6303d601d400540158006011c00a802f025e0caa017c037002a012c24c804703d500560238037009600bc30c846712ae0052017c04b006e01344ab802f0c890056004801101be00fc00a402fa1a203944ab80110156002406f8045117a00bc1168128809b007401b804b08d20f6400480112266037c01f85a6806f004400480df006e0f6402e40378012004486880e5004200da025c04b09460044004801b01be08e400c812680970044064800912ae0f6474580e50022349406f40478012219c1ec8011047100fe0a48091041e286401ec01f0aed00ee06f8e7701ad002e0f9800980163a2c68b84a3002200240058d171d1600ec291804c807733dc005c011008e00fc005860f009e002415d81ea8017004401f83ef001200f4029820b01ca0d34080800b007500fe01e805300960fbc1b6834d0fc6081c62a80d10cd200fa025c12f0945011e43383ed01f6086401ec03d085a011c2688180808f44d401ec42d007a1b5440e80610cd2315401fc03f1d21010e7548122807f0c347bd403d885a128c7c28808807700ec0644011920a00f43478521002203343e6807d095614846db81e309a61a3c00880cd00061a8401e86fd007e13ec71290af0f66045c05c80bb0026225c1808f651ede283401c821a807f14840f184ab1b6e1a3c00880cd0d4200f424689ef1fa21abc01f8013112e1ca401c82430286070c318403f8a4200fc00886fd03d500fe3478d3880231a3c008403d807a38141a1403d9c0a1a3c29086cf0b2603cc35a86af01e22412017c0e501b61cac07c4021800e0084013402593ce28c2010c021000e041c06f402181be001c0448503007a0364012802f0c3600fc33c830f01aa03b48af802121ea07744e1403f81b20ddc1bd82d103a61dba01ec03f015a00f400380df011200fc1078503064a100407284c319ee04e201fc0d701be001c044803d086232ec01f828f0032115a01fc58f0b46044c6dd403d800e032a017c0c5016203b426980e90cb1009606c80230d5a0104012858101a900960118025000e19e41bd871d04fa3282012c0e90235008e013800781ae001c01181df004a0e5c06c817f02da21947f68069011d009601181df00d200941ba82790046001c06c802f01ae05fc0b68f53012e0412012c00701b20094017c4a701f9009618780c9000e0dcc18180d902da035c18f8f53041618ec082400780461ab402580df004a001c1bc826901ae163c01e803e800f008c021802f0b02001a017c0230086011c02580df01ae163c012802f010a09a401f4047839a077c04a82db008e3522017c6ad0046022c0ef8043039a36cc01280eb1a920e64336867705aa1bc401780d68087008c0ef80690085011e1b78865054d010e01186ad007a0dfc01181df008601b4011804b03be037c1f0805e8087008c0ef81dd004a012c0528049021e0fdc04e403f9c560412012c11b0046077c01f81d3004a0424076403f86f20ddc13c8679194203a406a40258046077c02580250d5a022c06f80e922be36cc0e6918107aa02fc6a482d50cda042c2f38b5b027618e2012c0430047008c082804b01be009401f80bd002603b40a3837c807f008c06b81050862012c06f810508a6004c0a3402581b205b401180d70026023a011c02300ee1b1c02881830c3200fc35683b3008e00947f68b2d06e60474348806a80a3026c011800300ee18640d583b903b60ecc07a837702420c5c0508b18807f00fc06c82330096037c028810b027602a2028c05506f20ddc134867901ae447c076403f81ae08cc02580df007e041430c8023016e042a01fc04b01be113c2188051008a00fc119858d01fa129c00180c90a7a033a028c0df0466163409d860680971804025805101ae0534017404b80a20164356804b0c461604363405980c6089417c805880c7089417c819e80b3185c1578095055209ec3568cc900ca03dc071404b81b2012c06380d50cea0f4c30b80eb043a16e42d9404b81b20302011c00701361aec02a80a30046388c0bf8aa48047008c04d80a30096326c043404b8136028c0a68aa5111202ec0bf81ab19b20e2a011c0070d76008c01640438d5a00f630c804280770264191402f846604ec7348104803b0d2c017801d00633a5c067402f8696027a00ec34b03be000c00e8029819203bc06e401d8eea03f2008c52f13a10006008876b000200741f780830b26127424085fc803b00741e3845b07f5007606f8017003a000400883d901ae02cc092401d8002000c51880df0022020c1f4801d028a00a4175802f18ca195a017c0df0b36090c0409021027a21f43dd4029800628c42968cf701ca2ce41a7401d88d2119c008801d042a44cc034401d802211a423380df003a01cc034401d87b2035c6dd820b0e29004600087b701be005c085400180020fc400e80830ed61fc4008849a803700d401f40118d2212ac24184810076454a000c00301060044348801b005219bc2c980008053004400d80830d2212ac00189d900520fec3d380010f160d1c6e840298106276400880708037020c34884ab00360fb42c98a128037) (q (ReplayFast.packedGroup 5 0x216c000801b0022003c08f40058056000400b80090022001200bc007002621d2004c0110aee002200ac0010026004450c85050aed001e0038013002200c2007c0010a06001400e801e80170054010800f002a059c014800f002a059c013801700320094018800b005a06ec308802318d2104438340238066010200ac00f0032007c00e8023002a00c2007c00f0012290c017400d801a2d42015c0d3001a3fda003c02b000d002e0058b268067002c061403180160caa017cc1d000d00b6005812c8053002c3cf40278016150a012c00b1a51008e37b800680431494003401f9fa2001a00ec6bd000d006e347800680331a3400340178d3e001a00ac359000d003e6ec8006800b001400f8baa8013001c00786bb00562fc400a80d317f21a3400188e910d600045d5800d001100560008007002a003c0158bf10006286435d8a851eba015c4c840099756002400284ca802b002c003800f00562fc45d5800d000602d41c98ef91e3a0d641c5886b00123a12007c0030002003c6008bab002e00541ec905b029a18544c88ffd17f200cc0058c011606339c30f8bfc802b001c5d58a1916a2005200bcbab18022fc400680170411003e50c89010002003c00380ef20d2001400ace0510d5004e7028006802335b4003400f800e38140018a0310063a5c539400ba0ee001a004c07f1431001e000809f000e003c08140078016001c00e80fd001220bc0a481db000d00260118102800f001c07e800f013e037485c8102800f004400380088023039c3a583a2801f003c004400b8e56000c005400f8006003c00080fc801f001c06480dd01de00c2004c09f019e0004004802703ba052457980fc8013002404f80010636002e01480fc801300c404f40018022002c064803b0a46004400c801b000222f402486ad00120054098830f059a29c2000c01b002200ec291851f0002004c01a81ea8003002c00c801b0c22004400480df0002003c06d811913d637b406b4001802200ec2918009002a04c434880df095601241c9874b1ac600e475b859f00023bca005c01b0032004401d852300120054098869101be12ac00580130042009402483930e96358c01c8eb7041e0e8c08640258c22024c87682f70172016a005c31b0036004401d85230012037c25580250016279c022803e804b004418d801b003200ec291800901be12ac4f3802d007d006e0088009003612ac06f8015002e000c012401b80760054008800901be005c1a780031462148c0a4801300850066008803b0a46052428f800901be005400b801b0006049400c802f006e037a00dc0110012005400d803c807f000c048403d807a) (ReplayFast.packedGroup 1 0xc003800b001200140004009802600540028c0b001a21ea000c001177900160008013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38962 : (runProg 6 (evenMask 217) (s38962,get4 s38962 0) p38962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h100 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38962 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4749,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z5380,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u100 100),(R (R Z5851 u63 63) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2732,Z6831,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5490 u91 91) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6074,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z476,(R (R Z5041 u63 63) u127 127),Z476,Z476⟩,⟨(R Z1232 u72 72),Z5636,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u107 Z2241 107),Z6368,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3422,(R Z7744 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z629,Z5285,Z629,Z629⟩,⟨Z1554,(R (R Z5737 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u80 Z2490 80),Z6588,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4803 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R (R Z5407 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1828,(R (R Z5867 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2848,(R Z6861 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4940 u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1114,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1114,Z1114⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z6136,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R Z3118 u116 116),Z7274,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z492,Z5197,Z492,Z492⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5661 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2271 107),Z6428,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3500,(R Z7780 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5308 u117 117),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5768,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6638,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4846 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),(R (R Z5431 u91 91) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1899,Z5980,Z1899,Z1899⟩,⟨(R u104 Z2907 104),Z6892,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4962 u91 91) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5549,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,(R Z6194 u28 28),Z2145,Z2145⟩,⟨(R u126 Z3304 126),(R Z7578 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z561,(R (R Z5218 u91 91) u117 117),Z561,Z561⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5687 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6486 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3609,(R Z7851 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5330,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2622,(R Z6710 u116 116),Z2622,Z2622⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4882 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5461 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1956,Z6026,Z1956,Z1956⟩,⟨(R u121 Z2951 121),Z7018,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5008 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R (R Z5586 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u107 Z2220 107),(R Z6256 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3357,(R Z7648 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z588,(R Z5251 u100 100),Z588,Z588⟩,⟨Z1459,(R (R Z5703 u100 100) u117 117),Z1459,Z1459⟩,⟨(R u107 Z2428 107),(R Z6534 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3670⟩,⟨⟨(R u80 Z803 80),(R Z5360 u100 100),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1729,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1729,Z1729⟩,⟨(R Z2662 u116 116),Z6757,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4777,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z859,(R Z5393 u117 117),Z859,Z859⟩,⟨(R Z1789 u43 43),Z5855,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6838,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z265,Z4921,Z265,Z265⟩,⟨Z1076,(R (R Z5495 u91 91) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6092,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z7159,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z480,(R (R Z5046 u63 63) u127 127),Z480,Z480⟩,⟨(R u57 Z1244 57),(R (R Z5642 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2255,Z6392,Z2255,Z2255⟩,⟨Z3428,(R (R Z7752 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z641,Z5293,Z641,Z641⟩,⟨(R Z1578 u63 63),(R (R Z5742 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u104 (R u80 Z2500 80) 104),Z6600,(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4814 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z5412 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1838,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1838,Z1838⟩,⟨Z2858,(R Z6867 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z305 7),Z4945,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u94 94),(R Z5522 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2091 57),Z6148,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3123 u116 116),Z7289,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z515 u43 43),Z5202,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1322,(R Z5666 u100 100),Z1322,Z1322⟩,⟨(R u107 Z2278 107),(R Z6444 u116 116),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3506,(R Z7801 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5312 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1637,Z5772,Z1637,Z1637⟩,⟨Z2596,Z6650,Z2596,Z2596⟩,(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R (R Z5446 u91 91) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5990 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u104 Z2920 104),Z6897,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4978 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z5566,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6204,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3318,(R Z7591 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z576,(R Z5223 u100 100),Z576,Z576⟩,⟨Z1432,(R Z5691 u100 100),Z1432,Z1432⟩,⟨Z2339,(R Z6496 u28 28),Z2339,Z2339⟩,Z3633⟩,⟨⟨(R u71 Z748 71),(R (R Z5339 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5817,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2630,Z6719,Z2630,Z2630⟩,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4887,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5466 u91 91),Z1023,Z1023⟩,⟨(R u104 Z1963 104),Z6036,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2955 121),Z7047,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z452,Z5015,Z452,Z452⟩,⟨(R Z1205 u20 20),(R Z5595 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2224 107),Z6272,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3375,(R (R Z7695 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z592,(R Z5256 u100 100),Z592,Z592⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z5707 u63 63) u100 100) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2434 107),(R Z6544 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3752⟩,⟨⟨(R u80 (R Z809 u72 72) 80),Z5366,(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,⟨Z1743,Z5838,Z1743,Z1743⟩,⟨Z2667,Z6763,Z2667,Z2667⟩,(R Z4709 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4783 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),Z5398,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u107 Z1805 107),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2812 126),(R Z6844 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z270,Z4927,Z270,Z270⟩,⟨Z1088,(R (R Z5499 u91 91) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6108,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7204,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z484,(R Z5051 u117 117),Z484,Z484⟩,⟨(R u121 Z1270 121),(R Z5648 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,Z6408,Z2259,Z2259⟩,⟨Z3445,(R Z7763 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5297 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1600 u91 91),(R Z5748 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2518 57),Z6614,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4058⟩⟩,⟨⟨⟨Z35,(R Z4826 u100 100),Z35,Z35⟩,⟨Z909,(R (R Z5416 u63 63) u127 127),Z909,Z909⟩,⟨Z1879,Z5958,Z1879,Z1879⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6883 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4950,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R Z5528 u100 100) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z6162 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3197 126),(R Z7358 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z5207 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1338,(R Z5670 u100 100),Z1338,Z1338⟩,⟨Z2287,Z6452,Z2287,Z2287⟩,⟨Z3522,Z7819,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),(R Z5317 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1641,Z5776,Z1641,Z1641⟩,⟨(R Z2610 u116 116),(R Z6666 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6903,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4995 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R (R Z5576 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z6224,Z2177,Z2177⟩,⟨Z3323,(R Z7596 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z580,(R (R Z5234 u63 63) u127 127),Z580,Z580⟩,⟨Z1436,(R Z5695 u100 100),Z1436,Z1436⟩,⟨(R Z2346 u110 110),Z6508,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3645⟩,⟨⟨(R u80 Z787 80),(R (R Z5351 u63 63) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1701 65),(R Z5824 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z6736,Z2652,Z2652⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,Z4891,Z163,Z163⟩,⟨Z1044,(R Z5471 u91 91),Z1044,Z1044⟩,⟨Z1977,Z6052,Z1977,Z1977⟩,⟨(R u121 Z2959 121),(R Z7085 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z461,Z5019,Z461,Z461⟩,⟨Z1212,(R (R Z5607 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u107 Z2233 107),Z6292,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3384,(R Z7716 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z609,(R (R Z5267 u63 63) u127 127),Z609,Z609⟩,⟨Z1487,Z5714,Z1487,Z1487⟩,⟨Z2454,(R Z6556 u28 28),Z2454,Z2454⟩,Z3757⟩,⟨⟨(R u1 Z817 1),Z5371,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R (R Z5842 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2672,Z6799,Z2672,Z2672⟩,(R (R Z4730 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4792,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R (R Z5402 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1821,(R Z5863 u117 117),Z1821,Z1821⟩,⟨(R u126 Z2818 126),Z6852,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,(R Z4933 u117 117),Z292,Z292⟩,⟨Z1105,(R (R Z5504 u91 91) u117 117),Z1105,Z1105⟩,⟨(R u104 Z2070 104),Z6126,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7248 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z488,(R (R Z5055 u63 63) u127 127),Z488,Z488⟩,⟨(R Z1282 u91 91),(R Z5656 u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2264 u43 43),Z6418,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3488,Z7769,Z3488,Z3488⟩⟩,⟨⟨Z657,(R (R Z5302 u63 63) u127 127),Z657,Z657⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5752 u63 63) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6624 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4842 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z5423 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z5968,Z1894,Z1894⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6888,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4956 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5538 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6180,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7527 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z546,(R Z5214 u91 91),Z546,Z546⟩,⟨Z1353,(R (R Z5683 u100 100) u117 117),Z1353,Z1353⟩,⟨Z2308,Z6468,Z2308,Z2308⟩,⟨Z3547,(R Z7830 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R Z5324 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1652 80),Z5780,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2614,(R Z6694 u116 116),Z2614,Z2614⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,Z4866,Z88,Z88⟩,⟨(R u84 Z1010 84),(R Z5454 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6016,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R Z6972 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4999 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5582 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u110 110),Z6240,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3351,(R Z7616 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z584 80),(R Z5243 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u84 Z1440 84),(R Z5699 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2405,Z6524,Z2405,Z2405⟩,Z3661⟩,⟨⟨(R u80 Z794 80),(R Z5356 u100 100),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1712,Z5829,Z1712,Z1712⟩,⟨Z2658,Z6747,Z2658,Z2658⟩,Z4666⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4896,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1051,(R Z5486 u91 91),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z6060,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z7118 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z469,Z5037,Z469,Z469⟩,⟨(R u84 Z1219 84),Z5615,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2237 107),Z6358,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3390,(R (R Z7739 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z623,(R Z5273 u117 117),Z623,Z623⟩,⟨(R Z1497 u94 94),Z5733,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2485 104),(R Z6568 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),Z5376,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),(R (R Z5846 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2680,Z6814,Z2680,Z2680⟩,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4750 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5381 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R Z5852 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2735,Z6832,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4901,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5492 u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6076,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z477,Z5042,Z477,Z477⟩,⟨Z1235,(R (R Z5637 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2242,Z6374,Z2242,Z2242⟩,⟨Z3424,(R Z7745 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z631,Z5286,Z631,Z631⟩,⟨Z1558,Z5738,Z1558,Z1558⟩,⟨(R u104 Z2497 104),Z6592,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4808 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R Z5408 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1832,(R (R Z5868 u63 63) u127 127),Z1832,Z1832⟩,⟨(R Z2850 u63 63),Z6863,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4941,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1118,(R Z5509 u100 100),Z1118,Z1118⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z6138,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R Z3119 u116 116),(R Z7276 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z493,Z5198,Z493,Z493⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z5662 u63 63) u100 100) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2272 107),Z6436,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3501,(R Z7792 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5769,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6644,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4847 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,Z5984,Z1902,Z1902⟩,⟨(R u104 Z2912 104),Z6893,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4964 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z6196 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3305 126),(R Z7588 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u80 Z573 80),(R Z5219 u91 91),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5688 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6488 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3610⟩,⟨⟨(R u71 Z742 71),Z5334,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5786,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z6712 u116 116),Z2623,Z2623⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5462 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1957,Z6028,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z7020 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,Z5010,Z436,Z436⟩,⟨Z1198,(R Z5588 u100 100),Z1198,Z1198⟩,⟨(R u107 Z2221 107),Z6260,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3359,(R (R Z7650 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z589 80),(R Z5253 u100 100),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1461,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z1461,Z1461⟩,⟨Z2429,(R Z6536 u28 28),Z2429,Z2429⟩,Z3725⟩,⟨⟨(R u80 (R Z805 u72 72) 80),(R Z5361 u100 100),(R u80 (R Z805 u72 72) 80),(R u80 (R Z805 u72 72) 80)⟩,⟨Z1734,Z5835,Z1734,Z1734⟩,⟨(R Z2663 u116 116),Z6758,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4779,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,Z5395,Z864,Z864⟩,⟨(R Z1790 u43 43),(R (R Z5856 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6839 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,(R Z4922 u91 91),Z267,Z267⟩,⟨Z1077,(R Z5496 u91 91),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z6094 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7169,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z481,(R Z5047 u117 117),Z481,Z481⟩,⟨(R u57 Z1248 57),(R Z5643 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R Z6394 u116 116),Z2256,Z2256⟩,⟨Z3430,(R Z7753 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z644,(R Z5294 u117 117),Z644,Z644⟩,⟨(R Z1579 u63 63),(R Z5743 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2507,Z6602,Z2507,Z2507⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R Z5413 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,(R (R Z5872 u63 63) u127 127),Z1871,Z1871⟩,⟨(R (R Z2872 u117 117) u127 127),Z6870,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4946,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),(R Z5525 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6154,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7292 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z517 u43 43),Z5203,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1328,(R Z5667 u100 100),Z1328,Z1328⟩,⟨Z2280,Z6446,Z2280,Z2280⟩,⟨Z3517,(R Z7813 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5313 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u80 Z1638 80),(R (R Z5773 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2605,Z6652,Z2605,Z2605⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4858 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),(R (R Z5447 u91 91) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5992 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u104 Z2924 104),Z6898,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4979 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),(R (R Z5571 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6208,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3319,(R Z7593 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z577 80),Z5227,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1433,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1433,Z1433⟩,⟨(R Z2342 u110 110),Z6500,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3641⟩,⟨⟨(R u71 Z749 71),(R Z5340 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5819 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2631,Z6720,Z2631,Z2631⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4888 u63 63) u127 127),Z141,Z141⟩,⟨Z1025,(R Z5468 u91 91),Z1025,Z1025⟩,⟨(R u104 Z1966 104),Z6040,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2956 121),Z7052,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z453,Z5016,Z453,Z453⟩,⟨Z1206,(R Z5596 u100 100),Z1206,Z1206⟩,⟨(R u107 Z2226 107),Z6280,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3376,Z7708,Z3376,Z3376⟩⟩,⟨⟨Z596,(R (R (R Z5257 u63 63) u100 100) u127 127),Z596,Z596⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5711,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2438 107),(R Z6546 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3753⟩,⟨⟨(R u80 (R Z810 u72 72) 80),Z5367,(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨Z1744,(R Z5839 u117 117),Z1744,Z1744⟩,⟨Z2668,Z6772,Z2668,Z2668⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4787 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R Z5399 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1808 107),Z5860,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2813 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z272,Z4930,Z272,Z272⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5500 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2058 104),Z6114,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3071,(R Z7217 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z485,(R Z5052 u117 117),Z485,Z485⟩,⟨(R u121 Z1271 121),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2260,(R Z6410 u28 28),Z2260,Z2260⟩,⟨Z3446,(R (R Z7764 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z650 u69 69),Z5298,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2535 121),Z6616,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4837 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,(R (R Z5417 u63 63) u127 127),Z910,Z910⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),Z6884,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4951 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5529 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6164 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7491 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z5210 u91 91) u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1339 u94 94),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2294 u100 100),(R Z6456 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3524,(R Z7821 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R Z5319 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1642 80),Z5777,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2611,(R Z6668 u116 116),Z2611,Z2611⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R (R Z5451 u91 91) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6004,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z6905,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4996 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5577 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u110 110),(R Z6226 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3324,Z7597,Z3324,Z3324⟩⟩,⟨⟨Z581,(R Z5235 u100 100),Z581,Z581⟩,⟨(R u84 Z1437 84),(R Z5696 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2347,Z6512,Z2347,Z2347⟩,Z3647⟩,⟨⟨(R u80 Z788 80),(R Z5352 u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1703 65),Z5826,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6737,Z2655,Z2655⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4892,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z6054,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z7097 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z462,(R (R Z5020 u63 63) u127 127),Z462,Z462⟩,⟨(R u84 Z1213 84),Z5610,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2234 107),Z6352,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3385,(R Z7733 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z615,Z5270,Z615,Z615⟩,⟨Z1490,Z5715,Z1490,Z1490⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6560 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3800⟩,⟨⟨(R u1 Z823 1),(R (R Z5372 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z5843 u117 117),Z1757,Z1757⟩,⟨Z2674,Z6802,Z2674,Z2674⟩,(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4797,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,Z5403,Z895,Z895⟩,⟨Z1822,(R Z5864 u117 117),Z1822,Z1822⟩,⟨(R Z2821 u117 117),(R Z6854 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z293,Z4935,Z293,Z293⟩,⟨Z1106,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1106,Z1106⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z6128,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7253 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z489,(R (R Z5056 u63 63) u127 127),Z489,Z489⟩,⟨Z1288,(R Z5658 u100 100),Z1288,Z1288⟩,⟨(R Z2266 u43 43),Z6420,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3489,Z7772,Z3489,Z3489⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5304,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5764 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2548 121),Z6626,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4197⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4843 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R (R Z5427 u91 91) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1895,Z5974,Z1895,Z1895⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6889,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4959 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5544,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6184,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3301 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z548,(R Z5215 u91 91),Z548,Z548⟩,⟨Z1358,(R Z5684 u100 100),Z1358,Z1358⟩,⟨Z2310,Z6472,Z2310,Z2310⟩,⟨Z3550,(R Z7832 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5325 u91 91),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1654 u94 94),Z5781,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2617,Z6700,Z2617,Z2617⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4867 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5457 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1951 104),Z6020,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6997 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5000 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1177,Z1177⟩,⟨(R Z2188 u110 110),Z6244,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3352,(R Z7628 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z585 80),Z5245,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1443 u91 91),(R Z5700 u100 100),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R Z2423 u43 43),(R Z6526 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3663⟩,⟨⟨(R u80 Z796 80),(R Z5357 u100 100),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1723,(R (R Z5831 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2659,Z6752,Z2659,Z2659⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4897 u63 63) u127 127),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1054,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z6062 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),(R Z7128 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z470,(R Z5038 u117 117),Z470,Z470⟩,⟨(R u84 Z1221 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2238 107),Z6360,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3412,(R Z7740 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z625,Z5274,Z625,Z625⟩,⟨(R Z1498 u94 94),(R Z5734 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u80 Z2487 80),Z6572,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3824⟩,⟨⟨(R u65 Z845 65),Z5377,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),(R Z5848 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2683,Z6818,Z2683,Z2683⟩,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4772 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5390,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),(R Z5853 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2738,Z6833,Z2738,Z2738⟩⟩,⟨⟨Z247,(R (R Z4902 u63 63) u127 127),Z247,Z247⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5493 u63 63) u91 91) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6080,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3018,(R Z7143 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z478,(R Z5043 u117 117),Z478,Z478⟩,⟨(R u57 Z1239 57),(R Z5639 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,Z6380,Z2253,Z2253⟩,⟨Z3425,(R (R Z7746 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z632,Z5290,Z632,Z632⟩,⟨Z1574,(R Z5739 u117 117),Z1574,Z1574⟩,⟨(R u104 (R u80 Z2498 80) 104),(R Z6594 u116 116),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4809 u91 91) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),Z5409,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,(R Z5869 u117 117),Z1833,Z1833⟩,⟨(R Z2851 u63 63),Z6865,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z298 u69 69),Z4942,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1121,Z5513,Z1121,Z1121⟩,⟨Z2083,Z6142,Z2083,Z2083⟩,⟨Z3120,Z7279,Z3120,Z3120⟩⟩,⟨⟨Z499,Z5200,Z499,Z499⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5664 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2274 107),Z6440,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3503,(R Z7796 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z680 80),Z5310,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R Z5770 u117 117),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6646 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R (R Z5443 u91 91) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1919 u69 69),Z5986,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2913,Z6894,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5562 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6200,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3306 126),(R Z7589 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z574,(R Z5220 u91 91),Z574,Z574⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5689 u100 100) u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2334,Z6492,Z2334,Z2334⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R Z5336 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2625,Z6713,Z2625,Z2625⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4885 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5463 u63 63) u91 91) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1960,Z6030,Z1960,Z1960⟩,⟨(R u121 Z2953 121),Z7041,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,(R (R Z5011 u63 63) u127 127),Z440,Z440⟩,⟨Z1202,(R Z5591 u100 100),Z1202,Z1202⟩,⟨(R u107 Z2222 107),Z6264,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3372,Z7652,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z5254 u100 100) u117 117),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1464,(R Z5705 u100 100),Z1464,Z1464⟩,⟨Z2431,(R Z6538 u28 28),Z2431,Z2431⟩,Z3729⟩,⟨⟨(R u80 (R Z806 u72 72) 80),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u80 (R Z806 u72 72) 80),(R u80 (R Z806 u72 72) 80)⟩,⟨Z1735,(R (R Z5836 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2664 u116 116),Z6760,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4780 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R (R Z5396 u63 63) u127 127),Z873,Z873⟩,⟨(R Z1791 u43 43),(R Z5857 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6840 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z268,(R Z4925 u100 100),Z268,Z268⟩,⟨Z1079,(R Z5497 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6100,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R Z7172 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z482,Z5048,Z482,Z482⟩,⟨(R u57 Z1254 57),(R (R Z5646 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2257,Z6400,Z2257,Z2257⟩,⟨Z3441,(R Z7755 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z646 u69 69),Z5295,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1581,Z5744,Z1581,Z1581⟩,⟨(R u57 Z2509 57),Z6604,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R (R (R Z5414 u63 63) u117 117) u127 127),Z907,Z907⟩,⟨Z1873,Z5954,Z1873,Z1873⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6879 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4947,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R Z5526 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),Z6156,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z5204 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1336 u94 94),(R (R Z5668 u100 100) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2281,Z6448,Z2281,Z2281⟩,⟨Z3519,Z7814,Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R Z5315 u91 91) u100 100),Z705,Z705⟩,⟨Z1639,Z5774,Z1639,Z1639⟩,⟨(R Z2607 u116 116),Z6660,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R (R Z4367 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R (R Z5448 u91 91) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5996,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R Z2926 u116 116),(R Z6899 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4990 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5573 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,Z6212,Z2164,Z2164⟩,⟨Z3320,(R Z7594 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z578 80),(R Z5231 u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1434 84),(R Z5693 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2344 u110 110),Z6504,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3642⟩,⟨⟨(R u71 Z751 71),Z5349,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R (R Z5822 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6724,Z2632,Z2632⟩,Z4562⟩⟩,⟨⟨⟨Z159,Z4889,Z159,Z159⟩,⟨Z1030,(R (R Z5469 u91 91) u117 117),Z1030,Z1030⟩,⟨Z1969,Z6046,Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z7083,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,(R Z5017 u117 117),Z456,Z456⟩,⟨(R Z1207 u20 20),(R (R (R Z5597 u63 63) u100 100) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2230 107),Z6284,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3378,(R Z7710 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z599,Z5261,Z599,Z599⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5712,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2440 107),(R Z6548 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3754⟩,⟨⟨Z811,Z5368,Z811,Z811⟩,⟨Z1746,Z5840,Z1746,Z1746⟩,⟨Z2669,Z6794,Z2669,Z2669⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4789,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),Z5400,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),(R (R Z5861 u63 63) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2815 126),Z6848,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,Z4931,Z290,Z290⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5502 u63 63) u91 91) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2059 104),Z6120,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3079,Z7227,Z3079,Z3079⟩⟩,⟨⟨Z486,(R (R (R Z5053 u63 63) u117 117) u127 127),Z486,Z486⟩,⟨(R u121 Z1279 121),Z5650,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,(R Z6412 u28 28),Z2261,Z2261⟩,⟨Z3447,(R Z7765 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z651 u69 69),(R Z5299 u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5750,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2541 121),Z6620,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4839 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,(R (R Z5419 u91 91) u100 100),Z915,Z915⟩,⟨Z1888,Z5962,Z1888,Z1888⟩,⟨Z2878,Z6885,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),(R Z4952 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5530 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6168,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7502 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z5211 u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1340 u94 94),(R Z5680 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2295,Z6460,Z2295,Z2295⟩,⟨Z3545,Z7827,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z5322 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1649 80),(R (R Z5778 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2612 u116 116),Z6672,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4864 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),(R (R Z5452 u91 91) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6008,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z6906,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4997 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5578,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u110 110),(R Z6228 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3326,(R Z7610 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z582,Z5239,Z582,Z582⟩,⟨(R u84 Z1438 84),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,Z6518,Z2401,Z2401⟩,Z3649⟩,⟨⟨(R u80 Z790 80),(R Z5353 u100 100),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u65 Z1704 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z6738 u28 28),Z2656,Z2656⟩,Z4642⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4893 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1049,(R Z5481 u91 91),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z6056,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7107,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z464,(R Z5032 u117 117),Z464,Z464⟩,⟨(R u84 Z1215 84),Z5611,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2235 107),Z6354,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3386,(R Z7734 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z620,Z5271,Z620,Z620⟩,⟨(R Z1495 u94 94),(R (R Z5716 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R Z6562 u28 28) u116 116),(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176)⟩,Z3821⟩,⟨⟨(R u1 Z827 1),Z5374,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,Z5844,Z1758,Z1758⟩,⟨Z2677,(R Z6808 u28 28),Z2677,Z2677⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4798 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R Z5404 u117 117),Z897,Z897⟩,⟨Z1826,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1826,Z1826⟩,⟨Z2825,Z6856,Z2825,Z2825⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4936 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1108,(R Z5506 u91 91),Z1108,Z1108⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),(R Z6130 u28 28),(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7255 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z490,(R Z5193 u91 91),Z490,Z490⟩,⟨Z1296,(R (R Z5659 u100 100) u117 117),Z1296,Z1296⟩,⟨(R Z2267 u43 43),Z6422,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3491,(R Z7774 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z5306 u63 63) u127 127),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1606,Z5766,Z1606,Z1606⟩,⟨Z2560,Z6628,Z2560,Z2560⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4844 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R Z5429 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,Z5976,Z1897,Z1897⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6890,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4960 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5546,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6188,Z2136,Z2136⟩,⟨(R u126 Z3302 126),Z7531,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z550,(R Z5216 u91 91),Z550,Z550⟩,⟨Z1359,(R Z5685 u100 100),Z1359,Z1359⟩,⟨Z2313,Z6480,Z2313,Z2313⟩,⟨Z3606,(R Z7838 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R (R Z5782 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2619,(R Z6704 u116 116),Z2619,Z2619⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5459 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1953 104),(R Z6022 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2949 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5584,Z1182,Z1182⟩,⟨(R u107 Z2216 107),Z6248,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3353,(R Z7633 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z586,(R (R Z5246 u63 63) u127 127),Z586,Z586⟩,⟨Z1447,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1447,Z1447⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6528 u116 116),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3666⟩,⟨⟨(R u80 Z797 80),(R Z5358 u100 100),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1724,(R Z5832 u117 117),Z1724,Z1724⟩,⟨(R Z2660 u116 116),Z6753,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4898 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R Z5488 u91 91),Z1060,Z1060⟩,⟨(R u7 Z1997 7),(R Z6064 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z472,Z5039,Z472,Z472⟩,⟨Z1223,(R Z5628 u117 117),Z1223,Z1223⟩,⟨(R u107 Z2239 107),(R Z6362 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3413,(R Z7741 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z626,Z5275,Z626,Z626⟩,⟨Z1499,Z5735,Z1499,Z1499⟩,⟨(R u104 Z2488 104),Z6576,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3825⟩,⟨⟨(R u65 Z847 65),(R Z5378 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2688 u20 20),Z6822,(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4774,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5391,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5854,Z1788,Z1788⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6835,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z259,(R (R Z4903 u63 63) u127 127),Z259,Z259⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5494 u91 91),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2016 71),Z6086,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z7150 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z479,Z5045,Z479,Z479⟩,⟨(R u57 Z1242 57),Z5641,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z6386,Z2254,Z2254⟩,⟨Z3427,(R Z7750 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z635,(R (R Z5291 u63 63) u127 127),Z635,Z635⟩,⟨(R Z1577 u63 63),Z5741,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u80 Z2499 80),(R Z6596 u116 116),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4812 u63 63) u91 91) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R (R Z5411 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1834,Z1834⟩,⟨Z2857,Z6866,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z304 7),Z4944,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),(R Z5517 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z6144,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3121 u116 116),(R Z7288 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z514,Z5201,Z514,Z514⟩,⟨Z1317,(R Z5665 u100 100),Z1317,Z1317⟩,⟨(R u107 Z2275 107),(R Z6442 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3505,Z7799,Z3505,Z3505⟩⟩,⟨⟨Z683,(R (R Z5311 u63 63) u127 127),Z683,Z683⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5771,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6648 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4852,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u91 91),(R (R Z5444 u91 91) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5988,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u104 Z2914 104),Z6895,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z387,Z4977,Z387,Z387⟩,⟨(R u71 Z1158 71),(R (R Z5565 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6202,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R Z3315 u127 127),(R Z7590 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z575,(R (R (R Z5221 u63 63) u91 91) u127 127),Z575,Z575⟩,⟨(R u84 Z1431 84),(R Z5690 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2336,(R Z6494 u28 28),Z2336,Z2336⟩,Z3632⟩,⟨⟨(R u71 Z746 71),Z5338,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,Z6717,Z2626,Z2626⟩,(R (R (R Z4510 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5465 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1962 104),Z6032,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2954 121),(R Z7043 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z450,Z5013,Z450,Z450⟩,⟨(R Z1203 u20 20),(R Z5593 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2223 107),Z6268,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3373,Z7659,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z591 80),(R Z5255 u100 100),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z5706 u63 63) u100 100) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2432 107),(R Z6542 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3732⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z5363,(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1736,(R (R Z5837 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2665,(R Z6762 u116 116),Z2665,Z2665⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4782,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z5397,Z882,Z882⟩,⟨(R u107 Z1802 107),(R Z5858 u117 117),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2809 126),(R Z6841 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z269,Z4926,Z269,Z269⟩,⟨Z1082,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z6104,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7203,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z483,(R (R Z5050 u63 63) u127 127),Z483,Z483⟩,⟨(R u121 Z1268 121),(R Z5647 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,Z6404,Z2258,Z2258⟩,⟨Z3443,(R (R Z7757 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z647 u69 69),Z5296,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1582,(R (R Z5746 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u57 Z2512 57),Z6608,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4042⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4825 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z908,Z5415,Z908,Z908⟩,⟨Z1876,Z5956,Z1876,Z1876⟩,⟨(R Z2874 u117 117),Z6880,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4948 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R Z5527 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),Z6160,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3195 126),(R Z7354 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z519 u43 43),Z5206,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1337 u94 94),(R Z5669 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2284,Z6450,Z2284,Z2284⟩,⟨Z3521,(R Z7817 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R Z5316 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1640 80),(R Z5775 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2608 u116 116),Z6664,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R (R Z5449 u91 91) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z6900,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4992 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),Z5575,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,Z6218,Z2171,Z2171⟩,⟨Z3322,(R (R Z7595 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z579 80),Z5233,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u84 Z1435 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2345 u110 110),Z6506,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3644⟩,⟨⟨(R u80 Z785 80),Z5350,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6727,Z2651,Z2651⟩,Z4582⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4890 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,(R Z5470 u91 91),Z1032,Z1032⟩,⟨(R Z1975 u110 110),Z6048,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2958 121),Z7084,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z459,Z5018,Z459,Z459⟩,⟨(R u84 Z1209 84),Z5606,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2232 107),(R Z6288 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3382,Z7714,Z3382,Z3382⟩⟩,⟨⟨Z606,Z5266,Z606,Z606⟩,⟨Z1484,(R Z5713 u117 117),Z1484,Z1484⟩,⟨(R Z2451 u127 127),(R Z6554 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),(R Z5369 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z5841,Z1755,Z1755⟩,⟨Z2671,Z6795,Z2671,Z2671⟩,(R (R Z4729 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4791,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),Z5401,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1820,(R (R Z5862 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z6849,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,Z4932,Z291,Z291⟩,⟨Z1103,(R (R Z5503 u91 91) u117 117),Z1103,Z1103⟩,⟨(R u104 Z2064 104),Z6124,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7234,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z487,Z5054,Z487,Z487⟩,⟨(R u121 Z1280 121),(R (R Z5652 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,Z6416,Z2262,Z2262⟩,⟨Z3449,(R (R Z7768 u28 28) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z652,Z5301,Z652,Z652⟩,⟨(R Z1603 u127 127),(R (R Z5751 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2542 121),(R Z6622 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4841 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R Z5421 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,Z5964,Z1893,Z1893⟩,⟨Z2885,Z6887,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4954 u91 91) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6172,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3204 126),(R Z7522 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z5212 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1352,(R Z5682 u100 100),Z1352,Z1352⟩,⟨Z2306,Z6464,Z2306,Z2306⟩,⟨Z3546,(R Z7828 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5323 u91 91) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1651 80),(R Z5779 u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2613,Z6692,Z2613,Z2613⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4865,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R (R (R (R Z5453 u63 63) u91 91) u100 100) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6014,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),(R Z6961 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4998 u100 100) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R (R Z5580 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z6232,Z2186,Z2186⟩,⟨Z3328,Z7614,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z583 80),Z5241,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1439,(R (R Z5698 u100 100) u117 117),Z1439,Z1439⟩,⟨Z2403,Z6520,Z2403,Z2403⟩,Z3651⟩,⟨⟨(R u80 Z791 80),(R Z5355 u100 100),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1706,(R Z5828 u117 117),Z1706,Z1706⟩,⟨Z2657,Z6742,Z2657,Z2657⟩,(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4895,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1050,(R Z5483 u91 91),Z1050,Z1050⟩,⟨(R u7 Z1993 7),Z6058,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7114,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z467,Z5036,Z467,Z467⟩,⟨Z1217,Z5612,Z1217,Z1217⟩,⟨(R u107 Z2236 107),Z6356,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3388,(R Z7737 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z621,Z5272,Z621,Z621⟩,⟨(R Z1496 u94 94),Z5730,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),(R Z6566 u28 28),(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176)⟩,Z3822⟩,⟨⟨(R u65 Z840 65),Z5375,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),Z5845,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2678,Z6811,Z2678,Z2678⟩,(R Z4739 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4801 u91 91) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z5406,Z899,Z899⟩,⟨Z1827,Z5866,Z1827,Z1827⟩,⟨Z2826,Z6859,Z2826,Z2826⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4937 u91 91),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1112,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1112,Z1112⟩,⟨(R u104 (R Z2080 u72 72) 104),(R Z6132 u28 28),(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨Z3116,(R Z7270 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z491,(R Z5196 u100 100),Z491,Z491⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5660 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2269 107),Z6424,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3498,Z7778,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5307 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R Z5767 u63 63) u127 127),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨Z2576,Z6632,Z2576,Z2576⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4845 u100 100) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R (R Z5430 u63 63) u91 91) u127 127),Z943,Z943⟩,⟨Z1898,Z5978,Z1898,Z1898⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6891 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),(R Z4961 u91 91),(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨(R u7 Z1145 7),(R Z5547 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2140,Z6192,Z2140,Z2140⟩,⟨(R u126 Z3303 126),(R Z7568 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z555,(R Z5217 u91 91),Z555,Z555⟩,⟨Z1360,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1360,Z1360⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6484,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3608,(R Z7849 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5328 u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),(R Z5784 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6708,Z2620,Z2620⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5460 u91 91) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1954 104),(R Z6024 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2950 121),Z7001,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5006,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,(R (R Z5585 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u107 Z2217 107),Z6252,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3355,(R Z7643 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z587,(R Z5248 u100 100),Z587,Z587⟩,⟨Z1458,(R (R Z5702 u100 100) u117 117),Z1458,Z1458⟩,⟨(R (R Z2427 u43 43) u63 63),Z6532,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3668⟩,⟨⟨(R u80 Z800 80),(R (R Z5359 u100 100) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1726,(R Z5833 u117 117),Z1726,Z1726⟩,⟨(R Z2661 u116 116),(R Z6754 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4899 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u69 69),(R Z5489 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6068,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z473,Z5040,Z473,Z473⟩,⟨(R u84 Z1226 84),(R (R Z5631 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2240 107),(R Z6364 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3415,(R Z7742 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z628,(R (R Z5276 u63 63) u127 127),Z628,Z628⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨(R u104 (R u80 Z2489 80) 104),Z6580,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,Z3854⟩,⟨⟨(R u65 Z849 65),Z5379,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z5850,Z1763,Z1763⟩,⟨(R Z2689 u20 20),Z6825,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38962 ok38962)
