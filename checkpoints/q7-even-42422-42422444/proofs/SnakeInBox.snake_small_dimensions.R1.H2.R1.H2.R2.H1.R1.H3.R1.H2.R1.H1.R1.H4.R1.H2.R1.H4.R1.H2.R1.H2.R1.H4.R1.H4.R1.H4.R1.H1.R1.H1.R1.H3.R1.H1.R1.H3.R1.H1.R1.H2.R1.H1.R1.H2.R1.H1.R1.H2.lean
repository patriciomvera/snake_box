import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s23752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112155286732828) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 9150566957436944203852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860459299010) (lf 909815092638990368) (lf 119860459299010) (lf 119860459299010)) (lf 66528440295513)) (node (node (lf 221195) (lf 9150422824656682041388) (lf 221195) (lf 221195)) (node (lf 24741830492172) (lf 1103492968507588616) (lf 24741830492172) (lf 24741830492172)) (lf 14295916691) (lf 3195173)) (node (node (lf 14161207443) (lf 1008926169741606964) (lf 14161207443) (lf 14161207443)) (node (lf 12416508055) (lf 134703462678598) (lf 12416508055) (lf 12416508055)) (lf 1843423) (lf 116557292929076)) (node (node (lf 120409073901723) (lf 7822338327135587500096) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926090784102505085681668) (lf 7453178237092054122508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129454243941) (lf 900803493190074392))) (node (node (node (lf 1335431) (lf 1026926274868150300) (lf 1335431) (lf 1335431)) (node (lf 1324083581831888902) (lf 1008922871877861460) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14832738445) (lf 107764488405060) (lf 14832738445) (lf 14832738445)) (lf 17181819102)) (node (node (lf 253969) (lf 8412697176895033917484) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 1103472078591655956) (lf 4228243495) (lf 4228243495)) (lf 1098995421161226388) (lf 3309873)) (node (node (lf 83572884127876) (lf 1117019159478976564) (lf 83572884127876) (lf 83572884127876)) (node (lf 1531963) (lf 6493929528659879837704) (lf 1531963) (lf 1531963)) (lf 6510280736) (lf 954873081225707592)) (node (node (lf 2214846491) (lf 1026926275271098432) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 828747003763834900) (lf 125908377182341) (lf 125908377182341)) (lf 16175177957) (lf 7379562404179991855128))) (node (node (node (lf 9463472261) (lf 1008922871206674460) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 8855464095949909688410) (lf 12416508041) (lf 12416508041)) (node (lf 14966972615) (lf 999907975907491910) (lf 14966972615) (lf 14966972615)) (lf 3227907)) (node (node (lf 1695879) (lf 1080966172666970164) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 1103489671583268896) (lf 11879702701) (lf 11879702701)) (lf 48933972287513) (lf 3318163)) (node (node (lf 1253527) (lf 9150485882748046737466) (lf 1253527) (lf 1253527)) (node (lf 1581121) (lf 882806691161735176) (lf 1581121) (lf 1581121)) (lf 15369789603) (lf 1026943867054456843)) (node (node (lf 1318945) (lf 8265096218100487585864) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 7453250300183650320406) (lf 127007486189767) (lf 127007486189767)) (lf 16040911023) (lf 8486421091800106762264))) (node (node (node (lf 1237127) (lf 1080989262411497500) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 9150621013826612281444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 16175079569) (lf 3244303)) (node (node (lf 10805715081) (lf 109958276907060) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 1103490772168654896) (lf 1466419) (lf 1466419)) (lf 999920078253867162) (lf 1026904286984699928)) (node (node (lf 88520954929289) (lf 8486529196882861523002) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624713411) (lf 6124985642184786214924) (lf 13624713411) (lf 13624713411)) (lf 1892455) (lf 900803493189877784)) (node (node (lf 1008911880453079184) (lf 9150593976835685220424) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 110514274869385) (lf 891797394520850458) (lf 110514274869385) (lf 110514274869385)) (lf 811091) (lf 8855446045267516456984)))) (node (node (node (node (lf 155659) (lf 125351036878876) (lf 155659) (lf 155659)) (node (lf 29140078338053) (lf 8855464088253328293964) (lf 29140078338053) (lf 29140078338053)) (node (lf 5167988804) (lf 7305703376888051138596) (lf 5167988804) (lf 5167988804)) (lf 8121024600)) (node (node (lf 42334217805837) (lf 7822320301741961707564) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 1103463281961631756) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14698569923) (lf 3227943)) (node (node (lf 1220629) (lf 1117012562409111604) (lf 1220629) (lf 1220629)) (node (lf 101167016493206) (lf 16442523736) (lf 101167016493206) (lf 101167016493206)) (lf 14967070927) (lf 136348502523956)) (node (node (lf 119859250970779) (lf 8043735284817523802176) (lf 119859250970779) (lf 119859250970779)) (node (lf 125907571876035) (lf 828752500785184780) (lf 125907571876035) (lf 125907571876035)) (lf 62129454243913) (lf 1008889885857579032))) (node (node (node (lf 1597603) (lf 981894675969933340) (lf 1597603) (lf 1597603)) (node (lf 1368227) (lf 1026937270387376212) (lf 1368227) (lf 1368227)) (node (lf 6375989323) (lf 12348883032) (lf 6375989323) (lf 6375989323)) (lf 2105593)) (node (node (lf 385035) (lf 8486511174787770613804) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 1103489670777962516) (lf 11879702695) (lf 11879702695)) (lf 14967005335) (lf 3350935)) (node (node (lf 116558232961156) (lf 7379562422871689527354) (lf 116558232961156) (lf 116558232961156)) (node (lf 34088820293658) (lf 675614717875765256) (lf 34088820293658) (lf 34088820293658)) (lf 15101321377) (lf 1117002667811340360)) (node (node (lf 2080595991) (lf 9150620994035402981440) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 7453223277486374420500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676909) (lf 8486367048604578218008))) (node (node (node (lf 10000375941) (lf 1080980466318344220) (lf 10000375941) (lf 10000375941)) (node (lf 828759099600830600) (lf 1117012562409242714) (lf 828759099600830600) (lf 828759099600830600)) (lf 16174932173) (lf 3326211)) (node (node (lf 927837191354318982) (lf 981890277923356724) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16174686383) (lf 1103489671851704356) (lf 16174686383) (lf 16174686383)) (lf 66526963769369) (lf 3187075)) (node (node (lf 18143619768341) (lf 8265096210403906191418) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362469408) (lf 7305793433487435923464) (lf 4362469408) (lf 4362469408)) (lf 1876069) (lf 1117015861950873696)) (node (node (lf 53330676293661) (lf 8855392028460266979400) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 891795195497594902) (lf 1646665) (lf 1646665)) (lf 7584202856) (lf 8412670144302153367576))) (node (node (node (lf 9739988966106397196292) (lf 1117019159478976540) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 1080990361923174502) (lf 837765199746654370) (lf 837765199746654370)) (lf 1080987069697327248) (lf 3227925)) (node (node (lf 1319057) (lf 1008918473160097844) (lf 1319057) (lf 1319057)) (node (lf 3959840787) (lf 134703329247300) (lf 3959840787) (lf 3959840787)) (lf 15101305051) (lf 1116976278524854279)) (node (node (lf 101715094446217) (lf 9150620990736868098106) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161600707) (lf 666609714825691148) (lf 14161600707) (lf 14161600707)) (lf 57731273252903) (lf 1035911484024258584)) (node (node (lf 2885984291) (lf 9150611991234194735176) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 792721502327144480) (lf 1663051) (lf 1663051)) (lf 2007267) (lf 8855464059666025971736)))) (node (node (node (node (lf 548883) (lf 136347495333916) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 9150666036628746534988) (lf 11611185315) (lf 11611185315)) (node (lf 13758980293) (lf 891803991590617126) (lf 13758980293) (lf 13758980293)) (lf 2105589)) (node (node (lf 112711552868493) (lf 8486403088396713525292) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1103489670241091596) (lf 1433647) (lf 1433647)) (lf 48933972254741) (lf 3162411)) (node (node (lf 46731190542357) (lf 1080987063388209204) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526425) (lf 5682227753418909384712) (lf 12953526425) (lf 12953526425)) (lf 14967070879) (lf 954868683179196480)) (node (node (lf 18143888236557) (lf 9150539929242110165056) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747322053) (lf 7305703363693911605260) (lf 117111747322053) (lf 117111747322053)) (lf 66527500738633) (lf 1080947480969248792))) (node (node (node (lf 1409359877) (lf 109958276907036) (lf 1409359877) (lf 1409359877)) (node (lf 1892519) (lf 9150621005030519259220) (lf 1892519) (lf 1892519)) (node (lf 7449862223) (lf 891820484265033796) (lf 7449862223) (lf 7449862223)) (lf 17249018097)) (node (node (lf 647215) (lf 1116987273641803820) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 134700107366420) (lf 16040452263) (lf 16040452263)) (lf 14899888278) (lf 3162439)) (node (node (lf 10256524826167014998022) (lf 7527172404258653405242) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550815898) (lf 6493974564656153624584) (lf 12550815898) (lf 12550815898)) (lf 1153045214564941984) (lf 116555346771979)) (node (node (lf 6375596055) (lf 8043699260418551283784) (lf 6375596055) (lf 6375596055)) (node (lf 12027628456416746422278) (lf 891794095985967124) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 62129856929871) (lf 8265042148516679974936))) (node (node (node (lf 13221666949) (lf 1035947767908483100) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275464) (lf 8855464099248444571744) (lf 101166882275464) (lf 101166882275464)) (lf 15101173961) (lf 3260681)) (node (node (lf 3288473613) (lf 105560230330420) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 134701181108260) (lf 16174686381) (lf 16174686381)) (lf 51683154083914) (lf 83571943833624)) (node (node (lf 48930482233367) (lf 8486484160886587736122) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115221553312) (lf 891787499989942280) (lf 106115221553312) (lf 106115221553312)) (lf 57181383442468) (lf 1117018060974129252)) (node (node (lf 87046201075363972919787536) (lf 8486484168583169130568) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333745223) (lf 828750302701420570) (lf 57730333745223) (lf 57730333745223)) (lf 17248952559) (lf 9150539907251877609496))) (node (node (node (lf 9740205143287027277830) (lf 954857684640104492) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102266259726498) (lf 1103458883646619656) (lf 102266259726498) (lf 102266259726498)) (lf 6107603027) (lf 3277079)) (node (node (lf 1812111379) (lf 1117004865827602484) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 16443179112) (lf 12550824099) (lf 12550824099)) (lf 15101305037) (lf 125353386082332)) (node (node (lf 828746454143238280) (lf 7822320312737077985344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 666609716570521612) (lf 1613893) (lf 1613893)) (lf 131407143526567) (lf 774702702281457688)) (node (node (lf 11476967587) (lf 1080973869248757832) (lf 11476967587) (lf 11476967587)) (node (lf 58829174300739) (lf 101165808025632) (lf 58829174300739) (lf 58829174300739)) (lf 1859763) (lf 9150620972045170425880)))) (node (node (node (node (lf 1204357) (lf 1026922976333217820) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 8855419056655101018196) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871693) (lf 101166479114282) (lf 130305886871693) (lf 130305886871693)) (lf 2007261)) (node (node (lf 918828891648401540) (lf 8043735273822407524396) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485359) (lf 134699570495500) (lf 7449485359) (lf 7449485359)) (lf 48384216432660) (lf 3178801)) (node (node (lf 46732801122309) (lf 1080989262411497524) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953526425) (lf 630578720528236552) (lf 12953526425) (lf 12953526425)) (lf 53332690018337) (lf 1116998269764829248)) (node (node (lf 17594132414476) (lf 8412724209487914467392) (lf 17594132414476) (lf 17594132414476)) (node (lf 125907571875973) (lf 891789699013197836) (lf 125907571875973) (lf 125907571875973)) (lf 60480320979018) (lf 8264979098121896673304))) (node (node (node (lf 2483134469) (lf 1026932871938015260) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 8486511200076538052698) (lf 12416508069) (lf 12416508069)) (node (lf 1958095) (lf 107759119564868) (lf 1958095) (lf 1958095)) (lf 17248821441)) (node (node (lf 1433745) (lf 981886979388424244) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 1103490770423824406) (lf 62126769446929) (lf 62126769446929)) (lf 53332287332425) (lf 3342663)) (node (node (lf 10268893331) (lf 8412616119798322495546) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244511) (lf 720650713075810312) (lf 35738356244511) (lf 35738356244511)) (lf 6778806339) (lf 1008926172358901850)) (node (node (lf 14966595743) (lf 918844282260521032) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 7453178242589612261398) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507192058031) (lf 9150485864056349065240))) (node (node (node (lf 188423) (lf 1035951066443415580) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 1117015860944126048) (lf 58827831894059) (lf 58827831894059)) (lf 16174915729) (lf 3195149)) (node (node (lf 9731940489) (lf 981894675969933364) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 134701315325990) (lf 16174817457) (lf 16174817457)) (lf 122610379350171) (lf 954846692946640920)) (node (node (lf 48929945329673) (lf 8486511182484352008250) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 5534689831825006821388) (lf 4765294659) (lf 4765294659)) (lf 1099008066820260004) (lf 1117024658043895920)) (node (node (lf 123708011454617) (lf 8412724213885960978504) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166948361) (lf 7453250302382673575962) (lf 48933166948361) (lf 48933166948361)) (lf 1153054011731837104) (lf 9150566928849641881624))) (node (node (node (lf 13490069641) (lf 1080958476085526572) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 1103478674856214536) (lf 24741897609229) (lf 24741897609229)) (lf 6107586579) (lf 3244315)) (node (node (lf 12013707411) (lf 1035944469373550644) (lf 12013707411) (lf 12013707411)) (node (lf 3557179412) (lf 1103492972534120516) (lf 3557179412) (lf 3557179412)) (lf 53332690034767) (lf 136347495137291)) (node (node (lf 50031738724379) (lf 8486403099391829803072) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 7305586270103599759372) (lf 46734412161093) (lf 46734412161093)) (lf 130857387704486) (lf 8412490000317058220056)) (node (node (lf 12013854883) (lf 8412670172889455689804) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 891800693055733792) (lf 120410282221763) (lf 120410282221763)) (lf 2007269) (lf 900814488306286620))))) (node (node (node (node (node (lf 155653) (lf 116553870114844) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 8412724216084984234060) (lf 1351717) (lf 1351717)) (node (lf 119860593516738) (lf 87967910264864) (lf 119860593516738) (lf 119860593516738)) (lf 66528373178456)) (node (node (lf 352267) (lf 7379562415175108132908) (lf 352267) (lf 352267)) (node (lf 26391299260428) (lf 134699301928968) (lf 26391299260428) (lf 26391299260428)) (lf 1794259) (lf 3309861)) (node (node (lf 12013756563) (lf 1026940568519524404) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 134703462809670) (lf 12013854871) (lf 12013854871)) (lf 15101321375) (lf 123154362794036)) (node (node (lf 120409073868947) (lf 8412634137495366893632) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 6051252709085342334988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500755045) (lf 918817891967991832))) (node (node (node (lf 1597575) (lf 1035933474257109020) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 8855446078252865290324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854107422429315212) (lf 108863999901766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2097390)) (node (node (lf 385041) (lf 8486484153190006341676) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1103473178103300116) (lf 7449468967) (lf 7449468967)) (lf 9003002017000365523092) (lf 3244351)) (node (node (lf 954846693886673028) (lf 131948912394292) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 828744803935240200) (lf 34638576050203) (lf 34638576050203)) (lf 15101321437) (lf 1008916276754251848)) (node (node (lf 2214846487) (lf 8855464081656258527296) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167502018) (lf 6051252713483388846100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175177933) (lf 7822284261949826400280))) (node (node (node (lf 10000343173) (lf 1026937269984591900) (lf 10000343173) (lf 10000343173)) (node (lf 12416589989) (lf 9150612001129799385178) (lf 12416589989) (lf 12416589989)) (node (lf 16040714439) (lf 1071965570348154950) (lf 16040714439) (lf 16040714439)) (lf 3252619)) (node (node (lf 1433759) (lf 1116994970222805044) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 134700912672800) (lf 106114751783085) (lf 106114751783085)) (lf 66526426865689) (lf 3342697)) (node (node (lf 1237139) (lf 8265060181606887161914) (lf 1237139) (lf 1237139)) (node (lf 35738356162593) (lf 891813890416492552) (lf 35738356162593) (lf 35738356162593)) (lf 15504007363) (lf 1035951068658057312)) (node (node (lf 53330676293663) (lf 8412670170690432434248) (lf 53330676293663) (lf 53330676293663)) (node (lf 15503794375) (lf 792716003695263766) (lf 15503794375) (lf 15503794375)) (lf 1080995317645164718) (lf 9150503878454858579992))) (node (node (node (lf 1368199) (lf 1117018059967332380) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 1080989262411546724) (lf 102816082665643) (lf 102816082665643)) (lf 1080987069697327304) (lf 3260687)) (node (node (lf 11879456905) (lf 1080973869248479284) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 1103492971191943216) (lf 3959857203) (lf 3959857203)) (lf 999920078253801626) (lf 1026904284635267083)) (node (node (lf 101715631349911) (lf 8855464078357723643962) (lf 101715631349911) (lf 101715631349911)) (node (lf 14161584323) (lf 6272559594774731063308) (lf 14161584323) (lf 14161584323)) (lf 65428391796839) (lf 954846689523630104)) (node (node (lf 8265006124671624741008) (lf 8486529204579442917448) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490512009) (lf 828752502127362080) (lf 13490512009) (lf 13490512009)) (lf 811059) (lf 9150593950447406153752)))) (node (node (node (node (lf 286731) (lf 126450682724380) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 9150611993433217990732) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167988748) (lf 101166076461092) (lf 5167988748) (lf 5167988748)) (lf 17181909236)) (node (node (lf 80999653353768227677749252) (lf 8043681230626878980140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 1103472078054785036) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14698569875) (lf 3260711)) (node (node (lf 29139004465171) (lf 1026943867054456884) (lf 29139004465171) (lf 29139004465171)) (node (lf 12349390998) (lf 134706147213400) (lf 12349390998) (lf 12349390998)) (lf 1827035) (lf 136347495333899)) (node (node (lf 119859250946194) (lf 8265096213702441074752) (lf 119859250946194) (lf 119859250946194)) (node (lf 117111747289283) (lf 7305649320498383061004) (lf 117111747289283) (lf 117111747289283)) (lf 66527500755017) (lf 1026904284635496472))) (node (node (node (lf 873787397950718084) (lf 1008916274136809500) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 8855464092651374805076) (lf 15503515811) (lf 15503515811)) (node (lf 7449731147) (lf 108857557303358) (lf 7449731147) (lf 7449731147)) (lf 2105585)) (node (node (lf 647179) (lf 9150593961442522431532) (lf 647179) (lf 647179)) (node (lf 16040468655) (lf 1103490770289606676) (lf 16040468655) (lf 16040468655)) (lf 14161600663) (lf 3178821)) (node (node (lf 116558434312324) (lf 8043645209526441345082) (lf 116558434312324) (lf 116558434312324)) (node (lf 32438948806682) (lf 5903651732698609958920) (lf 32438948806682) (lf 32438948806682)) (lf 141302345490593) (lf 1117004865827602439)) (node (node (lf 4228112411) (lf 1116998268758081600) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 7453250299084138692628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906480301) (lf 9150449835259330035736))) (node (node (node (lf 11074117765) (lf 1117009263874179100) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275492) (lf 9150666044325327929434) (lf 101166882275492) (lf 101166882275492)) (lf 15101190345) (lf 3178761)) (node (node (lf 1187857) (lf 1008911876090232884) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 1103490771363348516) (lf 132504104607919) (lf 132504104607919)) (lf 66526426767385) (lf 3219847)) (node (node (lf 13745439023113) (lf 8412670162993851039802) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288670369) (lf 882780299661443080) (lf 106115288670369) (lf 106115288670369)) (lf 55531981545509) (lf 1117015860944044043)) (node (node (lf 53330676293657) (lf 9150539933640156676168) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964805) (lf 891795196571336726) (lf 48933166964805) (lf 48933166964805)) (lf 62129789796400) (lf 8486457120597125791768))) (node (node (node (lf 79791760533807327459983364) (lf 136347495776284) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95669055742114) (lf 1117019159479009382) (lf 95669055742114) (lf 95669055742114)) (lf 1080987069697294480) (lf 3162391)) (node (node (lf 1450129) (lf 1026932871938015284) (lf 1450129) (lf 1450129)) (node (lf 1532083) (lf 134703463465030) (lf 1532083) (lf 1532083)) (lf 14832853205) (lf 1116976279532273688)) (node (node (lf 101715631349897) (lf 1116994970223198266) (lf 101715631349897) (lf 101715631349897)) (node (lf 15235342531) (lf 7231790286609372577804) (lf 15235342531) (lf 15235342531)) (lf 61029808136231) (lf 83569997479960)) (node (node (lf 3422855203) (lf 1035937872572366920) (lf 3422855203) (lf 3422855203)) (node (lf 58829174317131) (lf 882806692772347936) (lf 58829174317131) (lf 58829174317131)) (lf 2007251) (lf 9150611964845915668504)))) (node (node (node (node (lf 548899) (lf 900822184887795740) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 8265123246295321624660) (lf 15369281699) (lf 15369281699)) (node (lf 14832738507) (lf 891803992664358950) (lf 14832738507) (lf 14832738507)) (lf 2105581)) (node (node (lf 112711552835717) (lf 900814490588217388) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 1103490769752735756) (lf 3288719403) (lf 3288719403)) (lf 48384216547396) (lf 3195179)) (node (node (lf 46732801155093) (lf 1117015860944044084) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515673) (lf 5903588682303826657288) (lf 1515673) (lf 1515673)) (lf 1827023) (lf 1026926277217255488)) (node (node (lf 15944730714125) (lf 8412697187890150195264) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 101164465848332) (lf 125907840344261) (lf 125907840344261)) (lf 66528037642313) (lf 1116976278525083672))) (node (node (node (lf 2483101701) (lf 1080973869248479260) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 1117009263874359380) (lf 15503515811) (lf 15503515811)) (node (lf 1695947) (lf 891820485338775620) (lf 1695947) (lf 1695947)) (lf 17249018049)) (node (node (lf 81605370723245044590002182) (lf 9150666019036560490540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1103512760522489876) (lf 1450033) (lf 1450033)) (lf 14094483606) (lf 3227975)) (node (node (lf 1252013892092182534) (lf 7822320309438543102010) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12550750362) (lf 828750301493461000) (lf 12550750362) (lf 12550750362)) (lf 1859683) (lf 1080980467862077524)) (node (node (lf 6375858207) (lf 8265060189303468556360) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 891794097059708948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856929839) (lf 8412616101106624823320))) (node (node (node (lf 13221798021) (lf 1080983764853276700) (lf 13221798021) (lf 13221798021)) (node (lf 101166882259080) (lf 9150612004428334268512) (lf 101166882259080) (lf 101166882259080)) (lf 16174915785) (lf 3293449)) (node (node (lf 2214731785) (lf 1116998268757737524) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 1103512761596231716) (lf 106114751766673) (lf 106114751766673)) (lf 51683154083866) (lf 900803497418096664)) (node (node (lf 48929945346057) (lf 8855419042361449857082) (lf 48929945346057) (lf 48929945346057)) (node (lf 140750441873584) (lf 909801897425715208) (lf 140750441873584) (lf 140750441873584)) (lf 55531914428452) (lf 126450951569419)) (node (node (lf 106113677910169) (lf 981894677043822664) (lf 106113677910169) (lf 106113677910169)) (node (lf 48933166964745) (lf 7453205266386399789082) (lf 48933166964745) (lf 48933166964745)) (lf 16175194289) (lf 8265123213309972791320))) (node (node (node (lf 10268778629) (lf 981879282806980652) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 1103463281693196296) (lf 1417261) (lf 1417261)) (lf 5704933443) (lf 3293463)) (node (node (lf 1812127763) (lf 981901273039798324) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 134706147819630) (lf 12550824083) (lf 12550824083)) (lf 14832804045) (lf 126452897726492)) (node (node (lf 828750302635278472) (lf 8043681241621995257920) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 46734143692867) (lf 8191020978444014092300) (lf 46734143692867) (lf 46734143692867)) (lf 127008828350631) (lf 7379472332187444281368)) (node (node (lf 12013838499) (lf 1117002666804592712) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 7305793446681575456800) (lf 58829979639883) (lf 58829979639883)) (lf 1728691) (lf 1116976278525526040)))) (node (node (node (node (lf 1335429) (lf 1116994970222805020) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 9150566961834990714964) (lf 15369281669) (lf 15369281669)) (node (lf 14832738501) (lf 909820590197129258) (lf 14832738501) (lf 14832738501)) (lf 1941725)) (node (node (lf 112161729937549) (lf 8265096202707324796972) (lf 112161729937549) (lf 112161729937549)) (node (lf 3154468903) (lf 1103512759985618956) (lf 3154468903) (lf 3154468903)) (lf 121510330671253) (lf 3211569)) (node (node (lf 83418980732527781374738436) (lf 1117018059967332404) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688377) (lf 7305577260705321746440) (lf 16711688377) (lf 16711688377)) (lf 6510329944) (lf 1116998268757737483)) (node (node (lf 15944663597068) (lf 8486511185782886891584) (lf 15944663597068) (lf 15944663597068)) (node (lf 125908377247941) (lf 8781541968785162420236) (lf 125908377247941) (lf 125908377247941)) (lf 60480320978986) (lf 8412553050711841521688))) (node (node (node (lf 2483200005) (lf 1035940071326973980) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 8855446081551400173658) (lf 11208532105) (lf 11208532105)) (node (lf 13893198023) (lf 909835983359918150) (lf 13893198023) (lf 13893198023)) (lf 3162371)) (node (node (lf 1695889) (lf 1008908577555300404) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 134700241453078) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 66526963769429) (lf 3342667)) (node (node (lf 10268893331) (lf 8486403096093294919738) (lf 10268893331) (lf 10268893331)) (node (lf 11732417495893935505438) (lf 720650714149552136) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 7181492323) (lf 1035947767908483083)) (node (node (lf 10671579287) (lf 8855355999663247949896) (lf 10671579287) (lf 10671579287)) (node (lf 13490512067) (lf 720658409657204758) (lf 13490512067) (lf 13490512067)) (lf 16175194319) (lf 7822338305145354944536))) (node (node (node (lf 319495) (lf 1117015860944044060) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 9150666047623862812768) (lf 58827831861283) (lf 58827831861283)) (lf 16175079625) (lf 3244301)) (node (node (lf 10805715085) (lf 1008916274136809524) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 1103512761730449446) (lf 16174686353) (lf 16174686353)) (lf 122610245066907) (lf 954846689523597323)) (node (node (lf 48930482233353) (lf 1008908578226700346) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 5682263784414951669772) (lf 5033730115) (lf 5033730115)) (lf 1099004218327990436) (lf 774702701744455704)) (node (node (lf 864779649745617040) (lf 8486511190180933402696) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729259970569) (lf 765696606027989018) (lf 57729259970569) (lf 57729259970569)) (lf 974947) (lf 8412724187497681911832))) (node (node (node (lf 13490135177) (lf 1116987273641361452) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 134702523547656) (lf 26941055082509) (lf 26941055082509)) (lf 1745107) (lf 3277083)) (node (node (lf 14161191059) (lf 116555346772020) (lf 14161191059) (lf 14161191059)) (node (lf 29140413874196) (lf 134703328460868) (lf 29140413874196) (lf 29140413874196)) (lf 1576312102422429726) (lf 900814488306286599)) (node (node (lf 85232590831888008332066826) (lf 900825485704495168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 6051225687487578062860) (lf 55530505183301) (lf 55530505183301)) (lf 127008761233574) (lf 8855211858086892765208)) (node (node (lf 15235080355) (lf 8855392030659290234956) (lf 15235080355) (lf 15235080355)) (node (lf 981897982156300482) (lf 891800694129475616) (lf 981897982156300482) (lf 981897982156300482)) (lf 2007253) (lf 954857684640038940))))) (node (node (node (node (node (lf 286725) (lf 119852807651356) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 9150593979034708475980) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 7231889378995314442276) (lf 1679437) (lf 1679437)) (lf 8121139304)) (node (node (lf 614411) (lf 9150449846254446313516) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 134699302060040) (lf 95119232770189) (lf 95119232770189)) (lf 1728707) (lf 3162407)) (node (node (lf 14161240211) (lf 1035947767908483124) (lf 14161240211) (lf 14161240211)) (node (lf 12349489318) (lf 1103512763877933126) (lf 12349489318) (lf 12349489318)) (lf 15101321423) (lf 9060565044)) (node (node (lf 102265185853586) (lf 8486421113790339317824) (lf 102265185853586) (lf 102265185853586)) (node (lf 97926681115943859833552900) (lf 828750301761896460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 57731273498697) (lf 954846689523826712))) (node (node (node (lf 1335443) (lf 1116998268757737500) (lf 1335443) (lf 1335443)) (node (lf 1324114368157466630) (lf 9150593983432754987092) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1695823) (lf 108864000032838) (lf 1695823) (lf 1695823)) (lf 2097374)) (node (node (lf 647185) (lf 8855419034664868462636) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 1103478675661520916) (lf 7449600047) (lf 7449600047)) (lf 1098999269653250196) (lf 3277119)) (node (node (lf 116558434312338) (lf 136347495776308) (lf 116558434312338) (lf 116558434312338)) (node (lf 32439015923739) (lf 7305586267904576503816) (lf 32439015923739) (lf 32439015923739)) (lf 123710025212065) (lf 1035937874518523976)) (node (node (lf 4228128799) (lf 9150611986836148224064) (lf 4228128799) (lf 4228128799)) (node (lf 7822338331541218279556) (lf 828750302298767380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175177901) (lf 8043645190834743672856))) (node (node (node (lf 11074084997) (lf 1035944469373550620) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 8855473103149164445786) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 122052770775128) (lf 16040845519) (lf 16040845519)) (lf 3293443)) (node (node (lf 1695903) (lf 900825483422728244) (lf 1695903) (lf 1695903)) (node (lf 132503030849709) (lf 1103478676735262756) (lf 132503030849709) (lf 132503030849709)) (lf 66526963769417) (lf 3285391)) (node (node (lf 1302679) (lf 9150503897146556252218) (lf 1302679) (lf 1302679)) (node (lf 4362584112) (lf 101164197281800) (lf 4362584112) (lf 4362584112)) (lf 15504007331) (lf 123152416636939)) (node (node (lf 35736342732825) (lf 8486457146985404858440) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503777987) (lf 101165136805910) (lf 15503777987) (lf 15503777987)) (lf 1974385) (lf 8043735262827291246616))) (node (node (node (lf 1630343) (lf 126450951569436) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 1117018059967381604) (lf 102815948431523) (lf 102815948431523)) (lf 1008919579920498832) (lf 3293455)) (node (node (lf 1187977) (lf 1117002666804314164) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 134701986283568) (lf 3557187603) (lf 3557187603)) (lf 990912328639266970) (lf 1035911486239457304)) (node (node (lf 101715094462601) (lf 9150611983537613340730) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235326147) (lf 6493920523659648335884) (lf 15235326147) (lf 15235326147)) (lf 61029942616135) (lf 1008889885857382424)) (node (node (lf 1008911880453030032) (lf 1026930673317609544) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495625) (lf 747685504979615776) (lf 13490495625) (lf 13490495625)) (lf 679987) (lf 8486529178191163850776)))) (node (node (node (node (lf 548875) (lf 7113965596) (lf 548875) (lf 548875)) (node (lf 55528894275589) (lf 8855473095452583051340) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336164282380) (lf 7453250308979743342630) (lf 42336164282380) (lf 42336164282380)) (lf 140754200461496)) (node (node (lf 81000833945388945089052676) (lf 8265042159511796252716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062944631225090188) (lf 1103478675124649996) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1744981) (lf 3309863)) (node (node (lf 46732801122323) (lf 1035951066443415604) (lf 46732801122323) (lf 46732801122323)) (node (lf 11946737814) (lf 134706147213416) (lf 11946737814) (lf 11946737814)) (lf 14967070879) (lf 1116994971229945914)) (node (node (lf 981886983952621714) (lf 8412670166292385923136) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125907840311491) (lf 7305658327697637818380) (lf 125907840311491) (lf 125907840311491)) (lf 66528037642341) (lf 1035911484024455192))) (node (node (node (lf 1089541) (lf 1026930672914726940) (lf 1089541) (lf 1089541)) (node (lf 1433767) (lf 9150611997831264501844) (lf 1433767) (lf 1433767)) (node (lf 6375989319) (lf 108858631045182) (lf 6375989319) (lf 6375989319)) (lf 2105569)) (node (node (lf 385055) (lf 9150611975841031946284) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 1103492969312894996) (lf 11745452199) (lf 11745452199)) (lf 14966907031) (lf 3195205)) (node (node (lf 1237015) (lf 8412580091001303466042) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 7305604282303086018568) (lf 102816351084699) (lf 102816351084699)) (lf 15101304993) (lf 1008922873824018516)) (node (node (lf 6375596059) (lf 9150666030031676768320) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 7453277320681902964756) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1957999) (lf 7822320290746845429784))) (node (node (node (lf 13221601413) (lf 1008926169741606940) (lf 13221601413) (lf 13221601413)) (node (lf 96768164659336) (lf 8486529217773582450784) (lf 96768164659336) (lf 96768164659336)) (lf 16174932169) (lf 3211529)) (node (node (lf 1140957193) (lf 1026926274868150324) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 1103492970386636836) (lf 12953460909) (lf 12953460909)) (lf 1794139) (lf 83571943604235)) (node (node (lf 48929945346069) (lf 9150539925943575281722) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197695649) (lf 882780300735184904) (lf 141300197695649) (lf 141300197695649)) (lf 57731139018789) (lf 1035953267681312868)) (node (node (lf 53330676293649) (lf 8265123239698251857992) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259987013) (lf 82470352125974) (lf 57729259987013) (lf 57729259987013)) (lf 7584202800) (lf 954846691000483864))) (node (node (node (lf 9740205138888510980100) (lf 1117024657037197340) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102266259734699) (lf 9150666050922397696102) (lf 102266259734699) (lf 102266259734699)) (lf 1080987069563076752) (lf 3211543)) (node (node (lf 1204243) (lf 1035940071326974004) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 134703731900490) (lf 1466531) (lf 1466531)) (lf 14832853197) (lf 9060122652)) (node (node (lf 720660063086346376) (lf 9150666026733141884986) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235375299) (lf 7305577262904345001996) (lf 15235375299) (lf 15235375299)) (lf 4353927054535982596166) (lf 1080947480969052184)) (node (node (lf 2886000675) (lf 8855473093253559795784) (lf 2886000675) (lf 2886000675)) (node (lf 58829040083011) (lf 891813892027105312) (lf 58829040083011) (lf 58829040083011)) (lf 2007219) (lf 1035911484293300248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954865381221548060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 8412697198885266473044) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980237) (lf 91266445148198) (lf 13758980237) (lf 13758980237)) (lf 2105565)) (node (node (lf 94567664820356) (lf 9150485875051465343020) (lf 94567664820356) (lf 94567664820356)) (node (lf 3288719399) (lf 1103492968776024076) (lf 3288719399) (lf 3288719399)) (lf 48384216547348) (lf 3244331)) (node (node (lf 29139004465157) (lf 1035953265466703924) (lf 29139004465157) (lf 29139004465157)) (node (lf 2039993) (lf 828739306377019400) (lf 2039993) (lf 2039993)) (lf 1826975) (lf 1035933476472012864)) (node (node (lf 18143888187405) (lf 8486484164185122619456) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 7305793435686459179020) (lf 125908377215173) (lf 125908377215173)) (lf 13282160193960349040712) (lf 7379535382582227583000))) (node (node (node (lf 4630585349) (lf 1117002666804314140) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 9150666041026793046100) (lf 15503581351) (lf 15503581351)) (node (lf 1695943) (lf 8781541999571487998020) (lf 1695943) (lf 1695943)) (lf 17248952545)) (node (node (lf 1187975) (lf 900822184887795764) (lf 1187975) (lf 1187975)) (node (lf 62126769446959) (lf 1103469879702585366) (lf 62126769446959) (lf 62126769446959)) (lf 14899789974) (lf 3260743)) (node (node (lf 1252017190694215686) (lf 8043681238323460374586) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 102816283967642) (lf 7231844327605877866504) (lf 102816283967642) (lf 102816283967642)) (lf 6913040483) (lf 1117009264881107028)) (node (node (lf 10805829787) (lf 8412634141893413404744) (lf 10805829787) (lf 10805829787)) (node (lf 12027736542807803314182) (lf 909808494495481876) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175194343) (lf 8486403077401597247512))) (node (node (node (lf 1105927) (lf 1117012562409111580) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 8855473106447699329120) (lf 1400875) (lf 1400875)) (lf 13758963857) (lf 3326217)) (node (node (lf 3288473609) (lf 918844280247222324) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 1103490771497566246) (lf 132504104607917) (lf 132504104607917)) (lf 51683154018330) (lf 918817895927611416)) (node (node (lf 18143619751945) (lf 9150566947541339553850) (lf 18143619751945) (lf 18143619751945)) (node (lf 140750441873568) (lf 74773770731528) (lf 140750441873568) (lf 140750441873568)) (lf 125909316706469) (lf 1080990363466727526)) (node (node (lf 123705863954585) (lf 8855419050058031251528) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259986953) (lf 7453223280784909303834) (lf 57729259986953) (lf 57729259986953)) (lf 16175177905) (lf 8412697165899917639704))) (node (node (node (lf 13490004101) (lf 1008900880973856812) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 1103464381204840456) (lf 26941055131685) (lf 26941055131685)) (lf 5704933395) (lf 3326231)) (node (node (lf 10134659219) (lf 1008922871206674484) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 16442523710) (lf 29140480991253) (lf 29140480991253)) (lf 1008927827197329612) (lf 7113768971)) (node (node (lf 828750302635262088) (lf 8265042170506912530496) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 55530236715075) (lf 666609717644263436) (lf 55530236715075) (lf 55530236715075)) (lf 131407143297191) (lf 7822194189957278826520)) (node (node (lf 15235063971) (lf 9150666034429723279432) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 882793494874718240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 134155586912434) (lf 9150666008041444212760)))) (node (node (node (node (lf 1597573) (lf 900825483422728220) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 8412724220483030745172) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906480325) (lf 891809489148756016) (lf 15906480325) (lf 15906480325)) (lf 140753864851676)) (node (node (lf 112161729912964) (lf 8486457131592242069548) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228243499) (lf 1103464382010146836) (lf 4228243499) (lf 4228243499)) (lf 1098999269653364932) (lf 3244337)) (node (node (lf 117108257235091) (lf 126450951569460) (lf 117108257235091) (lf 117108257235091)) (node (lf 136902151184537) (lf 666607517547266056) (lf 136902151184537) (lf 136902151184537)) (lf 53332622901280) (lf 918844280247222279)) (node (node (lf 17594132365324) (lf 9150593972437638709312) (lf 17594132365324) (lf 17594132365324)) (node (lf 117111747289221) (lf 675621313871790100) (lf 117111747289221) (lf 117111747289221)) (lf 60480320782378) (lf 8486340027006813945880))) (node (node (node (lf 4630683653) (lf 1117004865827602460) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 9150593986731289870426) (lf 12416589991) (lf 12416589991)) (node (lf 14966972619) (lf 999907975236354118) (lf 14966972619) (lf 14966972619)) (lf 3187075)) (node (node (lf 1302663) (lf 1026922976333217844) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 134700241584150) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 53332287332377) (lf 3211615)) (node (node (lf 10671562903) (lf 900822187169611834) (lf 10671562903) (lf 10671562903)) (node (lf 1432179870104141854) (lf 747672310840082440) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 15504023779) (lf 1117012562409111559)) (node (node (lf 14966579355) (lf 9150503904843137646664) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 7305658333195195957270) (lf 127007083520195) (lf 127007083520195)) (lf 16175194287) (lf 8265060162915189489688))) (node (node (node (lf 581639) (lf 1035953265466703900) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1035953265735155812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101141137) (lf 3162383)) (node (node (lf 11879456909) (lf 1026930672914726964) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 134701583761450) (lf 132504104607889) (lf 132504104607889)) (lf 122610245001371) (lf 981868290710913048)) (node (node (lf 84122774184073) (lf 8855446063959214129210) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033746499) (lf 5903624713299868942348) (lf 5033746499) (lf 5033746499)) (lf 9003074083391570215076) (lf 83566373601304)) (node (node (lf 1008894837821472912) (lf 1008916274808094792) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57730333745161) (lf 7305793443383040573466) (lf 57730333745161) (lf 57730333745161)) (lf 974931) (lf 8486511163792654336024))) (node (node (node (lf 7379382255801213173892) (lf 7379535393577343860780) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26391299309604) (lf 1103489669972656136) (lf 26391299309604) (lf 26391299309604)) (lf 14698586323) (lf 3293467)) (node (node (lf 10403111059) (lf 1080980466318344244) (lf 10403111059) (lf 10403111059)) (node (lf 3557064724) (lf 134703328591940) (lf 3557064724) (lf 3557064724)) (lf 15101321435) (lf 94565113888779)) (node (node (lf 85232590957989897410068490) (lf 8855337980866691924032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 6272586616372495335436) (lf 55531042054213) (lf 55531042054213)) (lf 130857387475110) (lf 9150359763266782461976)) (node (node (lf 12013887651) (lf 9150539935839179931724) (lf 12013887651) (lf 12013887651)) (node (lf 113263389532354) (lf 8781541979780278698016) (lf 113263389532354) (lf 113263389532354)) (lf 8121147495) (lf 1116987273641295900))))) (node (node (node (node (node (lf 548869) (lf 123151745187868) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 8486529206778466173004) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 7305676355290286866468) (lf 42336231399437) (lf 42336231399437)) (lf 8121139288)) (node (node (lf 1155085) (lf 7527172396562072010796) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 1103512759717183496) (lf 792728653582860428) (lf 792728653582860428)) (lf 1728659) (lf 3211559)) (node (node (lf 7748434236364146507923) (lf 1080983764853276724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12349489302) (lf 134703731245130) (lf 12349489302) (lf 12349489302)) (lf 15101321375) (lf 136347495333895)) (node (node (lf 119857371898002) (lf 9150503900445091135552) (lf 119857371898002) (lf 119857371898002)) (node (lf 117111478853827) (lf 7231844329804901122060) (lf 117111478853827) (lf 117111478853827)) (lf 66528037642343) (lf 981868287690702872))) (node (node (node (lf 1597587) (lf 954873077803057180) (lf 1597587) (lf 1597587)) (node (lf 1324114368627269638) (lf 8486529211176512684116) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5302214727) (lf 111063023288394) (lf 5302214727) (lf 5302214727)) (lf 1949918)) (node (node (lf 253963) (lf 9150566939844758159404) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 134702523645972) (lf 11879702699) (lf 11879702699)) (lf 14967005383) (lf 3309887)) (node (node (lf 954846693886673028) (lf 1117024657037197364) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34088820293674) (lf 675614716802023432) (lf 34088820293674) (lf 34088820293674)) (lf 17248821471) (lf 1080973870792310856)) (node (node (lf 6375612447) (lf 1035933474525855808) (lf 6375612447) (lf 6375612447)) (node (lf 8412634141899923931268) (lf 720657310145576980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676941) (lf 8412580072309605793816))) (node (node (node (lf 13221568645) (lf 116555346771996) (lf 13221568645) (lf 13221568645)) (node (lf 12416589961) (lf 9150621008329054142554) (lf 12416589961) (lf 12416589961)) (node (lf 13893214409) (lf 130849266532440) (lf 13893214409) (lf 13893214409)) (lf 3318163)) (node (node (lf 1695919) (lf 954868679756480564) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 134702523777060) (lf 12953460911) (lf 12953460911)) (lf 53332287234073) (lf 3252619)) (node (node (lf 1253401) (lf 8043735281518988918842) (lf 1253401) (lf 1253401)) (node (lf 4362584096) (lf 101164197412872) (lf 4362584096) (lf 4362584096)) (lf 1035953273856082082) (lf 1117015860944044039)) (node (node (lf 53328528777241) (lf 954873079279550536) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486430125394151096454) (lf 7305793441184017317910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856913457) (lf 8265096191712208519192))) (node (node (node (lf 1122313) (lf 1080990361923141660) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 9150666049822886068324) (lf 102816082649251) (lf 102816082649251)) (lf 1080977173958426768) (lf 3178773)) (node (node (lf 11879587985) (lf 954875276826345524) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 134701986414640) (lf 3959840803) (lf 3959840803)) (lf 999919527894007962) (lf 1080947482513244184)) (node (node (lf 101715631349909) (lf 8855473085556978401338) (lf 101715631349909) (lf 101715631349909)) (node (lf 13624729795) (lf 828743704692031500) (lf 13624729795) (lf 13624729795)) (lf 61029942616103) (lf 1026904284635299864)) (node (node (lf 2617548835) (lf 8855464086054305038408) (lf 2617548835) (lf 2617548835)) (node (lf 110514207752328) (lf 7231916398394055458848) (lf 110514207752328) (lf 110514207752328)) (lf 64877763379250) (lf 1026904285038542872)))) (node (node (node (node (lf 286739) (lf 131948911951900) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 9150621000632472748108) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167939596) (lf 7305793449980110340134) (lf 5167939596) (lf 5167939596)) (lf 16712106168)) (node (node (lf 81000834017446539126980612) (lf 8412616112101741101100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 134702523580428) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 48933972369477) (lf 3326247)) (node (node (lf 29139004497941) (lf 123152416636980) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581241) (lf 5460866824533992112136) (lf 1581241) (lf 1581241)) (lf 14967070927) (lf 900825487650652224)) (node (node (lf 18143888236565) (lf 8486457142587358347328) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 7305676342096147333132) (lf 125908377182403) (lf 125908377182403)) (lf 62129454227529) (lf 83569997676568))) (node (node (node (lf 872488965) (lf 1035937872303685660) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 8855473099850629562452) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 7453376426261984362564) (lf 7449731143) (lf 7449731143)) (lf 2105537)) (node (node (lf 647199) (lf 9150620983040286703660) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 134700107235348) (lf 16040452267) (lf 16040452267)) (lf 14899888326) (lf 3227973)) (node (node (lf 10256524826167014998022) (lf 9150449853951027707962) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550815914) (lf 6051252706886319079432) (lf 12550815914) (lf 12550815914)) (lf 17248821409) (lf 1035944471588290644)) (node (node (lf 4228112407) (lf 7822338331533634011208) (lf 4228112407) (lf 4228112407)) (node (lf 56629748359235) (lf 101165002719252) (lf 56629748359235) (lf 56629748359235)) (lf 62129856929895) (lf 8043681219631762702360))) (node (node (node (lf 11074183301) (lf 1026940568519524380) (lf 11074183301) (lf 11074183301)) (node (lf 101166211170440) (lf 1026943867457142880) (lf 101166211170440) (lf 101166211170440)) (lf 16175079631) (lf 3227913)) (node (node (lf 2214731789) (lf 1035933474257109044) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 134701180977188) (lf 11879686289) (lf 11879686289)) (lf 52232909840411) (lf 83571943637016)) (node (node (lf 18143619768329) (lf 8412697184591615311930) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197630113) (lf 891787498916200456) (lf 141300197630113) (lf 141300197630113)) (lf 57181383442500) (lf 1080989263955099748)) (node (node (lf 87046200935750735069642768) (lf 8412697192288196706376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 40136939708425) (lf 6051252716781923729434) (lf 40136939708425) (lf 40136939708425)) (lf 7584153648) (lf 8855392002071987912728))) (node (node (node (lf 9740205143286557491204) (lf 900814488306352172) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102266125508770) (lf 1117024657037197418) (lf 102266125508770) (lf 102266125508770)) (lf 1728595) (lf 3227927)) (node (node (lf 1543675923) (lf 1080976068271767604) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 16443179096) (lf 1466515) (lf 1466515)) (lf 15101305045) (lf 116557292929052)) (node (node (lf 828750302635278484) (lf 7527172407557188288576) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8338874188302428700867) (lf 7453151215494289850380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526599) (lf 1116976278524887064)) (node (node (lf 11208532131) (lf 9150620998433449492552) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 909828290536620064) (lf 58829979623499) (lf 58829979623499)) (lf 1859795) (lf 8855473066865280729112)))) (node (node (node (node (lf 1106053) (lf 1008908577555300380) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 8486484175180238897236) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 7305703380186586021930) (lf 112713566560397) (lf 112713566560397)) (lf 2007277)) (node (node (lf 112159850864772) (lf 9150503889449974857772) (lf 112159850864772) (lf 112159850864772)) (node (lf 4228259887) (lf 134699570364428) (lf 4228259887) (lf 4228259887)) (lf 46734747664404) (lf 3309867)) (node (node (lf 46732801187861) (lf 125351439925300) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 7305541231908302716936) (lf 16711622809) (lf 16711622809)) (lf 1843297) (lf 1080969472745799744)) (node (node (lf 17594132414484) (lf 9150566950839874437184) (lf 17594132414484) (lf 17594132414484)) (node (lf 117111478853765) (lf 7453376395475658784780) (lf 117111478853765) (lf 117111478853765)) (lf 61030076604459) (lf 7822257240352062128152))) (node (node (node (lf 1409392645) (lf 954875276826345500) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 8412724223781565628506) (lf 11879637157) (lf 11879637157)) (node (lf 1827023) (lf 999906875724726340) (lf 1827023) (lf 1827023)) (lf 17248952513)) (node (node (lf 1302673) (lf 954865381221548084) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 1103489670912180246) (lf 62126769446957) (lf 62126769446957)) (lf 122059885166742) (lf 3293511)) (node (node (lf 1252017190627065862) (lf 8265042167208377647162) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 35738356244527) (lf 7305631303900850290696) (lf 35738356244527) (lf 35738356244527)) (lf 7181475939) (lf 1117009263874179083)) (node (node (lf 10805829783) (lf 8486421118188385828936) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106405347334) (lf 81370840498196) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 132507192058063) (lf 8855337958876459368472))) (node (node (node (lf 73735) (lf 1026943867054456860) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 9150621011627589025888) (lf 58827831877675) (lf 58827831877675)) (lf 16175079629) (lf 3178765)) (node (node (lf 3288604689) (lf 954873077803057204) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 134701315194918) (lf 12953460881) (lf 12953460881)) (lf 50033282596890) (lf 954846689523597319)) (node (node (lf 48930482233365) (lf 8412724206189379584058) (lf 48930482233365) (lf 48930482233365)) (node (lf 140750441808032) (lf 1071931485487562760) (lf 140750441808032) (lf 140750441808032)) (lf 1099008066820260036) (lf 1117019160485757030)) (node (node (lf 106113677861009) (lf 9150566955237920948296) (lf 106113677861009) (lf 106113677861009)) (node (lf 57730333745221) (lf 7453232287984164061210) (lf 57730333745221) (lf 57730333745221)) (lf 17248952497) (lf 8486484142194890063896))) (node (node (node (lf 10268844169) (lf 94565113954348) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131661) (lf 1103472077786349576) (lf 26941055131661) (lf 26941055131661)) (lf 6107586627) (lf 3195163)) (node (node (lf 10403094675) (lf 1026937269984591924) (lf 10403094675) (lf 10403094675)) (node (lf 3557179428) (lf 1103490773510832196) (lf 3557179428) (lf 3557179428)) (lf 1826911) (lf 136347495137287)) (node (node (lf 1269787) (lf 8412616123096857378880) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 8781316788803793485836) (lf 55531042021443) (lf 55531042021443)) (lf 130857387704518) (lf 8264916047727113371672)) (node (node (lf 11476983971) (lf 8265096220299510841420) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 8781532972581023940640) (lf 120410416455883) (lf 120410416455883)) (lf 2040053) (lf 94561490010140)))) (node (node (node (node (lf 1204359) (lf 981890277923356700) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 8486511196778003169364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931085) (lf 891809490222497840) (lf 13758931085) (lf 13758931085)) (lf 17248936159)) (node (node (lf 139275) (lf 9150539918246993887276) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 1103469879568367636) (lf 7449468971) (lf 7449468971)) (lf 1098999269653364884) (lf 3260721)) (node (node (lf 117108257235077) (lf 1080990361923141684) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622809) (lf 666607518621007880) (lf 16711622809) (lf 16711622809)) (lf 6510329888) (lf 918844280247222283)) (node (node (lf 1302559) (lf 8486529200181396406336) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 6051225691885624573972) (lf 125907840311429) (lf 125907840311429)) (lf 58830449360938) (lf 9150422813661565763608))) (node (node (node (lf 4630814725) (lf 981901273039798300) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 8486529214475047567450) (lf 11879637129) (lf 11879637129)) (node (lf 16040714443) (lf 108858631192646) (lf 16040714443) (lf 16040714443)) (lf 3195139)) (node (node (lf 1433735) (lf 1035930175722176564) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678096) (lf 134700510019610) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 66526426865737) (lf 3277151)) (node (node (lf 10671562903) (lf 8855337977568157040698) (lf 10671562903) (lf 10671562903)) (node (lf 1432179320012783646) (lf 792708307113869320) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 15369789635) (lf 1117012562409111563)) (node (node (lf 14966579351) (lf 8043735289215570313288) (lf 14966579351) (lf 14966579351)) (node (lf 13893181639) (lf 828755799991205910) (lf 13893181639) (lf 13893181639)) (lf 16040911055) (lf 8412634115505134338072))) (node (node (node (lf 1122439) (lf 125351439925276) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 8855473108646722584676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16174882961) (lf 3211535)) (node (node (lf 1187981) (lf 1035937872303685684) (lf 1187981) (lf 1187981)) (node (lf 8855301943827497320592) (lf 134702523875376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 999920078253867210) (lf 1008889888475185176)) (node (node (lf 101715094462613) (lf 9150593969139103825978) (lf 101715094462613) (lf 101715094462613)) (node (lf 13356277955) (lf 6051198665889813790732) (lf 13356277955) (lf 13356277955)) (lf 1099008066820014244) (lf 837753097467166744)) (node (node (lf 1008911880453079192) (lf 8855446071655795523656) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512069) (lf 7453376403172240179226) (lf 13490512069) (lf 13490512069)) (lf 974899) (lf 1008889886529028120))) (node (node (node (lf 106507) (lf 8043618180232095678508) (lf 106507) (lf 106507)) (node (lf 26391299309580) (lf 1103490769484300296) (lf 26391299309580) (lf 26391299309580)) (lf 14295916739) (lf 3244321)) (node (node (lf 12013723795) (lf 1117009263874179124) (lf 12013723795) (lf 12013723795)) (node (lf 12416606359) (lf 1103512763743715396) (lf 12416606359) (lf 12416606359)) (lf 15101321435) (lf 1116987274648551468)) (node (node (lf 102815008776339) (lf 9150485886046581620800) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042086981) (lf 828747003226963980) (lf 55531042086981) (lf 55531042086981)) (lf 1071983720075411622) (lf 837753097467363352)) (node (node (lf 15235113123) (lf 8855419052257054507084) (lf 15235113123) (lf 15235113123)) (node (lf 119860593524939) (lf 909815091565248544) (lf 119860593524939) (lf 119860593524939)) (lf 2039929) (lf 109955995041820))))))
set_option maxRecDepth 524288 in
private def p23752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a461498690998701fc665465780fe195a654c05b195111de0678cc288db11dc2364ccf810a335a65ac2951a2118f602e863c8d13016c34446cb852e32d2364c43109f51b1e2148cce8d8b019469b4131834604c2361c1a319f91b0603f8d1280db015c036406980ae01a2037c05700dd01ae02b806a8443016c110408f80fe023a12fc08304bd05ee040817a82fb02040be43b580ba0ed21d9c05d0765022e03f808a876301741d843b980ba0ee21dbc05d076d089602d8224844f016c113413780b204da099c059026504d602c8134825f016409743f5810a0fd2046c07f0119098604182608c831b1c32046698d8e19a235fc6c91a0d18ee364863a8d531aa436146838d821a0a356c6c50d7d18fe365863e8d031b2c35646498d961a0200ac6490029191632280148c83190400a463f8c7e005231dc63b0029347e02d8d1e998303cc02c8cc098ff013c63f4c6b81d231aa2acc5f90ab1127e2fd849e878f01941e3407d80be01f22abc5f90aad157e2fc855e8ab717e42ad455d8bf21572252c5fb094912862fd84a0893b17ec24e44a38bf6128a307c5f70c1d3526316861c8d231a4412f4ce181aa33826a3c5ab05111a6e14b80d706860aea349c69b0d2533de0d5805b19ed333666686a78d821a9a653c61506a51a2615081ab0646329c19f86890d8e1a8a35dc6a90d7531e6653825718f13516120830c9a87009c1d54d41837a34ca69fc1b7019134f601483aa9a7704e40834d39878612ca630c04718c1088e02d82228cc706dc0dc84b08167198c0594cdd80b6337269bc0eb1a6b10d40644d3381d634c621b80c88caf195c0474d2f88860322696c2c7019134ae16480c89a53020c3214d278d62192a0b1c16303b5349618983049a47037c04d4d2181be025268fc29b194d34760758d1b854e032232ec05701661974364864b00da00146544d1981ce0772359c04d012d1986059865d0cc21b24363864b0d6601ac00383b09a2f018c15480c89a2b10cc2014d13805e023a66bc0d5084e335a688c0d5085a15a466b4d0f88b20322686c2af04e1342e059865d0d92192c036413180ae053c0984cd787aa015c66b4d09864a179a683c65d01653416191833e995332a41114cff80ae33fa681c2a10d193406327869c80e3015c0384cff806601a267ec14f01a60a543464cfb84e200940c54cb586860afa346c057199a1b043468221001e001465a4ccd80ae194c3398ccc8d4b1b143524cb9802a02cc65c863e8d2f1b0434b46af8d8e1aba35cc6a90d71195e32b80b28cbf197c0594cf98c9e196a67bc0f3025d33d651f83ef140d0976041825c99e707dc15682708f9b1dac3c788fb022220323b5c76b021e044c423476b8f9a045c3b54cf188e2130c24a46658cca02ca34cc2e305f11a463488699057533be171832a99db0c3c1a9426f83e209ba675c239061933a60658ce788720322323c0d90c8d339636386888c9f1b1c3274ce180b63382321c0590c8519be17182f68c8702cc33086430cde04da671c6930d360af2670c03100d11966365865899bf037c025809499bb02cc33086430d12089a66dc6cb0d25334602d8cd0998706840c880b3011a195e32e86c90cad1a16068827b0579191e02080948c7b1a14346863d0c8e192c35b8cc299b319840594cd781661974330863d0c86192c3598cc3998601b266ac6c70d65334e34686c10d6d33460f68222999f0d741dc4ccd80d2000c0974ccb81160aec664c6590d371b2c34d4cc788660322662c6c70cdd1a8632386a09987001c1d9466b8d9219aa651c0690166328c325467b8d8a19ea63ccc79057532c66588684998306a40974cbf8d921a1233bc6cb0ced32f60f882708d631b243584cbb816619dc65cc6cb0cbd32de05986610c8619bc09846718ce21b143454cb5825e01a4659c66b19631b243254caf882a0ffa656c6470d1932ae29b859899531a3405986470cc9329e0f68220994b03f40c64ca38d921972650c62b0b6a188a306c5fb072213cc24e41fb8bf618320fcc1f903f617d264fc07702e532760a08308993717f42c58602993305e40cb4c9788be0322318c2b30689182e2fb86310c1532562fb83170c1d324e0f9802a992311c42694c8f83960d1a646c1c9068d322e31985f706361832644c5f70c15321e198833305e209aa16ecc850be90b2e16e82cb0191321601280270a8d320e0ff82af04d511e6156826a88db11c423c8381002a1aac364863a88c7118c05d846c9903006401383a4894f12b4253810698ff03e409043fb86ce0fea63ec43b06ce100a63dc0f5024128265048a0d941a16042c68a0e941b28442c18a0c9413282c5048587140d31e634286998d921a6263bc62f0c3931d635a81f58d8a19c20f9c1f303ea17d2639c43d080531c62f784b098df02d40f2c0bd03c1077e0f280b703bd31b62fb860c98d714a421b846a98d3030c0f043fb88760fea297c52f0a5a1872633c5270a461872292c1b903b6077431c85250c39317e1b08c5e98cb10d403283df06be0f1a631c05f086a0f8c1e34c6180be03941f2807c98bf104421983fa98bb0fbc2684c5b855e09b2134c1f704d131661f7859c98af13c430e4c558be60c4c118830898a70fbc26b444b889611740644105820a061a628c47f090200aa627c607189b177c17b4c4b856e173a624c2b704f9) (q (ReplayFast.packedGroup 6 0x3ab63a18dff079210746338eab8046005c2fd85f907513a6e01180170752169c1d24b41968e0f345a047439d161d0a5dbcb4b079a2d523a1ce9b1d0a1d2439684bf1d562edc1e480c1016a11ac031805f167a2d5437685690e853aae74d8e850e921cb425f8bb71d530f543044ea787b630fa74ec4f31b012ede74d8e850e923a2c39684bf07923a143a48065187e3a742c58742963f177c17c4b1b963e2c6a5d9c4f309492c6e02f806516362ecc1ee8bb0963f2c7c1ea83d3176d2c7e02f8ea707a22c7a753c05f16393a6e7428e9b0a353a9629e85589d4717bc2594477810211da750c6bf0c953a7e1e48e9d818202d4376846a9d37131425c8e8b0e693a6631b861c985313cc6e94c2398460f741e98c249847308c1ea8c289d2f17541284669832a19a26f0c47b09e6378273ac1e71ce93a5601180170b4616841d343f586ba0fd2749c0bd003e061a595c47109252c465888b1303262caa588c195031e2c42334c08d0cd2046a6ccc013000a3662748c5a10aad3a3e1c186810c993a362d4861c9a03340415e4e8b80ca0184744c47b0965341e68382229d0f030405a846b0b461192742c3151ced3a0e18a860e8e471c8c36981cb0e1d3a060778df88ddb019403185b50af91b4637686d09cff018c03082eb061939f62d4855e9cf701940318e798a7a15ea73bc06300c20c2a19dc1a5067532ce65981349ceb0a54654463d8c7a088a739c1e71ce30a8c11140418082036403e4e6f88860f1a6bfc62b1afd39b6267817c867f06cc152833e999706a46654e6b890a0db42fa4e69835e04da733c4ed07ee1422732c5011c451bbe37787010ece044c4214701821e045c3e446ef8f16202408888f68da31b3c36c81170da11bb638086ed02261bba380c111021e1c02731c5b50c4139862fe86029cbf11ec2fa4e5d8a6e153a72dc5dd092939662c68e578aa239562ed86049ca7177c3024e518a7a155a727c5851c9b14d42a74e4b8112103a724c5af0a761662723c389073200aa6a1c0191a853916026809c9c870f0c2bd4cb1996201b2720c4f70a3d38fe29a85e69c7b09e40cd4e3b80f605ca71cc37f0a9d38de2d0861c9c6b01ec719c3c307cd2e865d28ba103222d9a718c61b051538be5d1819116bd38b629b85509c5712ec6e14e2987de1662713c53704ae0fbc2cf4e2588e212f408984949c4718bc3124e2189ee134a70fc257065538760178d9b884e366a70dc53d0be93866241850b09cd385e24184e49c2b0acc2e64e1388e21252193c257064d10ae215835d0ad60ee2708c56b076d383e1fe840309da36fa706c2a103663362705c0e703720322022c04500f927b62c8858d13d938262c3858b0b06279a6ffc0611bfd381e29b85529c0b17bc2bd4e03856e0d126c9cd93076138065b8815316b11aee35d80149bff019425a4dfd888618826fdc04f024d37e602c8cb69bef014c0154df58a8617d2349c29305761a4c12e4df3885e15941d94de78876379a6f8c2eb065d37be0ec83549bdb14d42a84deb89de18726f4c4ef093904ae07b8184824b04ac00c812498db037c23446338c660c746364de786ce0f1a1d6c20b05010e8e1d1801d0759026606f80989bcb13ac23e849e9bc711f42514de18736128a6efc63705b217626eec3951bb711ec2504dd98976181a6ebc4c30c0d05d6189817486c717bc2ac855700a60d8c1d24dd589de374e23d849e9ba30e6c2ae4dcf82820c1a6e6c2eb0661372e0a084b09b93132430341fd83fa07fc2fa4dc78a8200aa6e2c081010a36826e1c4950bba181a6d7c1cb0a4134462ed854e8ea71504688473b8ea636bc285873a9b5f1d4c27b8dae8ea71d4c3134dc188fa137a6dfc48309c136f62d686209b7716f40644db9856e09fa6dbc11703351d4e2d68085010616743a94db58b3a36ce2d686229b63142c3124daf8102021426a4dad855e07c41354dab810a020c6d14da9859a0d4a6d3c08100fe36960e481989b4714dc2cf4da188e2135a6cfc05b0d6e33546568cd90016088a35fc08508561afa6cec4ed09c935ce0748d729b370d741ea8d998766349e693806c98eb06e40748d308d8f01643638c75026d0cee14b83430675365e01a80d507b601b26cac29706861994353833a9b27349c0354d918082025a6c7c2ab0ba610e42e145098a12363624184de9b1706ec07e818489b7136c0824d89835e04ba6c3c48309d213f426f4ce384ea07a4671456f8ade17d26c2c5470be90da61b583690be932c6658822299ef33dc3388220869f0d3c30e4d83886a0f1a6c0c47b093935fe2dd86209afb18b46bdc5010c4934fe0308d3e9af3174c16f45d58bae175430e4d77819a00bc0344d75818e11926b9c52903c135c631786229adf13cc30e4d6d88f618326b5c053074919a6334865a9ad319c41134d6785c60c9a6b2c4f3093d358e3258ce09ac30d7c1d24d5f80520e9a6aec3dd00e134de34786b90769199e69b86669ab707cc10f4d5988860d7c1e34ce38526338c12f40f381e606846a9cd530cb5355e32780689aab0d7c1d44d53998a04ba348c08304ea07a43484d5189e207826a7c36506c617d26a6c069196633026a5c62d0a02188269bc66b025d330e068803904f6330a689c0e908c9344629f802a9a0f1a2c0fa813699fb053c6604cd7844e334c1d94ccb81e604da63cc05b18f1) (ReplayFast.packedGroup 6 0x1b6459586dc8237108407740f3812a0f541e98c4481df0254077803d0a46052c079810900c2017c74286eb02da3a141e483d3079e3ad41ea80c1016a018c2328e8708d6046c30e8c151d3e17443ab856b188d046e188834c81df025401e83d31d5100f6291803d012a042407784210792030405a846518523a1474b84b9097e1d22077c14d02120f24032806100be05b425a811b09fa3abc755831d1d2603ba08dc6df1d0a131437540ef80be2c4436740559c0a12ca01ec52301de025408483c900c2017c08d81e5167205b40d18055084e04bc5a98e8b0cda1afc36c865916960de401e86d50352105458c40558236017c291810900c207940b68b3901e6015404a41d981ae37e202ac6cd0346017c54180ef079201541a58cb7019e076458c434b80c6017c59e829505462cfc5ab85d316aa1b9c18a85930dd50796079842103ca0c441a541e5816a10840f241d9863a2eda08dc05f0a4602f405a814702922ce408d81d90842078a0ecc109069614b425281d8869702f405a81dc8237017c29181491672051c05e80b503ba0f245a8805f0a4604240a48b390236374c74d411b80be2a0c08d861c81e7148c02f80f30696052c0a68b4486970254030805f16460f4c5e240f380be03cc04a8b4100be03cc0318a7b0792030405a834b083630cc1a584050a46017c07983c914f60c7458a803700c22c8c07784211666068c6a981a88697148c08483c9018202d4011801708ca37541d2431d883a030405a841f08ca119c31a8b510c3903ce0328c22812b02540328c2301e602542918065063a0d2c60e83dd183d0d2e29180950cd203bc0a5806500c60d2c1ee8c1319c2192c3358d8918590d2e0a5834a8d7f008c00b841118be37941d2466980ca01845e483dd1795199e0d8812e8a5f0adc1a444218a5237fa0ecc1d90da10d2e06a806500c601845e48c1118560a54758431d88420c741a544218792019420e87428697019408483c9018202d4011801706961d0c23283a5074e14b424f85ef048615621a5c34b069a0f2406080b50a5e1754235434d817a02d46a8431d879201947558b16839f0f6c57b40f3812a01940798bfb00ca0f745fc40f381e6068c03080950a46055402f8109039e0c740b686ce839f0184032815501a600c41e480c1016a11942028bcb07b62f1c034841f0c9a2de432c81a881e70254291815501a600c41e480c1017a02d4032801f039e1194743846b080a199c1a684210cd213b420d818701e60f6c35f865b03522e6235fc15501a600c46ab40f380ca01845ca8bc717ba03cc0d44669880a0554069803100ca015430e85d50ba219a41ed80690c96193432c81a917222e6c5ca829508221afc5cb466982aa00c45cc8c1f035233e467044218792019403085f91d562ae457b8a9301de0654334837d0de10d3606080b5079211ac743846500ca107c20a8421069a2c5e57b83db16050d360aa80d30062019402a861d0baa17441a682a3162e0f6c6178ea100d12c5e151815501a6019402a8c3b183e1afc6b14667818202d41e48465012a019429180630cce2e3420f8c0f07b6304a333c06100ca018c5de80ef018202d42328405006206a432d8cc502610d3661a83db1885073e04a852302aa034c01881cf1aae19fa0e7c517012a148c0aa80d3039e0c760328523012a0c740ca83c9069a10745ca83db17310d360328a9318ce37fa18ec18f017a02d400f8017012e107c20a831d1b0e061a18ec06517ba0f645f0409580ca017c2918b43012a2d3a0d4c195019e023204ac05f00ca0f2405e80b50046005c04a848d0972124425f8b49074a06a41a684f103c2077418e87488353017c0328061164a053408480bd003e05b40d486df165a12d427e8186869b3a6c02f806514fe0d3208dc52b1bfd025602f8065021202f400f8ea7012a061c596409580be01940308b25029a0424753811b162e29fc05a8017012e02540d484210b560d360328061096a18741a6852b18dd06a602f806500c22c940a68109166e05b40c786ce8237017c0328061164a03bc7498b2d0352199c08d4ea780ca01846f284b509fa3a1474bc72d098a1cd208dc0370326046a5a8c023002e13bc5a84c3d8bde128a047c27b011d30e62d08e50986f079c1104c339d2e11aa618c1c90a41148e2918b4d89ee37fa58dc3d107ae2d223a1c74318620f74619474387b23a9a293c3cf07aa0f4c61c452387922c6c3a18b4d187a0f3c1e985271d5a148c61b4527969a30f42938742987f07b4654452787920f3c1e98eb50a4e30fa75aceab15f530fe1e983d5079e0f2430e841d187130f63a18b4d187a149c1e480650a463adc5808c3f07b63ad46184cd18536334275bcb4d07ba0f643a18c3d0a46149c1e4806518662c0c75ac61d083b030405a841d1d2a119a620c759056e1c6261ec0651879149e0328eb50a4e30f661e83dd18813ad61ea83d30a4e3112758c1af0d193ab6011801709362d4627883a4969b1d0c6ff83c9018202d4032805f1d5a119c7588b4d07a20f5c53f8b5116912d367588b4d07923aac05a80c108ce2d4674a8c66969b019402f83cb96a20f2c5a64eb1816a0f2406084670a46149c02f8a8300ca2d3c1e4861d16aa3a541e68b4a9d5b019402f8ead1d623ace5db8b4e9d633ab4032805f1d5e2d241eb8b509d5f017c1e583d11699))) (q (ReplayFast.packedGroup 6 0x16847524f8f8b42157a7c6c1cb06912d566e68b551be13e2e2388c529f13006c01483a49f0f011c1264f8589763e0e30385dd0925386e2fc8e1a9f03086c2af4f7d9efa3de27bfc4bb097e130c3d84f7d897a13044f04f7b9ef6262a607cc0f11ca244c25c88fe981f3df460784c511ad3df646d84bf11e93dee26289709ef31f8c3dc84b90fa11b4e01e86d29eef0bc41974f758a7616bc2cd4f738b2616244904f718b26237a7b7c9230b2623827b6c2f10661310627b8e2285e30bc4179802a8dff310437f4d159a2a108a7b5c21b0ab5321e3178c8706663da615786229e6f0bac79b830c99070cbc64185f49ecf17e417885410be93d961f784089ec7164c3044f61846214f42bc4f5f85c20bda5aac17704aa2d5278bcf1705ed3d760848c6e9ca3169c7284f5b8bc60bda77ecefd1be13d6615b8f0e9eaf12443044f558b5a17327a9c5ad0b953d4615b8f0a9e9f161c0ec4f4d856e17327a5c53d0ab53cc6798802a9e073c0c6f84f4984f60bf2531ca630b1a164c4f24a6394c616444f84f478c3612727a2c39b1e87169c2ab4f41838e065a79fcbcb12393cf62d2861c9e7715042ab4f398a8a17d279bc1f7065d3cd62fd85a309e63a62799c4f307363602798c2f108353cbe1758bb69e5b13146184f2b8a82084c2ac4f2988fa13ac24e4b1f963e181a793c541042a1562703c3711c0d3c960448da49e470c4c5a04f2186c22d4a78fc4eb08fa014c02784a29d2716847494d5784d615046ab4f1d80a60ea278dc5fd0c0d3c660bb8dcc968308c45a04f1785c20cba6e1c1131b853c56135832e9b4336846e64f13841638b2788c4bb12193c3e1a48f0f0505371e2af8559073e371a787c19505f93c3616c83529e1707241a44f0984061562783c1130ec13c161058c449e0707dc5a04efd83ee3bf2780c17706693bfe17e82f90bca177c24b854d0c093bf61878b409a570b6c6954efb839207143c44ef98462349277bce9316a53bd665585ad1d693bce044840a9de317ac30e4eef8212370a60fcc1f04d53bb604482809dd702242064ee98096025a773c2b3051136f66de85989cc3160c7304ee5846215ea771c2d11dad3b861bf811718213b7e1b68546988f311c2ae4e2b822e38aa76ec20305ed3b6e06c828e8917122c0c184e09db3021c1474c119822125a21dc36708760ff276bc21905113b562d68caa9da710cc2354ed1839207143ed4ecf88f612ba760c4f31d813b362c6859111c53b2e0e38520986730cc4104ec99d8e276426587da9d8f131426487b29d8b16342c789f29d870c3c1854ec18736127275fc03d0e511c3e01e870e9d7b042434c4ebb804e00740934eb98976182222ac45501913ade159834899e3044c6784da182ee368275ac2310af93ac61b684029d5f16342e44ead8c5e1882755c1170d313aa621f82af1d512d565aa859e9ca7394c1954e9386da3a4a60fc2a7183d07fe0ff81f10ab13aa6138802908053a9e2c386049c1b0b847064ea1897612fc4ef4e518726394274fc3071d3706ec07e81869d2f03a42354e9386c2155a743c58d0b9539c60c383309cdb050425a4e63963e181272fc1771855393e2388d509c230e4c6214e0d82ee0cc2704c1171c0b07240ce4dbf8bde12ba6ccc02b05e6364e24385f49b23121c0a184b69b0f072428e4d738c5618926b1c3c31571355e0f8855c9aa70b341474d51822e1252682c39f1a0708742ae4cf78bc60be2670c86d022e28d265bc1b5019131be10182fc98cf045c17c4c478a66167a622c11705f9310e10c855e987720d42c68832986b12e425d89e89867071c3d34c2f878615f2616c11709311c8601e8720985707240cb4c2383961d7260fc2af0bb13076167828e982b362c2584c13892a30462f282f8981f12e425d88e497c312ec25e879297bb13243044bcd887e383a5e5c58303b12f262418dca978f0dec7274bc580b63832363c1b10d8d0a7614e8d04977b0a8467b47438be20cc2047c039011d149e2938742835b06b47364bb78bf6397a5cdc42f1c2127b62c189ec8d97035c36546c983661b225ccc5811bd92e5e0dc8d728d8303343604b958c56398a5c6c1bd09b509a6156826896f30ffc1fe847d06c2128a5abc56b0c792d562f084d696a710cc1fe4b518be60cd25a7c445055e03225a6c26b054e09325a5c53b0b3d2d261058e58968b0b341ab4b4382120bf25a0c2eb06092cf62c68608965b142c3104b298c263222330c661000200346c94b258be215ea591c14f1a052c6606a863c962f0d641da4b1584ea1a6a588c43f055e170a31ecd990c792ae6241850b095d25862858dbe8de318b431246dd8b1a161c4b046d586fe381a368c1170f0212fc3c946cf8ec61d8425f876e8d9b13bc24f46bf8b1e16242c98a608cdb23744e18117105919a6518837f141d174e2c0858f0b1a27ba2e8c9e91c12278a291c671026913c60f382a10441036606c8d9088f3010c07a815d0245119e23e84e0883b06f4095441b8bea353c1a6c54500550d2e25d860283ef07dc23c431d83fa09c20f2c6490d0d07662fe8604812b15ac738403d80c2025401e81d907a60f545e641d980c2017c59383d1165106a627984a2829b169c2fc811b89e23522079c1a303b103be3158620807b03bc291803d029602541e783d30212018402f811b02da2d340798dd509fa) (q (ReplayFast.packedGroup 6 0x357e23d8ca10fc20e7c3ed8f4716521f8c2c683711abd425e2d685c89abf39743ef4ba78036357a1cfd0970a7a169c2ab839b0f8e0e7c1c683711ca217e484c80211efe2cac5d387d2a12f14f47729096a1333a0c3f150979942118a84ac5a9051d424e24e87c6a07740ec0155043888a410a848c4bf08f61f1a847c5150c4942360de833099870d0c14b8cc2a117163442e505ba0b6188c1a881d70b75409e23d9026a11317ec275861ca10f11ec6e550819baa13bc828c05109392dfe2d49050967f420459f8b7ea10b169c2af409980920262841c2af209542060ca8b7e99a70a841134b1799a62c5a66bc5690542335a5edc08301022f6a83fcf370a8600aa5abc42f16ad3a3e01a835b080e3a3c83ec0cd00d93eee7dd85c297a3163472e4bc390d60fbc42a4b7f970a063c5bf4b3f83262f42590cb2102b6053c5e14b219642054459f507b804a048283cc4cd030d41de1ae8427076541d6044877ca0e300648385073837a0612349c1e904ea1a4a348cb6516be1a445b15071804e0e9a0a4c14916cd41be42c87690396208a739c04318f5049e02181268d53293451384bb14c116562b38e730d1e1aa42ca506d9b3e0ecc835c00d1953004c6544ddf8b42377a834c6130511419e2d28288a0cb05040b94d0181aa34040364d3d80a634f410f50638a7a3b9264bc4af096606fc64b4ee587863b922dbc2c905b608f406485b70af108d611a857c8a87150c1e2857a86db17bc27084e506da3e5a82fd05f0eee12ec3ba5061913e22ac25e877ca0bf1324261889aa0bb08c4125505b83a60d4282cc4870965415e104866ea0a714dc829855098db0b5431b8356882b10546364e998b4a3a6258cc2951631342e21a84ae8343015c685417b884e0d741d840f181e206840bd5013836204da233c4eb08cd1d2606a806c8e730cdc1a2472d8406093a194c2e306511c0e1ca8e908dbf0c640b944b7890612da010ce850e9201940318061002e008475184b31d1617ac2f984830e5a404c39c83130dbe33c438144b78a1612da82ac62b0c45414e7de820304aa0a22810c097051d0a760d5829c9fdb18ac7f64f278b423e02682c5ab1a09310e2d48c429ba3169c6e8408f81a2023a6f7c5a91e4d365631c8dee98f306946ca425984b231e2368c1110da1404e80983091f5240827a4ccd3044d0b4e7a4834885870b4c16180c8a0a30864752504f8b82188a826c5571e56391a825c0e919cd412631182af1ed20ccc823c103030d41161718dbb821e0be22ddc5bb1b750fde1fb84dea0870aac705504180f63dae0a081709cf70bbc1768e7b0a7a0ef47238f6b1f613ace2938eb2a07f050c751503d828612cc80e84b099d733ac183503b9f62364a81cc1411b9617cc18350379f620c1a81ac5a1073e3e02819c53f071e155a818c5a1205f0e847c042018a82084c11482ed040140b618582370ab240ae2f88306a0530c4c8035027828212ca812c3131b9d0c162f88304a04709c46bac0b91ae90dbe242836ea02b23d459589009f5f0a3414782c504e1306612b8cee981713244fb4b9398162e4c13c8c18977716842ac4ba79f623e625cec2a704d92ce605b8fae964f095c13e4b1d963a24dc25f8948963b12ec80a415582aa2e9c58e814f1739055659c8b2702aa2eea59cc14902962ce2808d01110f54086030802aa03f379c7cb84aea03b11041e3501b890e041a80ccf9709c9119623285d8a02f3ec42fa432785c60c9a80ac4c51265404e18481010be9404646182571249403e44684bb11113ec61768fb0a01b225445584b9113d119621c84649f630bbc0154f7d9efa1eb426489c09efb130c25d87b09ef33df47bc8fb1144907fe0ff8270a017121c17785f4a01305046e584b5090a0f1a803c14106153dee7bd897f132212e44ce4f7b9ef612fc25d89748cc301743305005828a12da801c58d1e2538ee0a083131c7540063c284cb11ad1dce80084bf09861dca800c88909961dd27ffc5830b1a247a7fec8af041624827fdc9270b1e23927fcc58514d93fbe1bf8fee9fef14045ca4ff59daa352a11ac23501913fce459820b124d3fc610185529fdf0df44de4feb86fe3faa7f6c5bd0c453fae1be89b09fa316042d78fd09ed33da41974fe98a76166a7f3c4c90f913f962fa834d8a860d3279bc5451e6d3f8e03d824e9fc30e2c2514fdf9d06244a7eec5831bd93f6e1878f0d8c6e3c327dfc20b1f7d3f6627b851c9f7f0bf417b81090bc63efc25143bd8462150c1de857a9faf13246d74fd583ee09327e9c4bb189e2cac2a686089fa338b42e582751f793f3e2d686269f9b124417e4fcb86fe0df44dd4fc986fe0df44d942f385e60cc27e3c3c31d69381e7038d809f8b12f40898c129f87044c17e4fc1856e3e327dfc3710aa50c6e314831b03f53ef629b859a9f7711143124fb98a260efc25a4455888e1152697c0651a5d3ede10582f69f6b0dfc72e4fb38092049a7d8c4c713953ebe06284649f5b03a40f180c508d13e9e25e8fa69f5710f41ff4fa9890a17d27d3c1cb0a393e9672385569f4708e42bd4fa1856e172a7cfc37109253e761708edc9f37044c17c4f99890617d27cbc43d07f936861f78da09f2b14f42bb4dbd89ee36f279bc22b0af51aae0a08f368c77130c6e143838c761aac1c14577878615da7c9c4f70c493d567aa86269f23) (ReplayFast.packedGroup 6 0x61214dc29505362d9468e8b629bef353c6fb50d38ad22dd20b5c16b16cd43465b290cf848e2d9a15ec275057943361808b66a19706d45ae4c3f810630fa790c56b085e335467283b300260252658c4111e4119762b38cb10cb943261228b66a18f2d642568b72996300040058cb0a0c32d6482fce010d193dfe11c8b669efb2dc41e88b749ef302545b64ba185b603941294b3f9ef21d967be8f7f099613143e347638ec61d9425d876e931b130c2648a1c90e3266425d898c8ff72cfc5d047f79322209408b88d28eeb417c830475b8eb61dd43fd81130fed1dd6087811110e11d6e3ba875b022e1dc2862c62b211d2c165868b030ad62b6256dc05307552a4602685f90bf62a42094c05102512a461b08a908cbb0a8c32e4ad595aa159c2b48b0495ab2b6c2b28ad4a18701dc5394d13809a430a296c52d1a2543063b488450226202a85ec1bd09b2062285ac1030309428629d8e28a123072464c4eff822e3bfa76ecedd1d4941ce11882509ed713dc8434e2f838a065a6e3c17917a536760878b1e979f095c7de4ba384060a1a5cfce2f173d2e0e5c18bcf03262e8a685c27516c9340e5af854d16d5325e11883050af530f624184e69787169c6e34171823a04ec0b84af789e60e6c61e8dd08913009c2448d9d20e6137a36dc6d704ca3dda36bc02b03063db2368c5a90742340a367c28d01ba025a360c541042a374231fc32d0be914e667c86c0844b089447f43759ffe24542c38918844b0dfc47841159a2e15e2085c39f0fb901de57b85f90bf61bbc03b8bc3216a132c264810b021e209c8558bcb1089042e2fd8d7d11e901de57b85fb0bf21bbc2fb86cf00ee1b443c2407795ee01dc3678c970bf6045c85587ad04621b6c36b90b5021604542fc86ef1cae081c2b08ad9044a1a1c31f853906ea153a64bcaf70d9e045c85a80770bf6045c0ec87ca8d9f17ec2fc86ef0bee1dbc36790ab17961da2368c6d10bee1e4c8558bcb0f192f0e2fb84c3022604444084af786262bda57cc3d915f92bde03b8af09523105c1d547df87ce1ace06f841f0d651ec61ef8afc8cdb16ec6a546638a2635fa2dcc85b022e2892298c5f70bf6303c2fc900d0416113e5168c3514a505d625f844e82df0c4c7b5415793b230d44e1407782121f7c0ab816f00ee03a40ba416f8cda16e40848531027e198c0b745b98bd6342a298d0910bda184430b8c970191113e2628a1c82af1f7c22785fb0a623df43ef844f0a6217ec0ab84910b6f1eb446b810f104d055e3ef844f0a6219b42fc85fb08ae0e8c57485b90986055c4e18ac10b0616dc4e245b98fbe113c2fd85310bee1e043d681170d9d16de84885e90c22185c33187b10b6e1762298c5f90bf612fc85e444f8cda42442fc86110bee17ec30b90c107a20f741eb85b91ef2113c230845707462bdc53e807d008200746c185310cc61ec45e180c88a6314c454845b995f204242dc80732142430c86390c502df0c4c0b750c782d62ba2862c16515d1430e2fc85fb1aa942862f584b302ca2baa2dcd0910c22185c8508a7d14fe10d463280c90b722f0e16485d895f317e42fd807714fa11641d1453188ae186430885f70a622b0427e819507f620f45e18af8a18317dc2fd90a5a182272a685c4371a15325e16485d905623492336c5f70cda325c85290c191ca42fe08b8834a14b19b464b85f90bee429448d811710c5429664b85f70b1e249c08b886c992f17e42fb85fb192d19b62fc85fb0cda42942c88593145519b62fc85fb097e19b4766858d022e20ca85ec4cb0b221f22852c5f90bf6270c2c689c8992f28b451a858f13951f7e2fc85f7215242ac7f38c97217242943ef50b98bf217dc2fd90ae992f325c06180b92122184430b82c90b761762856c1450961198e2f586629fcf17e47f384c32172116c85687e52177161c3f450b9898612ec85985830fb53f9e2fc85fb2146116c85b85831fce287285bca1f09921f2a852d0a512361604493504b8f26082c3f54c97992e0efc85590910bd6412c06481450a2a12c285ac5f70bf623fc3e8810f109542ce25d84c30fb9412e22f85f90bee17ec37790ad20961dbc858c84b02262042856d0a30b1a160c85647e18976130c3f050af945a28d42c08a30a14b17e42fb87df02261fd42c087ea992f17ac25784b3037e42ac84885f90bee17ec84f8c9708961bbc852904b0ede212c25e885aa14b160c85190a5215b130c3f750ab8bd23b92854c1092081429e2de85d8a0830c4c82050a58bf217dc2fd85870b1a1aa2851c5f90bf6428c2c3858d144d428e2fc85fb1456160c51750a18bd604fc25881b902d9427e2f583bf213b10dc25750918bd6018403284b2a09717dc2fd904b0b0228d408b8926a09717dc2fd8a31022e24826afc8690b0221b2617c2c9045a09423efc5f70fe2044c49047b18b72412a3bbc32d171a320a1cfc789073e1f6c74187e319421f842c690930eee1ec430a8d5f0c451ec63ef839f0fb614dc65087e11d061f8c2c68789200608c43bb8d5f0a9e0dc43049091185e1ec26afcca10fc2357c1cf87db0b5a3a1c3ef909b8566414a84cc62f1b51107620e84de9abf0e7c3ed8ca10fc23a0c3f1858d1abe16ac3bb87892127082c72b5091a12212fc8494d5f8c26357c64487e29abf0e7c3ed8ca10fc216343ef839f0fb61ef46af8fb50f8d)))) (q (q (ReplayFast.packedGroup 6 0x2c3c099c05b16b203b4700813282c7016c5ac80ed026d040602d8b5901da009c08082ab05520a9c5bb8b6116d22d8c0b18b750ace334465683e30ce62c3c7008d8882c70f1c2b08e69027719c4668410181ae1b1207fcc3716c1016e14d80ed004e03f45ad8081020206ac07f8b7705560abc1588b6516d22d8c5b08d690646016c09d8b6d095a2dcc5e68b6f035a10a465d413b820203fc5bb82b116c20abc5b181ed053604ec86982228277040407f8b7705622d8402d80fd16b62da41578b6306460aac5b28d690356031c040829b01da009c3438ce50cee0afc66c40ff82c61a1c080813b16ca0aa45b082a716c607b47bc80fd01fe16b4253862682c703f45ad810102762d945b482a716c60c8c1548b6103da06ac063829b01da009c66d867704c205f42cb829c8277058c5b683fb16c2133c587805701fa2d6c0808d690356031c05c80810536009c06b822f0ae60f1c3328cd902760f24350864f16e201c42b8815b0682076c5ae4163899e2c3c02b80fd16b604045b48d69035602e4040829b01ae10bc33286a10ae20d041a18b5d02c62d9a2b8cd690b2a2dd2267c0fd16b604041fd8b6116d20ab45b1832316d203845ae83431ad21a4c11d8b5e87f735a40d580fd16b602041fd8b730862133c58790d91ad239d486b44cf8356133c5ba856f87ba2dc2267ce0f16e90fee2b9805b1ad206ac07e8b5b01020a6c33286a116d20fec58780e116ba1b2c2e38b7487f706ac02d80fd16b6020414d8cd9095a2db486a8f20835703f45ad81ab16d104060808b68857f05f4213829d899a100c5b7410181fa2d6c07f81010d4a00942b8829d16c5040601380ff02020fec32880fd16b606ac040829b219a2d8402d842b0166007c06b84250192133c5b9869f0d1600940748d3316ba2d941a182bf0b8a170c2b08cd10c91133e544842d16da15bc86d8e6e8857007c06b8ce887f703f45ad90cd16c2007c06b8b7707f6032c0648435086e10cc5b68b7316de133c21546498ae22d8a215c42b1a7e1b221fdcb7701fa2d6c0d590cd16c2016c040829b0c9215cc0598cd90d5a33541fd8b6d0ad632a41dc43fb81fa2d6c013801f01ae12b45b986c9099a133c5b78d8308aa0fea324c56116ee03f45ad81ab219a2d8407f829b004a15c45b18c3f0ae703fc07e8431085e2dcc2538b6c8ae30cc413845238ae617d214dc29b186e2d94278c29716d10f9600f80e51a690d662b885f48537007c5b082a316ee035c21c829a867b06cc5b442a58d8a2db2113cb5d0346032c5b280d7029e2d9c5b482a506860cf4351864f0472333204acb6103ce2db404a868f0d7210bc2b58f7d076d06fe1558ce680d7034c0ad806a833f148c6694165995a334206bc0d716ca06fc8678b0e81af2dd40df8b0f01c22d7458b8b61033e0a5406b816507920f8c1f28b6d16d615a41ac906d1a6e089a0b2c1bf161e2c5c5b0864902ca2da45b3824509e22d7a0b2c147033e2d9c0b2852316b1192605b8b1716c20a545ba81bf161e030c630807d008a340c00d801d005a2d7c0f38b2304461a1c324820f04e609d41358b62964715842b48c6316d90a8634e86cb16d106fe5ba8b1716c206fc0698b5d036e06d45ac8b5b16d2345c6a68bbd0ce607d40028cad0ca2335c2b08cd2837f2c8c58b8b61033e06fc5b6856907aa41b41508b68837f345c6518b6f010a2c8c5b88b1716c206fc5b983dd00e2193c5e28b6899472c5c5b08b23033e342c1e483df16d600d47078b7719460a545b283c31b1d328e68b8b1716c2016c0cf8ca301022d6c0dd90609c1f0a8c32e4d0b86ce2c5c5b081bf018a030c5448de70ac2342c5b5803507b601b43258cbf19a22d8c63e8e0f0906060418e4d0b882210ea591c0a5037e2dcc2168d0b16d906fe58b8b61033e06fc0dc8b5916462da2113c0b1162e2d842b482269a17029458b8b61033e2da46858b73037e06e45ac8b2396462d72685c0a501622c5c5b0819f018a13dc2148b6f06ce41840dd8e0e962f342c68b8b169ad3035c06a8b5d01c22c3a2cac2990b292c5e7bf8b1699af01bc1ed83d516d631945b64b1796be2c5c66b4d4d836e06d45ac8cc116b52c5e0b58b0f006603545b3830116b2353458b90cb16b534fe35686b49a2f2dc4700815b036e2d72685c16b161d335e61b8b64962f30dc5878b69033e2d9414b8b16999b33fc5af4c37847a2d9a58bc0d30686333419e45958b8e0afa152c297054a2d945bb80eb0872345a123c2b10886170a070c0e102d709045b340e196e216545b08b7500be34fc5b583d701c22db41ac816b16c60abc5b48c7516e610b466b416b96c22dd40708b6d0ad234fc5b583d7162e3342070c3e316c2165461b8b6303da2dd469f80e102d6011403e8b5f1a0600740168e6f0ac23344343864916ce083c1238d0a8b2b165469fc16b18c116565ba8b6116ee2dac69f8b7107ae43242ca4d3f96ea171c868459596be340c2ca4d079ad204d2665c3c907b60f1c1af8b6a986f110c070805f055e2da40648d3f054206d45ac8b5b199619cc6568c3721ad003e0d78059196633643218ce5001d32ce004800b1a0d01a60198cb300d1436e1e480cb01d203945ae8b0f16e2056c03850d98ace2dd286bd0c916bd00460088013025e19c411146b78d6a1adc0fa8cad025e003e0078222a1ab0f4c5b84d1d8642) (q (ReplayFast.packedGroup 6 0x1665b481af0366431a007cb77000e000c5b6801100b62d8414a8095161e35a45b4800f1bce0f245ba806f0cba12b40d98b72801f158402d800316da00445bb8b69000e2d8414a8095161e35a40078b59095a2dc45b981b316ea0f7432e402385fe2d9a003c01100b62d8414a8095161e35a4003806f16d1001e0018b6d00ca0254587801100b62d8400680d7151212ac2568b7116e610c42148b7716de2dd41b38cc707ba0abc5b18d1f197e192c3a48d97005a2dac7d8841b18c9000e00380af0005001e04a8b0f002235a402d8b61052a434c0708b748007000c0308023084e001c5b740238022016c5b082951ad2076a003c095161e035c66390d50022016c5b08295012a2c3c6b48b5716ee2dd4157856916c633443478cbf0d72192c1da80070e91000e008805b16c202545878b59004615845ba83d516d2334c3458cbf03ea192c73480030e91008e008805b16c20a546b4802316ee10bc117402396b2004402d8b61052a02545878d6901ae2dd42b483d50e762c646678cb516de2dcc02c802316c6334465f864b1c0201c2011d0831622008c39284531f2d029626c818680b702941568b6305622ddc0088d69012a2c3c5ba85c71efe2d7c671805b0b2e1a745b7864f1962365c5b540a580c6035c6638b6f016202945b640b180c6035c69a40a580c6035c0528d3116e502960318b750022025458780d7019210e45bb856505320cf4667405b85260af2008cb6516ea03fc00880d70ace15a45bb8b6d055634ba008c095161e016c030806300ca00445b08b6d07aa2d9c1218b5f03ce00cc036864b0d6232fc11180b1076d016e02d8b77012a2c3c06b810102622d842be80a51a3603245b1810319a22da43458cbf0d4a1ab432580f3012a15bc58741318462040607f805b16ee025458780d70546029468d80c916c6040c6688b690d1632fc35286ad0c9604045b6842f01c1040604a8b0f1996025458780f380e2040470040a58546025458780d7018e109405282a501c30f5431e40a5812a2c3c7a480f280b7035c02d4095a1a243240528b7700be039406b8095086a03245af813316ea171c14880e116ba159c0f3822319ca0a82052c05f01ca035c04a8435019235a415980e116ba0ac41578b6116c62da41a190c916be1a4412c86928147028c0c2409581ca03845ae805f01ae2db4052809516ee10e406482b1055e2d845b18b6919a2339434e8b1521ad02568648b5f02d60252052c0e516ea017c06b85690aca2d845bb82b119cd028e190833a814300cc065806c800b0a543278ce5000901be5ac81af20c100467008b591ad22d9406b806702061b145b683d5014a0284051806f16e634cc0318b610ad2004435b83b280df38045ac8d6916ca035c03381030d8a2db41ea80a500de03cc1db80630ad22d82037c3d50d6a1ae40fa86550cce000c0374103961e35a45b282ab05520a9c5bb8b6116c6159c668868f0d72040c5b683d51735040e5878d6916ca0aa45b082ab16ee159c1538b6319a21a2c35686a516d2040c080c00d01ae12b45b9833f0d921a2419084cd0201040e5ac8e011ad22d941548b6116d20aac5bb85670142067a079c0d7019635a45b281bf16ee1b140648b6d086603cc1ae8b6e820306345ad40f387aa37ca02dc0eb037d01665ae8b0f029e029405780b100b2018c3468b6080b3035c02c82ab1a6501665ae8b0f16ca016421280d701921b0c1138b6080b30ac43618b60801b009c0808b6d02c62d6c0068425085a109c5b98b6f09ba100a006c16316b6016c5ac829b01da007c06b800d16e604c402c8b77035a111406480e91a8203945ae8b65161e053c079405982022db402c8b610ad600345b981310206016c5ac829b003e06ac0d18c7516b904c602c8b6102022db402d8b59053604dc09d813116ed04de02c8b6102022db402d8b5901da02846b48b6505560a9c09b8b7716c619cc2b581648277016c5ac829b01da0abc5b48b63035e34a2098c56b001e2da202cc13b055a2d8c041829b05522d946b4805b16b201645b481af19b23314076817d16ba37e4098814904822c3a0bec0e1161e04ec1548b651ad2016c5ac8b69035e0ab45b18083053603b47008df8827700345b9810300b62d6400f80d718ea10dc5ae80c903460394587814f001a2dcc0b18b5b02022db402d8b59053603b46fc8661010a0f3c5b78b6b09ba317a081c01f01ae032c698400d801a016c0b18b5b02060c1a006c10116da03b402d8b59202619d435c813b16c206c414d823d02fa2d941d88d69001a190a0bec24116ea0f54587413b84422d940808b6d04c22ddc2b5817d00b62d6407682a716c604ec809417d82fa07b2130c22116ca016c5ac81b1053603b4155842b0c8606b60b18b5b004e0094041808516c606b45b7422f8ad606aa110cd6903db016c5ac81b102022db414d81dba1a606aa0d6c43f04e2060c20141ab9b3e41ac1dc417d82022db402d8b5901da007c06b80cb019210dc2198b730d8e2dba0b1c17700b60bbc80d413382d62d82080c43500b62d6414d80270032035c0b183c70ac2040458780e107ca03945ae807d034608bc0a38d0716c104060808b651ad2016c5b88e01026607d43288d5d16e9058e02d83c902c607d432883e3161e04045b28e011ad201c2002c749000a08820b1c05b16b2058c0d18b5d01c2) (ReplayFast.packedGroup 6 0x3fea332c379097212642908195081d19861718f9a830b42d416e81848cbb17c41778fa48ca3130c605464f94b612f451a464985fe12ca321c37d185918f631e881502261d7a31ec117021e1e5a31ac4830a1630544b046339bca120c81384b301ea0ee22e9c761103a072c41545d1840619ba2ddcc651d45165645e894b12ae206471589648afb17b42f9831c8ae7144c6fe4571823a047c015416b863205aa244c3f9091101c606a807087eb109c1fa456f8b5638420b1c63702c504be28b812e848f15d4123400781d6001a282c4f31fc105760ae8e7289e30c3c84c44cfa14642e2263c2d520cd12ae017907c882b10cc20a40f1831e03c20d9c62d0365129e23d9080837706ec652443f83e2408a218c5a51f5d10be06a8d9a885b16a4771442b85da3ce21fdc04f19250ee6090812500a23ca2052c1bd01ee02921dac4dd18e50a8e30285db0bbe153c17c837102121282150c4bb0a3508d62c189ea80b31c14741892500b2248c15086630546168448b85910b06238448e83c3172a16d428a845f04690a8e02c89231d0624946be890f194224742fe82a31bb223ea151c2a30f1e0a8402c89231d0624943828ca1076a24744708583122e004408e813285473a0c4928d7d121e13241fd42a180b2248c74189251942076448e405980b23a0c4928d7d121e0ee475c88fa80b3171474189250b1a245c150887700b20a8c4688f4d085316b47b043b98bf6171474189250e0a0ee402c8f6f0b1a245c29e83951e96084c10d8c511cf617d21dccd7d121e0a8c468847b07721e3c40681c90a3e13dc6e544258a1610762758ab908763702201c4c50a410ee674189251afa2f7448743b78566173a1d8c30f044d0a8e6be890f0772100c1db88e1076223ec645892509921e3c6b882a308370f0c81342a38b5a0a8c49143b1880635f448784bb097a0ec2201cd7d121e310428d43b98806245c6ef8705037e0ee422f88e1076e328464d891c8807182c4928d710b6a3cfa1fdcecb10190f962fc8e36878b143c6bf43b9991624921dbcd7d121e131426383b1876224921dac58b194224721d9c11f072e12821d8c6330f1d0d9e1c3849c867f08b411885c2867b37341758e9e867705e426942fb8a7a3742150c92300b2163415042bf84623b0a15ec3c31d9d0a9e2d5861c854b17e474642a380b21722150cb7f122d04de2fd8136853b0dc4725429b8b520b3476b4295822e065a149c20b1bd90a0e044828285231514138426189e6127212cc2e305f508be1758dce844f06bc71142218a162f220fac5ad1c82189a0f6cf5b0aa1079e7e589c906f627ea0edc5f105de0bb47238e9083a302bc2a38c85003604820dfd0c50b7506ce28285bf0c4106c61c99084835f18bc1aa83532086188a0d6c27b04ee30120d4d0c10352044408b878c83531f2c08788f883470f3c0cfcd2702f5064e1148c9c82fb095c7ba416b83ae327a0b2c313045a401a0b1c5a52111053e20e8e168293036c04bc049012d001600286bf029216442c58a5e82931afc53385490d7e3fe209dc7530ab504de31a8dea826b18ac16490a68267413479587531c8e3e02098c39d0351035e23d8dd3204e127408f811d078a3ec420d40cb8bfa04bc51c80d704623f1c4e680cb099640a41cf40cb825e17f451c80d71942032c7b08b3d146d04be06b8d4a82070b3c1264101828208c4189830a81ff164430440f389961822073c2031c59035e07380d70b6a425c06540d78bfa035a073c5fd01ce032c2da80d681cf17f42c6859301ae35f44e69063146d038628386f081af35f451c40cb9afa28ea058c515200902be013801d024102b605681110226203a056c849021e23f2051c0a3107e043c47940a38222044c40240a1886632ba04ad0b3216d01be309835280d306f40c6405b8f761ef425d87c280b324742c3892280af0b8c1058c1904ae0eb40c982fa804716bc2c485c880270e445d94011872a12842f78e90801f16a42ae400d8c2a184c6908422801306546614007855635e2002c5d113da174c4fa4003801203fc5b38007000a2d6404a8b0f001a2d740a780030196003c5af8cff0c9619ac0568134801f001c14a824316c9003600180e700132d942788007800e00245b080af000a2d6400180cb012a417c5874009815e00145ac8003019602545878f7f16be03a45ae814f00d1001e5b48003000e03ac5b24007800e02045ad8009000a2d640d78003012a2c3c00680d701d22d740a7812f0ce61a9c0514007800a2d640d7800301960254587805719b233140028b590006032c04a8b0f00ae003406b80e901d62d745b28cfd18f234745ad4005800603ac5b88095161e00141ee8b74800b02545878b65219a2d84002867f000e2db42568b7316e22d9404a8b0f0006032c0748b5d02b6069c28c81d106862da2003cb65219a2d8414a80070c961ac465f8f7d21a6088c00983b4800f02545878b65219a2d8400180cb016a0034544800716e612a45b883d3014201b45af8035004607cc6fb8b6a800f0a54001842d000e069c0748b5c800f000c06581da8007001c0018b6d00ca004402d8b61052a02545878d6900ae035c21a800f16ea03241578b630106016466c8c3f0c9e15846cb8c6516d50166001805916d9003e5ba800f16de02145bb800316da001c008805b16c20a546b4856719ba))) (q (ReplayFast.packedGroup 6 0x3ee05f89e7212e35c205fc015017e27244e189cb138e03ec444900311ad03ee4e5858d0b56235c59e8bcb1cc6271403b8231023640a459f407380e605ba05fc0bf139e27544eb858d02f6236205fc0bf029203ec19284710cce19bc2a68065092d0c962c686671fa60b9e6be89de81f702fc0a482e713e6397407d88e5064a0dde24882f8864b11c4852849485cf005405f814905ce25f44bd88c51e26220c2d582e90b5a352c09142e9a136172a173c2e70c1235f475042e7817e00540a4817b05ce184c2d58db31f4221ba173c17b05ce2cf46a58c0e85cf05ec2d68fa10b960acc02c905310dd05ee0bd81e39a2218120bdce6309222cf20aac4f70675052646e82e318ce20b205fc015127224fc4a08929127a16340a485ab10fa02fc7d041498b1a24a40a480bf8b5a02fa0a4ce2d04063ef47d085cb04aa3b9c43e413792fa16344bf41239ef62cf207dc2e311c902fe07d8b3c802b00543058122802b048c09b89af136224c465089bd08e226d438f871d136e14d42c185fd137238b472e8e3f017e052401f837705d20b9c2d6801509ae15b435c817a826f048c09b89cf137e275c7f589d31cba160c4e88ff71f0a273209bc137024605540f1823593962f2c65089c483c7078c5ca84f708e231745ca84f713e60a847fb89dc83c711c428081e313e627bc29b83ef0b3e32ac62983250ac6179a0f1c1e3046914061bf8e5d1c9a27aa210c3ef1955055609b8123138627a423889e507de314c62e84f7172a278c2fe853b1a122d2a09bc939128224d4499837f127a0fbc59581371955048e7418123137a26ec4dc89af02aa26d21c9cc41192105565e8858d1d5e16b46a58eb91f91052629b80bf0bce16b41928fbc8247048c4df89c713860fbc65585ad1a96118a091c14902aa048c4ea89f113ea078e29b83ef08e20dfc2498e5d18a6368c3008d08824705240aa837f0246275c5e889d2824705240aa837f02463d9448b412386fe397409189f282ab27944e7847118a605e44164149927a24e449f89410b1a3ed209bc5ad01f5048e72a8e3881f7352c58e40c18c2a322205fc34b1a9626ca05ec5b5165902d64e58fef13d1019685f89ca80c72e5449d406184aa09fa02fc7ad138a3c8c49940558716098201ec1490242049407d860c802f005c03180611d8500862d187bc803f13ac6f1401780ca018c03080550a0202fc38b86e51d061d5c00b84c3026d005e38787170dca005c0e286f2802f3a0c01084211d06019402f803d0e4a0f9c3aa87170dca018400f801718060554389874d072a048a010c75700be019401e872507ce1d5438b86e50e1e030405e80b50042078c23481cb09920e4c60187130e99140605f8717007a1c3c3768e830e4a1b943ab845b1fae008209bce8b0e5d02fe7428501026e1c5c01e870f017e02d4030805f0e521bac3a886d90da6072c010845b05be1bfc59046d980be158403186d9049a080c384866f1cfe1c3236cc2b305a21d6438985ce8da71d4429a805f0e1e018c3698eb704991b4e3a8805f00ca00f439483e706e23fc2280c0c1016a019402f86d307ce0e4c36c84690a0237fa36cc6d300ca017c1f38395026e116c30580bd0e2e02d40f180210e1e019403186eb0e6a072c25e87188da704dc7428ebe826f17f45e581371d4e1b9a09bcbcb0bfa1c5c032805f0c0e04dc1f3871108b6008426486e1072a1b6209bc5fd0c0e1c5c3698723098604dc33a8720826f3a5439081370e471c5c01e80bd016a019403180210e46078c264871997ca2fe42b48c028dcf1c5c01e806500be1b9c393874f07ce0e546eb87328e2f0c4c73b47158b5e0162389c58d0b021d5a388c4bb08b60082387ca8900421c3c38887170dda1c54032805f0c161c642fe83e717961c4c1ca8a6295131c3c388845b0e2d1c466ff8e830e322a24280871100412a262c38a890e291c467458eb90e212a2603280630b1a39e43894a639bb21c424fdc9e10b1e296a4f6c4491a1d252e2d785c8924b17e47b38d98924715cc259491d85de40920dfc1bf20a906560ca8b9e922f298c5328ec514dd06565c18195031e2dea487ca5b1d42288a47dc08900050e961d483a50b4e3a92470ca391656287a468c07f010a2e0245ec4b31d4617cc424488d98a2128a43bc37f081d21267d4903a907f15c425048158c5a413a406c97d106607244ef48058bde36fc21d84de8f97160c72e47bd8bf635ba346c68d18e11e3e25f84bb11191dfe105866e8edb02b43b681170f211c1645788b30b0222b2235c0eb08d51b2e31783568d1316a43448def1c8d1b2627f86f08d8f05dc2728467087a2de235fc4f718b91ade76085ef1ba11ad61778d3a8d67043c84846b1862a2e9228cc47102f2324424a851919311a9e23d86a68ae70d7c2b983c68d4f127481386a7210d1ab60438ba28d0b023c66486848d4f0d7c80e46a588f6374c813857106be1272351c81d021e1e8234fc1cb0d3b3e4c28e463d916e410431e469384320b447c786b3051d140e28190ac8d131a242ab41078286041a348c5dd18b91a3e06586048d1b4074751468b82f20a52344c753043a157a343c211042e00aa33fcc810251028e05187c5022e1e1a33bc6770c7a1dfa33bc10f022222da33ac47b1bd119ce33990b10222043c47f46738fa21dbc08b87928ce3132428e46679d9a) (q (ReplayFast.packedGroup 6 0x5ee2c686050bb617742a783711e5205ec29a86671c4613dc351cf1909a505ee46c817b0f5d199e2c682a31169174e7dd86228ac702fc41a8c3b1afa1d8430440bf817e017c09bc311044d02fe41689e911ba1ecc6ce8d7d0eb1017e7418137017e017c00a85fb05d611ec6929087204e0da4291901c817f3a0c6be85d3017e27d44ef87b709921d4a05fc01500be35f42e980bf0ac61c3439989fb0cce1a8c3dc470d88f61c343dc87ad91ca2784351c10f05f2383461545d3817e077c61d85d30ec2300a05fc759017d017e3518c9500be04de4bb801512fe04dc46282a388f60a8a351c05f1252231435186988ea311ec38c405f9d06005402f8d7d0f5a25044fa89e1106a3c2c15982b7112a2394171866f05f2080c0848de513ae05e46d28751010e186c14747ad8f96017c6be80151026209c40687ad13bd209e23d858d054618142ed854f06e2376c794810911b622d484888d8902730ec23d82a30ffd1f2e02f8d7d105a27640e487ad802a1d5e72090868ea317ec06b86a680bf35f402f89e713ea277c3db8833099218243a888e280bf35f400a805f08f61d643b087570e661c323b0c8350ec21324415475993d23b1c4ec405f9afa02fc02f8b3d0eaf25043dc8755a08a23923a9c9f51b3a238a2b1cb3d0ac5017e02f882c8ea316346ce87b6859f0b0416780c88e9f02e4634474d8a26032239ac2cd0d950636847818c8e6716343db84c913bd1c3638684c905461e02386c2a311b5135e62d8626846b08d447242a1849e092c02380e300f908d61058894830b048c7834015864a00520a4c2d70e19017e41a8b3d106500567418015138608d402f406581ba026a00ac185029200544ba897f118a38ac40e4015830a052402f80150542303c26b89e1106a01946158e0d18cd005e00b888c8e5f005c5a74729802e32da393c01711791c9600b89ec8e47005c4244721802e20fa38fc01712491a9600b86a487f7005c1fd4687802e1a1a2b8c0170ae11a2600b86888cbb005c32e4227802e089a38ec0171a55035e00b80d68277005c09d41db802e076a1a6c01706991c6600b8fe4837f005c0df4717802e37da389c017206d1b6e00b86da8e23005c80b46d7802e1b5a387c0170ea51c3600b8d2c8e13005c82d46ff802e41fa379c01721051bb600b8f768cdb005c33642c3802e0b0a099c01702651bae00b8fb088ab005c22a42f1802e0bc2373c0171ed91b9600b8f308dc3005c5e146d3802e391a31dc0171a35183600b8e0a8adb005c63a42cb802e0b2a064c0170191112e00b844a8057005c0154501802e314226bc4d709762f2c2b642a18292017c31582a10c1a2782150c05f029214044ec82a109ee35ca306c83503921a72280ce611ae613dc2b68d870a0115b665089da8a033284417443b9fb235ca0c2c60b00bd052602f80ef8c5635ea02fc0ef1afa3a0c00a89c3139605240a383211796017a0a4c9c90292272a0bdc10f1cc503be74180ee8247045c088878081df35f40c281231afa005407789e102f630c441a41e789da2582077cd7d01de20cc4ef8e2b11c503be0c28d7d01dd06164f4882d1afa276471588dc81df16340778b3c824725f4091897e82f72cfc07dc2eb204903be0bd8c0e817f2764618882c817b0c4c19e4015817e182c00a80bd09da18d205ec0bf002a02f44e181af139625c441386c91382072431d8500817b15b405f862b017a005407d860d0906142c5968b950b5a16f431a861b0c320c7407782d1051238c477480b7030a12bc21d84e681df2e540f380ef179e27ca077c63b1cc203ba306c97713b220b426b8c3083cf2254443889311220dfc3e540bf9d06005405f81e70c1a1b4a36cc5ab18ed1b4e28584ed0906137c36989f28c1b0054285860d002a079c27680bf0906137c4f886d387d23f3c655460d81f6005431d8b3d017d079e2b680bf002a079c4e489cb0b1a1b2431d860883cf02fc07d860d0da627d40f38ea11f051b4e00a86d313c220d431d8c308da72cf431dc221167d18364b7897f026e0d2c4ba40fb8d92005205fc9c3002a27a446e863b04421eca05ec0bd126600543648937116a3f1407d40bd9272005405f8941126602f44988457126e22d47158812817b18ac499837f0c1a24dc1a58583017a24ea1a5c37f1a220d2a306c4ff172a24ec3e5893c8adb00540d7c50b1c4502fe49c893f128206bc499817b1169005600a860b017d14d6620833a802b02fc00a82351385140628e84f71cc22e544e240ef972a03bc44889eb0b5a2f3a26bcc3513b100562808015017e14d426b89d711b22734715882889af135c607856d13c2019428c88348bcf343431144d788e2135a2b6c663167e11c425d882b067613dc5ca90088ac730c44f0453593d2276446e8e2b1059135e26b8e4f106a313c304854d0925135e23888e50ffe0cec27b8e61172a237a00ac015017e24e426b89408a03005422b80be89af24d422b89371fa622d2031c51d09ee398403140bf9d0602fa1d8c20b03d903ee64a8794817f02fc07d89c91386272c46b858d09e2424c44440fb817e03ec00282bf9c460c3c64b84ad057d0c9600b83b0835f24e42c6893e81f702fc07d81af11ca13c444a8f1313e506be00b80bf01f60c944ea88e31c4606bc1888cf10f6d0c963178d710b5a172c1598e6506a60c440a4cb3f1679) (ReplayFast.packedGroup 6 0x243218dc6330e12077c36e8591002a160c1df80b10cc635b421283ff06361da4837883b10a22194264870c86370efc2c18591002a35b405884250e2230c426487c10fda0c6c3eb47118b2200542c180b10c660efc3d488230992071c3318d6d130a269c212899507fe1c361f78bfe8e131b742c880150df718cc0b846dd877e160c36e80950df623e43c681a91cb63722380cc8520151bee0d48b1e8dbb164400a80b10d3b0c4c03d8c2f0ce3431429646678fb612ec3e446339fb602c221ec467087a053e23e84eb029d180e6c58c3c8b7f05e46294595898e00aa29ac5fb0a021c42296c44d045114460498d14894b13cc252849f093a0e2c2b844a589e611fc2808571073a1292263d051093d108626184bf0f010efe65080b0874f129c1d386748767318412642d587f6128a165c0531f0d08a622f80c882d7071421d411188fa0b52058c5ff059602c4002816b0b06163408890a3145e35b433a8387094e1bac2c1858d0bfe28346ea810909de3ffc2638a69148a14dc1f7859f05f2095434c85e512ce3c0462941118b0616340ea87ef09860444433416b8bfe02c400282cb0b1a160c52a83b304520c3c0a0807b02ca05ac83281d301920efc2b68e6c8767160c2c68a55084228bc0b882298fde13244338d9d1ffd05c623d831300f6409c8438171076641941df83bb00561d3c306822904a110862c6858308422952088c6070222396a210c4bb0b1a160c21087ef1b863ffa210ceef208102c605882cb0b220052058cee50bde08c41e18b251f8e42ac81f83c10b8202c438c80c900ea0f9c07584208a0f388c2228d7083ab0504189807b20ca0754225822d0615131e25386eb09fa20147cc446d82861c9a165cd7d05951086029824c878b141c22542f58462150a16ac5fb1e3e356a081c07902050b2e16582d514a211b44858587149a2d0418987db05ea263423d83c30c6612cc74d8dcc85eb215c6ce87da85ab0b544308919078a0b2c16a891910c208bc17a43c586260bd633387e885ab0b2c16a8593105a161c42e8b41061e20841898767101213246278b1f05ea108216ac2cb0b0e0b5448a84c706260f12263c22f078b199c3f242d58596164c1e2831305aa08c4175830d05d6050c0a28d631ce10b562ff82d511b90f165a082cb8596218440c8593105a0f14410885710120b8c210c80905f204248208fd70ecd0f1616588610b0e21741188593105a0c3c28842cb8bfe0b2c00283c50b0e1b7448a86990212043c82087e485970afc2108a51134607241658919078a279c2628d9d0a3a3dac3f443c5878a258a210c593002a08c4263895712160b8c17c8421021e0c4c3ed442185c619bc17c8203021e1082263c2bf098e14b41898535119a1e2c2648c308a6b19bc34c820302121c0408787a703923c2c7728fc71ba614bc15985450c361de46868288898f17fc4968595098e30c2296c2310a230c1477244c78992106c3cd43c1878216fc75a446d93b2164c52844219fc61f6a1e2c91905c636ec3f4833ba1520be2165c861145638ac48c4235890a1c62031c3191b29017e175908c80af3a6c186401580be182c00a85fb017e0b2c02b883500c622544a089e900be18ac00a8021137a08d44f9808904ae0a0202bc0bf002a17ec02b82cb80c6058e7118d711b9a1ddc6f84063817e017c63680150bf63a6479a86630a59015e0b180bf00be35f419d8e2309e20f1403182cb0a16236402b89d28597388c285888a80c724d41658062878b017c05f8ca1105e20a42c185fd05961d843014063926e1e5426481c700c50cee0b180bf00be0f147118d71194213dc2d684f1084205e419d85e509aa0cac042846d1c3e01644f5820b1fb911b62f086fb1126224412d8e290b063934236803f0aa1108605f84f11ae216b43fc8bcf10610f160b180bf00be24f4650893b0b0622d478984f110f9058e49c80bf00be23746be8163111e20b416a8421139e0b2e3158e2306220f1428882cb0e1110860bc8c1913c90b563d987591b39058e02f862b002a058c2d282d5139e1ef4416817919de0954263828b1dd2036c1ab431b87de3b5482a40bf817e017c6be897f13c220d40e4817b8c5614d205fc17b063602fc3d0897717963c8c4bc417b817e1a7402f801502f610845e586711942224410582f705c24092210c62b0b4a42243de8bcb194227444db90550b5a10844f5469d9afa017c31589d9105a072429ace410c490c6e29a805f06362f2c34e86710cde082c6508890863714d418d80150e1a017a3a9c3710e6704246ed470d97961a742d286710cde1a64101810905a205bc6148eda8d3b328449d46719942237a29ac31b11ba24e4171805f002a0be40848ca120aa376c6ac90268637017c05f87b302f72f2c65087b4817f02fc6be831b02f61eb44bf443b85a606720bdc0bf1afa017c0bd8975038e132421d417b9afa02fc02f81c502f602fc0e28d7d028e017c31589d90eb21a7218dc0bf06361d544a0431b817e35f402f8535063623144ba8667821e132458f4535817e24e482288dc863707140bdc62b1796328431289db09ee19c205fc14700be35f440e8761105618ac34f405f802a017c18d805f026e02fc0bd89f5106614d44714563863236a229ac7b7021e36747318d7d0e6505ee05f805f002a158c0bd87b911ca043c17e84f10469))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffa3d0cefb0f411e8e3d18ed1186626620f0c53d03c11ea605487a8891313b424441398a7e04e23d9c08111a1141623f850481af17ec06b47ad818641220d1c03503451ea60538cb28f1f1e3c80641e583ca083a3d1c8210ece072c42b47a19846201a3c7d00f0f1e131444d443d887a130c25f87a0887b1e8c26589708583169c2ac414f8b56024460e412b851e0a341608270818b053c1fe80c5025610f21d5c05107551c362ff870c878312fc26587ce873f1314265839e80f30f0c1f38079078211a23cac0b10c111de60588604858f0b1c78a476989ee0af23a8c7510b0e422a3a8c8670b062182389c911097623f237fc39518851bb61ca8f8e86cf14041b3812100560e1c00b4367893e0d9c2b8469387861bfa336c90b097623da271c1810cce138c2f9908c8ccf0604272421180360844810417f804e006437686e704c605fc064465d9452293c715885e8c6702542c1860685e73c4447c418383060bca303c98d0ccd180626188408af30dc477545638b4a1a4a2adc6010511150e2d68dde8953036c145445f829e37921c6cdd5015e0e9a1a6c5ab0f790c6e29e8f4485ff17ec3a842f58082093216ac12500050b2e317856282e70d342bc413ba08e0c3209cc38d1e8502c605881391afa04ec16582d5072a05ca16ac2cb016204e409d831a859702c409c813b08f6168486286631fda40c48198f2b019200ac22f903c827711ec2fc853d0856402c16a413982760bd405884a9059635f409c82ff02e60dc430385fd1f0623e2254c2f505960c6e09d879485eb0b2c058813b0bfe168431590c50cc63fb437d831b0192117c2a1836306e215cc60784af09ee142c28d9014859702c42fc853d04623d845bf900b1dca0b2a0edc4a9061904ee058813b0ef202c409d8d7d0ab60e641c486eb03b617e40a181330e1e184c2fa84a90c49076e058813b05ea076c6be855b07320e243758461061a184c09986330c4e091c6c84633816204ec17a81db1afa156c1b8813905fe13dc28586070bfa146c470455b827602c40ed82f502e50bfe04a85870eed05ce0b981430266184c2d382138e4e174a0b9c1730436084c67585f10cba1bac7a18613077618941b781d58a163eaa0b9c55b0abe17c4309846082730c4c0a0813907320e24389413982823ee403d831302e60754074813908d1076e0ed813a845343143318fed04510bd6336813b81620bd409d847b05fe162e1d0838f0dd62edc81e870e88c30c3411685d285ff02c409d87ad0c36120209dcd7d02760dc405882f50bf20bfc230821b0426155439186eb06be18ca230c371016211843b485590a7e162a3b4c3710c2615cc319cab90ed1162e0588363203e1da428587a70c2a1ea2230c38d0b160c0e2d3846085ff04ec17a80b10bf2168486286631fda1bec795871d0192320407286330f661c5c18182ff04a11ece5d08301049904ee17a813b0f5f009c2c5c487207904ee6be80b105ea150c2ff813b0f5e2cfc2c58b1e827702c42fc801d0a7e3ea47ce813a8f5f02c43b087ae8b1706a42c58587030a27223d4c7a9095d1ebe058855b05ea05040f047ad8162155c2af853f0ec20bd42f7903c8f5339bc31045439f1e3a4479385f10e1e0e960a18cea85eb02c42fc853d20160e9423d842b05ab14d47a582f505a914d61c78534874b02c42fc853d201608c47b08b7f0597150c3b08f4b074a0c9400382ca8f4f142c6c647958f2a161c7b8479591c6162c48f44818eaa120424e4779872a37747ae8754890311fc240876082730c4c2d38f43026604e481547778fc2288c26487ce8ed31da42c3859313b627443bb89c48ed31da44ea89df13921dde23884bb09251da62c58a55145e29142628b2a8ec3086c109802a8e1314043844759890e050c25947558ab6157c2f78f468e4f02e4063846885ab17e42ab861b05a914d629e83a10a691c36262890e8e1315c436646e1a07a048234ec07b0626094a0edc0b10b4204cc0a184870966076c67583df0abd19b683180b0827b0c4409e830a8c6716841b181e109663a441af85a11d2235ac2ac46019dd20a2a230c55f071a1b821dfc5410ae1078629f868c82e302ec06281e0816305c407780b0863711843364171816218cc1df831b0d3a1804526858b002a293c42b89990bf6431433181711ada1c0421287db03be280c0c38a3707fe07146e683ef1b8e255a300c31b077e180442e858b002a02c442f87090d3a18cc33181711ada10941ff81df0ece20e442784c903961c32388c5ad20a9180638884c90c020c6c31987091e5a00540e4869d0bf602c41df90c50cc605c46b68701084a077c3f287270f7e1f540c383ff07de37346468b4b17a60c8c3cd4711863618cc3848f2d002a072434e80b1077e198c0b88d6d03be10941ff8bff1e3633d452e4709863618cc05883bf133e162c00a89a110421a7433181711ada10940ef87a71306264c1ff84c9038e1c3234ec709063602c41df8a4d0b1600542fe869d0fb62634303470981621c242c580150bfa0c6c34e8dd90e211c9e6e487e68e2337243e44709863618cc1df85ff133e21743548c308df7168c09a86dda18a1c9218dc3bf0b060c6c4868583077e18cc18d899b10b2164400a80b10dba287c37d87dd038a043c2fd8859218a35b43808425030e28e46e68c9912b11b762c183bf1dfe) (q (ReplayFast.packedGroup 6 0x23a430286090bfa132447681610f05028e6be80790162078c05180bf1cc6042408781170f7627dc30484c5208226ba05fc8e71d7223a2051c801106e3d5c73140798162078c1b8807901460bac6c08ddb0c2a219a03cc0790162028c175813d1cc6078c1bf817506620cbc0bb8255017e35f41498da31796101c0cc83050eda0fbc0e48a12817f211c7de8bcb0b5a3f1c42240798162395c0f183710a9605d402c86050bfa093c0658ca100f1028e05183c1017d028e05f80b11cae398c0f1810906fe152c0ba82d70c0a18245e585dd0526032c1cf8d630a0e16fc08490410145141e2ff90410c01032e2ee85170c5a1b2406583ef1b7a3172149c10920821daa05fc0b1027a018c02c85070a6a02c42ff8e5d0c0a18241b8837b0bba17f405f8f290c7a35f414985751202132420d87868c7b22e445f85758ed2317229ace5d0c0a0dfc0ba85dd0bfa22dc401824f1ac616fc479450780b202c409e80630a0e231c2ff8e5d0c0a0dc41bd85dd0bfa02fc4678f29057a1afc464450780b202c47da43c181620a8a1cfc0b10c12410404a43059ac602c4304822101290b5e0588e63021218f2149cf290bfa202c48689051bb604248484161911a12ec20d88e6827b0a4c43083050462141c09e816105ae0322182c0631cca0a4c05883050c110a4e031829301620c3c6b885ad1e1a07641e042939cca018c3ca8293061e08c48038305861e08c4182839f1dca0052149c4f1016204dc29a87951ae216b42ba84c90cfe1724149467f8b921e422bace650aea424c5e588a88aeb39940ec890c8a6b04dc16c8e65061e388c1a881b91742077223fc78b0992242a233c2311fc50a4e3f782930ef51086210900082eb15240ba446589d6119a02ac47f00a910f62fd8522807b012401e43c18b92297a19fc6050bfa2452127c8ed06fe23e20bac37b0029018e0078b7f001e018c29e85f91e96402c22f416f8bf211f4794842b0a69018e007853d1dca05bc0078f9100c602c430485ff167e1dcc1e0843d1a960adc7a9416f80c6003c18980e39f2241741188f61049e038c0ba400f801e1e543aa8d7d0162162c6ed81091cc618142fe86de812f012404b40d988f61c8205ec4ef0d4e1b82007c33f01621194110800f017a310c2d4838907321b3c3758cf31a49003e11081410b5207840078f890cfe0c4c0b7833d01b204aa232cd7d110d0cfe6be833f0162221a19fc06301620cfc6be860908ca18142fe82f30aea28bc625889c8aeb12ec449885888cb18142fe87cf13350cfe0a08bbb0b763e3a09dc1bb02750a86309813280c70a843aa82a120c6018c15080b1110e22d434e406385421d5423282cd08ca018c05880651dfa2e74187812517260cfa232c63919d90cfe3ad8bae854335c431788bd0bfe1e546b885071cca119419f8575054209241878ca68aeb0c44813880d0aea401a19fcb3f06220cfc80344659ae218bc45e8f911cca1e542ff84650b163e3a232cb3f062211922c5c47b0b15117e1d0838f09c9031622f8de51e520d84062480d88f6421c8138141203a07841c7880c82c30c440b048bd85560b647dd82a184620c3c7a59007054122d63178d7105560b647dd424988f6374c26382488dc33754253847b049302bc370416182c20922232c5a10c6e2e84232416186220d440b08ec29127045c731489181c60a3a447c911098a238a2bcc5790ce9223647484c511a91b7e46f84c5121914e609f86de84e314e46bb41bd837a032204bc6cf012e02e413847b780ae0cc21e0c7b70782130c4e44887910e1822444cd4f0d75221e0ec80948aef16d42bb48838fb20fbc3e14621887210dc310487d9416290c1f78a6490cf0cc405286248d7707cc6c243f586ba1aec1fa48659b66166a430c62f209d1d8e50289fd097a1f0a300c7630992180242fca5310c607244d248518fda0d5a427ca2506fe2812387c58f0e1d20be026812a8a07098c22a430b85663b6211dc23b0615112e281844a8eab0e543aa40b5905e02d2424ca2d097a294a415c8b11cba22b2412cba71a9e151a3d1cd15009234821e5c3e7079600522a8c5510f45072e41588250396216a412c7ab1056209241fc9f3137a0fbc4eb4831811209fa402c8050edd208e0b88e96889f3b4c21142e99666208c5f542df8b020ba20bac2ab05bd055e0ab8175089d1b3e3678288905f20bc4188a2c9077286c0bc884a90630de41be8a0a905f0dec1be89fc8827138420984e69057071c0e2899c904f16043fa48058fc607243d547e9900a164c2c887e890470f3c5f6464f8c9e1fd2410c3690965207606a81a28a4f00cc0cf43cb9d66149c58d83ca846b364c11a802a90331dcc44f84c10ef9204e01383a8901b127430d855c90132ce436248058fea163c3f547ff89e6108a3fcc0510751104e2098b528fdb02e406181dc88d710d423543cb8a4e0f2a3f0c2ab0b851c3e1be84930bc2153a386cea10e1a2722272c70f0dd62eda233c47d08ce0d8427242f58b4a0b4411882f5051d1f7657b8dd1023a047c38747d78406395a360c371081d13a62748d48843b2bdc1cd86c1043a005a3e7c4bb131d1f2e27687a68f930acc76b446788fa406423347b787821eda3c2c78509761e223e0c37117651ed629e8bb68edb26041f78988815b1db405687ce8e9b18ac79e41858a2a1d32091c123030a) (ReplayFast.packedGroup 6 0x5dc12a86050c12176c2ee85fd0b3616b418186271c42284a071ca25016218142fe8a1f0c12038c7e38101167d038e5108a250162038c44d85ad11ea1814304866f0bb617f4101859b0b32287c12a85b50606288c50985cb07de0acc6a389f682c3174403140e39442063c5128161144602c4071898b0c0a176c2ef8d7111ea16b417b859b04ea172a0c7c0e31916262a0b0c0e31fb6262a071ca21031e038c0b08a25016218142ed853482c3182c071c18f04ae0d041398a23056e11b4512831511ea19bc0b08f75040628740718a1e88db0adc05885ce831f21042748a23056e11b45128f4f0162172c50f86050c1216b413885dd0bbe14bc31388f514260be427b818f09a511b62748a2310822524268846d0f8d13a63058a250162181465085fd143d134613983171e0511b60e2852e85570094236411581720aac08a406b806a01aa23fc54d1d1d111622280c888cb119485d87ea88cb160c413441d8eee193a1fac35f0dd50df6558861c860717fc110809504e308846b18b3e827304e43b083028247048c2db41a9843215bc5bf87af0605017602e808507e9052e0a58270815b02b43398f4f0351086e6708926818b0c944d480c512d221a420e8a310436295c0e4844312410c2e0e483490616381210dc21b06fa16a42fc841d146203144b4811b09d2283c5238da114d50df620e8a3114c21194490847f18220df4334845113dd1196490841d064a26a44348a57039228c4062896908873c6414a441d9afa110c20e8a470bf6086c3a6862b09e6283c53583ef20aa18942d684f70b3217842684443864a26a44348a570392107406289690436147c27b847b0c4e12bc25884431d360ccc13185c2883b0c944d488690d563794794841d0212295c615817708c91aae10d80c512d211f42758055098e1b6a10dc921115e0c944d48869043611fc21d8869064a26a40628969038a1aac3f8421b8f9e298479988af12420c944d4821b056e29b43e78a61206216847958709206621a4507809d0112000c2b8819d038a1fc2384c5a120660c944d488690212043c6f087f1141e1c240448a5703921cca3e7c9211ffa120617b82fd0bc60a0e084813d0aa5086e49088af064a26a4434821b14c23ff4787421b8506283c27989210b4e0e6c79d84810406086c5a1801689030a0c5078921115e0c944d488690fba2bdc3f8810902d50a0e4578325135221a420282831ffa29841a481c914ae13bc24047339c960dc439947c984aa3c5a359c3e908110a8e2d487c8818b21a4535892105c60a8c50782f9021211fc0628a570d921b3452385bf88de16fa062c92105c60a8c17c847f10d20c8435980c5148d0a8e434892105c6319c17c8a31021e0a8a3dfc6250c4613dc2d6851f068617323abc66f0406385414446b3864a26a40e489210d661d5c3f847bb84c60a2a399c73303391e16187902a8ef716b46b842a385461fc23b9ccf70b350f861f0891a8edb17f43bc476b803641ea292c44f10f50b9e41988e30a4a3a0c4fa82e70ed301e43b3c2030eb7313430245259d0602c44fa42e79d0627d429289c91c560b9a292ce8313ea02c429289e71bc204247418e6313e914962a4801486af16a43118e230ba61f8405c852506ad1a7e25e869e8e43043c0e38c9889ff14f4160c2c100c506ce0d980e1102a032220ec4ff08391c7e029882e8e23080c381c0b11cad1a4634883cd07b62cda377c5ed06690b7e2d782de8dc311ec1c783a10e3d19b631c866c8dbf3c2413e466d8bf219b2368c77d04ae1e7a35fc231061900c60188d9a8d232fcc1ea8b348cff0064409466d8b4e315a16ec2ef05b9003e0d8800e8ca3412c3be46018c02194232ec4ed0822385a328c5a9025518f637587228c0316a42a082150ab915d62f786d10a0112a6254855a8ab3409c1dd85708a9709547ba410785de041a240c8af141e392c1b88480877f13bc352409b8efa1f0c0928673013623ec3b740118b421c0c0089033077d14d612b87110b35143e2d08f2b206a04e4015450784f2305a261c5570ab2014c39144ab90d6045c519447f9462045c434444f913e045c3fe441b8be60bbc2638121093d101e227846288031ff4087877c815f02bc28243f79cd610021f0c9270b0224821e0c1fd0d9d0e7e69087fe867f013c10f4305894a01e20c9c2ed0325041e243810685af121401542a39ada13cc353429399f212aa127c47d0a1e0fda0b6c7850986132447a405b8bfe194402d4161841609f209ec3711bb5032e3eb8079817e018c03c88eb016220e40658a031c5627e43028e630c1217f408784c5140e1efc20d80148197018c03c80bf11d620e40588e630212045c6ea89f8817f032c12780bf00c602c403c8161027a398c08782930212181430485dd098a10946ed8dd3002a185431284f70546050481383e1172e05b2151c7e718ba1f52149c0b1149e1f6c84382210c0a13dc3488a3682c301e40318160849f032c03c80631afa242c058833f0c1211fc262841b11b9058605888570c12181426484c50bfa1d9c416841b10b9032e6be80b100f2018c2ff81611cc6197437780cb0c12181444981570bba17f451382210786285435f8e6c82c302c43368608819701e403180b110ae3ae442140bf9baa04240588e62812f025c09540a38462151a03cc0791afa028c05882a30162))) (q (ReplayFast.packedGroup 6 0x16c28a81450969016e2388b3f0786016c7e38ee50c3e36fa02dcb3f0c4a413c27b8c5d08aa016a16bd05905ae12ca222caa70c391006200887a837306e4222457383061a64242406980d212d2247c48f20e114e63e18dbb11e114d61438cf304990b1e17582c68a1f1a6407944e3810e1b0226ecde510a9136e232818f021e1d446af886288cb11943f787e509a7163406244a580a6356a247c025094a19fa0e9c1d30a71121674184598f3e11643cd8703040602c43af80790306398c0848c290ced11663cf818308b2119e224806288b302c430286090bfa1e747998e510f2e12fc09140af801a13cc0578de107361e8a224c20307b302c43ad41239d061ee40588183002a1d6c731820302460af635b806283f7374c30a81fa85571a4415e401980320aaa188c31308cd01ae1ec806a801f13fc007424f89da093a0c9c313032508be188822e8877134c4934421872a162a1bdc4851041016e02d876286a326344244233879220620d4c27b1c090556805876081cf08640d4806281b7045c6228c1104060dc484240d7861e36a205fce830466243402c80d701b6244c05880bf0875035e1a88fdf1caa17fc1bd890b01ae35b407380f30bfe08cc48686050c1217740b6827102820f0c48084b502aa201a073c5ff06f6242c119890d1b9a37c402c817704aa039c6b680e30b36153c30485ad04e2123c3138e211201039e1bd890b0bfe035e06b88db0842244460780e688772dfc48540d78c1213cc46d8233121a132c06b8788884308cc650890c86f708cc4868b7f01b508ce119835181623f7a195c54b065d08ce74181d91225036e06d8fde81cf1c3c07140db81b61db448640db9942244443a83251196036c79187a10a5d036e06d8ca1122202c443a853d0bf217fc073860902c6232c7d08f2f0b5a3e5460740e78162201c02c80f301ce05e448082570c0a176c2cf886507d218543d340e784ae394a06dc0b1100e21d402c80f304ae242c6d1860507d2177c06d832b0c2a05e43d38900817f3a0c48988e901ce02fa0eec2eb1906136c6e641b584163d6207fcb8d0c7d036e6d98bce80df0b346e6830f00de0d4c1a88d530c72036c0da822f03b903ce11980b101fe02c408488bb01e6205c08b80e300261da207fce63117503ce07f80f306f6257c58e8c4f11750ea631583c70ae614fc748437b917603cc07f80e3192a3f0c3cc40f381e624dc10183a912ba0dec2c9858912be25645948ea48753080c07f80f31f222564305895f163a3c6a1bdc20312ba0dec4ac80f309fe3a94594895e86f7252c4ad421d89e6087207fce8312be1e5407f82339d06257a07fc93709961e640798f3300c6080c0a081e1176e3d7c45d40f386f63a0c4af80f30f3203fc58e84a509e60bb4353814104660c3207fc9571d06257c07f893681e7255c741895f126e1644079437b86f6257c305846286f724dc4a1895706f616440f14365916216bc459432d96060f3c57e4303816242ba15ecbfb17ea0f3c59d424b8e2a249a10fcdbb10a907de087843a8307087c1818e830f260af43c58405030607da10fc21f06ca1e2a10fc32d04961e44650878d043e07643c9432d8752087e10f824b84960cb2209c16d0f290ea6058879286cb0af4196ce830f250af62ff82bc85e31ab46d242bd8f260bc43c682bd0b6a1e442d680b10b910af66a580b100b21e2430286090bba13140b68781057a35b46b184f70f0631743c342f197961e4a125c063043202c43c1875d00c6080c3b885c91dda3bcc2cb805883ef1e047b18f330841060e3c18e510f1a17f430285930b0e16343c0878d1ca21e2a088c55f0aae14fc3b0409191061fca025c2eb0f6d00a63e190750edd0036175833108b20034014809109da060c2d184230bae191c0258fd51be100360c1809100520444006418383ee0e2c1ce82f11ae642340c1802b0e4a099c6f841f79be202440c1850f03ee114c32e83a9065a0d9412541f783ee006c029804716990ed66b983b51b99092e01486111f3104466b983f9076a1b9a014cd730222092c04884ed0b46104c01483b5089207c460f41118122104c12584ed005204442d184531e3a337c211441389da0f92125c4dd09da092c16484e30e49092e04885a3082613b426e85d90a6a1c94158824b049a191c2118313076514d60c08b510ccd143602a859489bb104c27685a31ae61374224c6ef0c39104e224841308b313746b944138122112427685a307f2104c60f82670a1a1c92209cef1082511262d184ed0c3a17ac27684df0cce112422c863b0e5e168c2ec40918b6e168c27680910c3a138c2c185ed065d02460488df08a13129405740918b6e13b4308853509c602441318509019116de6b985a309da13742ea85b70c3917562f683308b6f0b442db83f90b461a1c2e5c28f20d2024c132802a8b6f0fe401280190dad160e13187248a6b13b427185a30baa1eec39242d58ce60b52274c1cd0a41134e6be80b106ea1c4c30444d189761e521bac37500f2080c05884d11cae2462268c37500f20864407837511de21e403c820300b23bb412a82571be223021f0c71100f10dd61f083750f290f866be891086eb145c6b6888e86071e44305879319421db43c6421f8c161e42014c029003a087a0c7c37507c1038e07186291912038e51280b11442038c4a48dcd1be2) (q (ReplayFast.packedGroup 6 0x2f43bc85fd0e76027c05580a70152020404280c70b82189c0988bd70f522ee40d584ad17bd01a605e87790bfa1cec03481f119e609bc65e8d0d050a030c063813b0f6604c663e8eb10afd01a605e80b1010a020c0b8861102e604c400cc1bb003201a20b9c0bd01622f6a0b8c0bd01622f6c0aec0bd0162021404181bb031a4164098cc7d1835039637184c90e81035e74983b4817b3a0c05e40d3808a1cc2060cdcd09b2189205ec0bd0df2020403f819b0212379406040bd8df202f438d808100fe1cfc6d3874b033604246e28dd50e6d030639b8db70e1502f60d78c8b0e7e18bc04080851f261352051c0b121261c0c101807903c60dc474e80b10bfe181430485fd181e05b471a82f2812f18bc711850b0a2a144c3d682c3030a075c36540938b5a05ca03ec109021e1372022c045012608ec03e8097014611ec2fd81f3111234e40a187168147376c0278bb703a211ec63d8d38808b028c04b807d04760304049847b0bf602f45db81f30d76222476f836b0cea04c406980e50089034e0ef80d717e22d1c6128c2701a63082098c0bd012e17ec23d8093047601f405180c1111219d45db86bb06d607cc76f8533048a077c101824301ae15446008b3b17ea2fec40e8be881af077c05881cb0556005205ec0a3012e01f411d809308f617ec5db888903a211ec251861501ad028e03e82170126076c04982fe812f024c04b80a3204e11ec05e40a3a10e409c22085fb06d20f1a03ec07d014604c404bc09703261562051c0a300fa0504049847b0bf6376c24e811f0c361b3c1bd81fd0ae104c603e9087204e024c23d835f203a02f621e8d24814701f40a0847b1ada3a746b2839d02b9025e6b6823b012611ec2fd8dd30542376c5db861b072e085417f813080fb01f46b6823b012611ec2fd8097176e028c6e982a10c3604c2051c093012e08ec051409780fa11ec69c81431ada024c2fd8df5085602f438c83b91d36131c6e6861b012d02f66ed8397005501f605e807d1baa05c427982f508c505c623d807d093d02f605e847b00fa359205ec09300fa375411d847b0bf602f42d28171003e2edc3808131003a35d459c86cf030e373418e41718476024c2fd8825176d02f603e8dd508c501f603e85ab0b4a08ec23d80930bf602f46fa83a708c502f611d8093014707445db407d8476024c23d85fb017a01f400d801d009204ac79785470346148c186407d8476024c23d85fb176e05c403e81f9014501f60b88093176e02f403e815d0476068c130854705ea19d4235824c84c302f40498bb702e2151434641a3817a3a220b8c093017a17ec1bd40d381a6068a0aec09308f612cc258835f203a11ec2fd82130e3102f605e810180a205c205ec47b0bf602f413080978202025a05ec0930cea05140a180c10bf60a940ae812100920a3c68c8d810c2a13cc275835500f20fdc0e58beb16662f8c5f88b8517de02f423f42a586023ca4025423b8dfe16a48178093176e14fc23d8e1b0f5e1392060c09308f617ec060823b02820c5c18481f90d4908ee060823a84cf143c05f423b84ce374c23d84c702e3084c09041318a8e1aec080c01b078102f61748d751011024e05e813105da0bac23d81010126050474e831320ca127430d823b012d024e08082ef05da0bac04981208203376c05ec10102e20bb417780bd00560d7c81383870716117c043837105c20484152834f01621e540f18ec8869f103c29c883c820305c417682ef00560e1c1af90270716117c1c640bd82e204c4177834f1baa048471d810101790d3e0b882ed05de00ac1a78363070e118a1a7c2ed05d610c42d282ef06c61a1c1688387069d0d8e23d84f30a190d3e21f828a82e30bb4175809282630bb4175817101270d3c23d85ab012604c4027812a869f007423d84c70c361c7c06c8ddb18fe025a0b8c2ed02e213bc1df841a82e30d3c1b181710b4a0bb430d86a5069a3eb20b8c363069e0d3417581df0e9e05c4843857d0c1a12a21b1c2cd19da0d3e23d834f0cea14ac1fa84ae869f1bac30a861305da0bac2fd86a506c60d3c28487ed0afa12a21b1c61505da1a940ef423b848a08ea152c47b0c9207ea03ec041112201f2150c3871bb5099e0608d8084933fcc17e4213842608560a183df20b1072e0e5880484272474092849b05de049412481db82861afa0dfc7e9024504462d081bf1d223e3c08885f1074906fe0df862b0cc6431438e80df0b423cac1098c1f1be2328421081db02aa32842d086fb0c560d8c49141db82aa198c65083a90b421bec77b82150286117c0ed42158a16180c25b42138bf2425415282151c62155426182eb0bcd076e31584f507c9075629e857682ab05540ed855f0c2606c47a58f8f042505560ed85f902aa17bc2f8853d0a7e08a40ea8d811bba18541fd814308c107560ea81db1d060c941018c4304ce060c05f843b0826234c7e0887a84cf0f6411ac67305f907560aa85f1028233aa0aac1db02aa0eec1b785570c26169c0ea862482ab17e40aa41db88aa076c1cc83890dd61b4c0a18487061a12c4116818483b7009411a86890bf20e641c486eb0a8217d41008cf303b6135a11ac235045237c401282670542174a22ac235045217e405c85d30c2604cc80581430b7508d61cc83890dd617e41e1853d1e6e08d202dcb3f1ac61f643e883c30fe6) (ReplayFast.packedGroup 6 0xc94048807f01362d2404f80a10b5a003c4c980b11f41003e00780a59b5a37c2050c2eb0c46184c6e680a1001e04cc07e8cea814318b45a48993146e0adc7c680fb0fa9027e0588973002a3e842d686050bfa3d844e8409b864a024444580b100af18142fe88a305d63b9411880570e850246741807f0136024404f80a10406029472c88a0814b2d24337894e813f02444538a4312aa265c105809e81433a0c03f809b012202845a4846d13250286450887f0b1a01e417181e305f218242488d6d11310246048800f0122229c4aa899705c61d545248a1b04ae0be47ba8113018a0c4400f4091840602444538955132e027e15b8b271491026e03f89350ba23a0c4eb80150162076427f89d081231124007408383b228fa03fc3251d06242446c80b1119201fc15b88730162020c042c1d91209020e0588083062208c40c1810303662f7405f40838106240c5e58905077a1a1c77283c3207d020e10c800e80ff3a0c46c890900fe17f448290631f8e240c2d68e8680ff3a0c302890880df0424185406584ee09ec603405d80ee2a9a02dc1b70de500a6232841d0c660d442c080c4804710dc0de400d801a008c27587a707d200a2011c023012200a6006804500b6008c014405b80b60034022877d08f61fcc3f5801f0f5618dc01187c303060eb420686d106e2321c3128ddb014a127202dc00d008a1dbc3be80230f861fcc02d853b018a0a7461c405b80461fcc2d0801f0f5618dc00690890122150c2cc4023801a3ccc00f87ab001a13cc2fd86d90ca21fac01181830efa1fcc78981bf05fa04240094023803e1eac79a800d8fe601fc3be8065080a060c3b781250ce6016c03787d105fa080c32882050412169c0d88ea502462cfc0628d511c26008c23a87d900ba1fd400684891b062ec203fc1830ce631bc03285ab003e1eac3f9807f0fd60b3414482550ef63ef203fc065080a19cc3b7805b00de1f443f181830dd215240008c1105fa319c1ad803f0bca07ac1728d5109720e0a032c1830ce631bc0c186730fa23044032877d0f861f441b8837f1cfa1faa032c7c30ede09cc0448d2305a9016e032825500b61fcc03f87f50ac6026a03fc06504aa016c3f98da31eea027c3f54065803e1eac02d87d10106080c03287eb059a351c143807f0f85019600f87ab0536016e0c1877d00ca016c13c823480b71fcc03787d1010a020c328859f0bc214ec0628f4b00b63e7a04dcda30fd5019603280858406020e11a818280cb1df4339812505aa0214041809b013a019405d801d07fa2ea413a8bac810719cc050841701064214328408585aa1df404280a10832105c14087f3188e1942050c1250ce601bc5d4865103622cfc5da4085824a19cc04d809d017202ec00d801d04d60ff45d5406f810a0284364809100de1df401480bd0ce6049404d82d5017202ec04e80dd07fe006c5d68ba904d609d45d540bd80de1df405086c901221dbc2bc87c280df01143398085003e1eac0c1869900de1162055cf4b01890286042801f0f56028422c806f003e1eac33680ab0306194417e40a181561a640c140858406060c05582fc81070bf40c14081803e0c943d5401f810a1fac00f81830ede020c3e18ee10101020e04187f508ae0282055c1091baa19ca050c01f008a0282054c2fd0d0a3812042c01f0106158c3fa401f803e02143e180910052102a042c18301061fd404287eb0b461dbc06d87d1015e37840848572810b1fcc3be81830a6e082c3b78f0505fa154c3e881090f81020e0c180850fd6020c054877d036a1dba041c085010502a605481090fe602143f585c50ce6004c0df87c11cb902a604287eb003e1fcc2d5857305be0314053c231009502160c18085014e1dbc05482fd040616a42fc830b02361f8a054c109043a19ca053c0850fe6007c0488e49013d02163f9801f0efa0adc04284850da22c9c05380911eea167421480c4810b1df415b8183010a1f0c05387c904f9029e2d387f304063a940d880c5024616bc2c48fa0810b1df43f9801f0fb20fbc72480c5010a080c7a58371081102160c187c91891020602287d0803f02043f5801f01521f440c1876f18ce17946a8401f8156116400f800d0fea1b2402280850ef9007e055845901021fac2fc8183014e02f47cc82e105f20424370801e817b1dbc27587c30d921f8c1b68177008a3c943be40ab81021fac0c180bd1d7a02aa05ec1830ce61a62055c4eb003e0dc41cd87c30d661e9a054c6c902aa2cfa040c1830a9202040c184ed014e11f47df80450ef9029e36480a186821dbc0e58673032e3c642b9409f96fe0312042c341039614ba041c18301031f0c3f580810fa23b843b740818fd61fcc29b80450ca20a0c17e407f810e21da034c8f11022022443d40198fda15b2000c0011b5600646be8744803302f4058800100b2424c37e86f51c56034a005c0ef0221000605e80b10ef218242fe873b1afa002c00082eb1e4602f400c815501c900663b287b51d91002e2ff8d63044209c40b78ec8800302f43bc85fd0e76000411880bd0ef217f40428083001606ec0ae8611003231f45e087a91819002e040808500fe020c5be80a117b10006679800119f6030c09d400199e601a405e87790bfa1cec04f826d0522000463e8ea90afd0006139800b000202a4040808517aa2f5c0f28222813f)))) (q (q (ReplayFast.packedGroup 6 0x8406282c901961b142f680d1828a0c32065c2d1000e2b52064c5ed0619030e0288d54817708fc11b82a905a208f416d8aef14f62bc405d83dd017b116c00940bb8bda2b1c57880b10a62427c0648145060d005611e85f90bda17dc2fd8af11b9e00a2009c013062a183c009c02111ca20d44f980bd05c602ec4bf801305ce319c4e5801513c23d440228894802b02f41718c671396005417c81091bc226f436486cd0b7e275a05ec01305ce25046f889f304aa02f47ba80c4817b004c1738941002a02f444a8dcd1be227cc061826504aa0bac70d85751396045c3b940c38bf216b42d78627018a14f407f40bd817625fc00982e71ea235f44f040bb91ca20d405d89cb002a17e408b8699017a250205dc01511ca030c4a080bb112a20d406589bd0112034441f840a81a327cc47280c312820b8c05d889509d611f417c8c1902121b1a065cebd1bc1030e2fd80bd82c602ee4f9801305ce00545bf829b0a96031205bc1c90a3d02ce068827b057502b602c8021015a12ac05382fd041613c445840ad9916029e05380ad014e01d40108a33108e038c0e481250f9a077c35840ad8042325451940a780b200847418a59135621ac25581c900b2008434c82951e3225aa00cc1af0032075c3178e230c461eb40dc40199afa0062052c0451df9006600c8e228147259410588c2814306a417e409f8ab608446864095898a12e450d408582ee0a5203ac0211d062642010cd7d064a01d402280210162182404a8155013e0dd405f84c5010a312c437409f816201d404a87670579025603a804508f602c430487790bfa026c04a8015098a132c08581930609025603a804508f6026c04f4075816218243bc85db012a35f4050876502aa0f0c30387590a9e0dc4118869300ea0f9a050c09501422dfc0a08095016218246be87790bbe176c05285ff181e029c0ab40959afa028c3bc85fd0bbe176c05886090bfe025417986a90676029e00a80a7098a038a051c0e7014335f405080b10c1217fc05980a30f1e02b43ba40b38142008405886090eee1c34056c141014b315469c40a38162182405280a3189617fc7bd815510e1028605886090ef217f40508d7d012a0bcc0aa814103c21d6c10182c081431de42fe80b10c12177c2ed8d7d0bfe1aa417980a1014f0ddc2a740a5826e399401080b10c1217fc3bb876502aa05b43038b4909e21dd2010cd7d016218247f68111218a008405380e3097e0292053d0c502223fb40588609098a02962968014814317fc35480a31139027e6b6807880430114088847b013618ac0108078813717ec0f984a5067e1282042c155118901fe425807f132235f407181c91ea205ec51a407f84e628cc77e894d11fe18bc60c8db1107500060008e8080fb000465c406f80020682031c00101650176000865e803f0004322401780021902008c05d15dd003e007801700223a0c5254011801e005c008801f0c16290c48485a5114e082c2d18a011492018c48485a5114e082c524861b1c0d018e36a8a1a803f003c00b8011003e005202bca3d1e16265a00fc1350ce1004602b80111d06275a008c0ef00c6182c4848a3d114e265c037801f0022286c229885514020224704406f81de28f4484862b0d3e286c376820300fa0bf2031c5a100de1134344852d00c602dc0bf406f8c5616f416285d880c71684216813503fd015e1148c8b13ad005e00b805700c627fc4a980b100de290404f807f014e28ea037c161120d018e03188d9002a058449a406380c632843b6890480c70f84031894f03aa1db44a84063813619ba02bc063002a114c48380830162011450c88531c561a3a00bc05700de005c0a680850c56114c1a688d9139a20a471589be810b01bc02b80170ade0b9a00bc06f00ae17fc00a80a1120e2904058801680df015c037801508a6020e058809e80df015c031c06305ce39443b68a4480c7114c650876d13a1015e037805711b2119c00a405780ae018c0aa862d014a188a02bc0b1013e32840418ca101620214058909300ad027e48388a521262902037c06f013e35f405880a1148228ec4ff80a78696011450c40a19be2098c1758d73211a14b204fcd7d02a901be173801380160052007c00f00de039c007806f002601fe09787788027004c0228a3709a22852009ce8300fe004c050809f167a12ec0228946813f17142c6809f002f37c413285ab067a012c73181e306e2042405384f3002e141428840a7862608c405640a18b1a1a3a009c58d0d1e01fc00a858d1cae080c04f8b3d0976132434c81091796004c50b83110f89027e2c680ca8137080c03c406f9d0601bc6be8a3d012318bc711862309ee16b428f81c10b9a0acc365406f9d06003c03f806f0136290c4cb88551732031433782fd12aa043c048406f9d06292403f89d70136290c29b89970e7a0834103809f04aa3ef47ba859f018a01bc50083ed0142011450d40a1800216cc2d88fb506fe171c608840f068a0d2408681a5019e32e2037c20310aa01bc50d8eab014e2552037c5ab08a20e445d9806f1479027e741807f13ae026c52182031492265c6f8809f018a16044a5409f92aa0b8c188821f003d026e5248b7f018a3dd412a809b1be2255204dcb7f018a29247ba82550b5e16a43ab400f9d060c9400789971afa229c51e8f5110a90246791801e801f) (q (ReplayFast.packedGroup 6 0x8c5728e331afa1a7401440238062001c1268005005e0f9c1e18023000a0f24018802f006a00242fc85f7031e133c05880330b8e0a645338d010416014a019c009016217dc2fc8023000a00bc1f38031000e17ec2f5803300ce0ab434e844b0051019e2fb85f914ce001c30b82891fe6091c5694033801217dc01f803280a73f34564403f8b02134a019c0090bee17e4267818f0046001401783e7006600fc1238afe807f124434c4033801200c400385f70bf2094c0118005005e0f9c21a85ed0bf600cc15680b10d3a0c044b2802901a20cc422e815302b61ca455a40338bf217b42fb802101ed008e0028031005e00241f38acf15f6153401180330b8e091c58540338bf217dc0588a66805f00bc00283df0fbd00be033805300d600c400283df007e01b40198acb151600bc0384033807e185c003828f0bf217ec6a185f7006601c4549827b025201e42928aaa80e30f240cf406d806200141e4800700d9019e029806b0062002400283df004608b41e48007080a111c20f803f00ce01b657085271589019e01f806d1596019c545406d80661d243268659011e2a4c21785610aca170c54d405380d600141e48031000e01b42028411083e2b345718053152901b600283df0fbe17e42fd8d43006204a403c8cb10c2e001c14785f70bf62b345718a95155a09ec292406b806201ac5408a91082201b2035c00507be1f7c035803100db29dc0038a7914e209ec30b828f0bf217ec6a185f7025201e42928a7280d700141ef8a7f06ba01b40188a77000e29e401183c90012101420f8a71011e196c66a8df320ee2a1c2b08070800b00242fc85f700d6001204fca770a9a29f2037c031000e1a72011c031004501b62f5909c80130024035c031000e08c4126403d82ce00f2028c6190c22185c00980db01fa014403b837c8013002402dc6110c49014e149808e807f001c06a80cd1519008e003824c801310dc0188007001200d457e8a8515ce2b4406a802301d231ac2b6852908d20f24202806d0c9a1964340808f15321054583835b0702001c30c86110c2e2c24248837d007a1d3c0b383528047001c5738a8500622b4406a800915fa00d4561803f0ca61a84011824c807f01b403580d28047001c5738af506860a5c2f68b150d3602cc56e827315320ab413480df00460cc201ac0bb14fa00fc53b400998ca00c40038a8515ce2b4457a8b0301aa00cc0048c6b0ada14a41e4872700da101420f864d153219640474009950a00cc0038ae7052e18642fc86110bf6185c56181a5006a109c5838a9106c2104454c83ab00120df201aca85000e2b9c06a80c900dd00c601a805301fa00c411c85f70bd215ec01080c50bf217ec02d80dd0ad2027c58040dd806a00c411c85e900a603f42bd85f90bee016c2fd8ad7013f0c4c6be802880b718440188035047217a402980fd0af617dc01080c500b610e42e185ed1ed20abc05c8371000e17e430b8b03150a2b9c56e80dd013e11a420f8a99051609dc415409f800e17e42fd861708a2027c69e40dd802603261e98b0880b72b545824035806a0c4c0184035806217a402d8fa3006200d402d80ff0bee17ec11c80b1018a032406e40ff8bf217dc08184da81cb15a406240dd955615a4551405b80b600d406e85fb01ca049455740e58bf217dc1e184da80b700d406e803107ce016c86185ed0bf608e46fd80f50619016e2fd805b019308e46fd80f50191016e068815b02b2054c5548a9d153e08e455180e50bf217b42fb85fb078600a40c784cf018a11442b38a0915661a641bf805b01ef0cbc4b240e587863f9a068c5f90bee0f0c232403581ba0f2401880070c3218442fd861701ca1ec45428ae7161200d4068837d0e92192c33580ff1bf603d407b8abd157e054c66040ff800e2b9c0af8abd04722b640b380fe820717a47d140dd8026037454280db01a503fe3618ac281bb037400980e787b60f5c54140dd802629f406d8afa8063037453d8ae900a6039c57880fd15d600c42b0856515e610e4038c2b10b85019e017819e80632ba402980fd15d60f540038adf01aa18642fc86110bf6185c0338adb06c22bb40189077088a1ae475d8655028e01c2033c00715be0354574841100ce387457640fd8bf217ec1ef8d5481cf001c12840dd81ba001c30c85f90c2217dc2fd861715be29ec5798299006a094457881ef0b8e0f6c6808273067e1114577849120e60c0a06ec0dd06e203962fc83ca81bb001c123825080cf2ba420f8a8e802b019c00a832c81b70f7457c40d395f6031e1ed8b08817700d40198ac8802b00540e78a7e802b0f341ea8a7c800f00540a280070bda1afa00ac0070bd200540638114802b001c11880070bd21b142bd4007800e17e42fb80d3002a001405d830f0bee17e426d86190c2217ec30b81250889034e00a830f15e1034603b8b08819717ec09240159afa17dc01080c5000e17e430880d3000a063c26780cb01a2294c4d2869f010201ec5778077002a1cb417e40d1819617dc3088581211e2bbc84f82cf00ee0922065c5f70c22032c2c080d0819717dc2fc861114a6032c4d240d395e217dc00385fb004218441db8a3501a3296c4d680cb8d3e0c4c04040bb80f6074c84f8148800f02ec2f685f705b2008406280cb15b2034416482d10d8a2c0c2b580071619032e16c80bb0bee) (ReplayFast.packedGroup 6 0x26ac056806d014a25aa036c66f00b1017e010800d008a02b202bc02100b2029c175833102ee21ac6be8a590392015c14a8a3280af0114010805714de21ac6be8a591ea222c202bc0a7000741546b9805f000635cc02f8ca10c560bac198856300da2e34060806f030d012e6a580e10c5a1b2417583310f5a012c08280570ba5029e01080c3004225ac02c886b017a008405380c7008a22c2063c02110d63d440058a6e814f008402c896b05c600340538fb71161029e01080a7018735f452c40bd9d5628ca053c3410a2e01140534005800a004a05dc155061e0b6423185a7205a050c09c40af8a16001a046c47d000d01061758040803f1a0c00f401180220232055ccf3205102a626f8006813f0ad439c4085802e1a5202ac3790025014602c887b1186404440888f100d210ec776840f04060dc40be80aa807b07140fb400d807a020448d8863021e027c4d281c5001a00f4040891b10c6043c054403d813e35f442f886300a200f45058a53134a246c0228425115a21f405087531dd501466be809f123628b4431885f022e0a5434c81771b9a259201ecd7d007a13b40428d6d08fa093c7948055098e123c31a8ab900a20f1a042ca2d013e217c43184ed123602144b0403d81f600f2050c2d31c0900f6003809f12362594431885f007a1a2c0848c291459027e431809f017a02ec4b2891b014222b47ed80af09e6374c31a8109000e09640bc8e3d19dd02f605d8965014222b448d8a0b14ca218c044840b18320fa443e81771c3102ee0508efc8033006439a40a18c5e02844b28863123601147558a2c816b06bc00340b3821e3c647a040af90c6246c5168517022e02bc42f8efd0c5e259428c8db1000d02be516891b022e22b4533819702ee02bc77e89650a3202c60f38006815f3d444d240a98d322592050c0191689027e6be8a52812b008451a408384ca080203cc6c9000d000e00181dc80ef000c1ab4071800618f2037c00305b901b6001874c80d7000c08d406780061b6202ec0030e45016e00182a680af000c1ac40538006402a028c0030dc9011e00181f28083000c2fa403d90c6217c64c8964806713b40034031871e0e8437540298b12004a008c65900b9001e6be8006801f3c64717400d9e32065a003c0070c160042003c007007a00c4008800f0b42008442a802912aa24240038563114e015c0508109022e043c7958a1b001a40cc0199031140214040158f2502ee1ad2007c0211212215400380110b8a290c02b8c8d052e003c50d81171dc202a2007c02110aa001c5218a4900ae14dc4848011001e229c10582830141003e3158ca1001e0d340628bc7140100d610584808067158c06b85a1015e0e6c6f0811f073d00a60148909001e13143ca40298cde008442a80291486082c453800f008a286c04a864280530444008c011006600a4483885312a63a0c5258e2b143219bc1018079006a011404140359d7a2bda014c035000e00a401ec021132d00a60038011006a24ac40f88c905c61a646338109021e00a403a4035806600d40078e8310aa13147b140358392003c2018e8303923d4429088a7008a0252019c011006a00cc3e94035817e2134087826680673254018c021147900a63d2831f03f50056197833305c205dc17882f6802300840088e831479004601080111b9a012c19e8e9b002a072428f84f70c4e091c25a4015862a2152008c0071d06265a003cc8b0042001c7ed8a4a800f003c15f8d710b5a1724002c5890b260312001c005002209140108011000a00540018241000d000e03b8002802b00541f18004800700540108011000a000c12083e3000f2b5c58485e90bee2c042bd80e4800700a40658617000e00c41478029002a008400880050c3217e42f486110bee17ec1be80030eea090422d8e430e0900c62fb8021005202042fc85fb006600d401e8031154215346be8350806300142fd8479006100f600280150022186430885fb0c2e0df401e84791586054455e4035800a005400885fb155200f423c8ac102a22ada019cc61000900a6014801580220c4c00a4003800e2a84552827b000500560108011000a001c2fb85fb048a0104339801504820ecc30b8007051e18642fc86110bee0df45508aa51552000c2a6827b115900c600880050bda351200ac0050bf605a40924011802a001403d80050bf617ac008812701ea0f8c259402980f6001200ac00500262bc400a8ae9008e03f457583d115dd0056578801307ae2bba002c005045200c40198029000a115c00a40318062004c01a8028806700c42f5805b002600a41e98033096600d61ee8050806701dc2fd85f7167e12b4555815f15d500a6018803314ea00a403b8a7302be29ea019c013025a00cc53e80e7150900ce01885f90bf617ac03b84b3018629ca018ca8300b6001c2fc85fb006600d45728afb0746344c1af84ad080a2a5c3fc8f1d15762abc0188ace806b031c0094015802617e42fd83a3002900ce580801307aa2c22018c27b029500be01080b48053001c53c80050bee17ec30b807714e603d47d98dfb14e20a3c53b827b0eea08cc05e4023804226b2004c02101010016002802f07ce0f0c0188007001200140178023150629e404f824d0bf217dc2fd80b114ce171c54382b100b60f14037802880470024002802f0062001c2fc85f70bf6))) (q (q (ReplayFast.packedGroup 6 0x14201ac02b1bba00d4813811d0776139201ac02b1bba04840a180f919d61d52015c08d0c2a322404684f3028a13bc022847b001a00ac1768047064a00d40c9801b013a1dac03981df02ee05e40ca8331020100ae022847b013602342798045001a0514277802b02ee00d401c805305d601cc8438089211a41e2044c02701b208542474073801204bc0cc8197021e01a2029c47b217a305201cc6150072058c6c5878500a500e61178df1058e2144135402b811a13cc022802b1c8a02646ed4035808a00d2015c045001a00ac01c803580da00d40684039808a02340a284f3001a02c40aa803900de0384022810900e604d2015c00d0056022401a806c811302340a284f3008a00ac00680b102aa00e610580890072042409e840e8073066c0bc803880570114037802b01c31a6417c80a705c20cc2015c045021204d40838ddb204e0d7c01540b1811a13cc022814509de061c6e680cb01e602c45c48139038e043c070418782f22dec3378068811b3a0c04641018146029a046cd81008a000c1b88057001a02346e98d810202084c23d84c703260d9a0c0c549087601bc15b8181031e173a0c0c01101ce10ec03782b7030202fc2e7816900ae2c9c1018f8d03070c44004418180f2389c02b401180de0c846be8010829b01bc190814d002105fe09f8dca816f0334036805909ee02da0bec52f018e110c053417b80ee045c040405b8012389402d80cc82a301540a8417581ee14bc05a416782da01fc3c741498a2a05220a8c16d165504c61b88e3502e9049e08980f3023f12f460941059afa118a070cc99033a02c605380890159023629b85531cba05a40934067811a051424f40598de20164001843a80b302fc03680371ea201ba01ccdcd019500de036803701ce01640338039015e02c201cc04d019605e47c580388163013401b80e716fe003409f80b107d210241b8811f028a1272058cc1502c1019e02c8003087603147ba813104aa17242e682a3031d00de02680cb00da16ac01b862f00ce1ef401980c902f20e4a01bc06b006e03840584007827e02bc00340e1819a02fc001804d019601b484881790212369402280870222410418988230ff500de202804d020a00dc05f807901c2059a082c62f00ce42f43124037809a032c001843b00da362c0bb8273020a033461581c91b4a00dc0a88f0b013e0ce415c86570a3e13dc27c813f0961004e1d7801282e70f3c009417186e6004a0b7c4c1002505b625c801282d3163c0094167899a06220b1c4cd0315001e270800682c3139c003415f89fa001a0a2c4eb000d04fe24180068123006c38f405b80122f846d7404d809a0244276805b0a161f2c733896109160fe40a24091800e011406484710d46013403580bf000610ec02280c901222f84607805709ee04fc1e180c5129615bc0c7413f896a12bc09f8e9b0be6140c19a409180da013403580bf000610ec618809101990136026800d02be01140738057000e047c7b2415f82c2057c05f80e7008a032403686651ac6004a0b0c0030876015c02680c5031e252a0afc0e700ae1b2400383ef009a056e7fa800c809b04ec2d480e7000610ec02b8045019208647ba82550d9e0a34026808702b505762d786c92142001a01cc045019100460ae85ad1ae2057421d80570b6616c41398129019602fc2028105019a0adc13e827f0072380c7a8852f06720734008415d84e604a402b843b02be03347de800d0b4e05720afc0bf0c5e3ef4006815f1fd203143128e5109ee303c28d415f9f7a00346b680130b920c6c7b9415d856e166c29986de802b042c0e483490566005412a80571eea03145bf800d03ea3ef20adc877188600320acc0e501ba035c0abce5f1b9901960ab8065171e09d45c8406580ca141a074cf29000d002e06881c90179000e3058003001600340ac8fed02b61b74074415b8016003465080c51fda2f1c338801282b34314005800d00ae32840628fed0e4a14b4009804502b103a607480ad0efe039a0acc02f0b0a39720abcc07171609dc604406b8b5601aa0aac0e7041603a20a9c0e300ea323402f4151868e03320a5c0f501ce3f1406e4145830216ac34382cf0b9504ee5bf80c482730c4c0044021804216e2028c02100a10036010800c81470084051407f804201fa034c02100d104d60108400826700841b241318042092a097c021039504b6010821a818b0084062412980424042093c0211fe50496010844e82470084670411f8042089208dc021109d045601089fa82230084339410b80421fda082c0210e0d040e01086f681ff00843a340fd804224ba07bc021133903d601089fc81d3008444b40e7804223c2072c021130d037e0108a1081bb008450240db80421caa06bc02110790356010885a81a7008443640d180421ff2066c02111a5032e01088c28193008447f40c78042227a061c0211165030601088aa817b008444240b58042296a056c0211289029e0108880814b00844b640818042253203bc021103501be010887a80db0084408405f8042212a02bc02100ae26ac036896b1dfa008402b89ab0c5e188402f856300de2dfc03b406f8042015c4d5806d012e25aa036c02100ae26ac0368137010101b601080591afa296402b89ab10d61c8405a405f80420164006806d041622c46be805e80db35f4010800d00ae) (ReplayFast.packedGroup 6 0x27c6be80d502060504084814706264104055816d092613a4290851b02e2070c27c800100fa07a45df400f85d6015c791802c800b0024002869901f601da002c021092e0dc424a8009002e35f4002802b05fa003c00382031c0a0724848808703260094095817c8057002402b8017001616ac6218e35001a0b7c06240218042033407d8008804b032c2d585a700ae029c00680a31fa2031401282f6804f00f40a6800c804303f401c80cc803f19bc0bd82fc800b00846078b3f002e0014007814105d6002c04181e100610016001801f1ef6059c0b6805f039207d45bf80050b910086001801f181e2cfc00b800d02d20ec40f6816506261e3c101814f030a40e200fc0b502da0252007c02104cd001e00b8033015e04fc60a8006801335f40138009003e044c60984bd00160354007801901ed009e004801f0cc2049a00fc00901c6044402f86990166020200dceab01a5005e1928013002e007c28b802f00360b8c17c8109029600248208026802f00ac00d8321005e19bc1018017006a009c03f80c700ae3d941f783710816392404380c50c020f0c77a800c8057006c017866f0406005c01a80571eca0fbc1b8837f1c9200ac0064017802e00bc00d803982161a6200bc01b005e0b8c013801f002e017c17c866f1e16044410182b30d39005e00d802f05c6007c01a80390076359c12a803f039207340e1810305f219bc04f83451c06046408680f1040607a415981250cf219f433d8287002e1a5c031808704be0fc4205403f868e00ee01c8177003e00d43df8615000d00e600d802f003e3f1400483290072147c27b817e807300d41a180af1ea900be05b801e804f007c05b803500ae009c006802f02d23972013c01b0642007c28b8057004e00e433782030076059c59f85a9028207842ae8f890122358416b403b80ea30c402f403982a205b402a85210a3612646168409081e124c0d380cf09ee04641f483eb09f611bc35e81610cb205dc60c808a804f0b8c01382f8806b007c001843b006a00e404a8fc5001202bc0bf4039806a000c21d801b05c6010417c4035803e000c21d801b05c60be408480df002602540a8904100b5007e001801f1afa02d200fc04300ae007c03c8035001a00e4073803b003500d600d803501ce00ee34c8013004d00d602b815d0275007e00d804304e6015c05f80dd01fe1a64337803b040600d401f800d0b523a940628f750052007c724403f806a02fc00d866f04061a6406e80570006045401f854d1eca01040718661030500d605f801b0cde1a6401d804300ae00d472e8013023500d610180ff01ba09cc00685a91d4a03142d78f751c9200d400fc25b07da1a2410780ed003d010e02b801b064a010c06e80f701820adc12b883101a9010e00d8043008a1a640098124808b010c03c862d00ae006c12b8cef064e36cc62c859d01b603941f983371b7214bc82b8476808701e402b80e707de006c19081290c5a36d201ec0030302033201ac0290b91006e00d800b064a006c0018d7d014a029c07980fd1ea201da012c2e11df1006e01e80ad09e2000c02b80a5003603147ba85af129609542e6803f0566003410c8c4309c60a1a00dc00300ae03f402180f3014a2dfc00680450f7e184c00d837f0069006e29b840f0aa6021c101828f02560acc00d80250456024c2e6404580ae2dfc0068537191e00240228047081e39742a9808702d2080c03d86310a69011e1b8837f01d20202022c1311ec9010e00180a500f20fbc72480c516fe056a01ec019002600f2020c10900cd00f602b8003007a37c412a8041025a04447ba8f23018901066f88255009a1dcc2d680af0c4d00f60268057007a2d541f7802702b100f6001804a80730fbc7fa403580260202018cd0500b900b619580c480573d2c062400b85d6004c0158efd05d6002c00e8013005a034405e80350072373c018403980163bf401680ef018500d677e80bd018e03440618313001200c4609845b02dd00c60608775186100b6175800b003a00b407780d3004603ec0b58008805b4094004802d01ee00f406a402d80260024016811f00e900b6097800901423f1402f400b803a004c2e2800b1dfa35f403f80fb001204440978c13097a05d2015d0250221002e77e8013018e034400e8d7d0182002c221402781ea045c06b401d803a009c0e0862f1c461b2c3108148804f007400980c91afa089c71180bf09ee147418c8be0803b004c066805909ee0324036806f05d6007421d8f51056e14bc05f815f192205dc0c8806106650076812801300b213dc064806d001204440e28fa7033a02fc22b806880273a0c015801d07360e540098fdb02090076009867500560c3c31780bb06a5004e0158045004e006c00e83a1094e03640188043009e0124009802b004e00c40278754802704bc0ef9031074200b400e8549091a118c20284f30b4e0bec6c18423080e031421980b901d6355c2e18035002600e41c281730d5e2cc45898b2f0cb6023a01ccbe717ee2e1c0d68132806b2ff40328132806300ac01383a11bb5009e0158035006237546f084630b42009c81984e4804f00ac01a8025004e050c0f08070806300ac23d803101f2386c01880350f5d00c60908039006a00ac0a081e11bb600c45db403988f600d4015814103c201040228f330212000c5db82e105f2)) (q (ReplayFast.packedGroup 3 0x2001c001000610ec00480970015000e21d80a500360252000c003000210ec00380030002034c01181230d32029400b806b02ae02d2003c003000210ec091869900160292000c003002e000401b8027000b00740654001802e015c0008537001a169c29d80c50bc63b72000c0570042000402f80051afa038c0a981c91ea20d2406382b303ea00542cd8081003e095419182f0800b002434c800f0101000602b800108de1794238847308ea0be400b8033022e046408182f7000e02bc190800b015209cc1f4859f0b320a7c01240018012001407d8000804b07a4042825c8003045c08681190012008400f800700ee) (ReplayFast.packedGroup 2 0x6183c0004003862a000600980070002000c2e2801700220012003c037000300040058007001a029c16580088017000400c800a801b09cc005801f000e028c1018d7d01e6000c1398001002e06c42d381671d4a146c06284f70052425c7564007800e044434c4007826e0002001c0031fb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23752 : (runProg 6 (evenMask 217) (s23752,get4 s23752 0) p23752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h78 h84 h90 h91 h94 h95 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4941 u78 78) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,Z5730,Z859,Z859⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7477 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3079⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5233,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6006,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u121 Z2119 121),Z3489⟩,⟨⟨(R u65 Z428 65),(R Z5390 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1375 91),(R Z6638 u108 108),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u127 (R u107 Z2433 107) 127),(R Z4274 u90 90)⟩,⟨⟨Z641,Z5598,Z641,Z641⟩,⟨Z1734,Z6926,Z1734,Z1734⟩,Z2667,(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4985 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5770 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u104 Z1965 104),(R (R Z7746 u28 28) u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z304 7),Z5286,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z6114,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2186 u108 108),Z3550⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5410 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1447,Z6753,Z1447,Z1447⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4474⟩,⟨⟨(R u7 Z707 7),(R Z5639 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R Z7058 u28 28),Z1758,Z1758⟩,(R u126 Z2809 126),Z4826⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5014 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z5825,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2021 71),(R Z7830 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3321⟩,⟨⟨(R u71 Z329 71),(R Z5337 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),Z6318,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2257,Z3756⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5530,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1606,(R Z6840 u28 28),Z1606,Z1606⟩,(R u121 Z2542 121),Z4651⟩,⟨⟨Z758,Z5665,Z758,Z758⟩,⟨Z1797,Z7232,Z1797,Z1797⟩,(R u127 Z2869 127),Z4854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5044 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z5855,Z1049,Z1049⟩,(R u104 Z2076 104),Z3385⟩,⟨⟨(R u71 Z365 71),(R (R Z5359 u90 90) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z6506,Z1235,Z1235⟩,(R Z2344 u125 125),Z4026⟩,⟨⟨Z577,Z5572,Z577,Z577⟩,⟨(R u65 Z1692 65),Z6888,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613,(R Z4739 u78 78)⟩,⟨⟨(R Z808 u78 78),Z5691,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1848,(R Z7379 u108 108),Z1848,Z1848⟩,(R u57 Z2945 57),Z4886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4946 u78 78) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z881,Z5740,Z881,Z881⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z7515,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z267,Z5248,Z267,Z267⟩,⟨(R Z1124 u94 94),Z6030,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2126 121),Z3501⟩,⟨⟨Z440,(R Z5395 u90 90),Z440,Z440⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z6694 u108 108) u116 116),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u107 Z2438 107),(R Z4306 u90 90)⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z5609,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1741,(R Z6949 u28 28),Z1741,Z1741⟩,Z2672,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4994 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5775 u117 117),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u7 Z1992 7),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z309 7),Z5293,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z6138,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 Z2228 107),Z3613⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5509,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6762 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u104 Z2489 104),Z4506⟩,⟨⟨(R u7 Z716 7),Z5645,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,Z7089,Z1762,Z1762⟩,(R u126 Z2816 126),Z4833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5018 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),(R Z5833 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u104 Z2059 104),Z3327⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5344 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1215 84),Z6370,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2261,Z3866⟩,⟨⟨Z547,Z5544,Z547,Z547⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6856,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2560,Z4666⟩,⟨⟨Z774,Z5669,Z774,Z774⟩,⟨Z1818,(R Z7274 u108 108),Z1818,Z1818⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z4862⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5049 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1070 u69 69),(R Z5863 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u104 Z2080 104),Z3415⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5366 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1254 57),(R Z6538 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u126 Z2377 126),Z4041⟩,⟨⟨Z586,Z5579,Z586,Z586⟩,⟨(R u65 Z1700 65),(R Z6892 u95 95),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2623,(R Z4746 u78 78)⟩,⟨⟨(R u1 Z817 1),Z5696,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z7442 u116 116),Z1871,Z1871⟩,(R u121 Z2951 121),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4950 u78 78) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),Z5750,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 Z1951 104),(R Z7614 u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u126 Z3200 126)⟩,⟨⟨Z289,Z5253,Z289,Z289⟩,⟨Z1129,Z6070,Z1129,Z1129⟩,Z2151,Z3517⟩,⟨⟨Z453,(R Z5400 u90 90),Z453,Z453⟩,⟨(R u91 Z1426 91),Z6715,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u127 Z2443 127),Z4430⟩,⟨⟨Z654,Z5615,Z654,Z654⟩,⟨Z1749,Z6985,Z1749,Z1749⟩,Z2680,(R Z4796 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4998 u78 78) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5781,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u7 Z1997 7),(R Z7799 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z316 7),(R Z5308 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z6162 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3642⟩,⟨⟨(R Z515 u43 43),Z5521,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z6782,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,(R Z2503 u108 108),(R Z4575 u117 117)⟩,⟨⟨(R u7 Z723 7),Z5655,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u43 43),(R Z7154 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2828,Z4842⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5031 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5840,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u104 Z2067 104),Z3355⟩,⟨⟨(R u7 Z337 7),(R (R Z5348 u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),(R Z6394 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z3986 u90 90)⟩,⟨⟨Z553,Z5561,Z553,Z553⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z6867 u116 116),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4686⟩,⟨⟨Z783,Z5682,Z783,Z783⟩,⟨Z1826,(R Z7297 u28 28),Z1826,Z1826⟩,(R u104 Z2912 104),Z4866⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5198 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5954,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u57 Z2089 57),Z3427⟩,⟨⟨(R u1 Z392 1),(R Z5371 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z6562 u28 28) u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2388 126),(R Z4098 u78 78)⟩,⟨⟨(R Z596 u108 108),Z5588,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1712,(R Z6897 u108 108),Z1712,Z1712⟩,Z2652,(R Z4768 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5702 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1883,(R (R Z7451 u28 28) u116 116),Z1883,Z1883⟩,(R u121 Z2962 121),Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4973 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z5765,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1960,(R (R Z7650 u28 28) u116 116),Z1960,Z1960⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z296 u69 69),Z5269,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1139 7),(R Z6094 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3545⟩,⟨⟨Z460,(R Z5405 u90 90),Z460,Z460⟩,⟨(R u84 Z1437 84),(R Z6727 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2461,Z4462⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5632,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1754,(R Z7020 u116 116),Z1754,Z1754⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4819⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5006 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),Z5818,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z7813 u108 108) u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z321 71),(R Z5332 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,Z6206,Z1202,Z1202⟩,Z2253,Z3651⟩,⟨⟨(R u91 Z522 91),Z5526,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1556,(R Z6789 u108 108),Z1556,Z1556⟩,(R u57 Z2515 57),Z4622⟩,⟨⟨(R u71 Z740 71),(R Z5659 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1791 u43 43),Z7182,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2858,Z4847⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5037 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5848 u117 117),Z1038,Z1038⟩,(R u104 Z2072 104),Z3373⟩,⟨⟨(R u71 Z361 71),(R Z5355 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),(R Z6442 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2325,Z4010⟩,⟨⟨Z561,Z5567,Z561,Z561⟩,⟨(R u1 Z1663 1),Z6884,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2608 u116 116),Z4722⟩,⟨⟨Z803,Z5687,Z803,Z803⟩,⟨Z1833,Z7337,Z1833,Z1833⟩,(R Z2926 u116 116),Z4881⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5205 u90 90),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,Z5986,Z1082,Z1082⟩,(R u57 Z2102 57),Z3445⟩,⟨⟨(R u65 Z421 65),(R Z5377 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6606,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2403,(R Z4115 u78 78)⟩,⟨⟨Z609,Z5593,Z609,Z609⟩,⟨Z1723,Z6910,Z1723,Z1723⟩,(R (R Z2661 u116 116) u123 123),Z4778⟩,⟨⟨(R u65 Z851 65),Z5711,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z7470 u108 108),Z1902,Z1902⟩,(R u126 (R u121 Z2996 121) 126),(R Z4925 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4942 u78 78) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z5732,Z864,Z864⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7484 u108 108) u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5235,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6014 u108 108),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u121 (R u107 Z2121 107) 121),Z3495⟩,⟨⟨(R u65 Z430 65),(R Z5391 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R Z6646 u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u107 Z2434 107),(R Z4286 u90 90)⟩,⟨⟨Z644,Z5602,Z644,Z644⟩,⟨Z1735,Z6932,Z1735,Z1735⟩,Z2668,(R Z4788 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4986 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z5771,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1975,(R (R Z7750 u28 28) u108 108),Z1975,Z1975⟩,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z305 7),Z5287,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z6118,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2187,Z3609⟩,⟨⟨(R Z488 u78 78),(R (R Z5412 u90 90) u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1461,(R Z6754 u28 28),Z1461,Z1461⟩,(R u104 Z2482 104),Z4486⟩,⟨⟨(R u7 Z710 7),Z5640,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1759,Z7068,Z1759,Z1759⟩,(R u126 Z2812 126),Z4828⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5015 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),Z5826,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2022 71),(R Z7832 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3322⟩,⟨⟨(R u71 Z330 71),(R Z5338 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R Z6342 u116 116),Z1210,Z1210⟩,Z2258,Z3800⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5535,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1614,(R Z6841 u28 28),Z1614,Z1614⟩,(R u121 Z2547 121),Z4654⟩,⟨⟨Z768,Z5666,Z768,Z768⟩,⟨(R u107 Z1799 107),(R Z7244 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2874 u117 117),Z4857⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5045 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z5857 u117 117),Z1051,Z1051⟩,(R u104 Z2077 104),Z3386⟩,⟨⟨(R u71 Z366 71),(R Z5360 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z6510,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2345 u125 125),Z4027⟩,⟨⟨Z578,Z5574,Z578,Z578⟩,⟨(R u65 Z1694 65),Z6889,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2618,(R Z4741 u78 78)⟩,⟨⟨Z809,Z5693,Z809,Z809⟩,⟨(R u104 Z1851 104),(R Z7401 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 Z2946 57),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4947 u78 78) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z5741,Z882,Z882⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z7529 u28 28) u116 116),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨Z268,Z5250,Z268,Z268⟩,⟨(R Z1126 u94 94),Z6046,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2128 121),Z3503⟩,⟨⟨Z446,(R Z5397 u90 90),Z446,Z446⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z6698 u108 108),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,(R u127 (R u107 Z2439 107) 127),(R Z4307 u90 90)⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5610,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1743,Z6952,Z1743,Z1743⟩,Z2674,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4995 u78 78),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z947 84),Z5776,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1993 7),(R (R Z7778 u95 95) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u7 Z310 7),Z5296,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),Z6142,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2230 107),Z3632⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5513,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6764,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2490,Z4545⟩,⟨⟨(R u7 Z719 7),(R Z5648 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,Z7112,Z1763,Z1763⟩,(R u126 Z2818 126),Z4836⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5019 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5835,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u104 Z2061 104),Z3351⟩,⟨⟨Z334,(R Z5345 u90 90),Z334,Z334⟩,⟨Z1217,Z6374,Z1217,Z1217⟩,Z2262,Z3868⟩,⟨⟨Z548,Z5545,Z548,Z548⟩,⟨Z1649,(R Z6859 u108 108),Z1649,Z1649⟩,Z2570,Z4667⟩,⟨⟨Z777,Z5670,Z777,Z777⟩,⟨Z1820,(R Z7276 u116 116),Z1820,Z1820⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4863⟩⟩,⟨⟨⟨Z163,(R (R Z5052 u78 78) u117 117),Z163,Z163⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5864 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u104 Z2081 104),Z3422⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5367 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6542 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u126 Z2380 126),Z4042⟩,⟨⟨Z589,(R Z5582 u117 117),Z589,Z589⟩,⟨(R u65 Z1701 65),Z6893,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2632,(R (R Z4747 u78 78) u117 117)⟩,⟨⟨(R u1 Z819 1),(R Z5698 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1874,(R Z7445 u28 28),Z1874,Z1874⟩,(R u121 Z2952 121),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4967 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z5761,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1952 104),(R Z7616 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u126 Z3201 126)⟩,⟨⟨Z292,(R Z5254 u117 117),Z292,Z292⟩,⟨(R u7 Z1132 7),Z6074,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3519⟩,⟨⟨Z456,(R Z5401 u90 90),Z456,Z456⟩,⟨(R u91 (R u84 Z1428 84) 91),Z6716,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,(R u127 (R u107 Z2444 107) 127),Z4446⟩,⟨⟨Z657,Z5626,Z657,Z657⟩,⟨Z1750,(R (R Z6999 u28 28) u116 116),Z1750,Z1750⟩,Z2683,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4999 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z958 91),(R Z5784 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7801 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z317 7),Z5310,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z6166,Z1182,Z1182⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3645⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5522,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z6783 u28 28),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,Z2507,Z4578⟩,⟨⟨(R u7 Z725 7),Z5656,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,(R Z7156 u116 116),Z1788,Z1788⟩,Z2829,Z4843⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5033 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5841,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u104 Z2068 104),Z3357⟩,⟨⟨(R u7 Z339 7),(R Z5350 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,Z6398,Z1222,Z1222⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4002⟩,⟨⟨Z555,Z5563,Z555,Z555⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z6870 u108 108),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4695 u117 117)⟩,⟨⟨Z790,(R Z5683 u117 117),Z790,Z790⟩,⟨Z1827,Z7301,Z1827,Z1827⟩,(R u104 Z2914 104),Z4876⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5200 u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1076,Z5958,Z1076,Z1076⟩,(R u57 Z2091 57),Z3428⟩,⟨⟨(R u1 Z398 1),(R Z5374 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z6566 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2391 126),(R Z4102 u78 78)⟩,⟨⟨(R Z597 u108 108),Z5590,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1714,Z6898,Z1714,Z1714⟩,Z2655,Z4772⟩,⟨⟨(R u65 Z845 65),(R Z5703 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,Z7461,Z1885,Z1885⟩,(R u121 Z2963 121),(R Z4899 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4977 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z5766,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1961 104),(R Z7676 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z5270,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u7 Z1141 7),Z6098,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2180,Z3546⟩,⟨⟨Z462,(R Z5406 u90 90),Z462,Z462⟩,⟨(R u84 Z1438 84),Z6741,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4463⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5633,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1755,Z7021,Z1755,Z1755⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4820⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5007 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),Z5820,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2016 71),(R Z7821 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3317⟩,⟨⟨(R u71 Z322 71),(R Z5333 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R Z6218 u108 108),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2254,Z3670⟩,⟨⟨(R u107 Z523 107),Z5527,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1574 u27 27),(R Z6791 u116 116),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u57 Z2518 57),Z4631⟩,⟨⟨(R u71 Z742 71),Z5660,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1793 107),(R Z7198 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u127 Z2859 127),Z4849⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5040 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z5850,Z1041,Z1041⟩,(R u104 Z2073 104),Z3375⟩,⟨⟨(R u71 Z362 71),(R Z5356 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1227 84),Z6446,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2334,Z4011⟩,⟨⟨Z564,(R Z5568 u117 117),Z564,Z564⟩,⟨(R u1 Z1666 1),Z6885,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2610 u116 116),(R Z4734 u78 78)⟩,⟨⟨(R Z805 u78 78),Z5688,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1834,(R Z7341 u116 116),Z1834,Z1834⟩,(R u57 Z2939 57),Z4883⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5206 u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1088,(R Z5990 u28 28),Z1088,Z1088⟩,(R u121 (R u107 Z2112 107) 121),Z3446⟩,⟨⟨(R u65 Z422 65),(R (R Z5378 u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6614 u108 108),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R Z2427 u43 43) u63 63),Z4205⟩,⟨⟨Z621,(R Z5594 u117 117),Z621,Z621⟩,⟨Z1724,Z6918,Z1724,Z1724⟩,(R (R Z2663 u116 116) u123 123),Z4781⟩,⟨⟨(R u65 Z853 65),Z5714,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u69 69),(R Z7472 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4927 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4944 u78 78) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,Z5736,Z869,Z869⟩,⟨Z1924,Z7504,Z1924,Z1924⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5245,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z6022 u116 116),Z1108,Z1108⟩,(R u121 (R u107 Z2123 107) 121),Z3498⟩,⟨⟨(R u65 Z431 65),(R Z5392 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z6650,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,(R u127 Z2435 127),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z5603,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1737,(R Z6936 u28 28),Z1737,Z1737⟩,Z2669,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4989 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5772,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1977,(R (R Z7752 u28 28) u116 116),Z1977,Z1977⟩,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z306 7),Z5289,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z6126,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2188 u108 108),Z3610⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5413 u90 90) u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1464,Z6757,Z1464,Z1464⟩,Z2484,Z4494⟩,⟨⟨(R u7 Z713 7),Z5641,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1760,(R Z7072 u28 28),Z1760,Z1760⟩,(R u126 Z2813 126),Z4830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5016 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),Z5829,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),(R (R Z7849 u108 108) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3325⟩,⟨⟨(R u71 Z331 71),(R Z5340 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1212,Z6358,Z1212,Z1212⟩,Z2259,Z3823⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5540,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z6844 u28 28) u108 108),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2548 121),(R Z4659 u117 117)⟩,⟨⟨Z770,Z5667,Z770,Z770⟩,⟨(R u107 Z1805 107),(R (R Z7253 u28 28) u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2878,Z4860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5047 u78 78) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z5858 u117 117),Z1054,Z1054⟩,(R u104 Z2078 104),Z3388⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5361 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1245 57),(R Z6518 u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2346 u125 125),Z4030⟩,⟨⟨Z580,Z5575,Z580,Z580⟩,⟨(R u65 Z1695 65),Z6890,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2619,(R Z4744 u78 78)⟩,⟨⟨(R Z810 u78 78),(R Z5694 u117 117),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u104 Z1857 104),(R Z7419 u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z2947 57),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4948 u78 78) u90 90) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z884,Z5744,Z884,Z884⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7572,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨Z269,Z5251,Z269,Z269⟩,⟨(R Z1127 u94 94),Z6058,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2136,Z3505⟩,⟨⟨Z450,(R Z5398 u90 90),Z450,Z450⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z6710 u116 116),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,(R u107 Z2440 107),Z4414⟩,⟨⟨(R Z651 u69 69),Z5611,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1744,Z6964,Z1744,Z1744⟩,Z2677,(R Z4794 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4996 u78 78),Z35,Z35⟩,⟨(R u91 (R u84 Z948 84) 91),Z5777,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u7 Z1995 7),(R (R Z7780 u95 95) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z314 7),Z5301,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z6146,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2233 107),Z3633⟩,⟨⟨Z493,Z5515,Z493,Z493⟩,⟨Z1490,Z6772,Z1490,Z1490⟩,(R u104 Z2495 104),Z4562⟩,⟨⟨(R u7 Z720 7),Z5650,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,Z7122,Z1764,Z1764⟩,Z2825,Z4839⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5029 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5838,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u104 Z2062 104),Z3352⟩,⟨⟨(R u7 Z335 7),(R Z5346 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z6378,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2295,Z3895⟩,⟨⟨Z550,Z5549,Z550,Z550⟩,⟨Z1651,(R Z6861 u116 116),Z1651,Z1651⟩,Z2576,Z4674⟩,⟨⟨Z778,Z5680,Z778,Z778⟩,⟨Z1821,(R (R Z7288 u108 108) u116 116),Z1821,Z1821⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5054 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5866,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u104 Z2082 104),Z3424⟩,⟨⟨Z387,(R Z5368 u90 90),Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6546 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u126 Z2382 126),(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R Z594 u108 108),Z5584,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1704 65),Z6894,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2634 u179 179),(R Z4748 u78 78)⟩,⟨⟨(R u1 Z823 1),Z5699,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1877,(R Z7446 u28 28),Z1877,Z1877⟩,(R u121 Z2953 121),(R Z4894 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4969 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5762,Z897,Z897⟩,⟨(R u104 Z1954 104),(R (R Z7628 u108 108) u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z5256,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u7 Z1135 7),Z6078,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3521⟩,⟨⟨Z457,(R Z5403 u90 90),Z457,Z457⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6721 u28 28),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R u127 (R u107 Z2446 107) 127),Z4450⟩,⟨⟨Z663,Z5627,Z663,Z663⟩,⟨Z1752,Z7009,Z1752,Z1752⟩,(R Z2689 u20 20),Z4814⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5000 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z961 91),Z5786,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7802,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z319 71),(R Z5328 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1191,Z6174,Z1191,Z1191⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),Z3647⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5524,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6785,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z2509 57),Z4582⟩,⟨⟨(R u71 Z733 71),Z5657,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1789 u43 43),(R Z7159 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u127 Z2856 127),Z4844⟩⟩,⟨⟨⟨Z88,(R Z5034 u78 78),Z88,Z88⟩,⟨Z1023,Z5844,Z1023,Z1023⟩,(R u104 Z2069 104),Z3359⟩,⟨⟨(R u7 Z340 7),(R Z5352 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,Z6422,Z1223,Z1223⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4006⟩,⟨⟨Z557,Z5564,Z557,Z557⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z6879 u108 108) u116 116),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,Z2596,Z4698⟩,⟨⟨Z791,Z5684,Z791,Z791⟩,⟨Z1828,Z7314,Z1828,Z1828⟩,(R u104 Z2920 104),Z4877⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5201 u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1077,Z5962,Z1077,Z1077⟩,(R u57 Z2093 57),Z3430⟩,⟨⟨(R u65 Z415 65),(R Z5375 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,(R (R Z6594 u95 95) u116 116),Z1296,Z1296⟩,(R Z2396 u78 78),(R (R Z4107 u78 78) u117 117)⟩,⟨⟨(R Z598 u108 108),Z5591,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1715,(R Z6899 u116 116),Z1715,Z1715⟩,Z2658,Z4774⟩,⟨⟨(R u65 Z847 65),Z5705,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z7466 u116 116),Z1893,Z1893⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4979 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z5768,Z909,Z909⟩,⟨(R u104 Z1962 104),(R Z7714 u108 108),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z5272,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u7 Z1143 7),Z6102,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2183 u108 108),Z3547⟩,⟨⟨Z470,(R (R Z5408 u90 90) u117 117),Z470,Z470⟩,⟨Z1439,(R Z6744 u108 108),Z1439,Z1439⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4469⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5636,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1756,(R Z7049 u108 108),Z1756,Z1756⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4821⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5010 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z5821,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2018 71),(R Z7827 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318⟩,⟨⟨(R u71 Z327 71),(R Z5334 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R Z6226 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2255,Z3752⟩,⟨⟨(R u91 Z525 91),(R Z5528 u117 117),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z6814 u108 108),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,(R u121 Z2535 121),Z4641⟩,⟨⟨(R u71 Z746 71),Z5661,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,Z7220,Z1794,Z1794⟩,(R u127 Z2860 127),Z4852⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5042 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5853 u117 117),Z1044,Z1044⟩,(R u104 Z2074 104),Z3382⟩,⟨⟨(R u71 Z363 71),(R Z5357 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,(R Z6486 u116 116),Z1228,Z1228⟩,Z2336,Z4018⟩,⟨⟨Z574,Z5569,Z574,Z574⟩,⟨(R u1 Z1672 1),Z6886,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2611,(R (R Z4735 u78 78) u90 90)⟩,⟨⟨(R Z806 u78 78),(R Z5689 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1838,Z7370,Z1838,Z1838⟩,(R u57 Z2940 57),Z4884⟩⟩,⟨⟨⟨Z189,Z5223,Z189,Z189⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5998,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u121 Z2115 121),Z3447⟩,⟨⟨(R u65 Z424 65),(R Z5379 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6622 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2428 107),(R Z4239 u117 117)⟩,⟨⟨Z625,Z5595,Z625,Z625⟩,⟨Z1726,Z6920,Z1726,Z1726⟩,(R (R Z2664 u116 116) u123 123),Z4782⟩,⟨⟨(R u65 Z854 65),Z5715,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z7473,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u57 Z3020 57),(R Z4935 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4945 u78 78) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,Z5738,Z873,Z873⟩,⟨Z1931,Z7505,Z1931,Z1931⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z247,Z5247,Z247,Z247⟩,⟨(R Z1123 u94 94),Z6026,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 (R u107 Z2125 107) 121),Z3500⟩,⟨⟨Z436,(R Z5394 u90 90),Z436,Z436⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R Z6666 u116 116),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,(R u127 Z2437 127),(R Z4305 u90 90)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z5606,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1740,Z6938,Z1740,Z1740⟩,Z2671,(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4992 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5774,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1990 7),(R (R Z7757 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z308 7),Z5290,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R Z6130 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2226 107),Z3611⟩,⟨⟨(R Z490 u90 90),(R Z5415 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6760 u108 108),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u104 Z2488 104),Z4502⟩,⟨⟨(R u7 Z714 7),(R Z5643 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1761,(R Z7078 u108 108),Z1761,Z1761⟩,(R u126 Z2815 126),Z4832⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5017 u78 78) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1013 84),Z5830,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2057 104),(R (R Z7851 u108 108) u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3326⟩,⟨⟨(R u71 Z332 71),(R Z5342 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),(R Z6362 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2260,Z3854⟩,⟨⟨Z546,Z5543,Z546,Z546⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z6846 u28 28) u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2556 u117 117),Z4665⟩,⟨⟨Z771,(R Z5668 u117 117),Z771,Z771⟩,⟨Z1814,Z7265,Z1814,Z1814⟩,Z2885,Z4861⟩⟩,⟨⟨⟨Z141,(R Z5048 u78 78),Z141,Z141⟩,⟨Z1060,Z5860,Z1060,Z1060⟩,(R u104 Z2079 104),Z3412⟩,⟨⟨(R u71 Z368 71),(R Z5363 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1253 57),(R Z6526 u116 116),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2347 u125 125),Z4038⟩,⟨⟨Z584,Z5578,Z584,Z584⟩,⟨(R u65 Z1698 65),(R Z6891 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2620,(R Z4745 u78 78)⟩,⟨⟨(R u1 Z814 1),Z5695,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1868 u108 108) u116 116),Z7436,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4890 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4949 u78 78) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z5745,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z7605,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨Z270,Z5252,Z270,Z270⟩,⟨(R Z1128 u94 94),(R Z6062 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2138,Z3506⟩,⟨⟨Z452,(R (R Z5399 u90 90) u117 117),Z452,Z452⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6713,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R u127 Z2441 127),Z4422⟩,⟨⟨Z653,Z5612,Z653,Z653⟩,⟨Z1746,Z6975,Z1746,Z1746⟩,Z2678,(R (R Z4795 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4997 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),Z5780,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1996 7),Z7797,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z315 7),Z5305,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z6154 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3635⟩,⟨⟨(R Z514 u27 27),Z5519,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z6779,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R u104 Z2500 104),Z4570⟩,⟨⟨(R u7 Z722 7),Z5653,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1768,(R (R Z7135 u28 28) u116 116),Z1768,Z1768⟩,Z2826,Z4841⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5030 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5839 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u104 Z2064 104),Z3353⟩,⟨⟨(R u7 Z336 7),(R Z5347 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),(R Z6386 u108 108),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2310,(R Z3974 u78 78)⟩,⟨⟨Z551,Z5560,Z551,Z551⟩,⟨Z1652,(R Z6865 u108 108),Z1652,Z1652⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4682⟩,⟨⟨Z780,Z5681,Z780,Z780⟩,⟨Z1822,Z7293,Z1822,Z1822⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z4865⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5196 u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5869 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2083,Z3425⟩,⟨⟨(R u1 Z389 1),(R Z5370 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z6554 u28 28) u108 108),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u126 Z2386 126),(R Z4082 u78 78)⟩,⟨⟨(R Z595 u108 108),Z5587,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1706,Z6895,Z1706,Z1706⟩,Z2651,(R Z4749 u78 78)⟩,⟨⟨(R u65 Z840 65),Z5700,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z7447 u28 28),Z1879,Z1879⟩,(R u121 Z2961 121),Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4972 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z5763,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1957,Z7636,Z1957,Z1957⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z5266,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1137 7),(R Z6086 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3524⟩,⟨⟨Z459,(R (R Z5404 u90 90) u117 117),Z459,Z459⟩,⟨(R u91 Z1430 91),Z6724,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2454,Z4458⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5630,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1753,Z7016,Z1753,Z1753⟩,Z2735,Z4816⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5002 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z5817,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7812 u108 108),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z320 71),(R Z5330 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,Z6202,Z1197,Z1197⟩,(R (R u107 Z2241 107) u123 123),Z3649⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5525,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1555,Z6786,Z1555,Z1555⟩,(R u57 Z2512 57),Z4583⟩,⟨⟨(R u71 Z736 71),Z5658,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1790 u43 43),(R (R Z7168 u108 108) u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2857,Z4846⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5036 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z5845,Z1032,Z1032⟩,(R u104 Z2070 104),Z3372⟩,⟨⟨(R u7 Z342 7),(R Z5353 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),(R Z6434 u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4009⟩,⟨⟨Z559,Z5566,Z559,Z559⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z6880 u108 108),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,(R Z2607 u116 116),Z4702⟩,⟨⟨Z801,Z5685,Z801,Z801⟩,⟨Z1832,Z7326,Z1832,Z1832⟩,(R u104 Z2924 104),Z4878⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5204 u90 90) u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1079,Z5974,Z1079,Z1079⟩,(R u57 Z2100 57),Z3443⟩,⟨⟨(R u65 Z418 65),(R Z5376 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6602,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2401,(R Z4113 u78 78)⟩,⟨⟨Z599,Z5592,Z599,Z599⟩,⟨Z1720,Z6900,Z1720,Z1720⟩,(R (R Z2660 u116 116) u123 123),Z4777⟩,⟨⟨(R u65 Z849 65),Z5710,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z7467,Z1899,Z1899⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4921 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4983 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),Z5769,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1963 104),(R Z7716 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u7 Z302 7),Z5275,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),Z6110,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2185 u108 108),Z3548⟩,⟨⟨Z481,(R Z5409 u90 90),Z481,Z481⟩,⟨(R u84 Z1440 84),(R Z6746 u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4471⟩,⟨⟨Z705,Z5638,Z705,Z705⟩,⟨Z1757,Z7054,Z1757,Z1757⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4824⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5013 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),Z5823,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2019 71),(R (R Z7828 u108 108) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3319⟩,⟨⟨(R u71 Z328 71),(R Z5335 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),(R Z6286 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2256,Z3754⟩,⟨⟨(R u107 Z526 107),Z5529,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z6835 u108 108),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R u121 Z2541 121),Z4643⟩,⟨⟨(R u71 Z749 71),Z5664,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1796 107),(R Z7228 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u127 Z2868 127),Z4853⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5043 u78 78) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5854,Z1046,Z1046⟩,(R u104 Z2075 104),Z3384⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5358 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1232,(R Z6494 u28 28),Z1232,Z1232⟩,(R Z2342 u125 125),Z4022⟩,⟨⟨Z575,Z5570,Z575,Z575⟩,⟨(R u65 Z1689 65),Z6887,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2612 u116 116),(R Z4737 u78 78)⟩,⟨⟨(R Z807 u78 78),Z5690,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u104 Z1845 104),Z7377,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u57 Z2941 57),(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5227,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6002,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u121 Z2117 121),Z3471⟩,⟨⟨(R u65 Z427 65),(R Z5380 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),Z6626,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u127 Z2430 127),Z4246⟩,⟨⟨Z637,Z5596,Z637,Z637⟩,⟨Z1729,(R Z6922 u28 28),Z1729,Z1729⟩,(R Z2665 u123 123),(R Z4785 u90 90)⟩,⟨⟨(R u65 Z856 65),Z5729,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z7475 u108 108),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z3071,(R (R Z4940 u78 78) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23752 ok23752)
