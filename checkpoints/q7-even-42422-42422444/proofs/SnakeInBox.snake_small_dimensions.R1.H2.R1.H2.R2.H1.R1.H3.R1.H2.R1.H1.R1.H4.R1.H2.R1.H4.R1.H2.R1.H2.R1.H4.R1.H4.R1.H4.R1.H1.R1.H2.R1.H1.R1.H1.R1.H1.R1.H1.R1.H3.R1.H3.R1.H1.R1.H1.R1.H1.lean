import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36278 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 7453376409769309945894) (lf 90117)) (node (lf 55528357437477) (lf 136355146301546) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 1116998273187381306) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 7453232278088559411208) (lf 15638257863) (lf 15638257863))) (node (node (lf 106507) (lf 16644104312) (lf 8191291226307494019142) (lf 106507)) (node (lf 102266259726498) (lf 92365688209448) (lf 102266259726498) (lf 102266259726498)) (node (lf 1712335) (lf 128655746220132) (lf 1712335) (lf 1712335)) (node (lf 958547) (lf 7969687071156861091852) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 12886278184) (lf 10403094675) (lf 10403094675)) (node (lf 4094074931) (lf 1117009263874179116) (lf 4094074931) (lf 4094074931)) (node (lf 1098997070629994644) (lf 9150566961834990714964) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293449) (lf 7453367392674450538516) (lf 3293449) (lf 3293449))) (node (node (lf 10478020865789331144716) (lf 131953878499386) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819325087) (lf 8855446060660679245876) (lf 12819325087) (lf 12819325087)) (node (lf 52232909938767) (lf 134705745313866) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473717) (lf 7969885237237047148570) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3506539) (lf 1044942877098541098) (lf 1335431)) (node (lf 56628540203047) (lf 85766739247132) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 8043735281518988918842) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880488) (lf 1044931879700398088) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 139275) (lf 9060286518) (lf 139275) (lf 139275)) (node (lf 11068316686594672459788) (lf 981883680853491756) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 62128917192781) (lf 116554944118856) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 7674611223571009454092) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 589868) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 954862082686631988) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 9150666044325327929434) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227925) (lf 7231862349700968775702) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 14630469704) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 126456722931766) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099679) (lf 5534689829625983565832) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309887) (lf 8191237162221244547104) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 7674755358550294872112) (lf 4630814725)) (node (lf 26940786663433) (lf 963856087936204828) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398212802) (lf 117660629778504) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177933) (lf 1044946173351772168) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433759) (lf 126452897726536) (lf 1433759) (lf 1433759)) (node (lf 1433767) (lf 954865381221548076) (lf 1433767) (lf 1433767)) (node (lf 1080987069898653840) (lf 1117012562409111624) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147481) (lf 1044946173620207628) (lf 8121147481) (lf 8121147481))) (node (node (lf 86871553228934) (lf 116560312827956) (lf 86871553228934) (lf 86871553228934)) (node (lf 33539064422427) (lf 963875885453852724) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865737) (lf 936830094608564244) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 7969876227838769135638) (lf 3178785) (lf 3178785))) (node (node (lf 1297054836638056464) (lf 119860995244116) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55530505150469) (lf 963886874261880886) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025179297) (lf 7305586267904576503816) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162443) (lf 7231916400593078714404) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 10470088732) (lf 7969885260326791331908) (lf 1237127)) (node (lf 792726454291169416) (lf 8043591156435308150824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886822541) (lf 1035944475413495892) (lf 130305886822541) (lf 130305886822541)) (node (lf 24696987728) (lf 7453151215494289850380) (lf 24696987728) (lf 24696987728))) (node (node (lf 10805715085) (lf 102265050841116) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026295952) (lf 112155286896684) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569875) (lf 954875277900152908) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 7453205263087864905748) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 15033172022) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124061) (lf 1116991671688036404) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844703002650) (lf 1103492970520854566) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326247) (lf 7231844337501482516506) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 126458467762266) (lf 2617548835) (lf 2617548835)) (node (lf 56630151012419) (lf 1053965465221333046) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772442819) (lf 7305631303900850290696) (lf 15772442819) (lf 15772442819)) (node (lf 3359063) (lf 8191264186018032074788) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 7969903258232626429990) (lf 155659)) (node (lf 88255274414891845003001860) (lf 105563585609756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964745) (lf 981886979388538938) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007335) (lf 1044926382142177288) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155085) (lf 98965106622508) (lf 8191291228506517274698) (lf 1155085)) (node (lf 1053944579064422562) (lf 8265060171711282511912) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14966972615) (lf 1117021363334217834) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 7305631306099873546252) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 117659019165736) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 1008926169741606956) (lf 3557072917) (lf 3557072917)) (node (lf 52232641470535) (lf 9150639019429028773972) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 7674737328758622568468) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 14228652116) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953567408) (lf 9150639001836842729524) (lf 12953567408) (lf 12953567408)) (node (lf 12913148743045081579550) (lf 5534653800828964536328) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227961) (lf 1044946174559731738) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597603) (lf 3441009) (lf 7969903260431649685546) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 8264979100320919928860) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 8265105217603160948794) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630370142498865194) (lf 7453367386077380771848) (lf 1630370142498865194) (lf 1630370142498865194))) (node (node (lf 385035) (lf 1053944576446644282) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 1053941275965161516) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 1117009263874179144) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958549) (lf 7674638245168773726220) (lf 958549) (lf 958549))) (node (node (lf 117110136283269) (lf 14630469676) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623157) (lf 1116991671687888948) (lf 8120623157) (lf 8120623157)) (node (lf 972895731106496662) (lf 9150639029324633423974) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227927) (lf 7231889371298733047830) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 15704342600) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 116553870278710) (lf 14161633475) (lf 14161633475)) (node (lf 14967038111) (lf 7231790284410349322248) (lf 14967038111) (lf 14967038111)) (node (lf 3178821) (lf 8191264183819008819232) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 1044949474571059248) (lf 13221568645)) (node (lf 2751766537) (lf 1080949679992668188) (lf 2751766537) (lf 2751766537)) (node (lf 42336231399437) (lf 126456722931784) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974503) (lf 8191327221019652587528) (lf 1974503) (lf 1974503))) (node (node (lf 1187857) (lf 112159246549068) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1116994970222805036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933443) (lf 1080987063388209224) (lf 5704933443) (lf 5704933443)) (node (lf 136905574121688) (lf 7969669061156398088212) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1269787) (lf 12080414772) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1053947878001426484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930391) (lf 1103492969447112726) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293473) (lf 7674737329858134196246) (lf 3293473) (lf 3293473))) (node (node (lf 123705863954589) (lf 128657088397396) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 1053958868151468086) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958062240) (lf 8191029983444245594120) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391821) (lf 7969786163542802956324) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740061023700435124228) (lf 1105974) (lf 7969903274725300846660) (lf 9740061023700435124228)) (node (lf 1044931881915957384) (lf 918826688061030440) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062962225558880396) (lf 981902379396579414) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177961) (lf 1044916486805815308) (lf 16175177961) (lf 16175177961))) (node (node (lf 11879456905) (lf 117658213859356) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 123151745351724) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 8043744298613848326220) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260675) (lf 6493992585651732906004) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 16107044918) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 8265096207105371308084) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 909820591472197674) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 7969714100451206758426) (lf 3260715) (lf 3260715))) (node (node (lf 11476967587) (lf 15033204832) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 1080992560946430006) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603345245797105700) (lf 6272631650169745866760) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3440987) (lf 7231916401692590342182) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 1044949473899970598) (lf 548883)) (node (lf 98967322140834) (lf 810733698457960476) (lf 98967322140834) (lf 98967322140834)) (node (lf 48933703852041) (lf 1053944574500208698) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905372803303) (lf 7674611221371986198536) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017446539126980612) (lf 954862082686615559) (lf 1044953874765119568) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 8855446054063609479208) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523156041) (lf 1008918473160097864) (lf 44535523156041) (lf 44535523156041)) (node (lf 811059) (lf 7231862344203410636812) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 126455112319016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566751380) (lf 1117015860944044076) (lf 134152566751380) (lf 134152566751380)) (node (lf 65426780905495) (lf 9150593984532266614870) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 7969930269934786052116) (lf 3162383) (lf 3162383))) (node (node (lf 86321998758028) (lf 1572964) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 1008908577555300406) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 6124949611188743929864) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440955) (lf 7453223284083444187168) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1044953872214982698) (lf 1409359877)) (node (lf 1035920284480454790) (lf 918839887569453084) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 120410416439491) (lf 8855419042361449857082) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906726059) (lf 1044942874816839688) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370723245044590002182) (lf 112155286896647) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 116553870131244) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 1035945568885194824) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007221) (lf 7453367388276404027404) (lf 2007221) (lf 2007221))) (node (node (lf 954862087049461892) (lf 15704342572) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1405189058061565992) (lf 8264979113515059462196) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 53332287348821) (lf 972852294155173896) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162395) (lf 7453277321781414592534) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 117661435084876) (lf 14966595743) (lf 14966595743)) (node (lf 55530236715075) (lf 6711476278) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690018337) (lf 8191020976244990836744) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 7231871364596804927524) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 7453376422963449479230) (lf 11074183301)) (node (lf 128104447402149) (lf 9150638988642703196188) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495239061920055308) (lf 981896881838440524) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15772475599) (lf 5903624713299868942348) (lf 15772475599) (lf 15772475599))) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783081) (lf 117660629778476) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 131948912345160) (lf 14430150867) (lf 14430150867)) (node (lf 1007677) (lf 7305604288900155785236) (lf 1007677) (lf 1007677))) (node (node (lf 32437673615379) (lf 136351522422836) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015911211163) (lf 954862082686779444) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570708) (lf 134705744920602) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260709) (lf 8191264178321450680342) (lf 3260709) (lf 3260709))) (node (node (lf 123708011454621) (lf 123159664394326) (lf 123708011454621) (lf 123708011454621)) (node (lf 112163408068740) (lf 1008923970718318646) (lf 112163408068740) (lf 112163408068740)) (node (lf 1859683) (lf 6125012661583527231496) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 7453367401470543560740) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205152083120300038) (lf 14228185172) (lf 1044949475913236548) (lf 9740205152083120300038)) (node (lf 58827831877675) (lf 92365688061992) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 119859653148762) (lf 5436465223) (lf 5436465223)) (node (lf 16175145137) (lf 7674521151578461880332) (lf 16175145137) (lf 16175145137))) (node (node (lf 14027202705) (lf 126454307012636) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 131948912115756) (lf 3691405347) (lf 3691405347)) (node (lf 119311307530437) (lf 1035940071327170636) (lf 119311307530437) (lf 119311307530437)) (node (lf 3416479) (lf 6494019607249497178132) (lf 3416479) (lf 3416479))) (node (node (lf 981886983818403986) (lf 112162668904506) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1432179320012783646) (lf 9150539922645040398388) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122060489244826) (lf 909831586588475454) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522861) (lf 7453250302382673575962) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 136354475212896) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 954868686601748538) (lf 127008023044291) (lf 127008023044291)) (node (lf 56631493189671) (lf 7453223270889304653832) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244383) (lf 7969786164642314584102) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1044931881982099498) (lf 1204357)) (node (lf 98967322140804) (lf 7822230220953321111580) (lf 98967322140804) (lf 98967322140804)) (node (lf 1663051) (lf 8043699252721969889338) (lf 1663051) (lf 1663051)) (node (lf 136355549880550) (lf 7453277314084833198088) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 918820095555379332) (lf 1008905281637974068) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055082509) (lf 98960878764076) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 1117004865827602504) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007251) (lf 7453232280287582666764) (lf 2007251) (lf 2007251))) (node (node (lf 10182981046450943836164) (lf 12080021548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405335) (lf 1117021358502264876) (lf 3691405335) (lf 3691405335)) (node (lf 119311441748119) (lf 1053962166686482522) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293455) (lf 7231817313704694988822) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 16644571256) (lf 2214846487) (lf 2214846487)) (node (lf 97322144410151951708749891) (lf 116561118134326) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321423) (lf 7305541231908302716936) (lf 15101321423) (lf 15101321423)) (node (lf 3162431) (lf 7453340377673756033056) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 7674728336952530599984) (lf 2483134469)) (node (lf 26940786663461) (lf 1035933477881298972) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982156300482) (lf 8855491099955487916090) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15772246187) (lf 8191246156226359771144) (lf 15772246187) (lf 15772246187))) (node (node (lf 1695889) (lf 116553870278667) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 128649974431788) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 119853479051336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 7674737324360576057356) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777031044682629126) (lf 102266661453876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 8855274923874838855732) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 909804098395127820) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 8191210135125922136086) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 128656551526476) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 136347495497782) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315872) (lf 6124994647185017716744) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408201) (lf 1044926384021225508) (lf 3408201) (lf 3408201)))) (node (node (node (lf 188423) (lf 3506557) (lf 8191264200311683235902) (lf 188423)) (node (lf 97318121808009) (lf 981877083783659560) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871693) (lf 963886881375436884) (lf 130305886871693) (lf 130305886871693)) (node (lf 1892559) (lf 6493920523659648335884) (lf 1892559) (lf 1892559))) (node (node (lf 3288604689) (lf 92369446043676) (lf 3288604689) (lf 3288604689)) (node (lf 132503030800529) (lf 126456722931756) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698602707) (lf 1117019159478976584) (lf 14698602707) (lf 14698602707)) (node (lf 1827007) (lf 6051252713483388846100) (lf 1827007) (lf 1827007))) (node (node (lf 85232590957988797898440714) (lf 13690830902) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 102816283967642) (lf 98962757976116) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 1103492970386636836) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 1044949472826228758) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079196) (lf 131955757547606) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56629748359235) (lf 1080981565829988406) (lf 56629748359235) (lf 56629748359235)) (node (lf 6913024067) (lf 7969687068957837836296) (lf 6913024067) (lf 6913024067)) (node (lf 3424597) (lf 7453376408669798318116) (lf 3424597) (lf 3424597)))) (node (node (node (lf 756683911430455428) (lf 1106020) (lf 7674755370644922777670) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 1053947877196120104) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6375989319) (lf 123158188032096) (lf 6375989319) (lf 6375989319)) (node (lf 132507057660081) (lf 7231817308207136849932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 11274649640) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 963886874261880876) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109380) (lf 8265105231896812109908) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178761) (lf 7453277320681902964756) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 123157785346106) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575611) (lf 8634058110177997701172) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 936857582399258694) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 7453367395972985421850) (lf 3260721) (lf 3260721))) (node (node (lf 8338730055520019054755) (lf 16643981412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 105565599334458) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13208400238163494748198) (lf 6272640657369000624136) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375457) (lf 7305793449980110340134) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7674737338654227218470) (lf 155653)) (node (lf 55528894308389) (lf 136355548954736) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 918836583665827898) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 7674593206973476683784) (lf 15638257831) (lf 15638257831))) (node (node (lf 221195) (lf 1116978478555529244) (lf 1044949476047454278) (lf 221195)) (node (lf 128654538793122) (lf 7822338313941447966760) (lf 128654538793122) (lf 128654538793122)) (node (lf 13893198023) (lf 131954281152612) (lf 13893198023) (lf 13893198023)) (node (lf 1007735) (lf 6051252709085342334988) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 11274879016) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 1008923970718318636) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 8634085149367948017748) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 7674728321559367811092) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397525) (lf 136351925076026) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299262110) (lf 9150593965840568942644) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105784551419033653416149022) (lf 127557845344344) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522869) (lf 7674755346455666966554) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3539307) (lf 7453376411968333201450) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 864793393505976348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 8265096210403906191418) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1925227) (lf 7453340364479616499720) (lf 1925227) (lf 1925227))) (node (node (lf 253969) (lf 117656804573238) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1008905279020367916) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1035944469373550664) (lf 62128917192777) (lf 62128917192777)) (node (lf 134155586912434) (lf 7969759128750899150860) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 99516339626117) (lf 13690830892) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 963869282075590708) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 9150639026026098540640) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277077) (lf 7453223278585886048278) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 15033172040) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 128655746220086) (lf 13624729795) (lf 13624729795)) (node (lf 14967070927) (lf 5682263782215928414216) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 1044942876427452448) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 8191264192615101841456) (lf 9463472261)) (node (lf 2751782921) (lf 981870486714122268) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 119859653066824) (lf 1679437) (lf 1679437)) (node (lf 131957302051020) (lf 7969930263337716285448) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1695903) (lf 128651921014856) (lf 1695903) (lf 1695903)) (node (lf 1564847) (lf 981886979388424236) (lf 1564847) (lf 1564847)) (node (lf 1728595) (lf 123152013983816) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 1044949472155140108) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 963857191810515078) (lf 117659824472116) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576050203) (lf 981890283963367476) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 972858891627593748) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211553) (lf 8191237156723686408214) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884652048) (lf 123159530176596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042021381) (lf 1008922871206674486) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025113761) (lf 7453160220494521352200) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195211) (lf 7305703376888051138596) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 11275395112) (lf 8191246189211708604484) (lf 1368199)) (node (lf 1044931881915957412) (lf 8264952085320225423400) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1062963875027697860) (lf 1053958873923010644) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 24696987696) (lf 7674512144379207122956) (lf 24696987696) (lf 24696987696))) (node (node (lf 11879456909) (lf 12886179868) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 116553870278700) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8043744303020015894674) (lf 8486457149184428113996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3219847) (lf 7674566191972782178324) (lf 3219847) (lf 3219847))) (node (node (lf 120407060603027) (lf 819254) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094074925) (lf 7822338320538517733428) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844702937114) (lf 909818392448942118) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162411) (lf 7305631313796454940698) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 128657491050586) (lf 2885984291) (lf 2885984291)) (node (lf 56630687948871) (lf 1080987063388209206) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772442787) (lf 7453205256490795139080) (lf 15772442787) (lf 15772442787)) (node (lf 3424599) (lf 1044949473765752868) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 1044946175365038118) (lf 286731)) (node (lf 99517145063587) (lf 85766739165212) (lf 99517145063587) (lf 99517145063587)) (node (lf 48933703852101) (lf 1008908577555415098) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 6494019600652427411464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217805837) (lf 12886007852) (lf 8191327257303536304202) (lf 42334217805837)) (node (lf 26941055131685) (lf 918826689671823400) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695943) (lf 954875276826345544) (lf 1695943) (lf 1695943)) (node (lf 1007715) (lf 7453205258689818394636) (lf 1007715) (lf 1007715))) (node (node (lf 14161207443) (lf 119858042454056) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 119853479051308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 9150666041026793046100) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 7674755343157132083220) (lf 3260685) (lf 3260685))) (node (node (lf 720662262378037388) (lf 14362869846) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953567392) (lf 105565598990390) (lf 12953567392) (lf 12953567392)) (node (lf 123710025195735) (lf 5682227753418909384712) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277113) (lf 7969930273233320935450) (lf 3277113) (lf 3277113)))) (node (node (node (lf 873787397950718084) (lf 3457393) (lf 8191264189316566958122) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 837755299309240348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 8265123232001670463546) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355992207350703931434) (lf 7674728314962298044424) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 385055) (lf 1116994971229945914) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1080962874132037676) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 981902372551442504) (lf 123709085573325) (lf 123709085573325)) (node (lf 958517) (lf 7969786150348663422988) (lf 958517) (lf 958517))) (node (node (lf 810733704834072708) (lf 15033172012) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120623145) (lf 837768491569725492) (lf 8120623145) (lf 8120623145)) (node (lf 999917878962077846) (lf 909801899371872264) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3277079) (lf 7453250300183650320406) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 16107044936) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 117653516124214) (lf 15235375299) (lf 15235375299)) (node (lf 8265145767599913156766) (lf 7305577260705321746440) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3342661) (lf 1044946174962384928) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 1044953872617635888) (lf 10000375941)) (node (lf 3288670217) (lf 1116978477548503068) (lf 3288670217) (lf 3288670217)) (node (lf 44535388872717) (lf 128655746220104) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974479) (lf 1044953869933281288) (lf 1974479) (lf 1974479))) (node (node (lf 1140957193) (lf 963886877550231636) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126824) (lf 12885491756) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6107619411) (lf 1117015860944044104) (lf 6107619411) (lf 6107619411)) (node (lf 1007723) (lf 6051225691885624573972) (lf 1007723) (lf 1007723))) (node (node (lf 32437673631771) (lf 126455917625396) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178115550791936065562) (lf 1080969475765698612) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930389) (lf 909811794976522266) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178789) (lf 7969885235038023893014) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454623) (lf 131955623329876) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 1080980466318344246) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709957996704) (lf 1044917586049024008) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457357) (lf 1044931881579446308) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205138888510980100) (lf 1572999) (lf 1044946177378304068) (lf 9740205138888510980100)) (node (lf 1044931881915941000) (lf 954855485616865320) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1062963875027648652) (lf 1008923977160851542) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177937) (lf 5903633720499123699724) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940553) (lf 119857237147676) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 6711476268) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 8634040108973627719756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293443) (lf 7231862348601457147924) (lf 3293443) (lf 3293443))) (node (node (lf 837756402579759250) (lf 16643981366) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576148511) (lf 954862083760619572) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245001371) (lf 1103500667370799146) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 7453223280784909303834) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 126458870415456) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 1117021358502264886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604253569890156580) (lf 6493992579054663139336) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473755) (lf 7305703377987562766374) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 1044953871946547238) (lf 548899)) (node (lf 92370051022980) (lf 6862999529118679597084) (lf 92370051022980) (lf 92370051022980)) (node (lf 12101460473106039095364) (lf 1080966172667084858) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132506789404841) (lf 1044928581165465608) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112710479126669) (lf 954862086109429812) (lf 1044957173836922968) (lf 112710479126669)) (node (lf 24741897609229) (lf 98959670804524) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 112156897542216) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 7453223273088327909388) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 128654135607336) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 126450683117612) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 9150639020528540401750) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 1044949472692011028) (lf 3211535) (lf 3211535))) (node (node (lf 87971467526284) (lf 15436611686) (lf 87971467526284) (lf 87971467526284)) (node (lf 4765294659) (lf 1053944574500094006) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 6272523563778688778248) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473723) (lf 7453232291282698944544) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 7453340386469849055280) (lf 2483101701)) (node (lf 1035923583082487942) (lf 954868684588482588) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129206509461699) (lf 9150566947541339553850) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307900137643) (lf 7453376393276635529224) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187975) (lf 112159246352456) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 117653515976748) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 1053959967663112264) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 7674728317161321299980) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087519248516) (lf 16107044908) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405189058061565992) (lf 837768493448773684) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 48934106603593) (lf 666609718516678668) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195163) (lf 7674638250666331865110) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 123158993305676) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 126450682888246) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332689952801) (lf 5682272789415183171592) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260743) (lf 7305658340891777351716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 7674737351848366751806) (lf 13221666949)) (node (lf 97318121824393) (lf 918826688060948520) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 1008918479602712652) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772475567) (lf 6051198665889813790732) (lf 15772475567) (lf 15772475567))) (node (node (lf 2214731785) (lf 1117012563415990362) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 119859653066796) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698586323) (lf 136347495727176) (lf 14698586323) (lf 14698586323)) (node (lf 208915397509180) (lf 7453178241490100633620) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 85231410240267290920763402) (lf 12482723894) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 963869282075738164) (lf 104466155454634) (lf 104466155454634)) (node (lf 136354006221012) (lf 909815093511405600) (lf 136354006221012) (lf 136354006221012)) (node (lf 3309861) (lf 1044946174291296278) (lf 3309861) (lf 3309861))) (node (node (lf 123708011454609) (lf 14362116182) (lf 123708011454609) (lf 123708011454609)) (node (lf 116561454579844) (lf 117654455762998) (lf 116561454579844) (lf 116561454579844)) (node (lf 6913040483) (lf 6272586614173472079880) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 7674728330355460833316) (lf 3342673) (lf 3342673)))) (node (node (node (lf 92918464454789) (lf 14362402902) (lf 8191327254005001420868) (lf 92918464454789)) (node (lf 90067113590792198824411146) (lf 1080956277062287400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 1053962172457893978) (lf 6376005711) (lf 6376005711)) (node (lf 16174948529) (lf 6051225687487578062860) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252833928) (lf 128653330300956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550840499) (lf 136347495497772) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 1053954470105088076) (lf 119311307530389) (lf 119311307530389)) (node (lf 3482023) (lf 7305676346494193844244) (lf 3482023) (lf 3482023))) (node (node (lf 981886983952621714) (lf 116560715481146) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1432179319744348190) (lf 8265105214304626065460) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122060489179290) (lf 1103492972534120516) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178801) (lf 7453277323980437848090) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 15435874404) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 963875885856505914) (lf 127008023109831) (lf 127008023109831)) (node (lf 65427854647335) (lf 7674584199774221926408) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277151) (lf 1044931881713664038) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 7453340383171314171946) (lf 1335429)) (node (lf 1368103) (lf 810733701544968220) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 8265060181606887161914) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957033582760) (lf 7674638242969750470664) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 112159850864772) (lf 1116991671687872519) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538393350157) (lf 918833285130780716) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192783) (lf 963886874261880904) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007219) (lf 7231889365801174908940) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645083369476) (lf 442412) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309031) (lf 837768490630168628) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881991) (lf 1117012562409193562) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326223) (lf 7453178242589612261398) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 13690830920) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 117660629778486) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 7453115184498247565320) (lf 15101321375) (lf 15101321375)) (node (lf 3211583) (lf 7305793446681575456800) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630618117) (lf 3539315) (lf 1044942877501194288) (lf 4630618117)) (node (lf 2751782949) (lf 1053947876390813724) (lf 2751782949) (lf 2751782949)) (node (lf 1053955576194228418) (lf 9150639005135377612858) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1062978719843958954) (lf 1044943974328483848) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302663) (lf 117656804573256) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 131948911968300) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360118928) (lf 1035947767908483144) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798647) (lf 7674755338759085572108) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238822162438) (lf 12886376500) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638710399019) (lf 105565196451892) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426882121) (lf 1103492968776024076) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326235) (lf 7305793441184017317910) (lf 3326235) (lf 3326235))) (node (node (lf 14966579351) (lf 131955086458956) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 1008918473160097846) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457250336) (lf 6272568599774962565128) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424585) (lf 7453250307880231714852) (lf 3424585) (lf 3424585)))) (node (node (node (lf 319495) (lf 3539325) (lf 1044946176975650878) (lf 319495)) (node (lf 128104984289445) (lf 1008898681950535720) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323589) (lf 981901279884951636) (lf 130306155323589) (lf 130306155323589)) (node (lf 1892527) (lf 7010429357724455305228) (lf 1892527) (lf 1892527))) (node (node (lf 5436088337) (lf 10469343260) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 128655746220076) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 1080992560946430024) (lf 14430134467) (lf 14430134467)) (node (lf 1818814) (lf 6125039689778361270292) (lf 1818814) (lf 1818814))) (node (node (lf 85232590957989897410068490) (lf 14227767350) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 1035926877187407924) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 1103500666968145956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 1044953870872805398) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453079184) (lf 136353804124246) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630151028807) (lf 119853479051318) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772475619) (lf 1044919785072312328) (lf 15772475619) (lf 15772475619)) (node (lf 3473749) (lf 7674737337554715590692) (lf 3473749) (lf 3473749)))) (node (node (node (lf 92368171745412) (lf 15436144742) (lf 7969903275824812474438) (lf 92368171745412)) (node (lf 90068884532267569981440010) (lf 918826688061177896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1035951072483262560) (lf 14027448523) (lf 14027448523)) (node (lf 132506789224625) (lf 7305604284502109274124) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 981901273039798316) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109332) (lf 8634040113371674230868) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211529) (lf 7969786154746709934100) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 12483067962) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 8855419039062914973748) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034775) (lf 972886379418288198) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 1044942876024799258) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442438) (lf 1035933479894564922) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638257891) (lf 6494001586253917896712) (lf 15638257891) (lf 15638257891)) (node (lf 3408225) (lf 7453367402570055188518) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 7969885243834116915238) (lf 286725)) (node (lf 55528894341157) (lf 810733698323677212) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 954865381221662778) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608413863) (lf 7969741112153366380552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 352267) (lf 92368037019688) (lf 8191327255104513048646) (lf 352267)) (node (lf 128655344124075) (lf 7896125290236420390952) (lf 128655344124075) (lf 128655344124075)) (node (lf 14966972619) (lf 136352327729252) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 6125039685380314759180) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 112161460944936) (lf 14161191059) (lf 14161191059)) (node (lf 4094074917) (lf 117654455762988) (lf 4094074917) (lf 4094074917)) (node (lf 52232775720983) (lf 9150593983432754987092) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 7969876226739257507860) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 1572936) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 8634112153373526245428) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913153249393756454942) (lf 134705745477726) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178809) (lf 7969903251635556663322) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3285391) (lf 7674737340853250474026) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 837755297430192156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 954865382295502906) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 1044939576281907208) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385041) (lf 123154362794038) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 98962757812268) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1053958868151468104) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991349) (lf 1044928581433901068) (lf 991349) (lf 991349))) (node (node (lf 117108525670533) (lf 14227767340) (lf 117108525670533) (lf 117108525670533)) (node (lf 65425170161703) (lf 1008905279020384308) (lf 65425170161703) (lf 65425170161703)) (node (lf 999917878962176198) (lf 9150666047623862812768) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3293461) (lf 7453232285785140805654) (lf 3293461) (lf 3293461))) (node (node (lf 4228112407) (lf 819272) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 136352327729206) (lf 14161600707) (lf 14161600707)) (node (lf 14967070879) (lf 5903624711100845686792) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 7674737335355692335136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 1044946176036126768) (lf 10000343173)) (node (lf 3288670245) (lf 1035913683047874588) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921925) (lf 123158187999304) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974507) (lf 8191291192222633558024) (lf 1974507) (lf 1974507))) (node (node (lf 1695919) (lf 136348502523976) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 102261292744748) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1035951066443415624) (lf 5839167571) (lf 5839167571)) (node (lf 16712106216) (lf 1044953870201716748) (lf 16712106216) (lf 16712106216))) (node (node (lf 117657878806662) (lf 119858847760436) (lf 117657878806662) (lf 117657878806662)) (node (lf 32439015923739) (lf 1008911881727639604) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509781) (lf 891795197846405142) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244321) (lf 1044942875756363798) (lf 3244321) (lf 3244321))) (node (node (lf 1297089471455674384) (lf 14227898452) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 97926090784102505085681668) (lf 116554944118838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 7674521149379438624776) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244363) (lf 7453277329477995986980) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 1105964) (lf 1044943978355015748) (lf 1630343)) (node (lf 8560081976655523119240) (lf 105564390998056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 936861435992506508) (lf 1080980471687282772) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 202317723467824) (lf 7969660049559096819724) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14026940557) (lf 10469572636) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497287824) (lf 117653516124204) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1744981) (lf 8634031101774372962380) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 7969714097152671875092) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 15435874358) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 9150503893848021368884) (lf 4094074909) (lf 4094074909)) (node (lf 12765696388194831515674) (lf 909820591069544490) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195179) (lf 7453205266386399789082) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 131956025983066) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1117015860944044086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1053968771877191842) (lf 7674566185375712411656) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3359067) (lf 1044953871812329508) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 7969930279830390702118) (lf 548875)) (node (lf 99517145063557) (lf 85768618213404) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120437257) (lf 102261292859450) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 7231889363602151653384) (lf 15503777959) (lf 15503777959))) (node (node (lf 80999653353768227677749252) (lf 9060286508) (lf 1044953874362466378) (lf 80999653353768227677749252)) (node (lf 33538393350187) (lf 8855355982071061905448) (lf 33538393350187) (lf 33538393350187)) (node (lf 1827023) (lf 963882476215304264) (lf 1827023) (lf 1827023)) (node (lf 1007699) (lf 7674566187574735667212) (lf 1007699) (lf 1007699))) (node (node (lf 12013756563) (lf 123156577386536) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1117012562409111596) (lf 99517816152213) (lf 99517816152213)) (node (lf 65427317907527) (lf 8265123247394833252438) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293453) (lf 7969903248337021779988) (lf 3293453) (lf 3293453))) (node (node (lf 87971467575444) (lf 14631305306) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115624206496) (lf 954865381221548086) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025195727) (lf 5903588682303826657288) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309881) (lf 1044949473094664218) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1044946175633473578) (lf 1089541)) (node (lf 783718705347707014) (lf 8633913981795782049820) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 129206375243971) (lf 981886980059775034) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726115) (lf 7969876220142187741192) (lf 15906726115) (lf 15906726115))) (node (node (lf 647199) (lf 128655746457706) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 12885344300) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 1008923970718318664) (lf 132506252353743) (lf 132506252353743)) (node (lf 2040053) (lf 1044931879968833548) (lf 2040053) (lf 2040053))) (node (node (lf 954848892909928580) (lf 819244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120606761) (lf 7822257255745224917044) (lf 8120606761) (lf 8120606761)) (node (lf 999917328870719638) (lf 1103492968507588616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293463) (lf 7674611229068567592982) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 16643981384) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 119852807815222) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 7453151213295266594824) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 1044953871543894048) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 7453367415764194721854) (lf 11074117765)) (node (lf 97318121824421) (lf 954848889621086236) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495239061920104516) (lf 136352327729224) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974447) (lf 5534689831825006821388) (lf 1974447) (lf 1974447))) (node (node (lf 2214731789) (lf 116557293060180) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 112163071557676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586627) (lf 126450683117640) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 6125012668180596998164) (lf 1007707) (lf 1007707))) (node (node (lf 32437539397651) (lf 128654940913716) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276715) (lf 1116998272784728116) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454570708) (lf 1103492969715548186) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195173) (lf 7674755344256643710998) (lf 3195173) (lf 3195173))) (node (node (lf 106113677893777) (lf 136353669906516) (lf 106113677893777) (lf 106113677893777)) (node (lf 116561924366530) (lf 1117009263874179126) (lf 116561924366530) (lf 116561924366530)) (node (lf 1013431976446263456) (lf 5903651732698609958920) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490125) (lf 7453340379872779288612) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605864921497911300) (lf 1105992) (lf 7969930296323065118788) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 981877083783741480) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 117660629893206) (lf 1695823) (lf 1695823)) (node (lf 16175177905) (lf 7231799293808627335180) (lf 16175177905) (lf 16175177905))) (node (node (lf 11879587985) (lf 123155772080156) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 126450682888236) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 1008918473428697164) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 981871590655615122) (lf 12886425658) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11732412989545260630046) (lf 8634031088580233429044) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 909831586185822270) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375405) (lf 7453232287984164061210) (lf 3375405) (lf 3375405))) (node (node (lf 15235063971) (lf 128657893703776) (lf 15235063971) (lf 15235063971)) (node (lf 118211393151171) (lf 105565599105082) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603345245796859940) (lf 7231862342004387381256) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3490139) (lf 7453277330577507614758) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 7453277332776530870314) (lf 77978150488493595035746308)) (node (lf 810740302977712260) (lf 864790094971043868) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12101460469257547055112) (lf 1116994970222919738) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136904835915945) (lf 7231916385199915925512) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112710479093893) (lf 954862082686615563) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538124898317) (lf 837768490630152236) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434573) (lf 1035940071326974024) (lf 62127843434573) (lf 62127843434573)) (node (lf 111830139851395718072385586) (lf 7969732107153134878732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 131952670539816) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566636692) (lf 136347495727148) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038939215151126) (lf 8634085152666482901082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 1044953870738587668) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 15705047146) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1080966172666970166) (lf 5033730115) (lf 5033730115)) (node (lf 15101321431) (lf 6493884492663606050824) (lf 15101321431) (lf 15101321431)) (node (lf 3506491) (lf 7453250305681208459296) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 7305793455477668479024) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1008911880117026844) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 1053944574500438074) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772442827) (lf 7674737322161552801800) (lf 15772442827) (lf 15772442827))) (node (node (lf 1302673) (lf 116553870278663) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 119852807667756) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353681) (lf 1117010363385823304) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147479) (lf 1044942875085275148) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832446984211) (lf 16643981356) (lf 47832446984211) (lf 47832446984211)) (node (lf 171531867439144) (lf 8486340042399976734772) (lf 171531867439144) (lf 171531867439144)) (node (lf 66526426882133) (lf 1103463281961631756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 7453340372176197894166) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 13691027532) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 128649974579254) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332287299617) (lf 5903633718300100444168) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293511) (lf 7453232293481722200100) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 7674755366246876266558) (lf 13221798021)) (node (lf 128104984289447) (lf 954855485616783400) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323595) (lf 112163071754316) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925327) (lf 6124985642184786214924) (lf 1925327) (lf 1925327))) (node (node (lf 3288473609) (lf 126452897726564) (lf 3288473609) (lf 3288473609)) (node (lf 106114751733905) (lf 123158187999276) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916739) (lf 1053968763756265544) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 7674539170375017906196) (lf 2007277) (lf 2007277))) (node (node (lf 85232590831888008332066826) (lf 1572918) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 981883680853655604) (lf 104466155454618) (lf 104466155454618)) (node (lf 136354476007638) (lf 1103492970118201376) (lf 136354476007638) (lf 136354476007638)) (node (lf 3326245) (lf 7969930271034297679894) (lf 3326245) (lf 3326245))) (node (node (lf 864779649745649808) (lf 126458199326806) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 116561924366468) (lf 1035945568885194806) (lf 116561924366468) (lf 116561924366468)) (node (lf 7181475939) (lf 7453178234893030866952) (lf 7181475939) (lf 7181475939)) (node (lf 3375445) (lf 7969876235535350530084) (lf 3375445) (lf 3375445)))) (node (node (node (lf 756683911430455428) (lf 14630838362) (lf 1044953873959813188) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 105564391145512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1080983770222166106) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856721) (lf 6125012663782550487052) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 954875276826345516) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 1117004865827799116) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 7453250299084138692628) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 9150548929844295155764) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410617757850) (lf 134705745264708) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211569) (lf 7453340374375221149722) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 15704342628) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 981890284366020666) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1612353544697692230) (lf 8191093033839028895752) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3318163) (lf 7453340380972290916390) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3441003) (lf 7453367404769078444074) (lf 1597573)) (node (lf 56628003282983) (lf 837755296490635292) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979623499) (lf 918836585276473402) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080093864) (lf 7969786148149640167432) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 112160656195725) (lf 1116991672695062580) (lf 112160656195725) (lf 112160656195725)) (node (lf 11068316686594672508964) (lf 954862082686615596) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 53331750395977) (lf 981901273039798344) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 7305676342096147333132) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 12482723884) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309015) (lf 105565196304436) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881943) (lf 8855491117547673960538) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178773) (lf 8191048005539336503318) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 14227767368) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 119859653066806) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 7674476113383164837896) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244351) (lf 7674728328156437577760) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 7674737344151785357360) (lf 2483200005)) (node (lf 22542605918217) (lf 918820090991411228) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398221003) (lf 112163071557704) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175177963) (lf 7674755336560062316552) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433735) (lf 119855827861576) (lf 1433735) (lf 1433735)) (node (lf 1433771) (lf 136347495350316) (lf 1433771) (lf 1433771)) (node (lf 8855446076609906966672) (lf 1053962166686400584) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986667575) (lf 7969903243938975268876) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044239291965446) (lf 12080185396) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638710399003) (lf 918839889180065844) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332425) (lf 127552745070604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 7453367393773962166294) (lf 3375389) (lf 3375389))) (node (node (lf 14966841503) (lf 136353133035596) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 112156897542198) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401054597152) (lf 6493929528659879837704) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457353) (lf 7969759141945038684196) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 3383707) (lf 1044953873557159998) (lf 581639)) (node (lf 128104447385737) (lf 1035920280117411880) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 1008922877649223764) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992568866095278) (lf 7231790286609372577804) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 5436219409) (lf 98966515908636) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912512144) (lf 131954281152556) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430134419) (lf 1117021358502264904) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 7231844334202947633172) (lf 3162371) (lf 3162371))) (node (node (lf 102815008792731) (lf 14362001462) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124085) (lf 1053941275965325364) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 891803993939427366) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260711) (lf 6051252716781923729434) (lf 3260711) (lf 3260711))) (node (node (lf 1008911880453062800) (lf 123159932829786) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687899719) (lf 1053962166686400566) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 6125039683181291503624) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 8191246171619522560036) (lf 3490133) (lf 3490133)))) (node (node (node (lf 92368641532038) (lf 15704580202) (lf 8191264204709729747014) (lf 92368641532038)) (node (lf 102816082649251) (lf 954855485617012776) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 1053965470992777312) (lf 14027448519) (lf 14027448519)) (node (lf 1085497268139327664) (lf 7453178237092054122508) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5570256915) (lf 11274731560) (lf 5570256915) (lf 5570256915)) (node (lf 837768498751226002) (lf 116554944118828) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9002984002601856041108) (lf 9150548947436481200212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 7453340371076686266388) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 126456320278586) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 9150566944242804670516) (lf 12953575583) (lf 12953575583)) (node (lf 53332690034767) (lf 1103496271471706186) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 7453376403172240179226) (lf 3391797) (lf 3391797))) (node (node (lf 55528357404707) (lf 136354877866086) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466157489704943750) (lf 1053947878404079674) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643271) (lf 7231871349203642138632) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440993) (lf 7674728331454972461094) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 7674755353052736733222) (lf 548869)) (node (lf 88253503491431971867082756) (lf 837755296490553372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453641) (lf 963872580610621498) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007367) (lf 8191102041038283653128) (lf 15504007367) (lf 15504007367))) (node (node (lf 614411) (lf 1116985075625295912) (lf 1044953874094030918) (lf 614411)) (node (lf 128655344099490) (lf 8043699242826365239336) (lf 128655344099490) (lf 128655344099490)) (node (lf 1695947) (lf 1117019164310962278) (lf 1695947) (lf 1695947)) (node (lf 974931) (lf 7231844329804901122060) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (node (lf 4094074901) (lf 1117010363385823276) (lf 4094074901) (lf 4094074901)) (node (lf 48934106488855) (lf 1117009263874310228) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 7453376399873705295892) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 13691781196) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624206496) (lf 9150620987438333214772) (lf 106115624206496) (lf 106115624206496)) (node (lf 12913153249393488019486) (lf 5460866824533992112136) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211577) (lf 8191264180520473935898) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597587) (lf 3408241) (lf 7674755355251759988778) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 7822257242551085383708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455107) (lf 8634031091878768312378) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630370142498865226) (lf 7305793433487435923464) (lf 1630370142498865226) (lf 1630370142498865226))) (node (node (lf 647185) (lf 102263641669690) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1035926877187244076) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 1080980466318344264) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958565) (lf 7453277316283856453644) (lf 958565) (lf 958565))) (node (node (lf 117110136348821) (lf 14362001452) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421737) (lf 1080962874132054068) (lf 3691421737) (lf 3691421737)) (node (lf 999917878962176150) (lf 1117021358502264932) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3162391) (lf 7674593214670058078230) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 15435874376) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 112155286896694) (lf 15235342531) (lf 15235342531)) (node (lf 14967038159) (lf 6124985639985762959368) (lf 14967038159) (lf 14967038159)) (node (lf 3457347) (lf 7674755349754201849888) (lf 3457347) (lf 3457347)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 7969930285327948841008) (lf 11074084997)) (node (lf 26940786647049) (lf 1053928081825792028) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 12885721160) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175161519) (lf 1044949471886704648) (lf 16175161519) (lf 16175161519))) (node (node (lf 927837191354318982) (lf 954875280248963148) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62125695672361) (lf 1053944574500093996) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 1053965465221333064) (lf 6107603027) (lf 6107603027)) (node (lf 16712106200) (lf 7453160227091591118868) (lf 16712106200) (lf 16712106200))) (node (node (lf 117658348609670) (lf 123157382692916) (lf 117658348609670) (lf 117658348609670)) (node (lf 94905178124558541550665770) (lf 105565196681268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043093) (lf 909809595953266710) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277089) (lf 7453376400973216923670) (lf 3277089) (lf 3277089))) (node (node (lf 106113677910173) (lf 126458065109076) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115943859833552900) (lf 1035944469373550646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709958062288) (lf 7969669054559328321544) (lf 123709958062288) (lf 123709958062288)) (node (lf 3342667) (lf 7674638258362913259556) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 12080701492) (lf 7674755369545411149892) (lf 1122313)) (node (lf 1044928033423917192) (lf 92363809013800) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062963875027697804) (lf 1117009268706312276) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 202317723467824) (lf 8191020978444014092300) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10805715081) (lf 116558702215196) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564830864) (lf 119852807815212) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 48933972254741) (lf 9150539935839179931724) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 6272631656766815633428) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 15704342582) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 8043735278220454035508) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 1103492970789290026) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 7674566195271317061658) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 136354072559706) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 126450683117622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603345245797105732) (lf 6125057697579801018376) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3391835) (lf 7453250308979743342630) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 8191291208715307974694) (lf 286739)) (node (lf 810740302977712260) (lf 1053928081825562652) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 48933166948361) (lf 1035930175722291258) (lf 48933166948361) (lf 48933166948361)) (node (lf 1044962122311188646) (lf 7453250292487068925960) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 81000833945388945089052676) (lf 105565196967988) (lf 8191327260602071187536) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 954855486690852904) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 981896874993221704) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7969714092754625363980) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 11275108392) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751396) (lf 1053965465221333036) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232641372183) (lf 8634085150467459645526) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 8191264177221939052564) (lf 3326221) (lf 3326221))) (node (node (lf 87971467575436) (lf 15033958496) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953452704) (lf 981886979388424246) (lf 12953452704) (lf 12953452704)) (node (lf 15101321435) (lf 6051162634893771505672) (lf 15101321435) (lf 15101321435)) (node (lf 3359035) (lf 1044953871141240858) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3506545) (lf 1044949474168406058) (lf 872488965)) (node (lf 8486285992611741450374) (lf 105563585839132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314784459) (lf 8634058113476532584506) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 8191237149027105013768) (lf 15906726091) (lf 15906726091))) (node (node (lf 647215) (lf 136352327852152) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 4832280620) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 117654455763016) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007253) (lf 7453340366678639755276) (lf 2007253) (lf 2007253))) (node (node (lf 954862087519248530) (lf 15435874348) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 171527438237736) (lf 8043618184630142189620) (lf 171527438237736) (lf 171527438237736)) (node (lf 1777753) (lf 909801899774525448) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 7231916392896497319958) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 116561923440716) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 123151745351734) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 7674512142180183867400) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 6494001601647080685604) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 1044942878440718398) (lf 13221601413)) (node (lf 92919941079177) (lf 1116978477548732444) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495239061920104460) (lf 954875284074168396) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1925351) (lf 5682263784414951669772) (lf 1925351) (lf 1925351))) (node (node (lf 3288473613) (lf 1035944471588290644) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 116561118134316) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586579) (lf 128649974808648) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 7231817312605183361044) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 131953475846196) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 918833285130944564) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159866687700) (lf 909811795379175450) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227941) (lf 7969903249436533407766) (lf 3227941) (lf 3227941))) (node (node (lf 123705863938193) (lf 119861129461846) (lf 123705863938193) (lf 123705863938193)) (node (lf 954875284410613892) (lf 981902372551442486) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709555343520) (lf 6051225685288554807304) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178833) (lf 7305793448880598712356) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205152082650513412) (lf 13691314252) (lf 8191291225207982391364) (lf 9740205152082650513412)) (node (lf 32438747504683) (lf 1008898681950617640) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 1117010368217940054) (lf 5436465227) (lf 5436465227)) (node (lf 16175145169) (lf 7453160222693544607756) (lf 16175145169) (lf 16175145169))) (node (node (lf 14027071633) (lf 10469802012) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 128649974579244) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486509076) (lf 9150593979034708475980) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326211) (lf 7453232284685629177876) (lf 3326211) (lf 3326211))) (node (node (lf 981886983952629915) (lf 12482838586) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1432179320012849182) (lf 8855392017465150701620) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 122060489244874) (lf 1103492972131467326) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457325) (lf 7305676349792728727578) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 131956428636256) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 918839889582719034) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455)) (node (lf 3211615) (lf 7674638259462424887334) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 7969786166841337839658) (lf 1106053)) (node (lf 98967120789636) (lf 7527082315773431414812) (lf 98967120789636) (lf 98967120789636)) (node (lf 12101460473106039078920) (lf 7822338323837052616762) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136905372803241) (lf 7305703361494888349704) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 85771571798148) (lf 981883683873701940) (lf 85771571798148) (lf 85771571798148)) (node (lf 33538393350181) (lf 105565196288044) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412361) (lf 1053954470104891464) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 1044925282898968588) (lf 2007267) (lf 2007267))) (node (node (lf 10182836931262867980292) (lf 136350717116456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691405351) (lf 1053968763756265516) (lf 3691405351) (lf 3691405351)) (node (lf 119311441748167) (lf 9150593986731289870426) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 7010456384819777716246) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 16107700336) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 12885491766) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 7231754255613330292744) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522875) (lf 7453277327278972731424) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3473779) (lf 7453367408067613327408) (lf 1409392645)) (node (lf 1384489) (lf 105563586068508) (lf 1384489) (lf 1384489)) (node (lf 129207314768067) (lf 1116994970223149114) (lf 129207314768067) (lf 129207314768067)) (node (lf 15772442795) (lf 7969885227341442498568) (lf 15772442795) (lf 15772442795))) (node (node (lf 1433745) (lf 116557292929096) (lf 1433745) (lf 1433745)) (node (lf 1450159) (lf 123151745204268) (lf 1450159) (lf 1450159)) (node (lf 1080987069898670284) (lf 1008926169741606984) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147447) (lf 7453376395475658784780) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 12080037940) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 171531867422760) (lf 8633913994989921583156) (lf 171531867422760) (lf 171531867422760)) (node (lf 53332287348809) (lf 666609718919331852) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277083) (lf 7674701301061115166742) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 126457528238156) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 131948912115766) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457315920) (lf 6051207670890045292552) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342663) (lf 8191102056431446442020) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 3473789) (lf 7969903271426765963326) (lf 73735)) (node (lf 128104447402121) (lf 963862685005742120) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 1117004870659801164) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925295) (lf 6272559594774731063308) (lf 1925295) (lf 1925295))) (node (node (lf 5435957257) (lf 136348502524004) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607913) (lf 12885721132) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916691) (lf 1080990361923141704) (lf 14295916691) (lf 14295916691)) (node (lf 1999084) (lf 7969687075554907602964) (lf 1999084) (lf 1999084))) (node (node (lf 85232590957989897477251082) (lf 589878) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155389082) (lf 1008905279020531764) (lf 104466155389082) (lf 104466155389082)) (node (lf 136354476007636) (lf 909815093914058784) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162407) (lf 8191291199919214952470) (lf 3162407) (lf 3162407))) (node (node (lf 1008894837821505680) (lf 128657222615126) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 1053959967663112246) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 7674539163777948139528) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 1044942876695887908) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79174032212100) (lf 15033491552) (lf 1044957172494745668) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 981890283158061096) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 1117012567241195610) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856689) (lf 6272586616372495335436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1117004865827602476) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 9150666036628746534988) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 7969759133148945661972) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 119859250413626) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 981883681524891700) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 127556503167044) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 8191210137324945391642) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 16107044964) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 1008911882130292794) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1612353544697692198) (lf 1044925282630533128) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3342687) (lf 7674701309857208188966) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 7674728333653995716650) (lf 1204359)) (node (lf 56628540153895) (lf 105563585691676) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 7896161328929044070458) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465768) (lf 8191147077034557440008) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 112160656171140) (lf 1116991671687872523) (lf 112160656171140) (lf 112160656171140)) (node (lf 11068316684945203691532) (lf 963869282075574316) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62127843418185) (lf 1008922871206674504) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 7453250294686092181516) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 1572908) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691307031) (lf 98960878780468) (lf 3691307031) (lf 3691307031)) (node (lf 119311441649815) (lf 9150639022727563657306) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195157) (lf 7453205264187376533526) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 14362001480) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 12885721142) (lf 14161584323) (lf 14161584323)) (node (lf 14967070935) (lf 7969624018563054534664) (lf 14967070935) (lf 14967070935)) (node (lf 3277119) (lf 7969876233336327274528) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 7969885249331675054128) (lf 4630683653)) (node (lf 3288670247) (lf 954848888547246108) (lf 3288670247) (lf 3288670247)) (node (lf 1053962173263995074) (lf 116561118134344) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906726093) (lf 8191264170624869285896) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695879) (lf 9060515912) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 105565598990380) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670224) (lf 1080983764853276744) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2039929) (lf 8191264172823892541452) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 112162266251316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33539064487963) (lf 954868686199095348) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526963769429) (lf 1103492969312894996) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522845) (lf 7674728322658879438870) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1035940071326974006) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 7231799291609604079624) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490121) (lf 1044928583044513828) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 9060286475) (lf 7674737355146901635140) (lf 1122439)) (node (lf 128104984289417) (lf 810740296735686696) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323533) (lf 116561118265428) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 7305577262904345001996) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 10469425180) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564880040) (lf 136352327729196) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698569923) (lf 1117024657037197384) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 14630469686) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124077) (lf 1080962874132201524) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844703002698) (lf 909818392046288934) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309863) (lf 6125039693076896153626) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 14630551642) (lf 1335331) (lf 1335331)) (node (lf 47834057990211) (lf 1117012562409111606) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504007331) (lf 7231844327605877866504) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 7674755351953225105444) (lf 3539285) (lf 3539285)))) (node (node (node (lf 92368641532036) (lf 16107233392) (lf 7969930297422576746566) (lf 92368641532036)) (node (lf 129205167022243) (lf 981877083783888936) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 1117015865776078944) (lf 14966989007) (lf 14966989007)) (node (lf 958563) (lf 7674539165976971395084) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1053958868151468076) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 8634058127770183745620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 7305793440084505690132) (lf 3260681) (lf 3260681))) (node (node (lf 10478020867438799962132) (lf 128655343566906) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819325103) (lf 8634085131775761973300) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001999) (lf 1103503968053215306) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424565) (lf 7674737332057157451802) (lf 3424565) (lf 3424565))) (node (node (lf 29140078370853) (lf 131957099724906) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 1080969476168351802) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 7305658325498614562824) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473761) (lf 8191237165519779430438) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p36278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488613d800f02a5486690c8440a43f46c43b3521b88de015c1cb921aa43b015c90dc40707cd1c5638a80b0a433008c06347158e2a46c403651d580ae00cc0f191d504f51c6e38d80b0a42f015c09c5205816a481290ad1b10fa1484e14582c8a4231c44058450d8a1a142628490ae84330864112483390a620cc34a520f81aa4542906c67b05c9482e02b823d006601a2904c34306d9481e8d88776a27744ec038520588ba0262901c39b07e946460698241054e454602b91910fea1d7c111800f000a45428c8c0570e021cb48c8517ba2f645028bfd17f04511e7e412879ea40319ec17051ff8b6602c4373c6e7038947f607d819f010a0d0c1918153026e47ee8c18734a2bb0054058915d0dc147e63fa876aa3ef01840dd851d02851ede3d187b6a3eb1c4c058515f868602c48af8152a3e746cc0e051f1816a0b728f7d1b10e1104de07d813684e70d0c13951ed899615ec2b0482b80c620aa8f5c08504e547a68c18744a3cf20943b451e584ea478e04691e18ed61fd438651df81c60b728eec60507f5476e07191a6a3b325344e4811511e5475e0df838aa3ab1dac00a87f50dd5474e159822c8deb1bd43ee482b856620aa8e8c4c10b711f9e42987e6a39f460c3b34843908a210a8e6c71901611f5e42987d6a1db1d8c87682c8a39707441c651c9a2ee0e3a8e3c043238b037c0ee517781c245da3c7c3490def1bdc3c751c38e3e213437d51c1808e01ea8dfc481018d46f6022807a8ddb037c37651bb816a44e28dcc0b122ba1d928dbc84b0ec543c602390f0a36b20f43ad51b38e8a46c641e86fca2d3016c1209168a35f01640589181027d46b642e878ea3572134383513da27a0b32857c6950da642bc41851498d2a452440251a9a1b617a242ac8550da5469e026809680ef01840218076a34b021402d81e5233a09d43ac91a3909a1d928bfd17f0eb546860e8838ea2f3016c8ce47b5832e05e4058808f0e22212c382407781be01da376c043012d1b7e3ab875f0dbe1bb437c87b522f1467e38a80b0a2f345e403647b1907a1ec28cec1e50449466e021919980c201da8bdd17b0eb9465e064914780be451a8cac3970a1e0faa8c9c045219945f602c917ca32301a40018136a31f011c860518d811a0b24383918b909a1dd203ac04500e9462602280e700fd461e23d80c6a30b4604058517da2fa02c28c1c83d0e514606394917f907a1c528bec71722f7439409b477b8dda1dea8bcc00707cd45de0c49138a2eb1e14393c84b0e4d1b8e02c86e2a2e7016401980d322e301a489dc0b122761be28b7c8250e6d45b618488faa29b45343ab516b833e04da8b4c03100d1459e4258756a2cb017c03a5163909a1cca3d6c84b0f594586058915f8e6645764268712a2b71d040e15159810a0a9406c9154a2af016c11f822303821d5c4258740a2ab070405886e7a2761d02371c0fb01621c4438987150dbe1b8c37387410e661ca40e181550af604e28a9c0ff02811cae39588250eb9454609b8069229f1c9c8a6c84b0df1452e426871ea29321744185147808601da8a2c059026d450e376875e9037214c40d42198ebe02c437687188423084400d8218a2830794111513f820e05ca89ec0b10ee644ee4258710a273012c04b513780c60afc415c1e7045901ee02f807a8de71bcc41551358a86128c87e46c78d5e151c36341f383e207cc35146f58dea2122899c6af0dad44c6049846aa25f1acc361417f829e05fa896c6c30d4a1bc4420477d90a61df237bc6f7109f213c3695123a25216da289c6b907ba144a428c6d30b76448c428512b8b7244a63fd86f18de22144369512783d600aa892c6ad09a2151c09384faa247214c3fd4835906a1a523ecc8450fb1448608686a2a23f1ab430886c4a23b1f543f2c85d0fc9446e0e885cea233158488bc6950fd2211441a47e190ba1f8288ac35506ae0be41415113a21e1a8a3bfc8450efd0b4e16d82d3018d444633486d6a21f009401385e4a21b024c0e7818ea21707dc884c2bd0505441e0e68093031d441634b86d6a2070aec140510185720a0a3d4c4c7099e0f1400a87a910961b7287fc63f085e118a87ec6c30b6e130642188450ff912de25b80b9098143ee3548533098a13a287cc019004e0f3a87bc35506b207a487ac2bb050543ce1bc8354a1e3017c12e807aa17f0e8c85f50ef89060e8c220430f8d620c3a876c84b0ee51e664258798a1d702e406181d6a1d3101471d50e781ce01da872c8250e55438e1fb90e18bfa1a8a86fc2f3061d437635385ed21b71b4c404884510a907ae0f581ed0d454366032848307e9435e2428440a1ab039c0d681d4a1a7123406350d1820a138a867c1b10b55433607381dd80be01da0ecc1dd016a0762364c6ad0d91432e35686c6a193170c863c47f097d43163638620a187017c074825900f1430602f825d00f142fe2418438a17b11f485dc06507360fda85cc05f01d601da85bc47d07e942d634c86d6a167157c858c6d30fca42be42e884e850b0af414250ad83de0a02855c841100f214c40350a98d9a0a74369876f105a215a853c6cd083a1592852c6a10d32048c18850a38c1a426a850c10f02d9427e34e860f058208b284ec4d509ae00aa84dc1ef057208d284cc6cd0af6132c2af50978a6e127484a46c38d4a1b0a677c49f094633ba84ac3dd0825) (ReplayFast.packedGroup 6 0x478a394cebd0a3e3ada383c2a91bc648846cd449581060aa47f38e011f263a641a180d502f200bc147872884ef09dc7b88e9f22a63bd40bd8fe71c1e090406a805b0342020c01882a922d21be437d86fd1096213441e87110e0e1ddc058808f059e110c236865f092a49c48134277a2a60aa404282771da63db46ea8e7d03ca0a3c13a8767107a1bf43724277810a454c15481a1068609dc0f2827b0ece20f43ab52279b5a05ec6cd4277810a3a64777828f01f205ec13b873702a5454e0d6871780c2454a19ac719066a1c4e7b98fed202a020c1a182af03ca1c4a1ecc08301f205dc0a943358e3202441ec8f711fce383c04181a100b6090419a8f9522821c5c77a52058b6a104491447658bc200aa38bc0ff009601840a08145037640ac06180b501aa0aa438b81c5038216cc2d88175204e40a49028765006a407238bc0d505521d143a3883d104a1bf438b877900d249441678035204e197c80e919d88ba12ea8a0c0d502ee47cc8b4476f8c7e1b5a19ac1ad1fce01840a08019241206b4030814101fe3bd4018810b0032051c070824101aa016c0d080831ace0aa43b2902909f645a437f831b104a25544ad878b03a20cd429f89608ecb035428f851d204640ac23c80b10e22212c04d86f900da101c201902708ba4072399c82d0edd0f6638c809107b21cca389c27b0ece20f43894733a44e021415480611c023db47c980d503420d0c8a08eef01fe050405a919d109a1ccc3b2827b234e003c926519d8f360dc28a0c1770eb71dcc0e043d98e3202441ec926e8eaf0aa4389c75b00b60c6c93491408dcb03548b443d983ca06b404282a900c205040a380250032009c07a810901fe49fc6a68dd51da6035412080310dca0f6413a83110516085c7b546e583ca016c04281a91f0e148c28e8f7d1f0a102403686f910961d5c3b1914106d609ea1ecc1e500b602143b38765107a213437286fd0eb61c4c00a806d233a02c41ec85ef08da0fdc7be527f81c2439c93ec175012d49be38c80911c023db40d68061028203fc777824b006203d400c83430342035402b8085241205d40a98735107a1bf4034520981c2025a38cc7191ee648247f6526b80c206b40a05209a02a1e76157808303ca0d0c13d8765109a1e6c0d0831b24111c66048879d0e32489e1c3831b12a94886067828f02f21daa901c0f501fe439c8f4d1e902f205dc73051e99d1605ec770476b810a0d0c13d876b0fea1c3487380030119479e154918aa3c71d9c41e875b00b60aa4913518b81b20b22876d0ed04e945ee18d926aa1cf02140d0834323ce054a3cec2a91fce3db404281a106861c647c980d900ee3a64147817904ee1dac3fa870d0e7249fa3b9c0850e8e1d0c412884d0ed21ccc910475fa3161d9238cc061035a050400c87188e53478c13b471980c2439a048c79d01223fd4819901b1e6a3dd407d819f054e016c18f823f22f502460488f731fda4054798808306860abc0f2827b0ece20f4394813681230aa48e3927d24063dc47958e9f0106068407d8323019e02447dd83df1f2a05e40d0813723d207021efc04721990246067805b00be078411c82990072088c3af87570fea212c38c86eb0e1a1cb43b980b1002a024409f82cd07220f7c24a8503204642dc8135203855202140f2920324de3c6a93fc08d0006054a901c1e5010a016c154832324fe0c8c0f2808500b60aa41a1920304f549fe73e828f04ea480e9018766a4fb0aa47f38f6d1e4a3a6404281a1068603ec14782770ed61fd439c815302f205ec7c9927ba3263bba93cd02d04ba083a901c83d0eb6480a937c34304f61d9c41e875b00b60aa49339203847e450209bc1a100b60c8c09b479d8f3a49bc7ba407181aa01a401a904d00e2026c22e90550dce101c208905920a2415c03284890a36480a932c029042d480e034803524064132373d2510b661b9a3ced2651fda3f9c7008f6d1e4a499c3ce51a7810a09ec0f191a71f691e760d08057055204dc394883d0f3a4822932d26724c949d62e284bea4cb0abc93a8dd51ee63c6c06a824124c949d61578083034249d41a181e504f61d94426879b241149d693a9014a4ef06c42e081d687fb01941fe5275855e06847958e0f241f09049075273a3061e728f3c27b0e6f479c39b527181de12ea3d0c7f50f4149ae157805b034248249359140a4d308fc934526f9fea40cc7118f35054e0354120926d833e454618f9150a4d71d6c41e879ca4d3090c70c526786360c747925265834a45423e3c7a30f8d498e382873190961cc2930c02700320f4a92fc1010055497602390c2a4b706b40635259891a48aa92bc1e7042546e68dc827aa4ab012485c52538aba42ba928c0dd08e602c2927c717016149360ba8152a3fb016c8fe524b81e211f4063524981e2491e23f80c699d3143c674407984be01e2922c043219901fe024825f00fd1c8e4128722a487170429452418f5a1be23d7d1630f5d48fe0ba81d4a3bb018c8ee523da3d2071291dc05700e145fe8bf80b0a4730aac8a052378b66071291ac0f124651f0e42687c2a4670ac406352318486015c058871110961be40368005043148be07681d6a45b015c91651818162460409c522d80d6001c1f2522b80c60acc063522980e246cc0e252238342020c911522786364502912c32322a1488e07d8323235d)) (q (ReplayFast.packedGroup 6 0x1c043e087470ef6071424d82cea33b015c06c82a522b2070423687450e921dec167865f233a4a068d8923aa33b0134800919ca4ff015c06c82a5010a01a43ab86f90dfe1c040ba87c10e8e1dec04b81c5059e039424d9006a2e70a9404282c921d21ddc0029172a4f3065c0bb80310ead402622e809aa00310442039009200249c627b926f87360f4a8ced00701ca4672932c1e30066487e13a921f00d149462c08f9301b2471c871ce9902f20a3c152808521c6001487451e18072078c04691e104e949360c686eca47305d43765229810a0a2c9144581854a160474c828f019e48e4911823701ce4624777817b006e023438291b704ea078c7da924b808e459291cce99019e0a3c91c8fb524963bbc0bd8037011a1c248d883df00d23802925ce992326380401780cf051e0a9416491730eed48e6067828f010a48a60f190e8a447092c7005221a42e1b5a90ec3a1073e1a8a90bc04d08c2026a908c6d7009a026c31f89949e4b013404d86410c7e27fa6b1c069229e437a2c0d1c71c02092c8e38e0100e248449028fb50062035403486fb229603e402681af241205d408b82ff0b023c940a080251abf013410b45818062035403486fb229603e408b830702321be4398872700ae358c6af82a5010a067c09c87c102aa13142c090b2a42347b4902d1771ddd47ce1618382a3db0a9414591e5807a478e0f1830904ea081c3a78766a3bb05ec8c651d5854e08e406780390532438a8e9d1430e0201a28ddc0ef097146963e68838a337011c0ee5195a36a4502058c0d504821b940348ef5005a02c28c8c2ff24f1463607c884ca2ff1da43cf836ca2e746c403446e781ba1b9a8abc0d922ad1b8e0d186e2a2d7015c90250e9854a43b23b5c2ad0ed5439e00e9264a1c702048c6421980b6086242ec05b22fd1ed606687b48f5313343d4485b80ca438a42cc04503b9215e04291d48dbf017436f4853833245ca426c2ad21cd09ce042827290970abc911484588ee465203cc06500f120f6032924a9077066490b483583324642416c4712439209615591a4903f1044874406d80ae01b2034c05700d101be02b806e80d7015c035462b8d9618aa314c6cb0c51189e36586268ac71b342b1455f8d9a157a2f5c6a70bd5054e04181528447016c1114279810a09e213ac08504e90556041815482b7020c0ad43e780ba0f9a046c08101191086043842087cb01741f243eb80ba0faa1f4c05d07d1055e0418156844f016c113422b80b608aa112c05b044908a602d8228827f016409f413980b204e209dc059027504f602c813c883f021c20f4423810e108a047c081011d2066250844c86171aac18544ef8d5213ba276c6a909d913ae35484ea84f7021413d4425810e10921a3c6cf068d159636685648ac31b342b0434b8d9e0d2a1a4c6cf069113a635484e882b3020c0ac45ed8d4e17b22f3c6a70bcd17a635385e880eb018403a4815908a20d2404c84510291f8e42287e28f7721143dd4803908a20223e4c8530f911e2641e87888e9f20f43a74721907a1c823e0c84b24211b7642586dc8f4b212c3e047978f4a1e5a3c1c7a50f051dc63d287708e7f1e9439f4801900620023f6c8030fd91f7640187dc8f9b200c3e647bf90061efa1ccc82d0731205e416881e902320b440b47cb905a1f2a3dec82d0f79202e416880a8ddf217437747f790ba20623fac85d10211e8e3d187f68fa71e8c3e947ab8f461eaa3c6c7f50f191d4e3fa87528fe720943f9478b904a1e2a3a3c8250e8d1b8642686e08e9b21343a646d390b61b4a41cc8590da520de42b86d28d2b20ec34a483190721a523d3c8370d291bbe418869487331e9c1cc40158dde0052375c6eb00291ba637480148dc31b8400a46dd8dba00523abc0d300ae1d5a8b4c34303420ab41b6514180b648e286fc0fb00b245aa1ecc19707b1436606f90c980864592860c47d23b942de03191d2a1471b348f6509b80aa4302828c065216d40ce07790c886271ac4189476380c6428a116c063045908d603182348463018c118422f80c608ba119c063046513ee35784fa87ef01941fb414180c205020a3c061028d01f602f807c828b01840a2414380c2050a280c6af0a0113f635784fc89f31abc27c44ff8d5e13fa188c6b106210c5635883148d8b1ab436243f980ca0fe21fdc06507f50fd603283f48e331ac486f47118746436237ec0eb231d16c602490cc892b018c84d4277808602c60c492088123117c36b4077858646fa038c09104ee3fd48198f7520360a9c04181e5092a3e6406c80711d5e0a3c11f90ec80e340cc24a8f991eea065c04180771c461c7c77e80ff00960904153805b00c205040a280b5037641648dd817501b201c437c86fd109620f438887450162070c23c85b10e311c7e0cb91408e33415c28f9050892b406c0f28f75010640cc15391531dfa125475780cf051e00dc0bd91e48e270464383c4c9215d12568a98efd1eea0cd471180312066035407c81ad2036079404182a700c205040128019241205d48b486f90df6212c42687630e3e09d408b828b05fe085c7e6433581c2466a13bc0910e320cd438982a904ee12547b68dd51cfa3dc47b2824101020a3c0f282750ebe479a24ac1a1092a016c3838e0f1d3e3e5406a8241005e05e43abd1f300d11c1e04182a90686079413d87070482) (q (ReplayFast.packedGroup 6 0x2c60d782a7047e383c9368f2b00c2038405881a32056434e16190d2a1170bfc95446e18106016c016804b009a013c0348ef51f76407437d80f903c20c248a5874d0dc2046c1db820881630384153823f24da3cac03081af0106016c05886f925161f0213bc3e31ee209dc74f90cd20f700b402280471dea3eec07c817b053241a61848709811a045c390870884ef039c2c083e3047e3dc415380430dce09dc0cf849884ef09dc77a80f9008641a411181e11f7601ec12e902ca0d3039c3ae90e5228a1262373c04301ce0c7c24cd1991e550f8e2c081e507c60a3c0678085047e43a21f1c58107c639f403884990dcd3d3e90a84a4893312646a3c19d0dcb1b647c3449981b208fc9148f6b009a02146a38dd50dca3b4c24c80e51f06487c8b5806924763e1401a84071ef249c47be46e581b20a9c02d80310dca1d5c37c86ff0e0205d43e087470ef6025c0e282cf01ca126c7c14d4783ca0a9c02d805f01be1bb40ba915922ae11b418f8f1b03724672373c3e31cfa3d948bb83e31cfa3d942c0823f00e249146ea92651ed601340d78ed30dca1be48b39141063e47b478d43e38b0201c41f186e7047e4a540dc8197037e351c6b9c71723d1351e06c81bf054e07043a082c3071e4a92373c3e30b0201c48e392c70482065c06c8d4700964a0c24c80b5017203946b9916b243e1b9c034923b006a101c7a380ff1e9e050c8fb851f20f93d3e834908b20f60e6c95f4f479e7a3d1c9388f4e9ae71c5c7a644998096090406c82a700b6025c04d817522b207043ab846d0e8a1d2401a91b1236a1dec91d9179059e0f6c2f784992596117422f8d730dad4b2e83390bb20f146ce20885b5247646cc0e1528384824a1290fc0d9010a0a9c02d92829e1f12241fa4d47848249940cb80d9010a0a9c02d92850e3e3b1c7768061009a487c0728f0b22d63c343738f0f2506351a373c085054e016c373521f812e026c0ba91590eae487c01a845d1e014b1e11f8197250a370c03081b9258e05dc38b8daca5934a5c8a052c780b6456423682c3018e1b640728e3f08e638f2962d18325870c7c86f51e185264782960c44b011d16067b685811fcd4afe29183f48ceb19d436b4f07a54a1be26a3c0c9017248ec6a384071e0e4af61cd851b07e94aee1cd83cea57300a41e852b38f821c6c37c87b725654ade208923aa56b07ac10952b380da001c1f252b18d5a1b5a957c50f027d4ab608e820b005547ee2bf857d027247ec0aa52ab8a0616aa90fc46d1e1611cc78781bd23391c8e23987138db238fa374c7230dd10f8e2c0823f07c51c1e74986fd1d810f8e2c081e5054a0f8c06a87070e26487c745472980d248ec01792951d7603fc20884070e52050a952c1e5236e4a3e13d8d5786720e0a389c70707c616046ab8712a43f0a3c017921e9aaf07946ab9289a2a64a52876c4f707a538ce2f7839108da0f842398eb71d7e148c1fe471387c61c1c3894d5781aa0a94042828f21d91c4e0388581035e03540f2808521d24a3c14792950282006494447078e0e16040388e330e25354e0dc81408e6f054c39b827a8e271c1c1f192651f2201346ab8d5301aa16040f2805b054a02140388ee101f21b9401886f90df6459c8db86dd2296088c8bc827504f6176435d828d068a4a9438952a982824a9e0128216a54b05d40a580970f820394951cfa708e64a8636c8fa88e0f0f8c2c0870700e145ce0f582169ab346c4036470d891642ea383c0e10e1a45dc38391430e021b946a38d3f24411c1e02680e1035e356404b817522ee0a343834d4781aa1b9403480351e011c1e0f282a504460c5c8bc86bb250a016c04291730df21bec8db914b04f61b3c8f68ec71a8e03e401886dd0232176438351738dca47b47634d5981aa45ca386d26501c206bc03382611ab2244c8bb870d028200643b7809aa4cb0354152828b24c94a7e8ca8766a53316b40ed51eda51205021f1c58107c6032406792991d16366c8f6804723324a528f6c0cf1d264a548f691531cc14a661f180c92532451c6f1529981ba03242c091971a5a38f494c929d809a4a6e048809aa5334a646d6928da2a64a3294cd1ed1be14a4622f809aa38b4a149434f25a50a3d32386d2851e4647b476346eb819207721f1c58103ca0a940388f2507c63a2c147827523f21c343758e33a50a3c7c412c1b90e2d1bae74591e9238a3b821f1c1e500b60a9404292911b360a3c41282750bde1d9c8fc91830e1a4a648a98dc3033e03ec09c91cd0a060f8c2368e3307fa0e441cd86eb007638a294ccd9b244e47146d652978eba1e2c197529181ce466c9485295a50a39ba949c48b018d4a460f2928f810a48a4874828f1d25471601b808c9e4b3c940259177238a378a946d2851b853c96792924d1bc54a2e236919ca4234a1478f4f25a48a36b48f68df1242234b40708f250dad48466d691ed1be2484402680e1012e026c69681d10dae117c31f8e3d13da128c4d45209809a4822908cd2d01c24842944c02502120c4410b52879a9202447a65285863e488e8a0872b21bd467616180c68b0316048ce9222a4ff1f942af52518e4e437a8cec245201643c47da50e38fca15f42af45818b023e4c06c92511c02438c02b80d9032e0a9404292291f6a013493c8eef24fe00d47fd919d02ea025c0729007200248ec941c6f90dfe) (ReplayFast.packedGroup 6 0x12ea172c0711eda3f9c0588e0107c63a643ad879b056a032c01780ed070a06bc7fa9029015e0b9437d870323561f4c046829305c63ed432f8673200e3fec254502980e23f9c05883e31d3240a43ad4ff5870a03b47b68e010f360ad4065802f1dde03e481480ab1fea0b96034823705ca19c480550299eda38041c280ed0f360ad406591e120523ed2254d29909513fd637c86fb0e6246ac0a9826f0119358611b82dc8f3705d40bc8f930f3303b47b9475b816238041f18e9901963f9c7b68ff5055a0d0c3cc879b0eb63e4a3cdc0b11c023f9c7fa82ad07c63a64065879923c23ed40178f6d10ae1be40358f31046e1c14047879b1dde3fec80384430342015c0418d6100e241a4236924f0e6b1e7c39a506981da12ec800c6790dad3fee028840d20023fea3cdc8570e3a03e48ee81170232077c17f83b9041e01547fd47999eda3f9c0588e0107c63a64065802f0f3201a41248fb51eda3a640bd8eef00a208dc0bc8f931fce3fd41a182ad0e6a1e6c8d1827b03be084a3ccc1791f2605ec7778ff50df21e6439a5029a2ae0b7239ad16922a6499a1f1c0b11c02358403880e307c608dc39a82b504923ed402690288e6b3db47f390691f263fd439a80b11c02034c83d50698e6a0f8c11b807101c602c47008fe71eda41a40c48eef0062422c7fa82b5070a0b72845c0f910ae213438e81df03c6045c7da82ff21911cd61f18071016238040ba8734a0d302c470083e300e21cd68ed82491f690f8e03880e3016238047b68d6107c63e4c39a9069006600d47da92211ff541a60cb87569e63215c37c806900060014426485786860ab439891b72116003c13d473581c605d40bb91391ddd0f8e03880e3016238047f38f6d1ac241a439a8ff5056a0e143a48fb500660f8c06b900705ba0b8c33d82668e930e1415a80e3009a3cc21f1c0690df6452c42b81891dde03e41f147359c021d240c48eef01f200c4426908b03be078c39a8fb50e42013408b82ff041e455e12d900aa1930134107508b868606840a9506980e2038c0588fe71eda05d43a48ff51ee70e1442bc1af03a91d2670091db1f6a00cc07182ad0686469c3b391b100de48148d387670e9e00cc0f180f90612215c10483b1012e013c7fd40b180e23f9c05890691d323db47b98f93032e05e43a480cd0e1700e4149808d0e161d1c0e0507b855a0d0c3ad4f739d3208dc0748fe723123bbc07c817b20f63fd415a838505ca3dcc8e08fb49ee73dcc80580d10cf6401a83dc17b006e03e41a181a123ba054c0ef81e30e6a3ed43908047022e0bfc1075069816208dc03880e9219141061bb80c681633f9c058906900e23e4c74c80cd1eda05e4074925d1f6a478482088591ddd41a619a8070a08b0ad40de9248a083078c07c803d0612160438e87250e621d4c1ec826f040d40de02182b501d20964814c2e1202b386404d4fed837a434a7e2c12d0266040c187475b832e1d6a7cbc0e903b909e61c983e4816301c47f380b1066a09e474c4d69806e35a27b9c037052641a213cc1af070a0ad4074925d03aa3ed40ba8039052609e405291e31dde462412f900a84f30a4c01c81e3011a1c148db8d5704f13cc604d8ef985c6386632086d6866b03a48a340b19fce3db40388ff501623a6419a8749a4ba3ed219ac1e323ba49ea058cfe71eda3fd4038925d1f6a48140f180f924722132038c0b11ee640547f68071066a386493492851e621d247cb81b924f21c5c77c4ea781fe050a3a4d015250a3cc43a480c901ae01dc820474983ca020c155805b0e923a9c01780690df21bec8db91ab229609d414991531f8a3be407c817b0dba0464047839109ca110c1d99037201301541e7474983720184155805b01c21d2486990428e93038404181a325161f0437c8069006245dc77c46e7806201a203bc1b900c201da19ac0b1066a3e5c80a86e7019203348a38ea68dcf3fb47b98f970556471c75381790dce47847e2807b04ba411219ac0b11fda039c19a82370476492c7e2433581ce02c480a8fed05561d2419a8ea701a2410492a90370076464c0ee8ef9008e3f146b4c29323c51d2605890151fda3dcc07382ab066a3a9c0ee86e7808a011c77c8fc502f6478219ac0b1202a3fb47b99285066a3cc22c0c03d07c70c2408b429ba43a0f4a058c58107c608fc7b8807101623e540cb829b1c1e1b9c74f871f805e05e43ab46e780b60a9c041823f01b2065c9368f2b0e3e3bd43a490270dc21b9a3a4c0ff22d640a48fb902b08e647fa373c0e5093205d43ab80352012407224cc0e5012d0a6e7ca8f71032e036411f82a706d212649618f2b03721b9c83d8179038247543a28fbb0f120a6c8ab832f03be464214dcf711f2a0364153823f09324b0c795819702f207043a191630e921dec164829b062e3dc47ca8179032e35946b4814101ea054c37bc6f7068d1b9e8e38e9e8933065c06c87270e8207040ba81790dda3a7a058c58107c608fc7b882a70162032406e80cf01aa409c74f8e0f00861b9c24c90df0e5a450c11181e104ef3eec37e902c816301c42c083e31ee209dc058908b1d3d43a61cd83f4a11708fc70782a724da3cac0d7908b00320502845c2a7047e383c9368f2b035e383c01780690df6452c0a0915301ea3bd40bd81170612422c7dd40b187c616047b88277016201c21ccc3990f4d)))) (q (q (ReplayFast.packedGroup 6 0x16c24886e522ee1b8a372c04d0136244c31f91050c751b8e18a917b1dfa45b47e64491810a0b448bb80c708da47348cf91f9236209ec034834300623bf21ecc2ab03ca124479a83431e6209ec0ba87672362482c0348f23005e0f62248c2ab24d90f668ed8e6e86e335bc0258097013605d43ab86d7006a118482640fd816201c407e83d91baa0dc478d80e9056a124437182dd06e23c6c24886e301d20ad415582590dca351c7b246e59ed606e402f90d502ea478473e8189018e3b4c18a83090caa2532371c1b901d2017c1c28f65033a434c7c3449181d206e402f82b50f6a06e4074805f056a0e147b2849100ea3b4c697817502fa1bb473e4491870a3d9407481b900be0ad415581e5010a016c12c8f6b018e34bc236817523ea1bb48d18e7d052609d21b8c49106e115fe18f9144892308ec14a437186e2069c372437181d2017c15a82ab010a016c1b884911eca0c7c8a0875d228643943a391cd027a070c2bf8f87037a34ba248c49101d2017c15a81af0f6912461c28f6503820c7c8ca874486e303a415a81750dda39f424886e3035e3d940be8ed3008a0dc2371c49101d2017c15a87b486e30c7c1b8876b1ed512460ba86ed1cfa03a41c28f6502fa0c7c3a18ed287b30f6407480e301da03c46cd8de31c7a05e40cb82ab010a016c0e087410e461f021ecc4910e26378c0cb86e31b8606e403082b507b2366c0bc8d2e87b3065c1ec8d2e8e2712446b981a30e2535ce15a838509221b8c6e181b900c21ed63b9846d018d1e761c281b9247d1b8e15a9285046e1e7472044918556124479286e30f6a478492e8f91032e06e402f82b51a5e3e423dac1b9011235ca371cf250556021402d8d2b1f2647847f381bd0dc63c7c7918f511ea6426c37e8f3d1e9a00ec22584730f691b8e92e80fb055602147c88fe125861b8c8fd872722b53f9e7928f9300be34ac15a82ab010a016c063846d0f821d047f381c11e3d3fee9428f229f2702240bc91e91e3e01147c94f2585560e140d78f2521aa076c0ba91e124ba017c15a80c708da16643b981a31fc13db69618ec69e4b06bc1c282b5055648fc8f087051e461dae12c82dc89231dac792876b1eda3a2c0cb81b900be0ad42488d2e9edb06e4376871703193c967929295047649747494f259a563c941ec8ffb1a9240dc7b64ffb9ff6017c15a82ab010a3f9c0de90070dc603ec8fd81c3258a1d12803cd7f047640dc7f04ffb9aaa40dc7fac23b1f213f9e155808500b6031c23692c5233d3db611d8f229e4b34ac02f82b50556021402d83d9250a3c7c6979155037a3d4406184731e4a19cc94384ba9a5f0aac042805b018e11b48aa4d2b832e067c78f476b8ed60e1415a8857835e0e0c935810906b11dce15581e5010a016c8e691f9251d1dae0d78385056a0aac7b981750e0a39bc6a481890e923b1c79180f90b024a9438e4705835e0e1415a82ab03ca067c07d81579aae1cda07ec0b105560794042805b00e203f407480e301da03c46ea8e231bc6366c1f18e3d068605e43b9873704f6215c0e1800323461c148fa8493011d03f6058807101fa3dd40ab8dd48e87011414a83718556079414982750ece46d47b6914082af0aac0ab8175228e39f48f08295a4ba3daa0abc2ab03ca1bb473e925d1ed60a4c11d827506364a7a07ec0b105560794042805b00e20dc43a183e30e9e3f9c6958d2f1c46378c1a1884d0ed61dcc13d80fd052a070c3b491a322de47d442790e302ad3f9e15591e11fce0aac8f0925d20f63e423a7c089055607940ba817923d2378c7cc8045068609ec3b391830e9e04dc78f920300ea497409582371f220bfc01c8293040d1d0e0f287350e86388c8ee91fd1b5a454c6e14743855647843a18fe7a4ba3f3271fc2b70f3b19c41704743855607941a1884d23ba47f413d80f50ece46d493584a88e6b022415581e502f615f47119227068609ec39a87688afb1e7477e9189046e4a148a98f3489533b1c8c4823724ce45021b8c0b105560794042805b00e20dc425483e30e86388c6f1834323fa1dcc13d8dc303861da48d1806122de47d40ab846d0afa38fc0dd8e99856e031a3a1d1471d5e41ec74544a986e202c415581e50952388c1a1884d04f603e43b487351b5912a61b880b103ca12a4757884d23fa03d49358e6e8953017c1b880b10556021402d8071008612a43a181890f363bf474c8fe71e6a06b4063846d233e068c24690589fcf4a147dac23721b13e4e9428f6d846e459274cc0f90e4216048618fcc8f370aac0f2834304f61d9c8da8e9900f50dc605882ab03ca1e6c1f18f6d1c460d0c13d87690f3e0dc27b6d14709213bbe0f282ab04ea1d9c8da8e99846e1f4e18d91408f3712a40ba80b105560794042805b0e86388c1a181a104f61d9c8d1918323ea04dc2368dc30eb7018492d474381620aac0f2808500b6017c3768eaf0686068413d87672346460c8fa813708da496c73744a9856e01c2248c85923d10f8e0d081971f310f660ba86ed012e378c02581771b590b961a181a1063645fc13d426f873618041fb40b19fce01c47b680b11c020f8c74c875b05ca3e4c0cb879b056a032c017805701061d5c0e082370e8a1d0c3a38249236246ac8b1900b1f6a01ac046808f0922493c13783d90ce23bbc1708ffb01e2401a248c44308da124480380f10cf6) (ReplayFast.packedGroup 6 0x1a47dd8035244240720e1c1970df21bfc39387472586070c7958061037201dc86990270b6640aa0accf7102ea046474f81790f323e5208cc24309263dc2046c24306d23dc416280f9006201a437c86fb0e6246ac8a584bd0296045c08c83070606132474f808d053a1db48d687e5068e054c0ac81a3098e157a264cf71048600c403486fb229612f40a58fbb1ace1d2493c8f94897b090c0ba817b1d3e124e07186e1012d0cf60a880fd1ee235940588071058a406c15781a104860c6c93683171e563eec816825b09260abc121831b062e3eec0d08d65058a03e401880690df21bec39891672356088c0ef84bd1d3e05ec19e44bd848600c403486fb229603e437091db041e05d417f811689273bd42498e9f005e01a437c86fb0e62459c8d58223001e12f419ec08d02a6055419e90a8897b05e48a98f9489270abc121831b062e3eec8ed917702ea3e543ab81c1000a1d148da8222862f0784905914d0445054607e80b100e20c5c15a8e0f01d2054424982dd1ee23a7c24980e9070a3e540cb817903821d14390918325863cac03a925d1dea052c7dd449384be40b219ac48b07ed0c5e03880fd1c1e02c418b823b02990c5e07e901b00e2383c058814d06360abc0f082230eba1e2c074832f0612216477a4151866a383a0a6d25d1f75052e07c858081fb02c403880fd062e052c0a68e7d048605421b8c0f1241905460178d4f1a960da415581e500d21be48b391b7228209ec13a835f05de1e3a0a6c24301c6052c6a6814d02a21be490580691ed600d49108f7882a3065407182b50556459c9529141070a0c7c7b28f1b033a0f8c2468f86829b038c6a682b5029a1be43a0920b1ed61d248ed84bd1ec90536155808500b6459c3e0914108da0c7c1f18f1a8297090c0a681a3032e4a840a5814d0346065415a82ab070a4a9437c8069005e00c494a8ebf1cc201848228728829705340cf81a3032a0ad4155814b02a20e1495286f900d248ec016803500620f840308493208a0dac1b891de89273f846bf874887c33fec6a4874886e3038c15a840708220dc41f183e10e92096c6c043e19fc212247ec43719e8e3b1a1b5cfdf1afa1d220a8c0e30346065c0ca8d2b1f520184869414b81c6068c0cb8195056a0aac0f2920b0df21bec8db92a5229609ec1c2814b02a234ac7d4858107c6169c7538ee0829b090c1b582ab010a016c26483e1016a03c4249814d005e00c47458ebb1cc245ac07f8ebd23ee1ca475f86f908e61f020a6c1e505560dc413d808500b601a437c86ff22ce1f043a3917925461c7c0e08ebb029a38cc36e43e185560ad4042805b07c21be43e0846d07c6124e15592950e3e124a1f0c06907c200bc69d8ec104b60b8433b86d689930dac15a82ab01da0e140d792a50ee61be42368069005e0f8c94a43e1a41601a40178e9286d70dac12182b501c60aac02d808507c21be43e0846d07c61bfc3a387270926132493c8f6c8993038c0258097097b05d40e04493a4da3c7a1f1c0610372031a1f0c2432416038c15a8069005a00d41f183e101360b8432086d70d6208421f1c0e307c6096c8358d8124410f8e07182b507c33fec7c88061037249f4697436b856a0aac1c281af1e0e06bc1c280e3056a482c1b580690ee600c423680c700c23fec3a491db031234fa1b5c23723bd0c5e07e831700e202c41b58f75048639f401780690df2459c3e9436b9eea0f84121819b1eca0dac37c920b00d23dac01891db03123b4a1b5c2ab03ca459c8db914106d609ea1f0cf7507c23d9412180e3063645043ae91430e8e1c040e0806902ea00b404b43e19eea090c18d914122861c04034803122ee3b4a1ecc5950db50c5e07e80b10556021402d8071062e038c07680f107c60f647578f9920aa00bc0bc8243250a49e48d980691e6a3bf482b86f901fe47dc3e0847320b10f6e017840d089601ac8f7808e87b30f8c15581e5068609ec1218370862f03f40588243062d0ece74991dd1dd90e660dd8140862f03f405882ab03ca021402d807107b20c5c0d083e307323abc01780690df21bec8db91ab229609ec13a814b02a20a4c8a9808f0dba3f3477e84430722046427283b3201241321ccc1a11ae235b41f182ab03ca021402d82c5011245dc77e80f9006201a437c86fb22ce46dc36e914b228245e413d82750bb21aec1a283410296046426486ef0eda1604150431780e202c407e83d905560794042805b062e0dc413d86cf06860d146b68eaf005e01a437c86fb0dfe459c3e091ab22961d1c8a0917908da1aec1cc8efd22a63e640bc808f0386110c2d6849320aa19cc25e43998e620e621b8c2ab010a016c3b391a3236246d48fa8069247645e42368035005e0f6c2f78eb121763ada18bc071016203f41ec831707c235bc1b88f9924f23bf402586e381360adc77c44918c7e18ea1b8c0610556021402d81ad22ee3bf401880690df21f042368e98862f0c5c1b8917b1d5e1c7c7cc437187c23e6493c83711df90f8615581e5010a016c1a18f3104f605d43b391a323b646c48da91f5241601a491d917908da00d41ed85ef1fa242ec7ec431785560794042805b092245ec6b68d711d5e00bc03486f90df61cc48b387c12356452c8a091790d760c5c8a98efd073303e40bd86dd02aa023c08c85d907c213341d98398892306b403082ab03ca)) (q (ReplayFast.packedGroup 6 0x3ce236ec0d70196035475445e387ce1766920806c86db0aa41b64581806a100c1f3857da48201aa266c2b70ce61326240865c897b041c93544a98b3a124e26c856e87c306cc083816a8767096c90043b1863a45121b8c10d05e605aa03fc0e900fd0dae0d2832322890cf608081ab030605aa16ec21104260bd4188429582d605bc087856e84ef0b8406284ba8387014c87641578bc61d920a9c15308e611e483c4153a11211c483e41518c0e1a8a0a6c5e50d45052e291814281fb16542e340b1874e0e94351408d8f6e0f9203ac085055a457a038c085055a0d0c8dc404781d2216201ec0710162023406480a5007a359c0238e0f01a6035c0658f95204e3a7c07e8d6700ea4a747dd407580ea0ad41c2902d0cf60b8a03ac23d03c23bd480d830906364a5c1114047807a02340238f9501b6409c0668e9f1ace0324021929a808f464c058808d007a011c74f80d1204e05447b880a300e23bd40bd8075056a0e140d7814d01f2052c38e87311aae054a0a8c23b04ed01d601e8f71008e3a7c77a808d014a02c4038901b02f60c6c03a4047a32601c404680c9007a011a03ad25d1f7607840a5822322ce1c72023cef50086359c36b925d1f760c5404d83090c7e253201ec08d014a03240588071007a034c06b80cb008e35347b28f831cfa01d476980fd80964a6a03ac243006201d415a8385035e20f49528f7d0df201bc20184091f123de47c2867b08ba171425b40759eea0c6c6a692c906124a747b54047811a00f406580d30146029406480b100e2011c745807504864a22050c7f30b0d0246121914080eb398407c80751d5e06bc1c282b503ca3dcc0ba815680eb090c2494047811a00f406b80d3019202c403880470096090c03a80911aaa4a6c7d34091809606240e191c5013101d6023808d007a034c05881e5014a45dc0a88f98808f023401e80b100e2011c12180d701a6032403a8fa700ee484203ac2b501ae079405280c9070a06bc95286f90e3a1d2c03a803100de024405081d502ea1c1403b83e081430ad40d780a5070a4a9407c871d014205d42c040a1835e0e1406481d4812303e41b5814b061205d408d8209077a025c027906680eb3c2c94280771d8d011e01e80b10486023401e80d70142029406480b1008e01d407c84930062079402d80fd009a013c7e6904d061202440ba82950b0102466b7809101390a5638e872522961b743a986fb04120ec403740fda52235bc36b407583ca054477e404783ca054482a403d811a02940588071007a375407e8f75056a01d473e80d1019a3e0c7b28385052a011c8c98ed2852b08dc1b88f8880eb03f47ba8d4d0192010c14a80751eca036c94d8f82852b03f47ba80c9249a353402183850dc503f607e91971cfa03347b2918924ba3dac1498eee81fb029476991971cfa03447c1804704763dac37e8f88808f35a414a403d811a02c40388047056a00f416e833d1b3603440668e3d1bc60e1407e803d05ba0cf46cd80cd251a378a19ec0450dd50b9626884f885bb00f415a80c9076634b417282dd047638f46f880db0e92378a172cd2d009603249428dc30386378c06d929b1c79070e0dc83850312075203ac1891ee500f615a81e50146029403a803d1b5a489c6cd80f9019a1cdc6f18339070a06bc1c140fd846e0dc4720403d83ca028405180a500b6070c8f480fd01f21cdc367834506820b9492e833d019a34e4749803d02961c7439891670dba05548a09179099a1aec2ec90ae867b3a2c6b48f9085cb0b9419e80cd04761c1a19ec23b1f221bf47d542e585ca033406d8eba85cb3a2c0688fa683870e140e1819121a9070e1c282b5019235840d78385014a032494a923f0e0a3b1c6b4925d1e4501d615a80a5019201d46d681c31bc6036c71e82dd250a01dc6e142dd846e480472042598ce60b8a0e1cd2d056a0e140d787491be208ec95292850e3a370c3ce814a80eb0324052924d1f6a3dcc0ba8705070a06bc15a92a50e3a215c1f0814b1d8d011e04680b1008e070c16e825900ea366c0668de285bb011c05881e5011a02941d982e51c4501d60f280a501920d0c13d87670ed246d43cf87d3046e01d493391688387070c023807101620234052833d22a60b7219ec0a52312097c82d811303ca0d0c8fe827b0ece46d48a984a88387011c08980b103ca023405280c900e20cf43a781c305ca3aba0e1c07101620234052804702ea476c1d98df10476070a1d9c0c90096077219ec1750e6a15f46cd833d0385096675780cd1f3103f677080cd1cc1011e05881e500e2023406480a5008e03f412c925d097a0ecc07c884d04763f3225ec4931dfa3abc6b48fcc892707940a8425980861e6c6b78efd013601ec12c8fcd062a0c243b7894c81fb388c8c68dac808f05d407e804723d2476c1d981771fe90ece11d8eec808f03f411b817503ca1cd419e8d9b1d5e01ec11d804707650cf611b91db21b208ec6f842dd83ca388c6e18343026e473c13d40fd85ba07940a880fc85bb070c0ba87350dda45ec75741c383ca388c0a8c34306364a7c13d40fd9dfa05dc7cc408d816201c407e8f7102a20cf4121808d1d3e00bc03486f90e4e4b0c79581c3056a03b41c282e30c960f8a0e1cf9502b3065c38f411985c60b743388266811b05640468ef504863dc46b380e3023206247ca81c32416) (q (ReplayFast.packedGroup 6 0x36367938d8d02f63732793c17d02ee362a2f1c2050bd9004e00980050bc518468658f2700ca018c02f8017004248342a3886d23fe481436292150c22218c8f18879109a219c10a82031f66090c6f7520da41a1b12908c5d30bcd48369068f27242a218c1219210a42b185c8ff886ca4233c9c03280630046005c4368407081a0f4c7fc520d90da3c9c031805f0046005c43891ff0c2e218c1e98879077a37f411f86711c29481643b91ff093a19044374dab80ca36ac77fc407081a3bfa6d5c06500be36a66d583ff1b51480e011801707a547fe43b84a310fd47f626284e88b030e4c2c051fb80ca01842688528a3df18fc32e413f84561cac09f51ed817e02cc25f86410971388611c8e20a3d3005c0108216a387470c0344f5786f20e32793c6c50d5a02fc0598f270cea12fa793c6c510d23d5c36c8f26a3c721ec43683dd10e53fde4348863064e219a79bc4c50a2616dc3f087f89e4f018c793831d063e3fda793c06300c23c9c18d8f369eaf018c03091e3201e0c7c7ab51e3817e02cc81451e184be01f28efc25322ca006c11651dd8dfe1ecc203922c86db066c1b646098c121a8a8e7c2a704311b7e36f8224a38b1a7435081f8a37303440d1817b0ab64b0493181549ab335643e851b3809201ea0aac0f902f605528d5c56902e5469e1bc859f02e546960f9822ca333156c0ad5197833e03ec09f519189b646361d586a2a313040c00d82f50255461621484a8a303074c25885caa2ff063c0c9810102e545b62438635075610ea804c5451f9a3dd48a9900897b31ad435b8bd8a2d71d3c2e5515f906e205c31347958f2a1fb42b0515b902e1faa8acc6e308cd455e0a48348a2ab25244778115138945364308871022a219a8a5c063018d451e48d808b11bd44e642088070bcd44162ea85d719e143b626886a2a1c70ef486cc5d50bcd435626c856f1aae14b2869c3bb0bcd432629e90c3877a34fa854c18f031a012c04d509b885e11a2845c5d30bce1134844c7cd101941f641b87cb08a135562ea8d550c4d41ee17b8121062520668d28818a0f3186c3625069900620a2833c6f10d1a13aa82dc64f046941667fe831f1e7d3ec6790831f1f61415e10085eca0ab0da437b504d893e198281bc5d30d4e42ba816d02d1ce21114736502d888e112479f502b8c5a190a814c66f097d409e2509122a03b0b841c7501b8a9e432a805c5492195402626885950a4d401e1df85e69ff720c47fac7dd09d13f9e16b867c9fc317543144fdf8d4a1b3c3788fd990821b0a7e8c11303213f362a288569f773b640bc8e529f6b1b4c39f81809f5717542f44fa9898e13aa7d3c5d504e210743154fa18f061f7a7ccc02f00d13e562bc85609f2717ec3514f91891e3e2641b8f878de619823c9c8170f253e1641b880b0bcd3e0e1008d6e8ed71dac31446f78d9e0d7c37b4f799ef20cba7bec6cf0ded3de63c687009eef49741c74f758b2a172237ac6f509d539fe0be81771cfd3dce16286649ee3131c3ccc79910a93db66a484e89ed71a9436188411ecb201c378868b0bd13a3e0bd8e8e9ea70ae40f7822e9ea30acc0f3824d045d2a3e027809a95072a3c54183bb14f91bde13886f683eb07d40fb86a29e8f1a8c0fb83589e73079c128822e9e6b03ec7454f319ace1102795c08708ee1f02792c5af0b0d3c8e79185af0b6a3e82791d0730b663e7a78fc1b506a205aa78ec0ed035e031a78dc0ed0362031a78bc48b07f53c1e1588efd83d20a0277cc1af056a0e141c14eef9dde38841218ff29deb039c9254eef847e092c7044eb780c23ada776c4d90f393b862a2871d89a21c72769c5d50bd53b1e02a829a91933b1c45983bd11913b1e1df83b9117d3b0622384451cb93afe3318ebd8de6211a75dc7d9103915f62be83e49d6f019429545d981de038473143e988e2101c2ec83e8874f0e9c30383f69d6301440984eaf8c1a08d2754c2bb018d3a9e07b80fb1c9d3a4e08681729d1701648c04e7d80aa00aa3afc2a505921d7c8f54275854a078c14582749c8308bc00d91649c6706cc711c1070285378e28d8dd589120fea6abc4831aad36b60cc9185027935fe0da835105760e0a6bec35122050b9e071809a85bf0b9c05b82de9ae712ec2e54d71871e41142e74d6f8ba617a26b6c4c50a6213aa6b4c7f51009359e26c8570826704040b5412f826600640974d6589a613e26b0c63d0dad355e1d183f69aab179c401881c9a9f07ec18743d580a60f421e6c3cd003a0f526a6c8370de6199a6a5c0e5013535263ee88389a8f134c27d4d3f8fae201c2f3868f09d134ee26984fe9a730bcc1894d2f85e60c42696c4d109f934ae41b88170c55215e26884fa909b1ac436b47b583a20e2a3d3c42f0add1e760b285708f371fa43ccc7d909d51e3e16b838e8ee71cfc369476d824a13fa3b5c7f7109d1da6269856e8ecf193432580c70e9e1d9625a85ca8ea71934063474f839e0724063474b837e172a3a4c12706251d0e161865c8e6f0bcc1a9473585da0d2a398c1e905051ca609383148e4b0b140df838c8e4715ec85187218fce1fec8eb85b88e3f1754315471d824e13ea389c4870cb91c1e26385648e0b038406346fba20e031a375c5f70dcb20443d346e3887a11041ce846a8dc31b8c0cf86e08dc71b8c78b81a71eed1b8e0d281a103523c72370c1a30342) (ReplayFast.packedGroup 6 0x4e8e3578e18a74321549cfc77f10060c2c9cf85ea87ab134c27c8d47073a0f529cfc3af022613fa9cec4d32737015402884fea6f31a9c9bc4af989962be29ccc6ab178a4e0c55850998a72426255cc20515714e5e32092b0a72b3fd486c535d877a438c7facff5101928569ae8a14a7270d941b18a08a13315ec84c87e90fc6205418c8514a7230efc1de8c96a71f0efc7b6538d8a7a0ef4274538b898e3db29c4c32915694e1e1df8d3ea7070d8c9c15385877a31329c1c20526854e062878e66a6ff0eec5a852e7a5ce4b7a38fc26d0e3d4df671e8e54a6b74d6c406537b86522ab29bcc41922bd4dde17586bb0ddd4dd61948bc2a6e7150c650537185ae0e229b7c54316a14d2e354934b17a13db63548f6ca663024c998536d8652259a9b5c4af0b954da6169838ea6cf12bc2e353658d4e457a9b1c04d013d4d861948bc4a31b0ea48c6535f8c2e1b129aec367152d4ce699c8b3ea6b71f742775359875617929abc48f0b8d4d562ab8524a6a713840b48570a6a31274845534f88f610ea9a6c5350a8232ca6a4cd4909dd4d2e2628798a6930efc8fe53478746120c21d530982ca4c229a2c1ab035e0d5a9a1c6cb0baa46a28afc6cb0baa457a9a0c9e90a862692260c5b909821b0a92fc4f909f60e7492f476d87961db299fc81d1006436299ec0c3028145fe0e8917e842b007410a533b804a05ca99cc32917314cde1948b9ca66b136c0155333877a2d82998c13103214cbe013801d02614cb61d58440a6570da436d52e386522f72695c4ed0d031f74406467f9a5619fc340862b22b61592695c84f1a561f9497153298a7e27b2993c53f0a823322992c0ef097d3aee75d84eaa64746442205321891e19827c2c5d31f094c7e2519128a63b209c3305263898e498a98dc1d7071d4c661579150a62f0504296531589ba1a8a88ec4c70e0e44742745313822a238a988c05507a54c3e1c086daa46748cc1c4473586ba1cd2986c3dd0be943ee1de90faa61714bc8655309a16a15c2983c53d0a6232ca982c6ab022a1e62514c35d06ca28a2981cd2326030ca45f04dad80b236b2695c6cb1a554bfe966881ca5fb0cac49b52fb86520cb447e52ef8d4e4bba97cc53719f54bde29e853118814bd629e853f0a6232d2979c9cd0a7226fa978c35d06ca289a977c6cb0baa34aa976c32917452cde36786cb166d4bae29f853116e94ab629f8950a53308349564075834201d2038c1a100e149b6121926c8453100c11451dd81ae47728a8c24322a1469e0db91a6a1170eec8454f2588e63c921f4c0d707d1483e153920ea43f03ac42c4de5891e37920bfc36102fd477e15991dea42b485490f519983464662876c6af21d93c7615a8f1c876703c41d943b1834a0ec21edc0d107b509ce1568272908b0174422529180aa4a6220fc46f083d48fe0db923e9d5f0b04757527181ca4a4203cc0e900f146ae0db91aa8bff17fc93852e58a8e47ea885c637221542b615c90aca03f409480f84031c214b7696e92e501354ba621e843b09a60e7427f52e7890e10f421d802907521e7414352e58036007414180c508754b8e3478564a5c305942b952df82ca15c43508358a5bb02dc05c8283005210ea96dc2bd018d4af624492bca5b312842db52d78d561b3c1ae8836a5ab081414f52d386f21b6a968c1d10b954b3e0b29294a59b200c2f452cb8cce06fc162838ea58f152c86552c58c2a1b12960c2b304654afe0f38230a3a70c7c9514229872600d4121831f00de1be43d6916707ce02bc11440a3863e090c07b8031257e451405580a323a608a295fc03104861cb487291430dfe08a40528068a553453c03552a585e60d52415c24d1055479e14591e68dbf121c15e86390cb9004e00986dea547078411d8222a54313642cf85249ed3167c6b34e8f877e3b4a740ce811d1e3da294fc9bb077e272a906c0f101da17326f2c4071bc9207e8bc8e47103e392a8bcd179241929ee1df83bd14f546ae08791aaa53b1cac09e529b83c20abc111529984b64a5e0f48212a52b134c2b8528f836e04ca946c5df00554a2e1cd9050a51314fc7b5441f872a111420f470b815602940bc870aa50f180419a510183de4402941c0e700f949f60698068a4f749ec62e853518fd49ee298853918cd49e60f38234a4e31a5c34e825503e60acc117526b809e025a8aec08301f6067c8ae526980920772933c0e923c1499600e83f4a4c70bac85751ef817e02f432091eea4b71a64296524d87fe3912925c4c709d149163fd85bc9c7b078471e52418046005c22b83d0a25344a42de523f8ad605b291cc19901b23a2a740c17d02ee3a028dcc1a720cb143c09c4de5a0ca1034841403f807e46e26f0c5570aaa134427f4ddf9bbe37941ff8de0a45b0ffc6e25227864620d2910c0d504820a9c3e08e8b0df2000c034521fa0ca103c84352158806102483a51798812101c848421983ca0862793c2ab22f11dd605f80b308b63c9c25d4317847a0c5a3a6c74d0ee938f611c91ce919b13dc90148c99c7a11246ce48c79192231c1dd88cc9f373e6c2038f9ca41b420c2089086a40b1bbc41f4fb38f661ec4872919f001204e2710ce211c113d8e15792249cf739ec7b1817b1d1139ee0be81771cf53cd639391449e4f008c00b864107a136960cf8f349b471a842964d8d9b1a36946c381791b45))))) (q (q (q (ReplayFast.packedGroup 6 0x47be17c898ea3af19a4362512582ca4f4c9675109900635ba858c2eb0d4e3d1c261939e9fa308141758fd09e8f0bac35e88149d771efc4064d1d8d5a0bcc892942d061e0c443628165030e048c0c1838f07161b5c15a825b076619dc109864305c200a405c83d32646119268cc53126912d6608981fb06252d562509128851b1754331828d052e4bfc7f04b0b9d763f824ffc3632162428a428c6a70cc920be7a390f48ccb1b2c86d90d88b7710ac9f142f98d5a447436b864105f24f4c1bc92d3029205942bc93bd2872184436385bb0cca27dc68e8933040a0d8c355883910aa1fb441789e48ccb1aac4ff8d19134a128c332885106c62c2ca0c8afc90a31bc44288827037e4f1a4ffc9ff0946198441390c919fe249435583630de127fe490820506c61aac4d086cd107221543f6882f8ac21a3c96645bb8d5a1b5c320894f0b762d645bb8b6b09461994a0c45bb8b7627fc54e45bb96aa128c330882f1002475c2dd4b5d840223ea5aac6a727f62d745aa91ef0fda442441c51ef8d5a50642b08b5109864f0c9e6876d07924f8a884c7e90fd6200c3798fab052e198a852c3bd24950be617c8991123e1aac9c1899485f324ec9fb82f89f0f41a433342f9a59e0be4a3849ff95522a8454c84c728ae2a9217cc2f9223a1ab436b82f328be442488e86ad0dae19048528f8713ca27fc26389ab28ae27da68ec6cd0d9634727c3d0a505f2432c2978f869a331b343658d18a14b447435686d70c82272c88e86ad0dae19044e486c50c360bcc17c94650bf61a8c86586ad0a9e50bc1878311214a0f4c0fd818708ca123c3308827100e3eac4e25109861e0c4436290cb030e18542a7864128ca47bc32e9299090250bc1d084649f0f447435682f3061e0c440898123030e084c01481eb07a6130c7c39465091e11923f1c4a321924c7217cd11d285a1f8c17d944105f24d149ee81db0262012c05c801d00a61104077846485f30be4884547196762d245a18b47167e14f4a37c3bd098e4e52967d11d0d5a0594a3784d3259e15d43b685790b4a10ac30893dd27c6049ca33546fa826406aa36c165285551ae10f85f6a8d3123436d5467a6de43d41ac83550036008401282bb03ea0e0406384d326614dbe2d184290ae51f8e9b790f48a2b1f8c28a5465890e463422054638e0e456c31354618052138aa2fc37f057a1cdaa2ec363040a46a2a11d42328311c9639b872503d20c3aa2cd4590d89516e0fd8718a23b516c362471f883a0efc925911d0fb6052440b871f06b1516e35686d70cd2190aa2cc6ad0c2e5132a2bc53d26b9515635e90aea8a71a9c9c1545195a6080453b544fa1ea0d64012802909c607d2a26c6430dad512e3539342a8930efc92594478d0217b2a22c3bf27293e1e2758f870fb5510e24f844ca88306340c7943f809604c2a1ec2c1234950ee0b2942ca867131ca1990a28e4b0de488487368ccb1fac3f386f30ff6199439285baa8730de439b82bd050607a438c5437865625529e7c15d279d50d62bd89d8a86750943f44ebd9d7a199aa18c485087950be26d86a288f711ec21e54258fb25094275542d85e650ae87b8718a85342c4a0c54278fca1582a12c1130621508e3f487d924955086250849d194d4cae2bc932aa83f505ca0ec04f03214dbe00d802526dd419e0f3860e978316dc3fd87d720cd1ba6242843a85e30ca45e0411785e21ba408b541b8652257aa0cc4c70ac1505e0c6819101c2026aa0ac4c7214d345636686cb1a29504e2cf8eeca8234ecc5a6540f8a7e15044d14cff8d9a1b2c67f4bc78d6e1acc5e3540d97ca14f45dc540ba2a6149a9f9d40b18b94dbe09893f29a2f345c2638d04a55b4ab45b08b830a7a2dc2956d40d255a4dbaa06cb570a822da2a05c543187d50265e18541175d4bd61968900a5e727c44d6853d13993eb69ef893a84fb42447d685b3212507e601081f904fa031a67cccf925ea4bca67cccf92816502267cccf91a0a14ec64f540b8a6a15046565409999614cc68848a586522292a03c329123550164df90a31381500e02f806304d150062a1893ca7ff12842518b4ea77b4b4c24693bd0b554ff62eb8628a7f71b343658b7896471adc35a8b22a7f31adc89653f785e64fd60938310a7e74f741aa81af03194fc6173838ea7df155427c53ed891a433a9f5c5390a86267a9f4d3e300564f9e0b090f4a7cb268c29d89d0961b2c348518b06a7c70be417d802aa5bb2554193890097371adc35a8b9aa22b44541ab80b725ba4cf60ed818ea1df43bc21e933d0a594f861bc838aa7bf4ea44cc53dd831a064407081daa7b71b343658d1ea7b31b343658c72a7af1b343658bdca7ab11a407284bea77b06dc9de53d386f2445415e8356a7a31ad435b8bd0a79f12342d553cd86a6442c35153cb865225829e4c1cd07194f1e7b9838ca78b120425f53c389a2151c27c53c18c1e4efe24583f4a77b03040de91149fa31aac42a88370efe1ccc185829f01123f429ddc20506c643729c5c6cd27154ee625093b78116113a790cfcf0a1e3c82840c39d087d1f8e3f187e8a0df060c0b64e45a0de42042018e44a76b0d8c56d53a186c608149d046918d220c2a9d9c36315bd4ec62ef86a2a75f012c9d6c0e3012d4e9e35993a6a1eb0d6487a8354a7570d941b18a0ca7530ca44aa53a78a8617a49d2d0ab0d85) (ReplayFast.packedGroup 6 0x45c09a8897105e1faa09ac117026a1dac357889989a2226a3b5c2f9112e0ede9ef8950826b04d444c82f9112e43cc4a8814913b6156426583b6826b226408b82f9112e227c09a81490ed504d69d986cd0ab21a9c4ff88a5040a2c1c265813493ff1a3c2ea83b71a25229636693b30d4e21545d290b118dd1dae17c88971132227c366835904da1dac9d98b191fa22faa3b5c89f0d9a0be42ea93b30ed5227e17c8b4c91370de49e641f782ca43dc87a8359220207da44cc2f9022e279c417c1650d5e134c4174897a7ea045a449c6b50d6e2f3a392c539139d1c86105820d005516760c1831083ef05941ac81f700520d541bb8eed09b216742ba81f9220e10ea178d0a516c1045e08b89e905e2045c39293d30292059444992d30af214fc1bc872113bd224e08b82f111264d845b54893a8721c9608b899085e3045c0fec2f913f1045e3538117282607f468a82f10e4a224c9e9837925a605240ae85790b4e50e444b8b0f15462c2455b85d5098e1adc44c48979a2a225c44d489985d6446244bc28d112e49fc452889891374c045bf489797c60ca45c0489383fa263a3f6c5d50ed71a9c3b5472585e207f44c4943926ea2da2178d3bd03fb045ca0981fd05e21c9429f87ed1126205c9e992d3029215e444b872127111d7e06e875e912f14fc5508a9328321adc3f488430d85224e1bc8817a6f62a5a3f6c1fd0e4a045c40b87ed03fa1c9408b82f128261a9c9e992d3029215e42d3889306c60ca49eb94290d4e4e0c5ee4893a7a605740a4853f11261c86390941891274fec44b8b7924fe0a345bd4817a78e0bc45a494130a7e4f6458e86b727cd1fb639283790fda0ca4a298ba28fdb07f408b941305e21c941bc87eb098e0de45a4945716751fae99b8b428e4b0be449a811703fa1c940fe81171136227c26382f928264f6c17893d325a605242bc85610fd21fac3f68803102e1a9c41c836311262e22392c2f928264f6c1788724913f0be4a098c772826347c46993db27a64b4c0ae85a724fe0a34690489b85f20de456f82f9022e07f4178837928264f6c392cb4d19120d8c10285d50d4e215440193850bd50bc6a1c872505e1225634285e891232e7463a86b71c321b0c628938710811ea617990f706b20c4c136811316151c96a0987250a7e2e8c35b86c31082432462547258a7e1c9426394570e3207ec85586b7172d1c9629f8b9d0d6e1456a2d90aa85e30be4500941318ee131ca2b8c4c851b1a9c14686f1109e4d0c41387f70cc60a2c7f041fd822e504c178851526724f4c1bc92d3029205742bc85a703fa2ac41948a9c83fb07f45909399179107f667f86b706522d9c44888950e4a44d45b686a7051a20e48af866526861fb420e804103fa1ea42b0428d851a209c403881b11273eac1488fe08e4b224c93f8b6e8a2b0bcc4c483790e490f0e99f8fe085e3045c35382f916023424178938316e10bc6a098d011a12319c17986b127a60de496981490e6e15e49e6826d09863f848ad8560822f0bc459f93d302ca045c68a86a718fa0f0c9e885151a1e2c0c5b98bd11a1a17541b192628a2b2cfc08b93d302ca0bc463e83c327a234543538535098a14541948be1156e17541b190af06064d2a28ac11718fa251a1e1cd150d4e0be46918b111a222e0c68b8be50baa0d8c96642f1822e0be46828bc318fa0ca45b44117967e0bc408b94390786145444d832917ad226e353832927062aca28ac53f27a605940a483790e46506a1e1d3d302ca05244a1853f06f21c8c4a2411785e22cfc9e9816502920be40ba8c7d022e276c26283b7a7b61a9c1db85d5163227fc68f43b7826a0d8c586927b157904d642a88391e8e1fb48518bde822f4f6c3538b7516fa227c44d8b8916524bac262857b2146175435e94230a2a1fa41db83c3026a1f6440a81171ad90bc659f93d302ca052463e8b45128233fc35382f115f64d1457f4afb8baa1a9c57d934586c620e43f6940495f72bec55884cb214649ee7a387e898fb50e459f4b4585f2273259fd345167e0be463f8ad518fa31ac93d8b44a6631af47fd4b3fa6622cfc9e1934528664f1c9bd5433a7b214fc54b8b4916464f9e85586c3225a0a449eec84110363f82998cb3f27864d1429f86a726624f1c5688adb155a1ad426286cb0baa0bac902d2050d854f1e353820506c64a249c186b717454cc63538b4916462d0436585d5098a1b0ca228841167a20cc1749330a7872cfc9a286a705f231bc6448adf169a131436585d506c621547a38ba4967f0be49a28b3ea66305949b792ff21ee0d641aa90f522020e0400d81f7266207e259fcc6718b22cfc5678c6324f749ec35a939f840a42ae36190ab1f554d1617c82f3268a4e7c9e18c7d18d649ec35a84c50d8621045acc8070fae3eac5ac84eaa7874d149dec2f913e14e7e4e19345931250ec17982f9285a05244cc853f131a50cc4c5527f8c9a0b4c9e480c6a3df14bc3ee924aa24b0efc89245158a2a15823b6c6811da516ee0b284d328ce15d43b685ba9d1f49fc4024d1d98a231a4a2883bf098a3fd474742f99a3a0be44f44d1d9a3a0be44f64d1d85f234748f75125877a324268ed12505f234744c75323a49e1fcc2c151ef925647bc4a3820528954c7635391a8a3df0d8c4a35125a24a4ef48f752ff804a4f9a967c6ef100a3eaa966cf4710a9)) (q (ReplayFast.packedGroup 6 0x4f6c3538b6517122ca45be83bf0baa131c7fd86bb0c922e1a2cec1df04da1a6ca2681350b3a1ea409a859d05f61a842ca83d906fe0e041a7910d1137050429688af252516762ce86eb95fe04d22cec2f305d21a8409a84e928224f7c9ed86a716fa2e245ba8b2915f61754a2a426d84da4472178c3bf266109b609a900b04da04d417986a109d22bfc6318c730d9a131c2ce426d826a0bec13681d10dd60d3c1c5426d826a0bcc178826d131a1e74a29875e8f3b131c9ae8b3a89d3163c3ce42f185e60bc4274482389961bba274cacf18b625043658c591732132c2f242f1826a09b695886a102ca1e742ba8459031e170486541df83be0bc450081df04da0bc409a882309d21ea61bc83d889d304d43d484e918ed208e0ef82f113991ea62c58eec84db09b40ef476d8eda492a3afcad328de2b2a2cec59d077a312a2cecb49276a3db2178d00b026909b609a83d906f2402c644813513fe0f641bc900b18ce504c2ce8c77098e09b49ae8af284db131ca0885d527b6057409a826d0292518c20c8f6d075e0ef4462894484db4bfc87a8359003609b40988fe10322207441180890fb21dc496a82f08b3b504c09a859507b2402c0ae89ff06f231dc26387a90b3a1d7c2e545e58d7a1792445d37f16c52226a13884e8e670c3c5a846eb826a0744a1694408bcb1754353820505d64b3a0aec38102ba0d522b2c9ff112e16742e543ab877a326210fc3bf043d07e625787670b32031c049915883bf04d457f81f903be0eac64481f903be0eac63384e98e3e315a1d5c3ab12621bac492871f26ba2b821d5c3ab09d2131c2658cfa89d327249c884e90fb6516453c880b20ad0eae1d584c7099631621d5c9890e3e4d7461e41f983be1c9463b872518e61c940fc421f877a323a0fccc5b28b234720efc725026a4bfc0fc88891136077c9d9821f16024e2c1de8af2843f1b3435393b3109e1f9441b873310162bec392813525fe081410f814902ba15842b2857908321b6c1bf83ab0daa17943afc8af112d17962e5818508cd0eae0ae8a930d4617442f583af115e251210fc725026a0d5487a8359221a513c1bf8381004209b475486d5112e0a7c044848708cd077e392813525fe1ab4a278a930d461744550888b026a4e5c35692ff0e4a513c54986a30ba205749e6837f15421bac56e833907562c0c2f28adb03be087a375c4c715f1087e36686a7155a2b6456882eb0d7a3d1c375881d105219847f08663043e1d7a550c6cd0d4e517244dc8890e4a31cca298ad291131c9409a92ff111207e60e893d306f24b4c1c6815d06a6166488082b122160a0c010802903d207e444b84e30882024c9e686d508cd222644d8aa111122dc4a08933327152226392813525fe1ab4a27814902ba2a4c9e686a306fe17445848aa9153a222426393951616518a584d3970d9a2c245a54b0b875e10644a24b09851a2d22581c13502ba225c2ef93e9012a2c0c2cc874f265a064c02989449607172c32c874e954304d45508aff83a24f8257dc4c7099633f2550c1350d621c9497f944f15262a5c4578aa0875748741d58944952f1ac43518a970042005c01185e5061e1b1430a821291371c9409a92ff15f62df4356944f1526226c5a14afb8e4a21d4550c13525fe1c94358942b15262a5e35886a302ba1c9409a945f0622225c35881230306172c2cc932d05362512549c15d09c6008c90e83a9128a27fe1bf82bd06a5251644b8465030a024c2e58599018d225e25884ab018d1c9609a81650b1e0d5487a930f25c20dfc01092e7221a4dbc06345bba2b6429a09ac1170b7604d417982f88b77225c09a811705f116e629c89d285f3258c194894885230ca45bb41fd8a7e4dca09ac1fd022f0be409a82f3022e0a449818b7e85230a4408b813505e6251a148c9ff2796045e08b829126da045c17c8a00852304d408b82f31299045e09a82e90d4227fc14881171542501a148c5bb022e1c944ff813505e61a841bc93d325a605742bc85a728020a444448a9324fe1adc555913515310a461c585d50d961a9c0df81830b7244ac27f87fb075e201c40d8ed3052218a2449d43121dd1c9609a82f927be0bcc49d45bb8b76224c4a245bb822e27fc2ea86cb026a0ba435085bb152e4dea2ddc1170b7627fc09a82f30e4a1faa2ddc2f927be04d417981170d4205943ce85750b4a1a6c44785bb0db244522b1c62722b6158a550c5d50d962a5e35393a093ff0be449a82f90d4e04d417482f30d96175408b86a1274225424a2d3d3279e4b4a449c16527a504d64a281352796224a4a2c13527792296351889f8bba4a3244cc32b12c1224e09a811727ea251a417c3c909fd1dae26884ff0e4701541e881f78052084a09ac1f7026a4db439141f7826a07dc2a1872328a624820fbc76b0e4607dc09a81170d5e20bc268889b25d920be9768329105e2f5a3b5c1170d5e1dac268889b0e464ea409a476b8e4607dc09a93a928a620bc1948ab28e4704d444b9401022e1abc3b588990e4520be8798379105d1c8e44b81f70ed643cc1bc81490e46250a417c1490e451dae44b893a8e4b2c743578b230baa1b343538b410af6132c84c841d167a38645a59135167507de417876b0e4a07dca0d8134905f225c3b5872503ee2512392c117105e04d43928897026a045c417894511264b8c9cf93888ed7) (q (ReplayFast.packedGroup 6 0x3b42766cecd02f23b6a8f8c03323e148ce019806aa45309046445221804a04aa90cc1f50501483e0da83510529481e301822ea40b481c16451f1848e01a28eec6d708b6400407884ba97571adc35a8baaa3a302d406184baa35305ac8afc01921e5456e01380190c7e0f428acc2ef06914476194894ea23306dc0b551158376051a73bc085010639da880ce591ca648a472b50f3804e0f42864c029004e4322877c0e9071d432617e921ca163066491e91448e1f1eac38750af83de0ae411650a7808a04c2852c48307460ff2851c39d0dd1426e2c78570a13303fc0a25095858208ca39bc1b9028d0dd61ba92330e6d41a61609278894f11bc253505780aa085a820c5dd07e2183a81ec6a71ed61a1434191a8a0732dac2965017824e351a7e8c63f25613f2624f83bb1f7b198483485e69f670b5c30b878f26e209ac7cac1af01ce075a7b2c3bd0a823d1e9d285ec8dcb1b942fa4f3b886e15ba249c59f09253c860d5816a9ddb061c0b6471580ae1c52107c20f1a5e440a048c31f01212d960d3850516c93b4e075805f037a491a758c475072e0f92755c1a7255d35b63eb87b89a3b3fdc439886710ee02fc05e8d1d11021ab430886c521964b1430b85790af621d42a7865d09a635b2751c0d500d922a636786cb11513a56311865c9b7b100c8384d6d8ade348e31786d69a43150c8e8912e9a3f04542774d1d865221a268bcd6f06ce436a68ac2e90ddd34461de8f208deb1bd43614d0d8c1a08c2682c31f241d054e2bc8152942b4e4c50a4d018c7e426a67fc6cd24a5046615b811899fb01647d94cfb86364a6a656c40d006a01aa644c75d0dfe01a400282248afb477420390e510760044001857c98ff020c6d24c7d8d4e3d9263ac05321f204b2639c2c30db531be078838e98d313341c343cf80a60f3a631c2f7062131462cd85ca93ff03bc8df4357857a27fc1ab810d02d92fae0fd85ec97cb074c5e74be38d9e0d8437847538c961d4a5efcbcf0db60e2c5eec38917a30adc78d4bcf86fa0dec0634bcd86f60adc8e54bc38b1e172a5e0d2151c95037e06f809a975f07440c944a98ade15d425481b7018d2c860e6838e95a72c845694ba589a6135c0b94b9d835605ca5c4c193031e04047584b8780a604c25c1c1af031512e605980bf09712dfe26d83ac96fb3f94725823d20252d165a2899896f750dc480429d84e20a72531c58b1acd297e52f854314c52de699d828096ef06f41aa4b7596ea405c75582931f912dd65ba828b05323a8a5bace95051e3ef24a2c16312892dce158828096e303048f84b6d83d20a1a5b5c1b3020e05025b4c1b502e52d9e1ce802a96cb03dc09c415388ee054a5b1c48b0a5910e61d48438969b13fc5a5c6a106212c86a04854316412d262578d4a968b4bd449d4b4389120fda5a0c50f1b492cfe1a188fe967b386c81c840320792cee37485749653057c2b84b2197522ebc29f8bb89633143c6564b1187362c2a587d3eb27c9191e31d864705012c3608e802a96170bd417b802a8a3314643514b0991224bca583ce170a1e36f2581c99d0a7e268a580c05b24412bfe160823495f7205c4cc4af992ae14ec4ae4af78a76250a569d40d17992af65548c4d18ce14f463f4aa9a7e6150429f8c449543127c84a4a97a5ba23ea081c103020a1a8a549c6a9178129e617682eb172101c60f28070915f1274457494589c215c2457c3b90a7a41b21bac375208122b64c489850a66262a375c4df08750ede37583b68f531ea44e446e388ce1b8c21390d6912324942a08920876f0edc44881de913727242a089a8912b15044df48918ebe0bcc9fa81350a5e0bcc0ae88170b2a03f44ff8eb7112d223e9a68ca50a7633ea40bc8170a8214d46204817933a14ec4df47e988aa1b5a38fc4c310650ede38f87e9076d1ea64eb853313511c963d489cc8e3f0bcc0ef852f026a0574392859513fe3adc38f47e9a616077a3d4c9ad0a66276a3cec7310e6d1c969fb89990d620bcc3ce8725152e513a3cec72525fe04d4549944e83bf1bac0ef476d9e7e36fc2038f3a873325ac193891683f314a41cc852483bf077c9d481f912751d7e9d4893a83bf077c0fc90cb076d1c7e44b85c70b9e16643a741df826a077c0fc854b076d19361cd83f88b3b175431344e9890e4862178c2692336098a0fcd3f703bf1bac0ef81f905e6193417881f905e60ba435081df026a13a440b86a70fd6131c9c185d50d961a9c58e86b724090bc60ef81f905e64ce20fcc2f103be16743af81f90c9b4bb45a441f98b3a205c0ae87250fd61c7c09a9453167a223c320864d03f11d7e0ef82f1267216764c489950d621c942ce86b11c321c7c4c3459d8cbe2242178c1df0e4a0bc499c93d90d4e16745a48adb06c6081442a912d100622522cec8170d4e4e0c3ce8b428acb1ad489642f183be1ac4a3682f128990bee390830e85e30bc40ae8989026a31cc5d188ad098e1adca1286c30fd221043eb84eb02260c4c87b81491f2a1592178c9890ebe265c146c6cb051909b626384c518d1077e09a81df0d3609b42ce86d705e2074417d43ab877e0eaa17dc3790cda0e32178c69b0dae386417982fb05d21a8409a84e90c9a4f6c63387a919120bc42ca83d90cd60e042e581cf11350bc635385d518ee131c3b68b0715ee0bc455e476d840a1db41df8c568f53) (ReplayFast.packedGroup 6 0x39f600782249c47017c07480c68337066c15487c0855b0214156919e883f0a9c1558e59246a395a0cbd21d1cf901fe02e846f010e036c95583ff080a028472e8e651cce01fc72c91cf032e467c3e091f50f6246d43e1841e832f06540cc81971c9a393c28e8e22a557036c02e846f010e499c72c91cf2556467c0cd819d1cb64df636c8e66a55711bc3d88eb10a06036c02e8087239e4aac733819d0b66143c9278e4d0fe638cc727855b0b094aae95590f11ca54aae16291b5037e4f741228a750db20e1a20fc46f010e43c4729937d1cbe4f7c9ee85ad236601f472e80b501720ffc20f8eb10ab24aaa9becde30bde18149be53dfa1e2394c23787cf27ba46cc72e8ec107fe12929eec23704ae395467d93d78db2396a8e7c2a3054a0a9c72b8e5503de095c90340a1a7a239442d9819d010e0ffc72e8e6900fe396402480db08e2017403d90f1046e095c7298e5503c20a9c8e7924f07ba0282283c2a708e2017406e80b9091a121c7338e61010e141c728819d0b661f043e793d707fe49a472e53d788e212949348ec08a0f021c238805d27a2141c3d8919f034e068c72684bd1c9d4cb69e8805d1cb20374123803300da1be43d6932d1caa0a9c24684871cce39847958eb1034e068c2818e4d1c66393a996d3d11cb20374123803300da1be43d693d70bde12342438e671cc23ac4287932d1c994f6e1458e56a7af486c2438e60a703050c7264ed388f23b4c7334e4181ce0b0430182571c8142269338e588a0f3ac428193810a0e422472645078a06141c2878e651cce16c42e090cf1a76153a9c0c50301861234733850f1c9a050c00c90cc8eb7039c02f875b018e39340d89380a7a7035c03653d1880e0ffc6c385b11cb90ea624283a8a79f437c7274219810a0862769c4711da6398a9e6cd051c9948969128e4ca78f091c72953c3a172361a921d2430a594ef6075826aa76b4ed4716840720d94ed61ff84031c8530be3658c2ea5e74bcc581cb03281e150c4e153b380a204b23f6c2710fd93df61af82ef1ef94ea663c853f18bd145e28b86a28a4314840f953a1a74208ca9d2c0d303814e8693c826aa73f2b3c56a853f15bd4e6649288db022a2462785c60d1e2d30be36686cf185d35667608f028893356478584491cc5356622584451cc1129e06b8d59094d34362458d0d0c1a00a41fe5393803a0fda9c4c2432475129e22284a6a70b01248b25383873a0f4a9bfc167254944ae7458cfd00220f927dccfb9049238223cdc359036a0d4a2afc4c70f36157a7ddc10d02d53d7607492689dd3101c1ff8e309db70b5c1354ed98d4a44aa768c4c50a6a13aa740ce811db51dce3b9817e9d970a4c1478ee89cf73eec7654e0b9d063d740bd8ed89bd3132c2b04d9582f63a126c7ce7b1da121166f488451b1e0a2c6ca4845851e0a4c6f547b389a2151429440fb833e03ec28788450f66439409c47af908a1ebc8cc4de99b2637a414c8e0a8aef13642bb42fd8052009c17e537b804e137c88cc575223215ba9bad3a521b14dce214858d0add4d861b386f0a69b1acc4a5534b9d7e1b0a9a2c5b3033a07129a1c64512994cfe49b895b022a237a97ed2fd11f54cee194895ca11306b40a3445188a242242f65339822e27aa99bc1d10b9145268a485e693ff0f6407e8f7506f60df44ff5333846a0982525c6ad0d5e1ac46548b61022a292a998c951040a27e2996c141004a08d24dfc94311d204544df4563883a158a13fc27f04254c0e35d946aa5eb06c49694bdd86f251a436d8bdd27c14b562bb83e10a594a3e1008faaa34b146c3884567857e469208bd28f13e21ab408b43a98752159c220528fa5c61ac408bc1170dad3fce1bc8388878715d4947856e822f27a435392f50c7e27b449592d51fe60ebc1e18979022e23b41b38664a6030da41a343c3a5ea24ac31f89ed04e24b547f983af078627a296ad2f5125618fc4f689e90a5e4c044a3930313e24b540fd871912c225e435b827127ba1b0a981d301128e4bd4495863f13da19244f789e910ee1b1430a890d04020b1c7d5880f0ee20a744bc811728be263c9f0837925a643ac78d8388853b0d7c14e53018a5e24ac4f4820525aa27c43628615121a0c9c4b04ff393d2432c4f892f5125618fc4f689a31fe64b540fd8205128e0c3c4b086a10d6e13e496789c2a5ab27a497a863f13da42ac35b89609fe73fcc2a092d4a5ff34fc7ec52f58c92193c32152ed8baa3f22975c4f721954ae600d92b89133226448652e785ea0c3a971d3cb128d4b5627c89c2a40b0e2c1c48bd1891a2f427f9c541161e13444e14f878492092c710cf870bd92e162d486da96ef06dc5bb423d847a38846fb423d970a090411e8fca970b3ee41238ff2966b015c9024aa7954e2cd41388b84a40b016402e8dc08e9b067c0cb8db4840f035415281e300660a2c12382c90e9a081a87ed1f1048e481206fc6b50af643f2021c04301bd3a3e26385d5077e179c20e8e8ea59f438c2a093a4a59b3f342a292af80a613e2949c6a90d562502946c6710dbd49ee08081050ae1498e15e89fe9ceb05f40bb8e74a4a70afc1165247a8d2197291ec47d07f53d865e786da8cff1b2c33f4ee58b8e03bc2e44e878d521bc273cce7902f605dc7434e799cf205f47b04ed19da2397a766cecd1ca93b6e7328ed702f23b92768cedf02f2)))) (q (q (ReplayFast.packedGroup 6 0x503a3a0c35b1b0e1bf4729819b1caa016c0ca924f239a43948a18a650e823932532c19b1caa06e472d831b25451d061ad8d870dfa394c0cd8e5500b606542bf8ea7036a299472d457f833639540ca857e86b7066c72a835b1cb606e40da8e4d1c9e1d0487292c28e8339a41ad8e5b037a399c0da81af1ca2034c3a08e5f1912393c041819b1caa016c0ca86ff2416394c59f924e991311dc6448e60967f066c72a80c1054e4cb23a0c35b1cb606d47278083035e394406981bd1cce06e47268ea71cd2066c72a8195018211e428791b91602439472c86ff24160ecc729435b9cd2066c72a8195018602d41578b3f1c9a06cc0dd81ad1c9e399c728808301a60d6c72c867b1e561d040e285ad097d3cae0cd8e5500b6065479587c11cc211e472f8c8987464a1a1adcb3f1c9a06b472880d31cd2066c72a8195018602d4120835b038a16b4814435b967e39340d68e5101a606cc72780830376399c0cd8e55055e016c0ca87410e8e1f0464484790bde0d6c72f4b3f8336395419182af032a4a6c59f8e5101a6454294dc19b1caa1cb48a18243033639541918e69032a03047b1929b01aa394c996c3b31cb1484e33984be8eb7453c91d41f583ea0a221adc4770eb5066e1ad819b1cb2481e12a8e68a3cf030c05a84be8337066c832c0d901aa0c1672882cb1b0d066e1ad819b0eee46c48f3940d1b0d066e162835b060a066c8328e5f2316394c1358605092a395c1529212a317079c75750658336481c393835b060a419472d82a90592462c932c2511cd1462e162835b1ca609ac1458e570c0612520cdd2070e4e0d6c18280c10596093c7288e532316395c0f787631cbe01748328e5b050618e4730808708ea066a832c195037206d40de8e4d1d4e419473352078df2479c9038d86a3170a94145918aa40f50341ad51e786b639a412a82511cb2394c06a91f0967f06b40d58b3ea1bf06e40da8b3fa79e393236fc3fb1cbd0d6e1ad92071b0d0d6e36f835b035a394406980570376399c0dc8e5b060a065405a80c100d21c048d8877b045a42bc0f38e571ca6479c1568e5908e60b843398e628dbf03040198e5303ce08b21adcb3f016a006c8b2835b0dbe39321adcb3f1ca206bc72d81ab1c9e0c140f881ef06b6395a36fcd87060a034c59f81e703de394c72b803300d21be438087270ef61b7c72d91e721bd1b7e0ca81b50dbe3a9c09c52338066394a911c0c3016a49948b25089a11239a2182c305046e481e05a807c860b03046c38e6927ca3ce41824b3f8182498a1adc35b167d437e73490df1cb1477e37c8727076146de18e8e5aa1bf02d471f4da5837e396c4158387063a25523c6d0e91cb91cf636f8e4c8e6b45946c346dfa7ca140c01483f927e6397a283c2a51cb24f94919436f8372050a182c2491ca509d606b9344838308dc160848f04ae095412886031b0e396436e8e530066070472f840727a61be437f91b70e8e09d4061932d091a39449a28e6684eb3964160865d0c4609d4113c4951cad07060198603091e122c85d81c11cba188c20693d30df246dc3d282751cae1b7c730844908de0e5421041c18582122c32e41818596394406d805f038217bc734807f1cc2089c0748e59054e06049514227890e0b0c7f680c71cce06d42878e4f0106488c6d28e57054e4a3472c41c183c2089c0c0d0df0eb904f61658e51033201742838e6308e2036c5328e55027a08dc1228e691cb203a415991650036481a09ec05d059639440cc847101b6299472a831d21be04f439691830f421e343a282ad065e070472b830503de0604041924f0552396412990b68303060439e91ad0e6a0dba09ec2cb1ca2066402e813d228a143c0048ea71cce493c0db82a91cb203a492c50df8596394406d81991a6634dc87287470f16437c0e0832f06ca3ed2532c31d03c208ec15782230eba46d4872919f00124512283c31d059639440cc8a651caa078411d82af0446141c3ae4a6581d60c741b482cb23be39641c38245281a29929efc31d1c99141e3cf8372859739a49ef8e5f0a0e0b2c72d53df81ce4a1c720c01d03b90b2e7208e5505964a0a283d3df1caa4a0c12f8e59281212042838e62a81f4a8c72953df81ce4f7ca069164a7bf4f7ca06c2571cd14f7e00d82bf24c74f9411751eb8916397a3adcd571cc10cee00e93be8597039c8c78e53046e33ec8da87770eba43943ac91a304be396418d82af03c20b2c72b82bd0676030c0d581ad0eb64f7c727433b857a039c02f92631cc6141c06342cb81ce463c7298d331a6e0a2c8f582cb05920cec06e8f88a813039c02f919d835e4672a02c34302b504fe0d280590646002c8cf91af236a003c115400b8012002c09f529d9c9a17bc28181e5253a0b0c72d529d85460694191929d04554fee0ee8d86a7eb183472f53f38a1e4df2919c0e91b0e03b472880f11cc6032405b93f31caa48cc9fa8234a46703240748d8701da39449f98e55016e48cc72f93fb046948ce0768e5101d2361c0cc805701e2398c06484070afa143c9198e6723620ab49eb53fb805202e41fb53f59a6a11bc23884731cc2397c733852121494fce0cc82ab22a14fae152828b21f94fa6281850f270112f60d381a3033a393472784bd1ca14f9e24a93e58c0639a29efd1971c994f762918e66a557454472a52358c161a8a8fac6230511) (ReplayFast.packedGroup 6 0x160c00f80a9018e05448b7873b020e393c0d083690afe3954085810901ea009c01286e90f5a01c4730877906aa435c72b8559280901c6013873b020e393c04182d9034215fc72a805b0212042c00f80a9018e1ba48e691f902a21e7c8b7836901ea00946998d3500e20d5472b81e5068601d48b482730d46056c1b383250642174467f407180b634d431186a30c6e01c23d6c73b020e393c2bf8e55004e0424085801f0152031c374815122de0da407a80251a6a399c3d68e6123320d0c72b85ff06a91eb672787790ae315c4220477980b6188c31c807180e2395a374cd350dd2399c23c84771cbe39842dac3f90b6a1a8a374cd350eb6397c2388e630dd211d473046e98f9e12cc32286e88eb7148c1fc41518e76041c72781a10afe395402d80830216042416c80271a6a493c3d68e670eb611c42378e5f1cc2148c0a890a48eb7009c084810b020e393c0d0808305b215fc72a805b0e76493c00f80a908da031c3d68e670ef21d741b480251a6a398c92480eb1cb2361c12082cf0cbe1d6c72f84751cc21f3c2f78f271cae18e41aa47cf8cba1ebe31a86a28eb734d43ad47ad9a6a11e472f875b82a20cd239dc01f01521cea3a0c6231cae0d561aa82888e77032406d80c70902398a2bfcd350afd107e212833923e90b6615182d9004a416c20f43b1804a3aba16cc41f0546009416c82348143101c0508d8685b3196420f82a3003e009405480c707620a2472b82a51cb24f9416c472b9056394a16cc65d05b208ba1d8c2a3003e107c0138019004a34d49f183b1004e007c00c93e30672107c15180f5004a042c270810f1c9a11047278e61046a17bc3068e5f06aa1ebc9be441f8546009472a82ab1cae107c14147159a6a160e7c98e68883f39541578e5b26fa39541558e570c72398431182af1cb61cac1a88e4f06720a9c72c8715003e3c74728841f1cc602bc05580f5004e16cc2ad91990e761f1c3d184250b060e5c28193bf1cbd1cae72a82af1cb60aac72b802522051c5672a82ab1cae0a8c01286550505107e0548481083d17fe31b86a28b6b121c31a8f308aff0094084810b0763182411a435b81520ec472d83831a5e1b147d64253834a46c402c80db055a395c37c87ad001200443e082af0552395472c82531b0e0d6c24a425384a64f947a9449781b634d46568e5d243a01ac20384111cbe39a473285ff0c0a145c1fc436b834a001c0018033228a394c3978f510f6e0d6e2f7882d27e90c1695b8e6484df0ac41d9422184823a8a0ddc0f123c1066e15b91be832b1d848b387b70df20f9c003806e827f02a409f92591ca904fe09f8d8701b602a424682b70db2396c063814b855e018472681a522a104fe05482cb1ca201fc7308485026f0adc71140d999fa0f9203cc137003a39a485c801d00f239648e782cb1ca203641d18e61010e0e6c72e80270152398c232844908de04fc73285b50816129445887cf0f8206640a58e4c827f18046f1413d8c1a395209bcb430c0239a2054c1950336395409b8e6301b604fc1108d87059639440548e67037606f40db8e4d1cb6393c75382af0646020c8be8497216102a61108d87026e398c06d813d1cbe066c72a8195018602d4239919b03ba394c00e83f70bde02a471e9088844304fc09b8e63027a397c061840d1cba09bc734421da50e39a209fc1371cc604fc2378e6108e6399c09e8e5f043a4694732421d8336395409b8e63027e11cc73381bd1cb606ec7268323036239440db8ea701b616d4858413f826e398c06d82211ca204fc72d81b91c9a06f473385b3036a3a9c0cd8e55063e42c209fc1371cc6036c10e83051b0e02a41108e510336395402d8195055e493c3a3813f1c9a06ec91b8e66827f066c72a81371cc6036c0548195055e04f472f8323027e21742818237244502a609b8e6301b604f472f819b1caa030c04380830152398472783a3036606d47268e5b027e140c1fa4305826e398c06d819b1caa0c1404180010012393c0d981b51c9a396c954836a860b39a41108e51026e398c06d813d1cbe066c72a80c30c0242ec72e8305055e0aac1538e5b1cae39640de928d1cce32b422485b31e9d0c1609b8e6301b608740cd8e55032a48c2110c1371cc6036c0cd8e55032a0b2c0d681af1b0e393498c8e5a81b7035c06d8304843b17bc10e8d87027a397c06180b51c820fda10ec5ef027a397c0cd8e55032a030c10e83f71aae0e6c7308e5d010e00d41218714843b066c72a82af0442087472d875b21bd004e1218012827b04f47268279837206ec36d418187fe09e209ec1371cc611c40cd8e55032a0d6c72880db027a143c73381bd036e396c7278ea7055e0c8c041917c827b04dc731835b1ca2036c238813d1cb606d47278c7f033639541538e59027a396c09b8e6306b6394423880db0afa361c0cd8e5524ba394c11d831f030104f609b8e6306b6394423880db0afa361c05a8e69231e04f4729435b826e398c238819b1caa0b2c0d581b1035e361c7278e671cb6035c287884a826f39a41ad8d87059639440cd8e550afe396415380d9026d15fe05a80c104be480209bc19b1caa04dc7338b3f0e82020c0048e4f036606d47268e5b0afe0c8c3954137826e06ec7264137836e393c0de8e5b0336395419181370e571cac5324b3f88f2322472f4a65833639541ad8d870dfa)) (q (ReplayFast.packedGroup 6 0x481c960415b84824194940413d8736087209dce4d034a4892083c6f90f4a11bc85d8e5d1d8200d425383950842197c74a40d38c02186203bce571e3e393a03ac0ef0cde120493a405b80ea39642478e6900b6176472880eb1b0e120433780771caa034c0538e4c81a70c7c41a40a7801602a40a040779cb2092c05b90650c063ce432e8623092a440202dce59090202a402d8e6500ee031c732805f00ca361c72f840910d901de83282a305860af41608e5b1cae395418d823f228246d48b387770df20b241458e530dfa361c91d840f0812397472f839b250d016e3378481097e396483280a90b7e17147338e51167e067403b8e5500b608fc05380c705860af472d8e570636465415640a780be01849e68d8680ef02a4160914a80eb39a433784811a6a03c403a85ef0376180c3008d871caa397c25d84bf00ee39942df85c51cce394459f80d30b02477472e40778486102403b8e5d08a6398423a839707ce06543db8f270e06395c037826f246501de05482291c9a018403c40759cd2120407884cd0cde34d43b784ba80e3361c05380ad015e01d40548071056e492203ac063255501c67288d871cb201c472a86d91b0e029c0578da51cd2394c30190fd092a4f6a038c0a7015a02bc8a8400b9a6a009c0058e5f00ea393c086810f00e211b423c84751cce39842b587af088101c60838e6700e2419409d82b71cb101c60388e4d020e399c0cd80711c9a04f472a831f00e2393416c80f500ee056c8be407780ee021415e8e5680ef0adc72c80b7027a39540388e4d00b20b6400c919f236a0af472b80772281066e0d293d68277007c05480c901b6031c23f8e62820f01d47278107004a04ec72a82bf046a34d4087810d0c11041e00f80a90336396c0058e5f01ea01c472681071d561cbc3db9183027639540d3850f00b20b6401291af055a003472b83eb057217bc11a413b8276396415b819f02b701d47278027004a02140438e5702b639820cfc13b1cb20adc39d80711c9a069c0058e5f0a1e0b6407a8e8a827701c472681a70016397c28782d901ea419409d8d87059639447458025010a021c72b8e61033e18e4143419f80ea393c0058e5f00e2393407a833906a2396c1918eab24e60db209dd0650275056e2438639051205a4220413b80e2393416c81a722a101d603a813d1caa01c4726819f05b202a415b873b0276388c8a88d86827701c4726819f0106002c72f805905b211b4243848d09021c6c7308e671cc61edc1cb850f01420f9203ac0711c9a04f472a831f1cb201d409e8e550016397c0388e4d003e02a409d8e5b02b611b42388ed3018e17646c388351ca1056e72c813b1cb641940388e4d033e020c0058e5f05b203d49f991ae827701d4832813d1caa01c4726819f0106016416c813b239a1e841b9413b8016397c0388e4d003e02a42368471018e398c07585d91b0e489c7284075a0ca04f472a80711c9a067c0058e5f01ea009c06282c3057a396c72b8323068601d409d815b08ea156473086570881066e06480db20ca398c0cd8e5884f711fc0d0c5bf0b5504f69f2802515fd04ee0388e4d0106067c16c8059239a1e848b4400b827604f40388e4d063e002a0a8c2431ca904ee01383f7001601c47268025018a08d4085c31f1ca9002e00584891cce01c4726846d034e11f473180db01ea0b642418e61010e45f2005c0190016398c9e1813b1cb2419401383f70bde0fd416c810b21ca48a409e413b8016398c00f80a900f303c40cd400b804e0fdc2f783f505b2036c0058e670a36399403c8d870216104439690e50762450c37f8e5500d60014115400b81b6009c1fb85ef07ea137428180711c9a0b6407a8d35034e11cc8d780830016393c72a810d2469042e0388e4d01ea140c09d410780e24f7a03ac7390f420c8c8b4407185b203d40138d35020e04240858e4f010601c403a82b705860af41608e591cb6395c72a90650686016c0d081511cbe1d6c73385b51cc2466423b916082a301c415b8e590582395411f82c31cb60af472b87d300e20b0472a805b020e393c1618e5b057a395c1a181e5056e39648328075018a020c16c80f5004e1d648da91a322c6467c13d815b08ea188c0a841a18216042438a41518ab211047304077846e090439a407580e202dc0838e4f003e068c0d08e671fda396a038c075021604240138d351cd201c442d8e5e80e339a469a80711cae04240858f93004e00942ff814c80e3009c0838109021601d400f80a9018e34d42bf8e551cd23e4c37480c900e2396c02d8e4f01060b6407a86a30db2399c0d1924f0e3645bc3f987c700ee398431a857080ef068c6998d37072e156c8cc842506820d14312850d0b1101d60388e5b0afe395402d81071c9e020c16c80f5003234cc69b80b908da1cec03a8e570916397c03b848d090e398c7338e61034602841cb924f233e45bc3d8919902a23ac41a083450be217cc28442738486361a03ac1071c9e01d40d1848d1ccd01d6236857f1caa016c0838e4f01060b64927871b22de1f1c03a4151817220b49fd407588da03d4012848b091a121c72f8e671cc2156c8cc8397083d01c62bf8e5500b6041c727808302120b6407a802506d2068439d815122de01c4236848b091a121c38d8e5f1cce39843e3855b23320e5c1a18741084901c608581091a6a) (q (ReplayFast.packedGroup 6 0x15c3e0919f22e22c0437c91b5000a140c91d822507ba17bc36f4013810a020c72b8d7f1c9d003e0538e4d000e03240068d8701da39440cc91508013029c7268007019202e40068d8700ae396c0d280131cb203c473180091caa0c8c18b8e69001e394a004c0a71c9a00346c38007002639640768e511cb603244158e53006601ac42980690012477a035c00d1b0e20ac7298033000e029c72680f11cc606940648057046e42dc85781f11cae0ab48d88496802700346c38013048e09040358e5303ce3952009c007019200346c380a71c9a396c0d280131ec63952009c00d1b0e004c03ec0331ca6079c00380b724ca08b2009c0a71c9a396c0d2800d1b0e015c00380c9002645c202ec00d1b0e00d402e40139cb6029c72680850002002472b80131ca607a403591df00b901ae00380b7001a361c11b8241045a395202ec007019200340348d868027396c0068d870012029c72681a5000e032418e9145229e47c2007c0130f82467c8be86f9236a000c0078cad00d608ac72e84070bde42ec72f4013800e03c473180a71c9a03240068d87010a002472b91452522439472e86ff1959004629c853f18b1001e00580a9000e397c05080110912399c0d38e4d028602840038e5f0022122473381a71c9a0fcc02e4011800e397c0068d8700223954050807d1c9a069472d80a900ca3aa472b80130df2459c048407d80fa041a009c07d00b6398c0038e5f001a361c00980111caa0904046878c80fb016c73180071cbe01940068d870026004472a824120ca02a403e8e5b1d52395c06d85ef1e4e459c37c813b0a3e0c1209dc0111caa02a40038e5f00ca01f472d8ea91cae036c94e80c681b701f472d80a100ba0464726405d80b6398c02e80071cbe004472a801320ca00346c3851f0a46399473384110b5e355c0ad8e610fa2129409e8ec080fb02840038e5f034a06a403e40a18142395c0038e5f00ca02a496d800723d5028602d8e6300ba001c72f801300223954153800d1b0e09048328057010a08648cf85ef236202343868e5c811b00d420693d280bb01747338013002239541539065001a361c12080a70276396c0038e5f00ca3fb202ec013002239541539065001a361c12080a70276396c0038e5f00ca02a423984771cc639841619186800f02841eb801300223954153800d1b0e090483280a900ba101c23880071cae0af406380611c9a036c42f808c81b7069408c8e5a800f004400983d700ba001c72d82c301b604641f18e4c8233069c9be40db802239540428471001a361c2038013054e0904832808d80ae44ea003c0111caa07940428471001a361c2038013054e09048328057001602a4003919f256646d4281822306464e02003c471001a361c2038013002239541538241001602a40d28e4d01b6088c3b091670df2088400381430a06023206dc01106363952008c2c10022028602d8e62802339a430180a11cbe004c0548011045e06748a540118142397c0098f391ca600346c3824700660364380877b20ca070432f8227054a0042050c0a9027d004e72c801300ca02a474c8e590916004a03fc035081a129a009c05b0142397c03f80a91cc6004c730922b1caa00346c3921b0f6e1c0c20380db2711004e72f8e6308e200346c3840701b6028403f80a92456395408c814b032a004c72b419585620b8a0a5c0a1015248ac72a8e5f01b601fc0068d87056e031c01081951cae18e414483790296396a0cac471001a361c20380db00270aac00941198ce239a2085c00d04e5028603f8e5f014238fc73440a19cd208dc12d80a11ca5036620393d2814300346c38033001602a402d848d1cc6399c9f483e880ff39a400680a10216096c06c8e5f00fe046206cce690bde0364731867b08fa48f425f900b0c310366245800d1b0e39a4085825b1ca600cc0508e55046e17bc05490bb1cba10349e986f922ce33ec72d82b501b104fe24580d880ff028472a810b00b6398c0068d871cd2096c7298033046e101c09f93d31cce1be437f91670e8e33ec13a807f1cb5042e73486710bde186c73440d980ca031a050c5ef032901fe1c28e5080fb4f74726401185160b32006ce69059639440538e4d00b2066402d8e6301b6003411b825f04ae097472c8e551ca6473c18f92a30eba46d48a190e50e8e1ddc8a2819f059e002424d91cc801b003472f9287003a01ea006c05b1cc60b2c728807f1cc2029c726800b001a143c73380110106393c0c9923e80230b2c72880a71c9a016c73180db00fa39648e78471033201648cf87b10022240c05090f11caa08e4729401180b606ec731400d859639440538e4d00b6398c06d807d1cb2473c238819919fa003489592391b5a0ffc0088e5d07d64e142f780b70466042a006c07d1cb2473c0538e4d00b6398c23882cb1ca2066406d800d01b206ee1ff91b31cb901f6074807c833f41940e24107801602a40a140a188e201f48d9807b016e397400d83ff072608bc2f783e680bb397c72a82a700ba036c236800b0152121c2468e611cce021c1cb80a1020d06762438e61091a399c0508397010e017406d846d001602a40f78e57054a041e25e919f0f624fa41f2406d891234d403683fd0a422bfa036c02900da08dc118406d8736397401a83a31cc2378c73284110912036c03682c1020d066e124872a832b) (ReplayFast.packedGroup 6 0xee424e853d044a16f40be907c8b133eec889816a8b07305c29f8c1a8b0312bc33e457f91c204544b9457d8b1615f21f0c4d90b3e0f822bec4d907c3359c1f085268ad745b42b745239f420c2a290c4d90b3e3da436d86a3036a3eea286d0d50a1314741f08d668a0f03ac13041f58d361a840fa44cd964a150c58f436f82120dba25ec10d02e112a675d8412864b03bc19244a78ede04d2252c3271275126e215937a85b303c416c418188e20602001c0f1000502660c48098892f020473b437f89a24b320d9c1b3227d0d5e1bf8356891b1aa47fd448388f22d0223bc4d9095111d631e864680b301648ae42c985921c92204c5a5261d10163f58c768803014489340ab81564ed42048405080238aa055c0ab08ea103c2058e3488eb417c2088e26815702ac83044538ba614d41eb4425877e14fc97f44238d4a215489688030d0a434a20fcebb212d0ff6379810a87d7174c68c8681200d0fa62518f8887cf0b5459043e3839a4da21edc6b322590f5e19091fc878b44b4361868b22710ec63548798872f1aa47b84373864243ea1b6cd710f690dae0a7888886b702b41e843559ee60e3a19cc5d326050c96240919c86471a9c2e990db21a50c8634085e6863b0d9c42a431b8ba617d2055c0ab20fd0c5e269939d25690c1677284bb0b8d0b662409212859f168459442cd82ca505a165c6a70d523282164c2c90a762252164c99d0a6a267a15cd40b0b910ac629480ff03f10abe02984f721f204c2156c2ed06ba0c2a155d0cb23ee1b6a154c26105470afc11a4289a40a1b6a13ac6cf05de20ca047c59f09b21e9a01dc03b078a1c3c0474273840a201c3be86910bd109be2378447084509660cc875684af19b436b42538a3a4452120c5d30d721a5211cc4d3085e0f0c27f422f979e2e143a9422d8c064252115ca0906be288a114c36706c22b22113c065162108963548d48844705ac0b881b70add088671584471c5108768168f3c83e3079c0f88a8a807300bc01c803b1bd9086605883f4841f006c012812c83e32a0c0f383b9150107be091811d113d07a6029829a83cf29ec54141e591e2271c08a894a838347cc36d41bb831e012c0c641ab80a201340c841a984e24ff20d2c8550d16179a0cfcec5212241d41ed8e4a833b041499a419b8c521e4c1a3419586c21dca0adc10102d90266070804b013105467dc8243047637da0a5c591165104fe014813d857a0a0209dc53f2259046601280190425042e2508660820f1a7c18940db879613fa057cf910b9902b6013801d0255001e0038ead1d2e0a2c75240aba76a103471b40a98bc250ba053c081054a0a3c89e40a18ba63ef2048c0f1218d02361d7937480fb14d49a44077875e2faa038c271206101b62aa84fa80d704a49ce8d3880bb10bc248405b8c7e04d2009c1ab16f234bc080906e801f1b34006c6a92851002e0808eec8013156c6744007800e40641498fca800f0a641478fbe800b06d45c14003856e0962000c0a71c9a002c8db80091caa00140538e4d001a361c0008007019202dc001882b1ca600cc28380691cae1be40f790af0e4e35f412a82d51d4e0d6a001c00d0006003c003400b801a000c003800b001f016c079400b8012395400080a71c9a001c0058e570a0e1caa005c00b1cb6002472a8005014e39340068d87000e03240f78d7d1c9e358c01680331ca60934107400b800e03c473180091caa00140538e4d001a361c00080af015603241b580690df2094c79a40098006000400582af0556396c72b80091c9e064c78f4009814e393418f80010556395c00382a71cb200140068d870192358c01a80331cba394c9488e68800b00346c38151000200346c380051cb60aa40cd8e58800b0004057800e8007000400380ed1cb20a9472b82a727ce3952000c0a71c9a001c064800d1b0e00040568005000601ac2ec400580da39640068d870482001472a400380020034036800701e600247308e510026397c0538e4d1b0e01c472a80030df21c9c8b387111aae140c2f78e7d107500260538e4d001a11dc00440039ca201c472a80a71c9a00346c3806d000e03cc72c80010026397c064806900ba000c72e90bd251617bc281922921ca20ea038c0010026397c038918b1ca501c60068d8700da396400380c900e24fac72b40718002004c3b18e5e800b01b472c800d1b0e00149e3406d800202b40538e4d000e03240068d8701e2398c035d2ab0026397c0068d8708e6399c306806c8027029c7268007001a11c423c8e630bb200260388e66800b079c00380b7046e498a000c00900023954002800f846e029c7268007019202dc0068d87045a08cc89b8e53048e396473480f101da18147318e511cbe1cf42be4005811a00240008e55000a001c064800d1b0e015c03e9170800b02140418e571c9e07bc6be4001821600240538e4d000e03240068d8700ae34cc69b800f1cb2004c00086f90dfe1c0403b87470ef639441648199274a1f041b380831f6900060858007019200346c3806900d600040024077a2ce1c9c0538e4d000e00346c3800b039a02449618076802700240538e4d00260464002408d814e39340d38e670db20022035c007014e39340cc8e510bb2069c73380c9001a361c656923b1cba4f442088e5f257a3992002c00f1cb2042c0538e4d000e032405c800d1b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5aa3fed0cb03291fae1b881951096432a1b8c3710a061f4e80d819486e347a41b880170042084a1b8c19510d61b140fd80bb258a096c8d0863706221a841b8887921361a9c42e47a588063ff23acd30b0329170e2eb930c8b1700cc12c4229806209620cac86b045202cc2c586af032a074436b85c3024e216c3ac83148eeb0b9c0c9419590ee22040ca886b110a0b5c162887f10da47fc2a186671052210c36186b710d1162e2c58557032a02fc435888505ae1c54032805f1515162e440886d10e21dd4443822910d61ed40e8801f0b16044c188818d234e288a3bac88110da21c42a0819510d6221416b887f04520744162855310e6173c35a848f1d7a1b0a2c5c541032a21ac44282d710fe08a416288690d6e1b0c42088470fae1bcc7d4866710ea123c2c592d08453220444285c3045221a435b819510ca21841b3806500be21b43d281fb04b621e47b288710f6621dc2a282e5103e1dd442647b38a8640f23d2c88510d6170c11488690d6e065416b887f00ca018400f8017062a0c3c0968a230f6615e489a88768b87221c4404229910221f40ca886b110a0b5c43f82c51d7e1f4a0cac881110e08a4435806300be221413081fb0ffa46841c785c50b863adc0ca888110ca21e4430885306ce40f20cac2290ffa21ac442838f0b8a170c75b86b10dae500c33a81bf2342017c031826103f602fc05d80210eea0c1428084f91aca21bc089830d0fd643d445487a511ae220c46988ab0d4e06523d2c87d0f492176432887b10f221d44308d6f06ce21723fec2290ffa47b489947fd90ee22144358229091e02fc05987fd11ae234425f88c50a7a1e3c86181bf24891ff6a01887710d6123c05f80b3097e1e3c30981bf113a1ff42de489d8a8614fc45b47fd8ffa210c3fd87d7225e1b0c46088d5119e1a1c9c648859436218a437c63f109908a650d8229110a21bc4408fcd10c6221c43e806300be213413081fb0f4921be50d886310de220242ec80310b921be114886f0a5e47ec43ec86d0a7621ca437c229110a21ac00f8017113a07ec45992d10b8e04ac2a2884d0f4b21b43e98841100e21e43d28fab077621f431f886e9167221444e81fb10d6019402f838f0b8221b445980aa913b018c02f8260910b08a44428881113a13448fd852f110e0c540fd84ff11670ebc3d2c8690f4a21e244ec8850452155468e8a65062122164408229110a221e434832910cd221643580bb0166049c98d463790d6007c00b86368453221c435801f002e08a431bd1a1025908a611488870226286c031805f10ee227444288b704c214fc0fd9203117e228435b86c3084a42ac42088b311861f5c87f863711792276032805f1139221e443806500be155c545ca8b10d9221e436806500be221c545d2030155221e43591a1110e45349018a82910f21ac032806106220e3c35092430aa508a650d886b00c6017c462888711a209849018a8b2342220c114801f002e04b2545c06500be231444ed2030f83155c055422983f62a0c08a889d1a5e22ac11488d7077a1f02541c06500be36ac7848f03080636ba50dca1b11012a0626282749113049c444874894f7049c3a48a658d4213ea3e9c7d30d8528d612482431f6d288e03280611b45286e19588689413358409a4a078c822132465c4031f4922c6262935c86e70ef42e98372914721ac0598017202a2eba1a9c2f306a5225609384fe88e311c41f248898d4213fa42fc1270a012176366885490b7049c5a6485390a6150429d88ca90a722ec29a88b69097152c9728d1c907708fc6f5483580a65072416c6a71f091fe69d58aa506ce286a3f5c4d321411f4e35a86b7114511461dd84508a4715ec29147ad8f5a391c6de90828fa3015416e460f8d3e1a84a1e860e8f9f18ec15e92188f8f0aec0fa47c18d9e43723d7c36905111eb66f28ee91c751e9635b8f468e6f094c39b86da849f0d9412747a18e1a14a20bdc7a11cf505de0bb817b02f23b8a0bbc00102ee3a323d0ce0b02fa05dc739479f81ce0e3a14ec77105391e561ae8ac08f27497477a838e8a47132c1b5424f9a3e04542914087849e4702004c4450011021635386a91a0d02060428081010e3a7a241d09d09fd020e04184828f1b132c62d477d8d461dee27084df005516be34e85ae843b40b410e8e6f08963d323bcc0ed070a0b8a3bbc52f0af24b623b9c6db0b920c942e347638d9a3e123b0c53507b51d761dd94428eb70f746c7474d8e9a37340cc8db28eb3485c0c94757836a0d3c7dd4747992a338c1de8cf08e8303c471f435386f20d4a39ec5410a7e2ba239dc35d140d1ce619489408e6b23d408a894e8e5b256c4b5853512b91c26765800081f316342b94037806e033c14780f8835b06e40d6838b16e103e607c817b0e111cae5e886da8e4b3eec25e80bb09362c2a38dc6a3062204140cb471581e212fa387cb0f13591c0e1c48be5071d1c0635084d509ae1c843a446fd877e4d6c80346f988ce49ac23146e98ff216da36fc48f17851a562e990d28d23163c36d46818af24d5c226466d8d9a1b3c5974647875e3e1231ec4c70de918de29f8fa88c5306bc5c24625811211a22ffc64916b517ce51a853f146517c62ca86db1eea17660d781c08b9b1e548ac40cb81963e622bfc57f127116d64e688f7022a25422d7c111113d168674387fb0d52) (ReplayFast.packedGroup 6 0x5c1df814900c613b465d8cd9098e106c8038685084a33142828f6d0a5e14d44ff8cb08a0b0d7c57644ed877e052490889a1083720343ee88050fca131c383924b0ac213b420d8505034e2d9439787a30b0e3c942d684b720e1114e6249211100a20346268c430fca1f7422984c70ac2492c620852f0af2149a180c2cb00c630346028c09182a303c1df84c70d66174c22987d3084a45246038c0b05d20c041ec8b2b16d2040418842bb93360aec2ad84390aba1a643184761804a51821a1cc0d068630122adc64f0ab51a061af8aea8ab7156c64c8c0319163254359801700c6149409d912d192214bc29a87730b2a32322adc61905760b2c2ad8681194232a465183450d661a842618063106e40dc40582ed1ade353c5a8475983720702340c2bb0c32156c26183cd05961d841df89a7067e3dea2adc3cd181a301460483bf0fd6156c21cc65508710d0e1df8c090686303a31bc2ef174d0d062228f88867f018c2e99211105a2014031833f0dde1acc35d8bb885770aec1a086ad1a450d0e908880d0fba4c2c9254341857610641658341191e32646018c8b06861acc3278c9486870d0c292c35f15c10d0e26380630276008c8968305992215e4297865506090d0632782bb217e0f3403186190686302465c8c9d1976087c7bd882d068218e48104343868626721a2c35f15c50d0e31c8619079a0b2c03184c70686304c66f8cd719a24a7c35985d31ef640841a291488687131c31c861908320f3416580630ec20efc7bd902106860d0440c8637198a20e49c580230f9a14bc3404343877e305460787eb08a64844603880d23de149215dc2bb0c9e0d0c2ae8c8f1806322c5708c95098e0d7c865852f1926322c1658063106e1e6440581131ade07ec1028315169d157632780630eb2193c31182cb134a214c6028ae3187e005c1af8ca300c6213c41b91ad101635bc0fd820516a20c3c17482f505122ea41b482a30d760d2401e855d206d214e1df8063219614bc92587db0fb2202c9088c0f15da0d7c42a484b86be2b2a3fec01717be0b5438143438576266c32783cd00c61d6430c8761133a0efc810855b1ef61fac1a186d9209d1fae1df8c15181e1acc2128453181616546034761802e018c6068ca115d6334c666835f0d661d841ed813b195e14bc66185950ee50aee15d86ad0c6318c436b463780c620b215dc2bb0c9e018c31b8c991806322c5708c950d660d7c896813b0a6a32441ec8c8c8c6f0aec31b4759981232e464e8cbb15ce087c1af882c8c6f193c85683cd0596018c30c87590c6e30146518ae306be20dc4058f831ade29f40fd820504c62d449738b728c6f0efc31886368fa71d8c607475980c630346508aeb19a633341af86b30ec204ec65783d9198518de6ba86d685770aec31b86d52431156e83b906b0ab63dea31bd2b1079a1b5c36c864f0c3236046a88d851aea156c65c821f193918ce0898d2e80bb10bc02e920f0ae50eae65483ab19a5184600b877b1e7600aa284c58f0d3a18d42b744b9a5c24c2431992de86e3134c35786db252a1da431a87570d450c0e49e820513490bee2a5824085431a8c0abc01702ad090600b858f0ee5088600b82fa80c7018c4c24195802e082c39085e10ef902fe00b8bdc80c7005c5ee8062817b154c6b38b6b21a902ee2cf83e10a12193c86a40b38b1e1722044cb29038101962cf852680c71b3c4b74061973a064a02fc58f1345008e36690b28043005c0918b0c803f08846cb4017802e21ac0ca80210046007c18a90cb0a963f1431b86c503a21ed402f92c50db21d042e5405f90f6065401190cb0a96402c02f887310e20dcc43c405f832a007c01083150046432c2a587190a5e044c80588bb114e22dc44686cf098a0d7c1d8401f80460654805802310d6065435680bd0166007c00b805f0ffa152c43685bf0262219c4399203252621c454184c5229a0c2418383032342228c5d782c50112026c17088651fa24b141508879076e22a443d87710481017e01181950042018c02f801f002e432c2a5813110da219c4398871240601840328863146a36c41848df480cb06540108065258a478c43c8865040a3f72030c86700420194030887910ca08146884023832a21ac0118021061e18442bc80bb0716288c86583150a9e049c3ab9295017d02ee0ca802300420c3c30885791446432c18a80bb016623342a7885b03ad02fe0ca861110ee21cc2bd8874804706543628195004202fc059806300c2008c00f80171fee185c25f8d1d25ca04c41e9886d150621c4433886910f20ef41848fb0804306541b88021201621ca010d1e906e21d640fd819500ca018430885790fd6212c3e9852d1446130c18881130042231c43884eb0fb6202c2f68878804321ac8f4801f06e2212c00b81950c2215e442992030fa6288c188812d09720194030852d09b21ab405f80bb004600842538fd1042605cc798825b2392119225cc195017e02cc25f93970971212e425819490a71b140ca484ba5ca21ca3f5c1950c2215e48f483710eb207ec435806500c2228445d92e50a5a288c45b84c309b20c4435488bd022613ac36687db0faa202c96988a705de1fac46086bb0dde174c45f47eb8c9e22fc7d588c286e321ac3f58371032a02ec00f87fd0a9621dc30885790af621d436d837922661da494a924110b6)) (q (ReplayFast.packedGroup 6 0x28f435b81d125a21b0c24788470de60d5219fc3bf067e008a20dcc3f00fb269403e841a889f401c5d3441b987a313455e8341188901f64d2896f0596212c626806310aa1f6461e8b9700fa1adc62080230a5e17c21f2c0170cb23d821e0c24b1bf903e600b858f18e61b6c8c0837d1ec2225c24380f925a20a521dac3bf1a7e0dae413810a8687163c32480bd26cd0d061df8425067f1a143438ff50bcd008e9c38fd8802b1b6c2ec936a801b008c0069397002906ae4268b5106522ea2011c02303564bcc00b852f13fe0b220d5c00d002a0b2c4b789ad0c82213415d806310aa210c89781ab065219245d941c9927a0ca44ab4023804630fa0bfc0630c922bb43f68cd4804700545f6802305964bcc425806302fe31320d5c641109a17fa0bfc855108619248978c4881fb1924662402397da005400682cb0c8a281c07e8023188503f642584af0c8205fc29785c70b9e1b8c07086f90356025a011c4af01fa212c0318017098e12bc3208f6d075e118c8988419004615e42e581c90ea506ae00e90d682ff05fc62140fd8a5e03f4164417f898e06ac517814f022a3ea43ea87df0fca1cfc2b0817f0af21d2a0d5c06316c23a1c420912f0bfd005600682cb002a26140d58c05002e0a245d4836905de2b8c37b8fd1194906ae4d5800d002a25bc0d589a505763f444908303289626a2182c0170a9227fa15dc35f06ba2a620d5c2cb001a00544c2896f134a26841a190cb0a5e018c26381ab0682288441b83b1060a202c089831503f635bc15d430580c60cfc505828d148d06ae2638343219614bc03183050a9e131c1d8938b075e044c0d54305802e0a24182895686870d7c49041ab802e2134144837d06220c5434f82f505ee3a4c0d5802b220e06445e7845909162dfa1a0c361098e018c4ab833f829e213c1b591ad067d0a7614e8faa867f4cac8ac4015933a00544d64305802e0dec1be8897002e0dec1be836903a2172c2bc85990b9a052437d430185de066a156c35f15e50056165800d130a00544b78301060a005c03186d30f0620dc40582ad0d6e0ca409d912d16ae14bc29a89ff16a50ab65578b1f040a178c81e84e705590c164b780630d620cfc65f84c7176e0bbc1a086d70c7e336c57885d504e20c143c8834b068e053c1b487b514910d0635b80630276332219fc33f15ce213431f828d19790cfe00b806310aa131c19f86b7060a04ec89685d50a5e213431f8cc713fe223a19fcaaf109a18fc1468bb4860300544b7835f15ce0d741af800d1532131c1af82cb10de2abc35b8aef0baa09d442088910d850aee3278a44802b0b2c6068cd319a21a0400a86b71761087e35b813a802b018c09d912d1f12330c2978535091e03f4657400d8596003400a8645043e325c6478c031916324c5d384c70576447c64a42bb8c6e175435d82ba843f267400a800d0c8a0b2c19f821f060232f42ea935f14fe0efc5d6911f1976484440287f526050c061df810f176a131c0318301223e335219fccb9181a333c263841d00c619246668bb10bae0cfa14ec29d101d0cfe17786bb102a207431343018ba60bbc35d9148843f087c6044015802a266a15dc063102a20747f0827115c1005600682bb0602192400a430585de1adc40a401593420d041658645068632a465186b3002e32942ea841d116a22e432583050b3a10f41da83c1103a208440188090f9a35bc2fa85f703c20cfc26584cf1936005411787b7016a0b6c1f2847108f2113c2b1814f147e475493f86d920850cfe031833e8687131c1a18cdd19b2175420e80630b3a20745dc82ef0d7620521a1c4c7021e0efc0318cd50ba61acc8a482ef17690d061658cb91942191466783410c9233321a0c4c719a6175c359841d00c6189c40e881505de2ec2180cc43188e0c0461f83bf06810c06322800c857700346068c051812191410fc10f182100364cd800d05960aec4d28301193a087c65e866506be2b9a19fc81505de2ea2180c9a50602043c4ce4301934a003418082bb194a4e44263833f00c64c2c7b6433f86be2bba15dcc11181a0aec6024301933600341808c9d180a3294650841d068a4d92180c00d134a0c0465f810f19b50c06165800d079a0cfc18089a5077e106c6608cbd0cca43641b0880d100e290c3ee882700fa2eb465586b7084a32dc2ca834288370b2c0068301134a106c26383bf0cca0efc0318cdd11363db220dc35f077e0c145774343802e196436d82c3264245aa19fc6190602269400b83bf06860cfc6608cbb197a1acc2129375196e14bc14486d90ee50cfe1df8343098e0cfc66a8cd91d1e5114332853f0af214bc1b08cc5266e291219fc4c7077e484419f8f7b083606cc7a2434398860d066258305883a3552180cc11181a0aee604810f883a0efc6aa400d933626744d08301077e0aec00686ad0292131c865852f24961f543f285610af21b6c5b4810d021e1a8c31692b086030c0415d800d02920b2c65c8cd10d02432c2978063109e4e2c3f283410e0d0c06006864f0686300a006c64f057605241808c8f1932300c6458c950d66018c292800d225a04ec182430185760b2c18084531942328c1a280170292018c41b884f101646b46b781fb187e13b43d7834889db0ba4176873288a70aec1808619079a26940d983bf1e8a052427684532356043c5b486da89db) (q (ReplayFast.packedGroup 6 0x5c44f45cd802e22920f7c01703dd08be00b822e8b3b005c8c34197802e065a03cc01700f1161e00b919c8ac7005c7b04561802e2f3a2aec01717c90dd600b83748ab7005c3a94477802e11da292c01716cd143600b8b0a8a0b005c44b44ed802e4da2267c0170e4112ce00b925e895f005c78d4471802e3c72227c0170e09106e00b874e87fb005c37d43e3802e4a621dac01720890b4e00b82d2818f005c063402b802e00aa1d5c01721390d0e00b909e855b206c409429f85e60e045bb86da84eb045449e40fd898a18cc37a407d945e0d9c56540158b1e1e9a006c00d04ea03f426780fd001a09d403e80152036191432586ad0b1e03e436d8649057606aa00acc3f01fa09d400684cf134a25bc07e8275001a01f4156801526be31141a1911f188214c42628641095e312c53a8c490baa4e541d78acb04e208047c18805101e1fdc3b8862b053e10643124343859600344b7827500fa03f425789a5055a0054622935f223e0d0c6468cb3077e19921a1c531098a0b2c03188551eda200c1df81f10e8e3e0c57040158c961ab42c786db0c920aec00a81aa857706d40b584e10b1106ae2c7909b0dd615ca07ec275001a01f407e81ab187d03f613a807d001a03f40d5d397089e406c0bfc59f07f903f613a807d001a25bc16589a5272e03f462280891096018c42a87d91882346461e40fd802e192c2c786450db61d9c63981b5029645ac00a857309be4d3a03ec0fd04ea01f46548641035503f6006827502fe133c07e417f802e05fc13a807d0c82003432580fd092608bc324842b1aae12cc0e6809322624a840e1819281fb003403e82750c821b5c322884d068625bc1658cf90a9a269407e8cdd16c22bcc13882051ad62db46ad40fd8576018c42a8843225e03f41d5864919610eae03186b5027505fe00682750756133c006827500fa0eac32283b512de212c32082cb00c633e4623817f196a13143cc8a4b0dad05fe0318855108605fa1dac58f0c924d9c2298552875700344b7807d04ea212c32082cb109a0eac3228c4707c60ed462643e389b2167c24986491aae4d521daccf900c621544278843225e312c2ea8c4100c6131435a86ef05da17fa1d5c58f076a154c9b3407d933a09d400683e3099e01f4156841a80fb005c03e8275001a163c32483ab096a12b47b043e3802e01f413a800d08e213642cf864b16520f8c7b04471801a09d403e8645089e106e4b782cb19f226942768063083632d466e8471177213142ea87dd05de1af441844ed80c60d7c5798ae115de2b941df85d5098a1ad455782ef0919139e00b82e90f5e1bda227c0170b1e4b4422786d70cf212d42568bcf2395133e2cf864908a505fe897817e895f0d845174471993232d468c8cca88a714341f043b5802e163c26c83b4889f005c2c78699076b052c3b342ad8c8a09d600b8275001a0ab44c28fd101f2432c362828906f6153c26c859f230a3da432e86012071022626c859f01110c162178572833709c40cd42ad84ea0034182844f076a329c1828c9f19165084156827512de0034165806321963e241b08a3f07fa153a227c59f20350ed64cd8275134a0c14865852f13460ed44d543fd89b21b6c1be894507fa124a226cf4120da41cc8308f2316310ff695881410c5e4d1c2964305855a09d4006830513390d5614a8572860b090429789a513360c144cf83bf0b1e1b6c1be93490fb61f2c1aa8573068e0a521aac0170b1e1b6c20c8487089a2f9436f4347802e4b4403c91a0855b0ab44d54345802e030c8e8916a855b269400682ad0b1e167c61f8c3d188a4bdc1da42ad934a25bc00682cb00c60ab442586f1104e0d14645810b193d0d1613a930b12de269442582cb1336018c42a8803077e3db43479006855b0904297884b133a1b6c1b48063109e46b41568f6d077e266a156c4c30d26455c84d427592de00341658063134a0d5413a8ca9055a0d142bc858f0b3e332c67c8cb5098a1bc47b687fb075e16dc24790ff19ba1fb4579434599be2ee417782ad1952018c5798345196a131435e903719b20a343278cdc868b1364047856f19ba106413892ee860309c4180427593560d544d2896f001a0b2c1a382750af2167c67c83fd06be0d145748bab06be1b0c42088491a7e20041d785b7091e43fc5578aef15ca17545404275a5e609d4031912d07fa1adc26c808f0ade4de45da427586be09d435b8aae84eb0d7c36188410576206c3588aaf0ede2bbc2ea8275098615bc20c859c87fb018c5d5912c868f005c00683550b1e0d1c8c083e5075612ac7b043ab8b1e02f42e34347987e00341a3852f04810d1e006896f1096269416580630b1e213c41b903d225a46b437986870d121e6436d83690cc60d241a382a5048a052414591e526f215ca1aac355194e322c65483ab193e4bcc5d486b70d860ff442343ab86aa32a44b7800d00c609042978ba90d6e0d148964355879a0d5425b844f1932337c1d58ccb0942155c979906c889f0d544d2896f0596018c227853f224a114c332882d2652193c662445386be1cf2227c33f13350d564d5800d048214bc2c789a505960d5420d83ab00c620b47b68cd90986193c2b7937919b9106e0318855225a200c34286b7089d0d56006841b134a25bc1af836115e6005c2c783550a5e14d44ff933714810d562c7833f174e) (ReplayFast.packedGroup 6 0x115c9b89055135100360a784cb00190aee02a83aa83931abc504405f8aaa351a006c5bb1f4d00264d58957001a26140e480090d5e018c05f90cb0d8a14bc4d286a7079611141b082ef09ea0a241b482bb0af2017c813899b0ede248437b89a889eb0d8435390cb0a961b1c031899f1342148c4d14445930a02fc4b742bb89a61abc1b89295088a0aea229c2d505a2031a0e4c453039226b2229c9ad130a00242608453002625ba229c985134a1a9c229828906d2255c17789210dee193c4d4445388a62694031800d12ae1adc177912d134e40dc297882d09860ebc27c44c192ae115e195890288a70f2c1b3892080271a241a98012889b13442e644458eae3e4a1e5c00911c90c0e2cf8452824b172c8e881c0807702e406181d4802f169c0634009930a02fc00490cb001a005c01d89850012049c09289211fa20e3c162896f134a26a4181829c824b005c0048985001a00ec27b8fd1039a071c19e9177024a40cc1a2c465033f121c342412598e61b6c94a84e90ac201ee2408464802f00ec00686af0dae01ec0c9818d012a118422c801709fe00948d5844c80f70034004803b024a151c7e8807b0986018c4d2893d133e255c4d485e5124106461c2863280f700344c28009039a00ec35786d709fe11840c8807b024a071c7e886850b46018474986a3221e4b1408fc11f120504965a583ca823f24f41938956807700344c2803b033e047c35786d7024a063c1c586d9089a18bc32140f381e61582092c00d0076067c09293f11309067e4c281d10012003401d81bf024e432c297819e803f007c13ec8c9088a112c6cd403b930a003401d84d309ae09f43a9818c84fb00344c2800900761c84278854b0a5e06fc42d819f80c625bc4d289ab134624f44cd86a7030f0d745aa403b89fe00ec0c9804f27e100ee27f915f0d5e073401d819100f62e742d1868480f71abc2b184870caa1964226910f224100ee0e686d7009e485c1e8921d062a0bf2004c985001a1abc36b80090c7e00ec08f8345030e01ec26984d109e613d4387876702ea07348c9819f075240cc232419f8db615841928659033d01ee0c3800d130a09f40c780090076049c08f8345024a1abc36b917308ae1d3c2cf849302be461436d870708aa158c5b5837b005614b40f980d309821bbc03d44c181e60b540a8890288af00343578985001200ec0c3827d031e047c1a286d727de115c22686d90715113639f86da84fb00344c28009007609f40e6844d0b4e1a1213ec00d0d5e2614004803b024a049c8b9833d030e047c1a286d70c7e155438793ef08ae15d49f681bf050a1b6c1bd877916ea2bcc5728ae715d22eac2604187801a2614004803b023e0d1435786d722ee024c22f818709a213cc13e83fd8db20a2213ec70f0ac6196430c827d1345061e35786d708c2024c8bb818727de11342d485a707fa158415b838c889b1b6c3a5837d0e2d0d1635786d703a20d140c784390b1e2f0c22a876888732da40b9859b0db50d16049845f25a21664036c5610f6900ee35786d70c7e00ec1a284ff00da118422b81910326124c0e681c7173a3a4c351910f0727196432d80c6868b1abc36b803b09a6135c03084610e6501860308190807707445d7818d08c2117c27f91ab25a100264c2800d0d5e1b5c1a286430ee6047c004803b0ee21d3c0c781cd038e026436d85a70cae031a04cc6550ac100ee092809927e1002600683450d5e1b5c3218773096e05d427285550e1e1cac35084d309aa10e427a80090c9e18641fc9091210e41d48468ec5088a0e4c068803a801300343878555024a047c35786d70c8612dc0c38099013602d405c8143043216ac327844d0c3242447ad9087211a3e3c00490928e570d1400686af0dae190c3b98555024e1caa3b9c7210aaa1abc36b84d109fe456ca0f874f0ee318bc24947219a8e13ec28084d709aa0f44390804f00c11d9e0c7875396d246ac36d419f8c32067a3a7cb69170a05ca3a5c52d0916158a39fc76916d11cce27f87330a010d164c2834500191b7e07891a0868b1abc36b864303a20d1408f81250e961b7c2cd873f02e613cc0c78d4b0b9d1cfe0ab873f0d451d2e2c7862f0ed11cfe0e886df0b363a4c36c818f05ce472a36fc1d125a21b6c6a58b69031d0d165e683450b32163c36f4345868a195437546df8b361b7a39ec6590ff913062bd84c08e6713442aa472f884e1c52395c6af09f613e409290c907a11a66639869903811c8641a83d08e3706e4296426384ce3e5c1314707824a047c35790c905fa02c49f7852d0b9a02a438b870581821a62381c2671eba098a380c84b17d91bee0938b4a8df30bf410c46ef84c6388c13346df8d5e1b5c36f841b174a0632375c6250836031c07281928dc7030406181b5035e0d14312845f031d1b7e27d84ff0b82064c0c68461009e43cc0b943cb824e13fc41783cb0a1a0c4234cc0c30cb909d613a88e48d27083c189422f8c9608ba344c37900263fcc9f0937f05aa075a006c00d017e26121a9c58f25a5004e1bc92a506a63fcc9f082d10025120e071809c802f005c2414685802e2f7a340c0170ef919e600b877a8b5f005c2d74665802e1dca200c017080118de00b87008c67005c395462b802e1c6a313c0170e050c9600b832486db005c1b64289802e0a220cec0170339189600b916a8bff)))) (q (q (ReplayFast.packedGroup 6 0xbcc28a86fb0e92049c41790f702c2133a28ac06b109210e45cd8514859b22dc44d81df19022e6c36188410fae1f9c1798c5518be229c0898d39041a43dc1668149282a31c244dc06b0872226c5cd8023159e22f61b38a32916f4fdc035889b087201ac4248b9b26ea0eec03e489b94620d9c566484995b60d9c51d44858d7e14bc11584f515f510ee3c8843b018604cc24248318d42212484d481d877a0eec4d7479981861e623f2c6590d09135e35084d709aa133c189477d8c6e20bc43346098c26075c07380ef0c1209a2390c3bd0776305a1bfc6b109a23f341bf81210b99139e2ef883080d71924035407780ee216a035c06b0efa02fc39e87210fca2074352912d116e1adc0898be915762e5427383108e431df405f806b103a1cf444d8bd90e4244b244dc89b0efb01ac4cb45ff8bfe1df245bc6a510aa44b43ec86870d6e13ac5e547ed86da16aa0fec6b1044e1732035c06b0e7a07f400488c50fda227489686b515662f4c1468bd68fdb01ac39e8009118a02fc35b88bf225901ae0fe87ed117a002435f880900d64f6445b406b8482163c2a982f300d61dec9a985fe917b2c3c45e88b691871a8441780da8fdb07f400488090fda22da404c53b13151606093858083fb002440480bf0e7a23140fe880911370a241be8659017e158416a838f039a21d40df80090e7a23143b88f6905ea0bdc617814110fa0fc43d185790d4a44b435b8ed917222adc2738be090fb1bdc26783149013002443e889b05e6202445e88c2879713647b4859f079522f63658994913721f445e83d923e618a40da8a63185e1a947c4848f0fd520264488809051a226a45ec0090d7e4bcc35288bf10aa44b440186b7117a256c8718ba290fb1ac426888c705e643b49d885dd10f9231e0049009118a22fc46393f91745231e45f9009118a1a94378912d104e1adc4638b9e81b70bd437b80db0a19231e330828d09462ada462c543022d22ee81892c920250ec601b904a83fb1a9445f86f1108207f4896903d0d0e1adc0fd88bb062a044c1d88bc91562139c5c648b7916e44b2461d12d0d0e1adc45d478d8f1a3162460c58f178617662ec86da917f1b3c365897e83fb07f436188bd8d6e258a45dc30f062207ec089903d07622f123b8c8b90d620c3c18886a3041a1dc245cc6a109ae135411048b78d6a1adc4ae48b58b4e15823cac795153a0d7c596479586c61e52246c4c7091922ce4598a2b06ce2b12459c35f06c22832455cb3906be2aaa454c92d06be25ea453cc6d1da2317a452c289071e196416a856091471b3c3658b928b7316e44f448a18c8621323fac7f505cd227e013843a90bb2174502835f1425227636786cb172602fc5d147438e860f6244bc2eb172909e634e869f04f20442447c1b90db51a6e35b86b317cd183e34d860e911b4e8413448838c96220a443d3e11fe64bd491748859d9a39d46ca8f5e910708bc05a81cd09d921fe34386b70d662f1c43f8bbe91030a24325837d0aba13b243fd38f17cd214e3598852887310e451b487d8dee34ba43dca3906ce2b6243cc2d704d609a493c82bf071121de0de838a90eb1d5c0da8133062121ce1af8bf690cf21a4106820b10cd0b3e16784d9128a4c5a438c1ad071606f4296486d877e1232435c6a105ee07e2434c30f062a048c286480f901e2ccc1af8aa490cf1434010831090cb2e2c1af8aac90c7451c4ac4861861e0c4408c93b28d270bd43494343a0ce0d0a42ec36706c22a52429c6b50d6e2f52399c5790e65212e3c88d468ea73f3405687529093163c3ab86da907344744b4444d8d5e113241ac50d10631bdc188443986ce2b5a0afc43902be163c0e0482195ba0d7c5ff481d8d9e1b2c61c479d87b216548c0856086ef03041bb879c902b0d9c1b18a12901f0d741b18ac4901315044e247138b1e19e4389856e8ad71a742c7856a9003352c0c747f7820604b23fac04d00a2064a3f6c6cf0d962ff23f5c5950b951f9699389ca876b0e2c2e483b50b9d16462c885ca8fbf307c29c8c2280230044635853518b91f7688781028fa723bc4da808b12591f3656b835f17f11f2e1b293048f6f14e44ea41fd83fa27a2115c22b06c20d9c55f47af8052007410947a78032026a344c6cf0d111e8e268852c890b4a542428790859f136416747999a7646a494a479189a60f0a3bec3ab0d451dee35784d30d45182630486d50cf9138626f84e108763c842b947738a76242237bc1290ded1d963b280c68ee304842ff475386fe1d4a3b3d2af09f51d4e1e882e48e97250429a89428e7f0f7c3c7473388321da2395c10102e11c864f7853913b11c1e2ca86648def048401544358aa60db2218c58d0ade4dcc9688431086a4d3a377c48b0b0d1a263658c3483df34bc179830f04160834358819d0d1217340f785db024216aa344c19d0d451946956832915a516962d290f68c67133c1bac4db0b99059e179830f21ee059c1ba85e583a616ee16a838e8b570bcc187820d21ee34bc2d2c1010259160631b84fa8a4719042c042b989a23f342a282b889eb049c37d84fa8797155c5b5852686db07441b69336823f194432980c6801300241e5811f00120f2c260d1d71099047e9af811e88af169436d81b5252911162d581c0879726b44c283cb00120de49b884c0879700244c2896f0d4a24844ab82ef0c8a) (ReplayFast.packedGroup 6 0x1e963d2840d080e3fe23d2c7a5200500c6018802f000120266cb8d9d07fe3662068cd911c06034440448599c2a0ffc70b48099b7237446ff80831c0d0dbe13482a30711071612e819b862a01147e2406980d2029640489aa80d31b14865901b0b5616b411b82ff033617141c5838f10ea096c12f8255061e0c547e2836f005a012c0e283370f0a1e2c8b386ff24fa01a406580a51d0639ac8e98e84838b288c3a281c48337406c2f2819b10b208dc17f8a23145928c623285cb0b1e435a516d2c50336083c2e38051144a0b44516924681af0cdc3c586ff00d2032c06b8eb908063aca516d2c52036066c10785c700a2289412a801d0bbe0fe4025802d0b5608dc17f8875070a284c5164a2f881a100c7a44a13866e1e2c37f927d0196284a516c7450b5a07163a683370f0a1c9c3738a1b019b03340e24a2585520e222e3c6b1025a0bdc08291128337066c80d85e50d620c4418a82f7041a133c04b86d70c86119421387fc86030c042e34a238f120cda0cdc2ad07a6009c096831504b6066c1c443018dfe1e2c19b42ad80a6015418a419b87a6009c096852f06220ba42d58369258a0c04156819b12e500de70d8dd71c2200dc6d74a2181963b0c2068eb4943f00d47484a1b9b1236449618d8a94273a342038e888dcf36d46ee92c31b99171e36e80cb0dce0002244c5c7103e122487443438d3a0d0a13bc0f104ed283e32193ad08c928368cd81dd02520c5223dca090b8a16fc1c7838b04b641ec18786a10d3e0bd43ab887d252a0eb422a847a941745dc2dd80969413190c502c4f7102b0f2440a49ff93e214dc4ed49c7896e26a645c84f909f60f2409080db044126868de91c10629265606280b921d640724b7c82b216e0c3c8c4831492631ac41798d2f118b139c46248d787161b6c1c480ed24ed139e34f85dd09cd22c64ed88b113f12026490828d13490c064ea88e9124e25744ba85d706ce0c02156c4c526ba06a6404892d13e625ec15681a88337239c1b092c5138e24942eb819a91ab1204469c715264a0e3a468c4650c8514ce15b865c8a6314cc6598ca50a62331a299c8d1260e14cc68748d1a5f2340a467c3bd288e43ea0e1c05303862336013812c919343ac99248c79bc60eb2462c4f30d451b4636883148d1f1aa441b880b077a179c3478f6c917b4d6c90848b78cb20a2434286d9230122a62e986fc914f009c0b5480981fa27ca215c4d310120e742ba416389263da421581630055226e62983bf18b90226a09808880d701ac58e487f90fe44b2448c8411086222640381a480cb136403241678996059a439c3af1a751e3641886a284db09b43c648658d9617548a448578d964d82424c3590f36056a41fc87315a9205606d83109013134c59d929486ff435c232407d90120dfc03e4809902a40244044815902a01f2417c22710d5202603e8809130920564c7854313091fb64d8853b1335077e461831080ef01dc394407d92aa01f40ef47e78aae07e23e3c55710d51c06989898889eb1ca409387d110b5077e195890080fb1c044b3870103be1b2c3af807d09ea0f6c5d0477995623ea455a41df8e021d7c03e86cb03be21943bc41df83be2e7a3bcc3db12c91c0638089948e931f7409647358e6a272a380c9910d6e1b0c4208701100e438c004413b8276314a38ecacd06be2fba380c9890ebe1b2c35b89910e0214548964701811a12ca2e1c4a319d9005e2d480168b1b0acc11a44b38c6e22521d3c48b074d036e35080da868314fc1a040f986a603e2139c36304e5037e29c80de886b0d7c40a4377856a1de21abc6cb129902163528084869b0d343e341a58d4e0692053c0cf014d0c5e060835683df1abc18b41678d564dda07ec6b90b8501ae1b18aac8027004c297807d00d603f40f7843511222c0c1b3835f06da28942a08a2681fb01f4009852f00d603f4166836d161d03f603e80130a5e0bcc38c90f701fa1fb458140fd8e3234bc1bb820d041614bc09388b902b612cc3b48b0f0b1a059a009c013086a01ac380871d01fa22a238ec92506be25ca380c93106be25fa21ac435024e1df432486fb8c8644ca368c0531f8903f607e80088bbf42646318144886b01ac00982cc82c305841b3835f14590b36166836706be2382166c8db06c224720b0cac706c2283a009c07d0d7e34bc0f78013026a049c21a4013802601f207ed2cf0d0e4d7203ec06b0d7e03f403e81610a5e0b34115871d161218cc1af853f17ed0b362978b0305e643b42ee85df0dee215a0b0c06b00fa1b4409a88650d6e01ac03e86d1026a0b340b086330e024b3c3e64161824e1bec43284ff0d6e0ebc9ba87cc80fb03f40b0807d1dc20dfe4c48541130901f60b080fd00d608ac179837f00fa22442a088bc82c301ac0b080fd04563b8431988650d6e1b0c42084850f9918ce567835f17e1058607e86b105e61d2438c820d21ee0584319474980d6212407e82f306fe01f438c81fb087242ac34386b726ba256a368c06b0a2b238c1b3891e89eb287c1b38aac890b430c00440fd80d603f416684850f9a2e6c361883f1082219411586d10d4a4dd485585d5075e07ec444851506be2fc427a8bf28a2b1a945678ad115022afa27ac4c51a2a2d62166cadb06be2ff207ec06b01fa14bc40b84f5101201f207ec2cd0e9214541db8b9b18be03f46364749859a)) (q (ReplayFast.packedGroup 6 0x154c1648f5b202628d418f8f7886b30344125c25b0d89033e9628a24819b0f342928490805f03ec01783371012377c33e8a3f019a16cc18f8dc4814b120425d4083814a092c1ac8dd91c6e367c70e8dc71c92033c153808286b3101c7c08f4b210a40fc0d18d048497411c7218f5520fe3e2c84782a70dba020a068c9a101a105c66778cf71a1622bc69240d181a2191403440d182e2092c34983590592154c06886d1001241d448383bd121d0d660b886c484ff03ec5198571003e08ec482424b849601a41798d2f00a204b4080827f06b119f6717924d1c7100d601a831f1cd9092e0b886c50592154c0fd8e4b0c26092c121904b1056404a309c91711fe236448783612079159647788f711be239c35b8f6486771eb4004417180d201c6327861a80d301a4038817106761e3c298d19306290cee4d0817180e21a4c0348171047b0b5c1358613144905c60b8806900e21a4c362867d067608f416485530aca0cec298832507110cee03480710d260cec33ec649046114c6038871900e205c436282c90aa614c22b2c67d0c820f340f89074867701c40b886c500d20b6c164855300122df4339881f06760e6c9df433b903e1c4483a81f108ca0cec04b45318d260a1c39f82ff0bbe054445d417180e21c64038853121960b2434982870aca0c548bb819116ea0e24929817111f11cfe85b925307191b9e02987f6895b014c1e9407180d201c439f91c080e301c4373874500d21d1c9b882d704d212b4785874d903e0022256c1af01de075c25685608e8f1d1c373874510c20bd41098009003a4efc40f474780d219ac42647458d8a154a373c0690b8f19a4426453180d219a4958855280e314c41c7838b1a5e0c448ed834d0eae1594362855305923a0447988e100e2236a2b2c56500d116ae0de84ed8c9613b22b2c671071d14c6034878f08bb0c3443043b3920626b4195895682b33e8c7bd8eb502b238c2197c30f05ea2892123c31f147d071602892b48337090c964832f0f161bfc0658e9b081a3a82066c74d0f0a1e243938745019a1b9a0b8c171047e090c70e41719c0a092c7f840a59c0a4014203900c810f3fa42018fea80d301a405287a9038a05c42ef86c50aa6021c0cd41c5814a07140b8c0a507661e4c052c069014a05c43d485ab02c2091c2a98d8313ae159450042478d8a05c6052824702e20ec639e861882e3029412385e502e20c547e2804b003a01a436885df061e0bd435890cb258a0fe4512825505a2002446b896706fa1a140c88a3d090e28c407d831f0eda08743a38cf319ca0dcc67540fb8f4a03ea123c17100d21c642a782468633214c8964247a19614c451c8d27001229446898d0918760ef426286cf06c23db20b8c069147205c4052825b147216ac1238389041a21d4105828700d20bfc12882370d62154c36b92c50c86171c22183110a1a0e44313846d090e00f451187c50841091e034854f02e3432c50040d19c963f945be8247216e412a052c069014a03443648a0112260cac4b340d18c42432c052c5530d8a186c46b80a50aa61b1435f80d0814b154c36281fb10c2186c2a7852f00d220c445b89c913ea278ca2489b880df20ac89b838880d31ac403486bf0aa60b2403780a50bbe021c06fc30f062a1a7c02287f6810f08dc17f808704ba082c2d58287117502964d0806f80d21afc164855305fe290406f82370026177c7ad806f0c9a0ab4368820b079a0f4c2d580a50936009c143881f025a05c481888bb08ba3c547c78f5107623b12037c6bf0592154c72586a50d9641d401a8a45134e01bc4cf899d0d66175c89786ff098a21043c5883306320cba522d0751c962f04206923d212117761cd881e81bf290403486bf0aa60b2406f80091496291403486bf0592154c5208e4b0d6241d45e0840d212248f482885dd003a1fdc18a4a4b948e0024524ce4b20ea2f0420690910f5e4142522c3cd109a116c24440df80d21afc16485531482002452286d10d7e0b242a98e4b0d6241d45e0840d212212dc464923d20a211f42ee801d097e08643fb80e505e6126c06f4a4580122914523c05503ef07dc1e94a459c9641d420688d5212123ae013801d0259045e7e2831481bf479c247816f022e3a0447480df11d5290e05b80c103ad290651c8068947f0cbc96487851b7649446e946818d620bcc3404a3d8dae14143214a398d7e1864009862091773d6c809831f117522c61ef8f7680d301a416488b1135928d672580cb1d89287e109802903da4f02509c47d0e2922c645889cc87670c54022919321de4592034c06913421b1403483b30c351d06125824904863eba385c2770b8a0e3a2b8cdef1be60ffc6f6402f945a284c0178033143d0ece1d990cb00d2034446b40fb9472380a068c719061e0bd414386010c060c547e2804b00a600b400e85df2196153c2f786a105fe1d5c36c80090cb2157445b8571071e1d04385801f01f6241411d80d08e1728b450940d181a237446fc8d910e16377207dcdb71b9e37bc6f880fb1be90ece51a90cb0a9e0ecc1c7843d83a61f921d9d0cb11ae01a451a82b70c02180c2fd91db058a432c2a781fb0d620bfc36c82e10766218405c91810d420bcc17a830d0fa200243c6843d042600b451d8a33003d28ee4b889b5053a248a51ccdfd07fe37fa51ac0690c3528ce06b8a2d8486) (q (ReplayFast.packedGroup 6 0xc5417a8129109a20d400983c90c8608f40178719062a01a4187801309ee432c004884d02520bd441a83c90c860a1c35085df05fe0b2c33481510b6622ea009c01303de17940cf820903de0784017826100d221341338677062a04a4507420983c200bc0f78261002601a4187884d04ce19dc35084f908f61cf491e41ef80d2004c017830f0d4213e442681ef071e0e240e985c50412002433486ef0f5908260098069005e0c3c35084f903de0e3c2e2831522ee08220f7c6b104ae1ac4009802f00d20c3c35084f903de0a241bd82e101c608261048013005e01a418786a109f2152c31041efa002171407882e106f60e2a0f0c069005e0c3c350884d062a04a417a81ef0596078413586031449078616b825503c10b2e358896f0ace0e220f7c069002600bc18786a109f20bd42e2838b05d21cfa017c02f03de0b5c009806905964dc410582e98e7a0a8a165c2690cd244ca0f7c02f00d207bc9d1872283df01bc01780690d6207bc27c869d09aa432c899866927820fe40048a450f5a16cc8008eee83df1bfc03440d3863e03463b68a2f01a1032e065900e805f01a4009802f01a607bc4d488a083df034c3588723218a213422d84890011034e50288a0805f01a40098b4d005e034c865884d03de082432184b109561a120f7c6211352190a0f0c1ef141d034e0f0806901a62d340178208857b0c7c8084209909a190c23281ef8e220cea0f0c0130d6217141c7838b056a0df451e40d380d2004c2a583b10c4100be8ed91c8802701a43588013061e0c5417a8129106a00bc9d180d309ee0e6c004884d0cd2207c80082bc81a7004c1878069005e1c6417a82870d4213e4034831502520c3c9d1809f05ea20d41c8869f0d42177c27286b105fe155435f8fb30d8a447c9588675046219dc78b83ad001210641ff81e1006a21145298a5b26a22972017c06900260c3c17a8315025220d401783c9114100be009802f00d20c3c35084f88107002406980aa805f01a4009830f05ea0c5409488350d3e1a8435885550dae020c0178a0b019e190c23282d5084e1a12017c6b10dae00bc32141e181f600d42b888090476078401c82090ea21d543c587ab06620c7c3b68dc508960f1a017c013061e1a8434f806905ea0c5409488350d621b5c041802f0e2211940a1ca0f239100be00980690aaa1b1438c830f05ea0c54094883509361c94350869f0d621b5c04186bf050e177c17f83ad08b208b446b80090db200d407d85710cfa08ec0178385108a295c52d857b14b100be07d80350ae208ec01740d1a45a3702041c4b711a6115423e83ac802701a400981ef0aaa4e8c165820d04161e3c87591bb106a03441cd874d00d20b2c10680130f1e4dc406881ef0aaa037c9d190eb2376027c16b82510012082c10681af106a0e6c013814321d60ba46a390cf02da020a174c20b041a20d41d086b1061a18aa068c0690596004c3c79371035e22e40f78555274643ac8dd82d701a20c3430483fb05d10b2e009806927461c8c288806903de155406882cb02521dca288c1ef0c3a192400942e9815600220f7c01326be432c0f786c4857b0e3c87591ba83df004c88f87af07f2004c15e806900121ac40f7801b03d613cc16e41ef83de1ebc3a29397087e447c35f81fb05fe084c094804d0bbe4afc6978b6d006a007c174838f07fe43ac86786dc85d3007c1628a3b137100d607d8a2d00690af633d838f21d64e5c8dd401380d2004c174851101be1d1c4e38619057a392c004864d22f11d1e174851100260bfc30f82cb00aa193430f80df0232002494b92571c96404c40f824323ce050c45d4511a1960ba6009855505d2092c285c38f148643ac32e42e98aaa41e4009c79300d21e24105820d106a0e6c3a389a9013e177c1d790cb01be271c3878013046e0bfc3b8831106020ba44ed89f9140234c46e38e370a22142c432477180d21e2418687708f2701a43a38789117213e2387c2d50fc9037e06f870e8f131d1c865879300aa1e223c9c74700d2432c06881290f1318843b9d257143d1b7636e867c87ff03ec11f8a2d1c2e2cf41ff8e148e8f01a42aa92c50dfe1d1602a84f705b91bfe3588b4d025213cc95a46dd95122a142bd8a868c77290c1c345b38ee6245a27ecf170f590b2e36482bd8012037c522424da1d60e3a08fc49d094626ea06fcb0f13fd03465a584fc8197381c2068ffe80d31ac403480df116201a204cc587071d01a603486450132034408f80cb0d2609ac06786188197047c068806903f6083410580d701960b2c03189a711ca269468b892081af0f341e9839d0c7e009c2f0863b057a16ca065c11f1e2e09340558099071e03441c480690a9e06bc2f282c30ca500d619b878b0dfe066c06b80cb0069194e32a80c6849b047c04c923d049a0e3c2e28653059218645e04653849a02641c785c52195047e04c80d1023e1836135860304c1047e0688069041a082c306811f001118362ed83cd07a60e7424880270ca616ce140812d1a5d047e08f80d1258a154c04c80ab0c0209a430680aa823f0344034824d10de17948e8811e86b30c7c431424d813223241c7409981a201a416b82d505a2093434986d1062a3f1400e93bf06b208d413386192196026446b435985ae4b142a98009015601e443791d0849b03442ef823705fe476c126825b06b2) (ReplayFast.packedGroup 6 0x37f2103c2ff0c3a0024777823d000e081c13e8a5283fb0e241c781af002610fc22382ad03fa20bc18841fd98ea134409082b103fa1e82223c01307120e3c0d7843f21d646ec22392f3109a00243348208888f134436c8526887f454c631814086b30d6475c44338bba0f4a205c40b0843155c12b42d3a0020b4c96844118b9e1724078900108fe12ea207c6210445102e268889487f7224c013843e83e313dc63a415983e205621f7c0c501720b82169c5970b260b4a1efd0e105610f2640f92bb04ad0f1e0348dca866f12043a14223896e088a0bccd8f1b1a100c73c8001066e05e47674223879a088a1d8d31506ea00aa1d4ce711e5a0a3c79943a19dfe3c0c2018f08873f11e42398e3486db10342039034868f36a46d743438892356478043379dba100c76f42e98c3a12dc19d42bb8db214b2103c40d1fc64124103902e84af082412b840f0816391a12bce31082241c211ece311fae40ec103902083df030c38b40f981f212742518a8c81f32a4424f8a8881330fc4041c6d90f4501561ef85308027004c02a88b10629004e02a80130246464c8de85bb03b901560098055013203342a781d10f6a020c697831101f20632041c01303de01540418099019a153c091823d0f6a468415a825701c6092c1704277837a1b8a12bc01303de01540418099019a153c091823d23423f443da82b5061a0744358818f036a14142e586c504b60a6c0e283a908c908f63da91a1056a07444348719061e1a8434f92b101f244340c782e124e2118422c92c5118e172a07cc1b501f23a4a066ca0510b502660098099019a46840e883150fea2eba066c013024604740418055013246840f786b1019a0c3417386d70c86055c36291a10a96096c0e8818f0d461c2c3d785cb0ad2138a066c7b52342074438c830f05ce063c0da8e930b1e0d1a04cc013010601540f7854f10b61b14394884d019a073427a825b14120e2432a8098819b049c42d82ad0eea0e3a041c055002615540e891a10aa6049c42d8193055a28141734055a196020c13b8055002608f414383d30736033412b8008850f049c40a427781060ab40098a7b019a08f41e980090736095e40f845b109908f60418013079a4ae40938a7b057613ea066c23d00260db404182ad03de188430c89a910ce00240668a39140627e44e687e313e103361d0839f004e00a435880cd1f260bcc09f423d8026020c0f786210b020f32041c01306da004c42f82c90106088c0f7801310be0b240418009178202ae23e88d28107004c04181ef0c421864004886711aa02ac38883ef08ca024c3424083802607bc04181d1266e446c23f8c6f0975020e009885f059207bc25b808304470824004408383de12dc0f78082841341d4848840d1c9507be104801303de088c11e9397079908f63628729140a185c39142238026154c2aa8a05024e2ebc02781d116922a3c17382230b9507be1048013047a049c53d81ef09f508f61048a070799082610486b10026216c2a781d123421ed480085ab0b95088e36c93c88413082400985c70d92216c16480091492192443c42098026171c364885b059221343208009178241d476d82c903e234345be41ef89aa01549d183d082c3058485588b2833f1584634411f9356266c25089a280e317143d640699eb210347a2402f94e20eec534401380d2004c50689a105aa1e7a009c0130c8a00bc0348071033e0ab408f830f062a09ac113850d001213dc16a83c9014a207a08fc02f00e2082c08f81ee83c30ab41ce8834823f00bc08f8069002601c40cf82d504160ab441a839b07920024052881f0aaa19543fe419f805e01c40098069033e0c3c18a826b04ce1a8417a800902520b4416a8835046a07843888433085a12ec3d6419f80e200bc105819f03df0dbc327801283c3176c78583ac833f00bc105820d00e2004c03482d5033e1c4441a8433085a12ec19d419f805e0b5416891db0416083408f801300d2067c45c88350bc20eb478b85e1075a02941f780c709f215540e588770b95067e31f8468823f1b14038c01300e2193c30c407180e201a408f92eb0629047e03882ad005e01a40098fd107a20e448af88b92572149411b862304a2096c04f838f0bbe432c8af86bf0d620bfc2a584f7096e290c6979219044600da01ec11f13de127c4d94037807a0c0419b87870f0a1f0c3938a1b006e11bc223842080e301c401780690c3222e427c802f0e7a1552038c02f002601a49628071061e0c54350869f05ea04a441a92b11e2e067a038c06900263f4401792c5041a082c128825b013e0eac1c783890bbe20d42f090cb0d7e1ac417f854b096e43ac35183fb05e6440c0388008805f004c3588d6100d200bc18a8129061e0bd434f86a10bbe1c6483d80130d620bfc0f086c5001207bc29284f70f9e089c31f881f059609dc0a883890b66440c45d41ef805e0c3c350806909f200bc00981e10d8a00242aa886f0e161eb43278f1683c31884034831502520c3c17a90cb09ee4ac430d88350c021a7c350819f8c5e0eb2017c0130c8a004c017886f0e4500be01780690026067c3d781e110de01bc9df820903de002452287ad0b6609dc7774209868613e40f7c70b067507863d7855501be392c00493bf2429067e01786c480e3034407d8035063e218c404402f80e2004e034802f061e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ba037c0370062004c1f9871500de1174067c30f00ae026631081fc80df00c4358800900de0c3c0f4825b084101be00480370062015c2ab860104ad00fe1f78714806f004c018803f06220c3c028820f006d00fe3e38012806f06742ab82b0806300bc0098a07006200dc01f8d5700de004c01f8a070f5e26541fb406f80260c54187812900ae036c1f688d308c6119431f8142807f0fc427380db21d900de018802f140e004c26886b1135228146f08121006e00fc200830d016100fe18782f50c320dbc1688160806f0fc407c4031805e077c0178a07006200dc01f80130d6213440e2403f8c3e004c2688315061e41ec00481290d3e0bd4435802b140a1eb41d6842711a500de503801309a21ac401b81eb0c42183c1888129042500de0cd830e806300bc5038013135228146f08121006200dc105861906de0b5419d91e7218e05043d140379352281400984d1061e1a7c17a80db001218641d6836f0e5e1eb2018c02f135228146f081210252004c26886b10b9a0264144402f806200bc362803f006e186c30086c4806f00c4017803f00de004c865851f0d8a1b1c35f84b70d620bfc11b92c504b608341288d57071e0e249b190eb14860fdc0138391016204b417987571dfa1974311803680df004c36286c7062a3f1400e9286807f004c0178031019e07e401f838f071206bc21f806f0d8e12dc1e6800901f603441ff831f14e629bc53887e314d500fe00989950d8a1b1c08c88610d420adc71f803f01da050406a41f9819e00bc00986c50d8e1afc01884b7046e096c12883cd071e0e249b180bf006b06bc21f8a430026140c17f8efd10ea002407d80d1006a0c7c19887850e4e459c8cb91411ba5033e01780130062033c18786a1062a07e41c7838922a60aea0fcc315061e1a840d6c2b70d8a0fbc71f803f01da1c5c06ac2bb0715033e3638315061e1a8434990cb019e0b5446b80cb8d0a0df42d387170a5900be01884b701aa00bc16880cb035a07d4106825b0aae0f2400441ef8aae3f1400e8b4307ee07bc29341ad81aa00bc16a81ad002607e4105820d106a081e1f6868483f3032c06a802f05a200c40fac61902c106b601884b7035a03dc06580310c3106b601780d505a2032c018861902c2082c1068835004e06b400941d79c2638246ed917b1c4906b60fc828882c30c3c13382f5046903e627390ed05ee0bd443e40f7879a0cea065c02f0e1e0352051cd8d04862212017c02f03ad01a6187815105ea42da017c0d50062028c01780cb062900be01880a30c3e03544b784b7002603dc17a830d00121bdc0a881ad073603e412b90111c8e41c428f8069063e00ba07bc03101aa028c18780cb81960fbc07b40cb8062032c051c0d512de00c400985ef02c20c44310860f062212dc00480571a5a147c1e3803d1e2640440518e4682c3004c018812902420584186844c82c3004c18782f50c42058437b40d5806203540fa8206843b068c18a4207896e0f3430c81fd884200220fac1f501aa00c425b801303fa0c54188820d079a002428683f10f8107f600986b103fa0144186820b033a155c97983df044507f6009830f04d609843508605071e155c8a9852883eb03540ebc0310aae4bcc20740d58062004c06a81d7062a082c08d8315041a07d20fcc6d91aa61e8a0fac3110712026628682f71aa602620ebc0d50062075c17a830d04c207d4151863b046907d601880d503ae0c3430641f188063f6a0ebc1210252004c187844d0347082c08dc61906dd0356126803101aa046a0b0c3f10c1d046e18a811b06220c5400984b70c42183c02b8d2d001201bc28f8eef078e23f407c82bc81ab058418682f505e600c425b80130dee068c30f823102a206b46ab839b0f221cac00480f904ae41248088e471f1a147c15380d524da0f1a0d6c12109a207e427b82e883470fc40cdc6210c1d058618781210252004c018844d023703dc065c72305d100c60098031014f0b6c1174031802600c436386c5079a1ac433a935f223e0e3c1c490eb148606bc119843f014e0c5400480cb01ef1ebc1fb40cb81f6034418f83ff11f9029e018911f00264d7c1c78a4304660e240d790eb089e1b1435886750d8e1afc430869f014e4e4c3fb40a7871206bc21f83cd00261ac417f86a10d3e0c3429687f70c8a167ca18802d04fe0022041d1530aae14aa03fc0fb01a20c7c0cd824680af0ab4113403f835a21c4257852c806300c416d822f002500c60fe8557002600c40f8884d062a1dac324866910f100c600981fd0aae13441c486b1006207cc32482a28063004c1c4888710ea07f42ab838f035e290c7b4843f09a2139429781d7019243ac8dd844f037e197c35882ff010608dc3248261001207ec10681eb106a0a0432283fb185e07d428d80b1061a00fc02b8031060225644db86b702c20f6a018c031068603dc8e1811a80af015c10e80cb040e01fc2378f291cda3c647978f430346029a103c3a91245032e7a6840d1e7900fe00f80cb007e0c7c4b3896b177a2eec5df9105274d00fe6d08dc31b9236fc6c48db3007e37120fac52d01f603442bc831f033625ac00f8bbb1a422efa041c0130712221c43a81fd0aae0e3c0d78a431ed210fc26890eb2376113c3588083217e0e9c32486a30c8a0cd40fa87af040d032e0658e031b4e37447008d91007e) (ReplayFast.packedGroup 6 0xf744f940d781ae27d20f6cb6b04a64a520f4c4d709fd078634183c483af30dc1388b1483974204851879925d1071645681bd932226244c388a9132506b62e2880082732dcc13040838272020c160826082870bd430c814283530c3404dc2f700c201a4a0b809b016a05ca0a1c14304c6033c00941a386be30020cdc16509be10dc2ba41618ba617d46b485e882b305cc99e413f90ce00d62f0813f006905462f0847482730adc17140d381a603ea08dc11b0272341a0a1c26b0b1a099a09ec13d092104e61dc83bd19e9046e1dd83bd19cd03e6053887c81ef030405a80828133030404c86191119035e0d489d281ab1a3ca2589c8819f02dc11a40cba6be155a034c2f30a1a04fc03440aba68227e2053c027086e446204cc0c1016a0b8a041c2e32665003650088f713b6279c4c189f9137a003449a40758d62167c33c8577086e18d428686a280df1b343678c3280d31a7c01a850c80af1b343678c2c80ab1b343678c30808f0efc3b1403f8d4206f438d4035885a1242018c8071add00be6b789f88027466c0ee80450629001e009800724ba01541c74013800e0c548c9838f000e011c18a4007800e004c01787b523421ac436b82d304ee00c435891a105a61ed415a81d105c203c43f54031800e00bc8d087b5056a004c43385e5004e136c06381410b260fb4296402f800e004c441800700620c440918127005e004c01a86c50aae002401f838f264a40cc23e8082807f10cc12b4035800e00c41888123024e0474187802f00261ac401a90cb071e0a6c0e6818900ea4ac401f83e30fca186a01fc4db23221a8c23285e10c8500d635886210c320dd4433403185ee1a840038013006a00c436287e70012015c055840a806300bc00380310c360e3c0e687e480631a8401780070026219c1c78389038e073421f803f00ae00c201fc69f0d421a14243848b075900d617a82f305ee001c009812710b607841438057283e2dac3d181b7092605ca017c02f000e220c009402f806a01a4415800700261ac40178311024601bc10981f7007e07b404c90cb0a32145c00480a381a203ec18f896112d2258c3f1895a8133188420583b280df001c1888123023a004c35882ff046e219c168825b06ea1b14004882b25e6155c111806f1e0e1cc402d842d05b2118c386881e80df404c45d903116d620947c7917b20b900be01a830d00d200bc01f87d1000e004c03786c508160022037c035061a01a4017803f0fa20bd4109804d00de1ebc9434071933a266c1df89a480df001c19d8e3f039a064a017c2f7000e004c433825b0d8a00ba034c0070026049c42d93f709ea0c44156828707a20e7416882d505ee0b9c23b8060806b001c0098883006900de1dd83bd15e900d6003830f0d420c5408e88690e52004c01786c5006a186c1f881ac806b001c009886905aa081c1878013062a0b54350819101960e2a018c8b50a5900be350800925e6155c3f38a1300ae0fc430c8208800f00bc009800700620e3c0e9822e8063004c0538007800e00bc0098031071e072c21f803506221a8417b82f5248600dc24587af087a0fda01bc0132016133c1f8811a806b00bc018800700260c3401a900910c100d6028838f039610fc009900b0416067401b811a806300c401a8311000e34bc01780131f9a476c41581fb201601a415a8757070a0b842ca920d0a5e002430980a30ac901a6018806f006b004c01783110bca0b4400382f7099e00d41c2825b105641043f580a510de0cda01ac6a10716072c063843f07da490a018c007005e004c1868031006a0e144308545076900d601783d9002500c60038051005e00d41c2803100d223341e94069805e004c0038035070a00c4028812d004e0c3412d85e523b601a44378a3109561582034c0090d62029412b80f7074e145a01ac25b05a200bc2f2823700a2476c41580130716454c0e580c70b260ae4096802701ea04041e992a50dc23c1c004803500e214aa01ac503107a075c1e38139229e2882003c035061e0bd435083150e3200bc009900b00d20e241c782cb220645dc3108151000e23e2034c035061e1a7c35083150e3200bc00986b107de4ebc04c82b510ea0e1417080b5201216543ce87170fee1b9c296801d250e01a40ac4099806a01be1c580ed056e0b8201ac02f002600d418786a1062a0e3c1979153006f03e4921403585a200bc009900b0e7a07d2018c0130d6215144d48545082100be0178a070062004c36380370d8a186c01a82ad0da2082c12d80d70a1500d600980310d8a00dc30d823721961afc01780bf11ae0dec1be806f071e0cbc12688c9089e09442328d57006901be36282d504b6031c18a830f0b4e122c38b8da2806f004c01886c5258a1b1c86588610d420bdc46b837d0282180415d40318062281c0174031806e00c4017806f0132355c05580cf062a0c4402b8465009a087416e40cf819e187c06a805124de07f2067c1a3065d026601b803100260fc404c831506220bdc02b84cf0c42002446a84208133004c01b83f300de00c407c80cf00a249bc46980f90131033e46a80ce81f31ac407c8051061a082c1d885fd0c1609a207cc26b0c0a0982037c037006200bc509806f062a0c448ed82f700ae11941d184cf013101be0178031006e284c0378d5701aa476c028926f08c90356009830f0d42)) (q (ReplayFast.packedGroup 6 0x21601780a70022191404280f99062406c08d4085805e03e418a901b010903e605384bd0c8a00bc17b814505ea001c57f831526c6021436290cb1e2e09741e6800902de0934037402f814e0bdc17a86a101f2029c17a8007005e4d7c865854b020e0c340948083823e0774041411f816a02e42224107800e00bc865854b03b2029c17a8aff0a5e00249af86c5096e3c5c25e82f7028a0c540fd936304ba00f403783af01ea19844cb40f5904e20a440387bb0bda07bc209406f82f2034c46f402f805e029c18681290c8a050a017c01100de001c115831503f6041c01740a7800e1ac411580f5014e0c44089815726be432c2a7856b02661a8c261854f0b1e15cc20c852f001206644e589f71376047c4fd41998332127c4db89b5135e0dcc4d841998cc2209c37981990d4e1f24861875d106e1b3c60b41998fae1f242758afd19c24edc526412582de04920abc0a70c8a004408dc6190235029e07a80a7024204a40ab40a781ea134c05383131a7608341e840f5862208cc47583cf041e19140898011000e08dc17f909901be1b148658f170a9e00240b78aff061e083412e812d01ea0934068820701a606648a29175066509362df812484670c4409481210d6208cc86584f3054108ce0038011039701bc0e58008810b07ec003822b002201bc042802f90aa200c0174231802e2d8a113c4dd222500be01789fc822309e4088822384a607020fec96b13060bbc0fe413b8b1e2514350813a83fb25ac4de89fd13b6273435d85d3098a21b20f4c9bd13fa273445489f8839726f44fe89f904560c8a08dc55300120f34164811b20e906de2c7803b0cd6172a01dc58f007613840d5856f113e3c820b7c5c10bb1027e69d858f02dd02769b184830dda027404f8265016e006c11a41a98d4e20dc4058c5721a61a542ea8d2883371b3c3658c3a82df072c3b441518cde172a09fc383248d04f60d786da8277057c84d411f8ba607f2083c6a713f1037e6428afb190e315c4548c66817705bc057c1b5036e1b6a032c55700c902ae01e811e80fb1c24773405787a2457c292815080230044003864500f9008e2e8813c8023001c358807d00460bcc02b93f710ce02a440b800700fa1ac401182f300ae219c05487190c9e214c9fb820b002208341048d2f022607ec36188410156201c6b789928157317c31e8c7080af008c17987190416001c03e8011041a082469788490d6218c2011c011000e01f4358864f00461dbc36b80470156089c02b40ab824e12cc188915b00c1015e358823103d221fa023c58f128a219c014801d0c21008e003807d0022193c352822b008e14bc3608241004607a4804898d1326213c4aa899100ae262c2e9882280af0bbc4b64023800e01f400880470a5e193c11586a50046265c40b8595038218a40574047800e01f4008864f04561ac40239009046607a418c4047800e01f4008864f0456008c023869b2259011e008800700fa193c011822b225a2f1c34789848047001c03e86bf0d9e07a402e89850c320f346bb8721184a0ee460e4011800e01f435f819b0156004409f82230c9e2aa40114011800e01f4327800700fa1afc0cd80ab0022011c02b80071551015e115912d0d661adc5d04047845601f4367868303d2023c0238bf90d8610bc7b5889103f60ebc87f8d010932006c02581070279011e3ef85350a7e30a2008c00700fa1afc0cd822b0156004405d805710fe1b042f993a9273e011c06f81a90a7e04ec1778b98835331ec44d882c82771a94369879710aa200c29f8c5b18c231940a78d6f09420d2c1458d4c81bf04ec62740478d4a2fd42c18bfb008e2fc202bc6cd0d9e1a0c02b8c211832109461540bb80ca14bc011c87f0d9e1a0c5f88bef00462fe2032c59f00ca223c0e040118456214c35280bb0d9e1bc442080110d8502ee5fd8bf117e62fbc5fc83eb17ed02ae003807d0d7e066c05d80ab024e1ca42598311055a06a2055c00700fa193c003807d0d7e066c05d81e904561afc35286f11082264c89780df0c8e02aa11ec6b30d6e25920f4c6cd0d9e2fd205dc0070d7e01f40cd84d30176023c217864f10a608f43be81e91a8e230c1159119075e14bc189802503f604f436185d11082201c2f58fdf17f108f62698127078502ee003807d0d7e02ec4339017086e124c2aa40bb800e01f435f819b0176001c03e86bf033608ac126823d0a5e16e46b283af12da1b3c41687b718f5093626985db0ef60bd417b80f8847b001c03e86bf033608ac26986a510a6265c47186c31082210c40387c9047a2f8c0d283af03d20f0c20c8bf717de4ee455f42478d9a1b3c4bb423d8d4a210437886cf17f108ce28484d30f1904ce099833d23a22f0a02ec58f0a12017436d423180fa1f34319876f0e3a0cfc113c52f0be2205a111c83f0f9a18cc1a0871c8413163c9a9861083370bcc00386b104124fdc69788670226066c0548cf9173609b437a8988843b18fc89942098412001c28a4209800e1c640fd898f13221ecc004415b87aa212a060d0f50182056a0abc1570ef5081e6ef8f9b081a232a060c0c105061e6a0fec3bf1a56401a018c439006221ea0a5c14b018d07e65b5818c83eb13dc0fa40618136013c030417182e2046c83641a383462b7a0fbd38308cd07d647584ac81bf14bc17280de8387152c0e141ef93a6) (q (ReplayFast.packedGroup 6 0x2e042a18b5e80ff01fc1b2836311b501fe48c836711b901be9b6894c80d315841c3403b800e00ea032c76103e5015e00586b12569015632b86528097001c01e404592c60cac487403d933200eea1b800b120100d626c859f0db60b0c32e848b090e4b52018c69f0b5d00be100931c804f1b343678ac2802303cc1c6400d8d6213440908129276217fa005c00b258a03e2005c6b101f2002c805801110ce0034179803a801b03e40088007001a002c8058867003a009c014935f0d62432c0048163109a2bfc3b786990b5214746f1813f016e431c0ee815908c2020a008c6b1002203e400582f30e32082c697820d033a1a8c017811303f64d7c805800721960a7c004852f074e1c5c2968579131e00d42db803d00621fea01ec5b715261fec63e8c5e806b128c4cb402f81f21b1c005401181f2002c36390cb006a23ac10781f50d8a00249af900b001a001c358803f15fe00bc0fd820d061a09743fb8011066a174411580a3091e00f402a931d13ed00f61158661104e31f44c8402f81f2002c3638035041e4d7c00386b1005e00f43a4402f81f2002c86586c7006a083c0178aff007e23ac0fa8007201600249af800d046e0bfc04783350176045c022812501ee09840e0809100fd00d607c80070016402c86581d90d8a00249af831503f60834128825d006a1a642cf85a90a3a378c05d813f016e431c04b806f075e30bc11590dd132100d618a820d01f2002c865800d000e1ac401a808f0176133c03484dd02221a8a005c0f9009634bc38c820d04160bcc00686b128be4d7c14f805721ee491c39881010442065c8c6800b094e212426f86d90add002e282871300161192025c00d009603e400386b126be432c78b8009019a21343b7869900ca048c08e87370a9e05bc2df815f221a063c43381dd08c200a457f808381a62552032c00701f2003402590cb019a0c4417b854f02de057c0c6404b81f2432c032854f000e03e402b935f0d320194865800d0d62163c2df808303861d24475804b06fd020e02b800701f24d7c34c858f185e432c11580650a5e002418a81fb01aa035a032c0f921964d7c02b800d000e1ac49638099024204a40fa84f30106082c186840100ca463408f8097278a1192041c0f9000e0264094800d258e4d7c18782f501b6126c041409983be0032044cb3d00ef0db442c407591de27cc3ad89d280c31414233405790de0032023d10910a900be37693af0096098406780968023023c24d84d902990036008800d005e34bc08982f310ce4fdc00386b1038a402c01dc0a902690046006802f1a5e047438c820d04160bcc43386b102ba0504008819d015202c409a85950a590046006802f1a5e004408993f7000e037a017c03b0d6200bc053404398e6197201dc02f0022001c0d18133001100be0068047005e1ac401d830d0152219a01dc02f001a011c08e800701121d3c01d8123061e0bd457f80570086063a02bc62903b603b48668260808f00340178311062a0bd417b820d00ae167c308403b801a1ac401780470dae165432a86570c5a015c31281030e0e048c3a781ac805f1914030803b0022406c0174061801a011c35880570226358401d80608087010c173826080c30044003811b219614bc0de405786220c54106809a807700340038729024e216c31b84fb04160834188915f0012015c29780610276216c1d7872903f600ec03b8807104e01d4410904d0e3901d686e868b0d9e26047e48970807727dc01d80f50cc100ee24f85c2801b003438c820d013e34bc358809900761d24106820b05e61ac40ca816900e900ee04c809f001a1c64106820b0076432c340856b0a9d00ee04c800d05e61c641068d2f0b4a1914006809f0e3208341058209007602660068719041a082c69780f901324d7c37d40f9802203060038998813f003469787190416083417980c101322124358910b0fed026617986b102420eac150406587864d64351401387ba0582006c00d000e004c32280650b3e136436d88750aee4d1c3ac852c80cb004c008864526be0024003809f01f100f60228aff01ee09840e085a70a65004e0068099002600440038065219614bc01e8113000e06f201fc82501fe0aaa01ec007001a00f42cf86db23e621d4188803f1aae15da01ec247000e004c04c80090456041c0038013001208ac01e8f89132d019603281ca81330034008800706061b1c0e54013801a0f6400391f3016a402c0098098820f1a9c0834133990a066c0d44125892a04e207cc22b19ea349c61b8a4f1a3603e40a7841d0cfd041e51b8c5f18f2168462a40f983ae349a04fcc2f045606a201dc011005f0f340048cf90a9a12dc0b8400d805e1ac4053809f0076003467c8011022607a2006c09f001a00ec01784d3087604840948791005214949f7403b813e00340178007007602cc2a980070b1e1ac494a8133036e1b5a04fc00d005e001c04f935f219603e42a78d3b08ae46a421540f98b1e049204fc00d005e00440cd809f00be03e204fc00d005e001c01d80b3013e154a07cccf903fa27e2006c02f0d620034053d35f28990036008800c810b1a3c4b1402f814e00bc008864501f2029c0428007061a0bd417b802f025a011432280f70d621a7c3738113028a004406f90cb1e2e00242a78aff038216640d080d312b625744b2837312c5) (ReplayFast.packedGroup 6 0x47147f0821b0bee2a9a020c05f0046073409a828503220e242b080990fca1afc2a8806f0d96029c42986c32156210402c87d71df63bdc067828b153a3b4454f4031813211b40378023014e12042438061012a061404d8147008200c4429937481371a5c34e801700f62d8a020c06f0d96029c35f81470aa200c442990ab0082016604d8309225a0a5c48c404180823c4477d8ef71e1a3b2476b80dd054a078c1ca80588133008c0c480618902121c232405f8046017c0118061075e0e2c1c7837b06fa04a403780a70122114c1f3937501321adc230812501461b5a030c02300c2017e02f838a80c301841c5838f05b6192c2b04061804604d40ba86bf07160e3c1bd837d014e00240308193031a024c2b082e1046e027c719854d238e04fc1de8e2d1e823e7c1148f04813f461432c80b1013d018600480a700460e2c1be838f02ea1afc09480910aae08dc2298099238e50fc012813f00c20ef47168f411f3e162c7ea409b8286008c09a885301364f2c1838309251204fa04dc8530d86211c379809a819f1f5c19482730ef1026e331809a819b005c24587a300f70504084807a8163169c8c2848b0366496a051c0170916496a04fc74f1d26089a04cc37906fa064c0c78101170e01b40b94091904a07e203dc659044d01b6214807a80bf0de41be805f0126015202fc05f032500ee01d840080c3357c5c4405f831e04045c38d0102e5014e0118053076e02442c785990b3645fc049806c80a718fc02f859b00aa02dc04984b122622ebc0308053085a0f4a00ac015076e02442c785990b36114c8bf91cb01261582048c1d125a246041f284ab033d00560e8863f216a005402f85990b36114c8e585611eae024c8bf405fa5a246042558562807700a410a403589a6046a013c0df01e605ca011c0230d7e012c3af4023800e00d41948023004e03541949009128614ec0044027804600d419486bf01324ab2011c0bf006a0ca435b803b00be036c3618841100e009c0118b372259017e01a83290d6e1a9c36180a3108100d605f803512c202c401a896101221a9c02f80cf225a00241f488390c92042c9a6405f8076027c04886bf00be228c89686af024a0c0c1f0859f0a4207b430387a280bf10bc047879100bd027e04880cd019e027a066c0910d7e0334451912d07960492066c12f012200ec35f808f0aa2049489686cf1a86048450e4035817e00d4093900915f100d601a80cf01220334804912d024b1ad44ae40cd806a033c048809fa25a1a1c09f89370f96237a01ac09f019a227404880350075041e2298386806b163c8c083e5063208bc01a40cd80ba00ea058c54312ad029e35f865081471214066402781b6009a04fc52f0afa2be204ec6cd02c1008e269842f047244641d780250046179a013c6a70de231f43368205004d0246058816280771afc025809100760532048c93f00771d7c0b38091007607ec19483650d4a246c81e852f013a02fc4a9409d86ca1b3c176831d21ba1dfc1d783bf07760c2c08981688123024405f80da8123049404e8125007607ec04f903d001202440518107014d027e092803b03f60b5c7f980090776027c86e86cf1661049603f8129033600ec0fd903d027604920cdc03b03f6026481e412b80a24a9c095419985da225a0cad2b920ad05a62808ba882cf237419488de807700ec5bd803b0d7e002c7d641618ba6059a0a5ca1906c22cb204fc54302c1027604f814a8077027401d8128813b02740b4416396360d84508409d82c602720b7c539267502a640592d6813b02a40ca809d015205bc0cac5430011052e0b08008815302a4085d03d040a501a04ec09d279502a6005809d0152042c0a58194832f193c4a64195801624fc21180088217251c9a686c3108e1bcc49f810b129d05c649f8341128102a6324800b269a002c3618841112200241dd80a9153505be04e816b8016251a0b4c00b05f1058e005807e82c3108c1dd81e082bb0eec4814159877624f20abc9b5138a0ee44d24071903a01c204ec09d000e04a209dc00b20122c8c0a5813b2259052e3278356827714bc004875315ed027639e809c824f14bc3838142813b001c094813b013a049600582f900fe14bc0048753024e14ec3f684d313aa273c1dd8124813b04ec00588810d7e186404e80090d7e186417c900910a6052c361414d865225620a5c07f225a224469e83bb10c60ca449f41438d7e1d2c194872c827704ec00580090a8204fe39c895a8277220400583cd00121afc30c82f9025e04ec7f290751e2a0c241de888a8277220435f86190aa616541ec837d0276172c0e9838505e209ac57f801b219904ee19b8079277a015209cc0eb097504ce05e824082534bec97e412789f61d9c1ad84f8824b1a9c3b141238d4e452202bc05722e504860ba857e823f229c9a7411d831e064c0808b68823710c40a5411786ca0d74515411187760022083c08b08a103e617e918c81ef13242e540f58d9e1b2c61340f38f4e45fa06fc1d12151036e42e843506ca1cea06bd1d102d50356a008946819f1b343678b8e813722ac04d40cd94322f8c59640b186ca0d7450e409f81620cb4194809e8163297c19584cc81531a9450b88572685029e54c85431545028e24f93ff16ad027e537854314cd026e4a68b6f17022c9c365821e813314bc383874a8123)))) (q (q (ReplayFast.packedGroup 6 0x125c04080d9073e11cc1d08eb9203e0a3c9cc40d9892e16143f787f322c6493c1528f6f029a05547794081834e11e4287858526461fc415287b1203e06042038e0c807302040a985850fe21fbc3f991b10f86493c15382a501f6053480f906904de00e481180d91c1d01d60d7805f0b1e161c161848700ea0e0a05ec619111a2d1205ac0ed0d223be423881af00be163c2438075a5c20752034c03d00bf163c0cb805f0aba1b6a02fc19d1786065c1a9858f00d202d48c0805f0c9e047c0d5405f8b1e06741a98069016a0d5405b8197178612d432e862f0606037400391810ad603940758831016614bc0049133025e02f41e686ad0d4615b403a817911d2239c02f88f080d3068c0cb8068834706745e181970b1e19cc078807907ca1c1402e84ba833b163c36d8bc3032e1b7c2b04197832e12045e141978186163c1a981d1090e0d520acc027007900564a4808b12a2005449d408b8d7e022a00ac93d0346252c962819d11f600540ac893f12320b1c0d889470946199c4138807251e065a0d8c65b0a9610f433285cf0b3614120d1c015034624fc1dd869521962034403852f0f7e0dac55089472016250a0d1c919002a3f44146894c802b253c00a935f127e056647d8949126e05640d1894b0c92193c4a7893d25da25320d1c3391ad24842045c08b0079047e08f829482c7058c0f283dd137d06260488a96805700ac0c4416b80461b144f88899279605aa0d0c02301ab001c4c7408b804e0be2024c6c5007a25ac01389628047008c02486c512d5012601181a100921b1447b40498d8a00f4003802313f201244de895105d6044404589350d5e27e4a29876f1401022e011803d12a20d940d085b506161e043c1880b1ade27f41b286ab017e193c45f86d28093008c02486c51269012622180230342068c06a86c5007a06c450181b313f20b5c0458443135a0eec0db85e503ba466c0248e90836f002c13581951d6906ce0058023022106c60d1800b00461b14088808b004626b424f845113f1068e01181a3064e1b14025895083471b1448b40238d7e00f400381a100460be20d0c1a1034506b60c781bb24e106863da81a10db24b420d4c129073225420d0c7b5234206840788560834312040d041a38d8a00f20d0c6c5007a1664968403d807a3eb20a5d1c70295067e2589130802b253c00a8fad126e12949af88fa802b4e5c4a88015129106764a08949033e06744a1419fa58a24f401588ce833b402c49e8947129225043f18649129d0116005804483374b7449d4189925a25240ff890e830b106c0bbc58f18e504b6097812d00a21c620b8c6ed08c905be35684a682d30bb41028fab04e20a7440282c5235a4c041c4416782161b12066c4d3019905864ae8161000e262a0b1c2751339058648483271285025627b8b8680fb025403e401b803648820a6cd931d3a101c750414b8326063c08090a68277094c09d86da828f1c4491e864d08c5050e37c83f4827f02dc05a8382827706e4111409788ca063404b41358c023c5a099c34f1d25049e3b081ea8247048c48f4125835e06c436d4123858e265a090d1e704f6070208dcd8d01e6101c6c74111a66224d200cc0250032085a01ac6a70069042e005861a81e705dc0798f668213128c79b40f382ee39fc76a40df9c8a19f4203840d20c503766ea90a507f20e942b740d58dda120c9b1826a819f1b342bd9026819b10bc88c40b1a2461ccc40c40a78406512a051c7b91f0e105a04fc827259616f204dc90d12122444481806f120902661028a54812b000438482991de1024604687411076379a046c245047609246fd402b805623e4101891880f70e841a34013840a004a02fc3bd00bd01be1dd841f0d2901b62e9812280c7148c1e687ac80c34bc40a5405f87ba1ae48fe87db10220c6a02cc5d307ad0136026849880a71a2c346806306424e32020cfcf1fa6101c2b8403590a243747c2894d040a2c5a015c20516b9009e003801580460054094802b0f6a46842f282b501be06d4020803506f2009a020c0150056008c09486bf23421ed42f280df036a114c0e8873d27c216640998026805704a400a80230d4e00ac357805303924dc46b0836900de016402084cd12323df449c4041802a008c01586af00a635840378059127e04a41f3822f1646044402040598652514c48d4053802a00ac094802322660f9c32180318caa1a12015d2e3005605341a0813e805705c49714015804600ac9d18031002a04a2020c6c31082201c9ba85ed129a0ca455c40318512008c01881c7005604a41f3821d06f6158402c80530081016635780cc8083008c015812907ce1584018821d0fca01bc4299375075e008c35f8061031215542804031804600ac09483e707160e3c15a856101220b1445280410062014e06a816f279501062688230806320e4429934a8057014c011805f038e07342ad802300be07340e380550046017c03780a7039a00ac0c883890ac246149b78659030a214c046806c8057008c02f806f014e07340c883890ac200ac1d793750cb208f2015c02300be07340c883890ac20dec09a828500de175405381c70062010400b865909161204243806116fe118c04a86d500f614b426e802b047a1b0c85580991082211c0fd83091036016204cc5d50d8642ac420884703f6206c06780599022) (ReplayFast.packedGroup 6 0x1161b18168807f116c25b403d80be011404540218b3604f4628400d80a200f401f804b0d62003480592c70072049c00587af0041014601e803f00a20034025800b258e1b1403b86b10fee17ec30d403f800e002c01e91bd016601dc16f8074807b0c54025800d000e4b1c3628077001607ec878807900120b7c0918a4700790036005803b001601dc00382df007e012c00380b3014e1b1405e808d01aa002403b8997094614bc0068991011226241de90c30145022600380770246012c053854701aa1b1400484a3000e02cc05e8077001602a4710887302410036053804b0d8a02c405e80b301220c34358800d118a153a006c04b000e2644048830d001217bc35885030a8e003476383bd011100fe02580b1000e02cc05386c5017a023404880d5001201dc4cb84a3007e14bc35882f3126234bc2a78ec700a218041ff84b7094e04b43fb81050ba214b42bc85b70ff6201c2f48990816702cc02540bd801643c48de8314815302a470d40b3801608b436240b180961b1403b810a814f432c025403f8096432c09d803f1a5d01d604880748113022470a82431fd1022611f83c0810f19bc36240778982012a01ed0cb0b5a0684805800b007a01dc0438fc11f8e100c7e190c1012201e2043c00b010e022405380a99fde090c01d40a78c0a4afa043d00b001601e412187af20a208b40434077807a402c0058e1b1bd616fc70f87af023241440a28b0702c100f6805813500ed00be1ee8008804b026c0128979014e00bc354803c814f029c00a83631239029e003896c807b4b1c4b9402f801200944bc8039048e00bc4b988550fb200944bc809b201625d487d897a805f00944bc92c701350096058803d005e260401288bf011f0fa4004403d81520b32012c0a9059a25ec01789810d4e002401e897107d218fc00480a9048e023c3278975028e25f429b837307ba25cc6bd8371019a00944a9825315fe351418f8d5c807b002401789810d4e02a422183bb007a1ffc41b824700a625cc1b8877702b500be04d935f0152029c115864912fa19144bf85d7117e00ec4bd802f1239029e04d864512fe02a4003935f002a036c01d80a712f502a6054897f0c8a02c404d89810166247400480bd12da001c0bf8015048e0d8c1f440bd815202f44bf40b392ea0024059897d015225fc05e897100de25ea05ecfd1013502ce054864f12fd02a605480b312f902c6353897a815325ec0548981123a02d440388270162002205acfab251e00ec0058205002902c6251809b0cce0b1c05840b3816a02cc4ba40b5817a25dc04d897b016a25c408786c712e502f62f780b312ea124c2cf8d57059d02ce4bd80b312e202d648e828d28a626045038014816701bc00440b1a58a00ea054d11f0137260c0408952801b264c4c4800d13150206194832b002a01d6005803a80d301c48aa4063812200ee03c81a9261600ec040890500f2005454b8309017e026c05488fe80770204487803b03ce241c27787db10161f6403a81a48077018c01d890880c701e436381a88077020403c80630352447c96389030102241448a849f121e0eec01d80750d4e243425b8d41019e02c4485406380f206a4482890f1222174c37e8063120d00ee03c81a901022414487803b1222174c37e89070d8e01a201dc081120a243c48183bb00f206a43568075223e432c48a849f10a2244c2ed81030076241c112868b0df900ee15786ad0a9613cc25b803b00563f4a04dc90f02ba17b2040c07901023f440d4408180f20054487891328a623e203ac07500f3001c4804075802a0d8c47c406380c6110c2f7850300d3432c2a5809a80c71b1c484405f8d7e056202ec1b5026500f6379904c8073017c01e80390cb2402c3568075030a20c410c865b00ba031c073858f0db60c9403482fb00be018c46086ad0d8a34bc30186151f26002426f80792622062203cc3ff152d01d601c86590cb6017417d858f0c9e017c5e1850503561b1430a80751062047c9a9812d0622066a03ac03900ba196c5e185050cb2163c32781ab00be25140b2815e80d303b40788bc280bb00e42c786db036a15cc09285910c92474435687e88073163c01c8bc309021b6c02e84b50ab606d403a405d80d20bec01c80b30b1e31cc5e186db0902010c03c850500be017429786c50c36002c00a86eb0e0206f203cc1b5060a474202ec58f00722f0c93d8081016a191402e8079017a04bc0b3804a817b035c94a40798102163c93d807909a604b203cc0b50a12020441880790d5a1a8a03cc0b50b1e15bc317884d00722f0c20480790cae017c322921f017902d601c8bc30b1e02d49b584ab02ee197205ac039178612040d580390b1e1b6c0bb81b50eca1972040c58f0db6017c04081b502ca0702040c039178612040bb858f0db6017c03a80f7097204fc2c78573007205dc5e1848100ea03dc2178d7280eb163c322936b035500e62c7803900ea060c2b98487030901d601c806900c7163c93d805f05f6049409681c08073163c01c80690d5a199417d864b20161b6c78b85c50b0e11c400480e72222018a01cc691016a017c2c785ad035e01d405c80c9039e03bc07380e1027e20c49a9814100d21ab417d900b1e2e010c0048b350c46017428483cd0d461eb404480d101be186c697823700720d4431c85728073069c2ac80390ada)) (q (ReplayFast.packedGroup 6 0x152c01c800d003202dc15b8021025e00ac1d792bd24d649a418b80110176046c00988da8057008400c82b7016e432c2a58003000a17042cc859b0012152401c800d0056156c23584630dda017c388833b01be035430d402b856e02dc31f83170176022c006812f001205c4232809700be00741fa80d500560102010c019056e02dc865854b000600142e080090a9200e4006804f00f219040a5802100ba1194068805f8192357a02ec00d02960024388845917120352027d0cb000a1704006805f00f10066865854b000600142e085990b3600e400680c70032013c02f92b0809f024c2328193033e4cbc31f90d68033432c2a58003000a166c2cc80c70b8215e400485490a5e00e4005800d0d8a00ec07286150c2e013c03391c704be43c403980190c4e18fc06b9247098e01740b884190abe45549ae91d880bb131c50a812f00120ebc053924b069a1f6c3ea880b0f7a20443f0841500ba058c03e405d819e02542898b16809f003409780090016010c1d7926102da0054032806d0236013c07183d321ce098202ac01500161b348aa93bb2731010e006812f00f61cdc99f806501a500668e3807303ee11aa002c03b0db6000c86585490a9600e4006804325a64d7c96285e500ca00640549269262200142e5401998e61b6c1be92d30076000c2f28055007213a400690cb0a9200649af92d10012152c2e58377006211940b8920901a9010e36280030b9600e400590cb01ae152c2a4803b0c2a019430b81350e6e1b6c00180090d9a00341bb8043009a471c07381250b0e015424388d12561013629780d300d60212021c5b104c2032482b401989160302002c37704c1000e00280870072000c86585490a96003499790d1025e16fc63986db0b8a0e0495881ad0a0a01748158074800b000c865854b001a04bc2df85c5000a04040d68078800b003409786db007250fc08e4003800a432c00185c50326021c0524005a19616fc00186db18e6001422f80788027003486580150a5e00e400580d724961f6c40585e3132100160028504800716b40b590cb0b7e12042e28151007618540218003017a04e2001d0cb0b7e1b6c009848101e215840014013801a432c2a585c50a9204d4075803b0c2a002401c8065002a0984026801901c205e446d88f111de004c47440eb8076432c2df85c502a212042a58615079a02f402140e58c2a3c5a070c039015e064c0b640df8f5a037630a803a81b3097c36240d78a962622068c0d101ab1eb430a806504c103469628f16814b03940524021a01600841c980090c3613f2067c6cd13aa20b4582406d8d9a23a4265806c812b436458980fd160901b646f88e911de23c417586bd00d9022e045809480cb022c03240cd81161f72064c08b024d03060458142817b022c3b740b58116089a059c08b0b1102c604584a68153022c86440a781160a6a04cc08b03e501e604586d680eb022c351405784060262023c08b2736015a005c9df008e002a013d35f0075002e03a80a70016009c5ed400b80f2002c013829080f3020403c800714c1029e0408405001629da04dd0cb0a5e0454112408d877a0022045c6b10d5a022c03a406f8af60424004406580ca2bfa018c6c5006200f435691110c3500c60189458807b4b1401d40318c9e00ec0df803d001a012405f806f011a01d400a80250c2e432c2a386ab0d9e0d742978009263e02a44fd89f7139600c42e986fd039a1cd2046c06f017e0034024803b007a01d400a80250c2e432c04d854714f21b3c055852f001227a44f589611366270c40e85d32116023420c849280df00ec02480a30012026c30b90cb0a5e02fc00681bf014e02c40598015004a1aac367835d16aa276403789f6816700ec024800d0146185c04d80a7017e432c058852f037e005401289fb0d561b3c0c340b18012432c297800d037e02a600a802513761aac367835d263d029e4f589b3001227441ee80ab219614bc4f483bb09521a52051c03d00e9026e86581d30b8219542b140498d8a012204ac00d01f2110201dc0810075024629e868e811b4ce44ee86bb0919022615f82b3070d0206006823702520054040832712c608dc96e82030012432c11b86ad064e022488f8965011a152c363896112ba01bc70c8958811b01dc1bc895305da447c4b290cb0a5e256c1de8373049e058444188de811308dc00486c50c3608dc03b83790406432c29783270d56254c4b486cf06ba02244ad854b07d22582044c37912a60bb41be87e3077a093c4b088df007219648d0917f01c61582040c32712d5011e023898c80271ae40094047808e0204092837d070e19c43624081810213b40234081808e4d7c040800d0422425494181910122242a040d11f008f011c4f2800d01020054193895e8103270400487e313ba00ec80592c5139e0dcc4f0404780a22794494898d040a0d8c35390cb0a96277404082c712164b1405f89e1048e011a040c009094608143338827100e02d46b789e30c9e278203cc32d065229b2024c049010201d203bc00d0512066a03ac0c113f2005449a807528a6280203ac9f9133201d405f809a80eb193c4fe86cf00ea03040888d6f100624d447b80150d560c7203ac0c1002a26644b58327122e0f9c018405f88c2063c0c98101012901460068014808301042b8840d03e1012e1c48f95071d) (q (ReplayFast.packedGroup 6 0xc006803b0092185400a80071326005c4c4808d0002432c4c7852f0016014c183802a802f028c86580030146003401d80490c2a264c032898b005e255435d8015000e174c17586ab1e2e1cdc6bc8f49063e17e480188130e3e0072003c0031321001606180b9018a11fc03640038146001c0028003017e008402890cb0a5e066449989f713960234102824e800f005c01b8051000a0d9400d80bf0d9e0092002c017000a02fc0168037003e008c0038a2b0d9e006a016c02111e9008e00180bf000a289c3678017006e006c00fc017000602fc0028051001a045c0038060803701443558f88802f028c0288001000602fc4bc86cf000a28a44e18017003602344f4401b81460144001809b1385005e051800111d9004632a8074801f1aec2eb802f0dc9002e04688bc800b028c00581d1006200e47e8800512f227a44958051008a27b2002c0a3001600c401c8fd1000a00440e68685219614bc00788bf002d003e051800b006200e40074017890e3db49c584c3009d00460518051001a000c4e280f50f2a437401a92c500ad0016051800b0006003401880111fa200e40df80510d56432c297800501ea1e5403189ca800b028c005800d00624ac40088fd1007207440df80510d56432c297808d000a27dc3448062801f01441ae80248017002c1c780a3049600ea005c0a307160e3c15a8011001603a406c82e0801700ec00d80110016006425b8175001a000c1e6800f026203fc055805f002e38ac0198fd2803700440058019071605d4001802d079a003c412801780060f3400c84b7046e02ac02f8e2b1f3a096479f400f896e014400180ab00be3c0c1848fd28017028c01d83e7258a000c86580190a9e02c47e8838b071e0ad400780170015003e0518fd1001a000c0c680cd2881002e1c5838f056a06d4063801b00b60134005800e8037043405a40118076028c00190cb0032032a003c0a3006e432c297808d1a7e1fec04f40038146001c039800324d6038c86591c7001213c401d801d008e0982003c0a30006001c92a92c70076007c01f92b0801300f405140078076004400380211265001e0518011258a028c00183af00e6432c00392c700ca14bc497892d124e24ac03f802f006e01c400440118146004400d861700cd006e0518073000e01fc00a92c50046006c4fb88f5017e0104012401b8146432c03292c700e6000c00380150c9a13c405f8047003623bc47888e911da081401780371fb5006e05190cb004a000c039800700fe0054032864d09ee4b1c02089e913a627cc01b802f0035010605182ed2196000c278804709ee0ebc03982050bc605ec4028149015e46b405983490caa0da403540238146000c86585b1258a13c403992c7024a0074023922f04c1004605180310021007e05192c50c2e21e2008c011000601cc05f80af2351006e7848eb902fa3e92008c0070006065405190cb000e00540328003258a193427b8073258e00443818089257208d2008c0a30c2e02ac07988ef11e223a4102802f1fb5000e05180490006499c03992c70095000e05180490076185c00d80110d9a03740398007258e019405f8015004a036c35582ed004627dc47a89d913f6007c0a785d30005007ea1a89ee803700ec051804300920374003807300364b1c095807705b2028c86580070092010c05f807300360374032812b00ee2dcc9d782d5213213cc00e8021015a0fe49638345015601ec020848700f2007a020c2d508a6158405780408087028c865804901ba001c03984f3032200ec095801d04c10106020805d00863dfa03cc05d00f23d2203dd05910c63aca03cc3592005007e2328d9d003e38446f98293124501b62ce806c80ef0aa41c34075a7aa12da039c0a30d8a00ec05183e726be037400392c700ca005435580bf004a1b3c1ae82ed07fa01cc011806d090e158a011c08f13d6274401784cb13d2174c01140738146001c00a80bf004a0bb436786ab01ba01944fd89f713b225a42b186bb0ba600bc24386e5099601b2020ce111c0637140208dd680e31ee43dd888880db004c007406b820e01da034d1fd1ada00bc004404f809e003a033c6411fcd019636380a28087414c80180432049018e01b912880bf01c40ab40098826002202ec4030011016e2ac8172801710a40054055885e002a027c5a30015013626c800a808702048bd404181024a1201cc00102dd00de2518008805702440044029a196028a013d35f0145008e35c86e48043009c051401d81322bfa00cc0010145004e269800a802334ec005400f8ade002a002c7f900b6203a001c6cd099637a435c9116800300e4865854b0a92002400180130002003c00280df0086019439b91a10105001636290cb000a1524787801d0052378c007800101ca18141098062801f000400980050b32166c00190cb0012152401c800b0d9a003401d80230e6e114c12a80e5009a035a000c0050b32166c09b86c50032432c87891c70a9614bc01c800b0d9a003400a83630002044c09791a1072e035a000c00d219600541b18011002600142e085790a9600e4005800103162ebc0a4800f01ad000600a8009004200043e9881d040a3baa010c06900a9006686586c5002200242a4854b0a5e00ec30a892d124a249c497803700b1004e86580110a960f32008d0cb000a17042cc80030012) (ReplayFast.packedGroup 3 0x2401d8019000200c4013801b00ca00bc0118025000e00dc0054001802e002400d8021003200a4297800d0006008c00a8025000e00dc0008005013a15ec3744005803200ec01080090026001400e80470065000e01080290a5e0034949802f098a00d4015802d003e01bc01b82eb000201a41d7801100061b2c0074011804212dc31f8055002100d6014852f011a0162019c4bf0e2a141a001c003190100c6001898a805f000c4c4402d8006320a015c00318f1009600189968047000c4c7401f80062d1a00dc0031325005e00189548017023405040018146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36278 : (runProg 6 (evenMask 217) (s36278,get4 s36278 0) p36278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h32 h46 h52 h54 h64 h69 h76 h86 h91 h94 h100 h110 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36278 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7612,(R u1 Z4 1)⟩,⟨Z877,(R (R Z4899 u12 12) u76 76),Z877,Z877⟩,⟨Z1820,(R Z5519 u32 32),Z1820,Z1820⟩,⟨(R u119 Z2645 119),Z6812,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4042 u12 12) u76 76),Z7824,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1070 u69 69) u86 86),(R (R Z5132 u100 100) u114 114),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5639 u32 32) u114 114),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z2936 57),Z6928,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4755 u12 12) u32 32) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1289 28),(R Z5275 u86 86),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2188 u110 110),Z5766,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3357,Z7146,Z3357,Z3357⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4823 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u127 Z1595 127),Z5400,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2412,(R Z6666 u52 52),Z2412,Z2412⟩,⟨Z3568,Z7379,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R Z7665 u52 52),(R u65 Z26 65)⟩,⟨Z935,(R (R Z4954 u91 91) u100 100),Z935,Z935⟩,⟨Z1894,Z5543,Z1894,Z1894⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6837 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4322 u91 91) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1102 u54 54),(R Z5200 u86 86),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2044,(R (R Z5666 u100 100) u114 114),Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z6977,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100),Z476,Z476⟩,⟨Z1352,(R Z5317 u91 91),Z1352,Z1352⟩,⟨Z2226,Z5835,Z2226,Z2226⟩,⟨Z3415,Z7207,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R Z5438 u32 32) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2440,Z6731,Z2440,Z2440⟩,⟨Z3611,Z7465,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,Z7718,(R u1 Z45 1)⟩,⟨Z976,(R Z4993 u100 100),Z976,Z976⟩,⟨(R Z1923 u69 69),(R (R Z5589 u32 32) u100 100),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2812 126),(R Z6872 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4494 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5225 u86 86),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R Z2082 u100 100),(R Z5685 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u28 Z3081 28),(R Z7025 u52 52),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4789 u12 12) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1455,(R Z5343 u32 32),Z1455,Z1455⟩,⟨Z2256,Z6151,Z2256,Z2256⟩,⟨Z3469,Z7268,Z3469,Z3469⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4860 u12 12) u76 76),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1731,(R Z5464 u91 91),Z1731,Z1731⟩,⟨Z2487,Z6757,Z2487,Z2487⟩,⟨Z3661,Z7514,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3974 u12 12) u76 76),Z7799,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1017 u92 92),Z5080,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1969,(R Z5612 u32 32),Z1969,Z1969⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6895,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4737 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u86 86),(R (R Z5247 u86 86) u100 100),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2128 121),(R Z5711 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7076,Z3319,Z3319⟩⟩,⟨⟨Z631,(R (R (R Z4806 u12 12) u76 76) u91 91),Z631,Z631⟩,⟨(R u62 Z1510 62),(R Z5361 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2318 u46 46),Z6426,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3506,Z7299,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4878 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1777,(R Z5490 u91 91),Z1777,Z1777⟩,⟨(R u121 Z2550 121),Z6786,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3716,Z7554,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,Z7619,(R u1 Z12 1)⟩,⟨Z888,(R (R Z4924 u32 32) u86 86),Z888,Z888⟩,⟨Z1827,(R Z5524 u100 100),Z1827,Z1827⟩,⟨(R u119 Z2652 119),(R Z6816 u52 52),(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z247,(R Z4190 u86 86),Z7834,Z247⟩,⟨(R Z1075 u69 69),Z5141,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2021 71),(R Z5648 u32 32),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z6939,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4759 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1302 28),(R Z5285 u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2200,Z5784,Z2200,Z2200⟩,⟨Z3375,Z7153,Z3375,Z3375⟩⟩,⟨⟨Z689,(R (R (R Z4828 u12 12) u32 32) u76 76),Z689,Z689⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5413,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2427 u63 63),Z6714,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3583,(R Z7386 u52 52),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,Z7674,(R u65 Z33 65)⟩,⟨Z942,Z4972,Z942,Z942⟩,⟨Z1899,Z5552,Z1899,Z1899⟩,⟨(R (R Z2741 u54 54) u55 55),Z6857,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z309 7),Z4406,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5204 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,(R Z5670 u100 100),Z2055,Z2055⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6987,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z486,(R (R (R Z4776 u12 12) u76 76) u86 86),Z486,Z486⟩,⟨(R u28 Z1398 28),(R Z5325 u91 91),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2239 u123 123),Z5864,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3425,Z7230,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5444 u91 91) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2446 127),Z6740,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3632,Z7476,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R Z7725 u52 52),(R u65 Z65 65)⟩,⟨(R u28 Z984 28),(R Z4999 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1931,(R (R Z5593 u32 32) u100 100),Z1931,Z1931⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6878,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z334,(R Z4530 u114 114),Z334,Z334⟩,⟨(R Z1203 u32 32),(R Z5233 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2091 57),(R Z5690 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7049,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4793 u12 12) u76 76) u114 114),Z599,Z599⟩,⟨Z1470,(R Z5348 u32 32),Z1470,Z1470⟩,⟨Z2274,Z6210,Z2274,Z2274⟩,⟨Z3473,Z7273,Z3473,Z3473⟩⟩,⟨⟨Z788,(R (R Z4864 u12 12) u76 76),Z788,Z788⟩,⟨Z1743,(R Z5469 u91 91),Z1743,Z1743⟩,⟨(R (R Z2503 u110 110) u128 128),Z6761,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3672,Z7518,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z3990 u12 12) u76 76) u91 91),Z7804,(R Z162 u12 12)⟩,⟨(R Z1021 u92 92),(R Z5091 u91 91),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1975 u110 110),(R Z5617 u32 32),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u119 Z2905 119),(R Z6899 u52 52),(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4742 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R (R Z5251 u86 86) u100 100),Z1235,Z1235⟩,⟨(R Z2157 u46 46),Z5717,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3323,Z7084,Z3323,Z3323⟩⟩,⟨⟨Z644,(R (R (R Z4810 u12 12) u76 76) u91 91),Z644,Z644⟩,⟨Z1553,Z5375,Z1553,Z1553⟩,⟨Z2334,Z6471,Z2334,Z2334⟩,⟨Z3522,Z7303,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,(R Z5503 u91 91),Z1790,Z1790⟩,⟨(R (R Z2582 u52 52) u54 54),Z6794,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3737,Z7580,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R Z7625 u52 52),(R u1 Z16 1)⟩,⟨(R (R Z912 u86 86) u114 114),(R Z4937 u91 91),(R (R Z912 u86 86) u114 114),(R (R Z912 u86 86) u114 114)⟩,⟨Z1836,(R Z5528 u100 100),Z1836,Z1836⟩,⟨Z2697,Z6824,Z2697,Z2697⟩⟩,⟨⟨Z270,Z4273,(R Z7844 u52 52),Z270⟩,⟨Z1081,Z5175,Z1081,Z1081⟩,⟨Z2031,(R Z5656 u100 100),Z2031,Z2031⟩,⟨(R u57 Z2946 57),Z6951,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R (R Z4763 u12 12) u76 76),Z436,Z436⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5296 u86 86),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2209,Z5800,Z2209,Z2209⟩,⟨Z3382,Z7163,Z3382,Z3382⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R (R Z4832 u12 12) u32 32) u76 76) u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1659,(R Z5424 u91 91),Z1659,Z1659⟩,⟨Z2431,Z6718,Z2431,Z2431⟩,⟨Z3593,Z7405,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R Z7683 u52 52),(R u1 Z37 1)⟩,⟨(R Z967 u91 91),(R Z4980 u32 32),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1908,Z5563,Z1908,Z1908⟩,⟨(R u119 Z2749 119),(R Z6861 u52 52),(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4469 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5212 u86 86) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,(R Z5675 u100 100),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7010,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4780 u12 12) u76 76) u86 86),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R u28 Z1416 28) u32 32),Z5333,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨Z2243,Z6013,Z2243,Z2243⟩,⟨Z3441,Z7242,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4850 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1715,(R (R (R Z5448 u91 91) u100 100) u114 114),Z1715,Z1715⟩,⟨Z2461,Z6745,Z2461,Z2461⟩,⟨Z3645,Z7493,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,Z7776,(R u65 Z69 65)⟩,⟨Z1000,Z5052,Z1000,Z1000⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5600 u32 32),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u119 Z2863 119),Z6886,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1213,(R (R Z5238 u32 32) u86 86),Z1213,Z1213⟩,⟨(R u121 Z2112 121),(R (R Z5695 u100 100) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z3183 62),Z7061,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z611,(R (R Z4797 u12 12) u76 76),Z611,Z611⟩,⟨Z1487,(R Z5353 u100 100),Z1487,Z1487⟩,⟨(R Z2291 u76 76),(R Z6286 u52 52),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3493,Z7280,Z3493,Z3493⟩⟩,⟨⟨Z800,(R (R Z4869 u12 12) u76 76),Z800,Z800⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5474 u91 91),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2507,Z6766,Z2507,Z2507⟩,⟨Z3691,Z7540,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4010 u12 12) u76 76),(R Z7810 u52 52),(R Z166 u12 12)⟩,⟨Z1032,(R (R Z5096 u91 91) u114 114),Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R (R Z5626 u32 32) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2911 119),Z6912,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4746 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1250 57),(R (R Z5255 u86 86) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2164,(R Z5738 u114 114),Z2164,Z2164⟩,⟨Z3331,Z7107,Z3331,Z3331⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4815 u12 12) u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5380,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6579,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3534,Z7337,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4887 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5511 u32 32),Z1805,Z1805⟩,⟨Z2629,Z6800,Z2629,Z2629⟩,⟨Z3753,Z7584,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R Z7641 u52 52),(R u65 Z21 65)⟩,⟨(R (R Z916 u86 86) u114 114),Z4942,(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,⟨Z1871,Z5534,Z1871,Z1871⟩,⟨(R (R Z2713 u100 100) u114 114),Z6833,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R Z295 u69 69),Z4286,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1088,(R (R Z5196 u86 86) u100 100),Z1088,Z1088⟩,⟨Z2036,(R Z5661 u100 100),Z2036,Z2036⟩,⟨(R u121 Z2952 121),Z6965,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4768 u12 12) u76 76) u86 86),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1344 28),(R Z5308 u86 86),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2219,(R Z5824 u114 114),Z2219,Z2219⟩,⟨Z3388,Z7180,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4836 u12 12) u32 32) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1680,(R (R Z5433 u32 32) u91 91),Z1680,Z1680⟩,⟨(R u127 Z2435 127),Z6724,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3606,Z7455,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,Z7707,(R u1 Z41 1)⟩,⟨Z971,(R Z4986 u32 32),Z971,Z971⟩,⟨(R Z1919 u69 69),Z5581,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u119 Z2761 119),Z6866,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4475 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5218 u86 86) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u100 100),(R (R Z5681 u100 100) u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3032 57),Z7017,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4785 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,Z5337,Z1447,Z1447⟩,⟨Z2248,Z6077,Z2248,Z2248⟩,⟨Z3447,Z7262,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4855 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,(R (R Z5452 u91 91) u100 100),Z1723,Z1723⟩,⟨(R (R Z2477 u46 46) u64 64),Z6751,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3653,(R Z7499 u52 52),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,Z7784,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1008,(R Z5065 u86 86),Z1008,Z1008⟩,⟨Z1960,(R Z5608 u32 32),Z1960,Z1960⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6890,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4733 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1227,(R (R Z5242 u32 32) u86 86),Z1227,Z1227⟩,⟨(R u121 Z2121 121),(R Z5700 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7068,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z624,(R (R (R Z4802 u12 12) u76 76) u91 91),Z624,Z624⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5357 u100 100) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,Z6378,Z2295,Z2295⟩,⟨Z3500,(R Z7285 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4873 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1768,(R Z5478 u91 91),Z1768,Z1768⟩,⟨(R u57 Z2521 57),Z6775,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3710,Z7546,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4026 u12 12) u76 76) u114 114),Z7818,(R Z190 u100 100)⟩,⟨Z1048,(R Z5123 u32 32),Z1048,Z1048⟩,⟨(R u7 Z1995 7),(R (R Z5632 u32 32) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2920,Z6924,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4751 u12 12) u76 76) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5268 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u110 110),Z5754,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3351,Z7122,Z3351,Z3351⟩⟩,⟨⟨Z654,(R (R Z4819 u12 12) u76 76),Z654,Z654⟩,⟨(R u127 Z1583 127),Z5393,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2401,Z6635,Z2401,Z2401⟩,⟨Z3548,Z7371,Z3548,Z3548⟩⟩,⟨⟨Z859,(R (R (R Z4892 u12 12) u76 76) u114 114),Z859,Z859⟩,⟨(R Z1815 u100 100),(R (R Z5515 u32 32) u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2637 u52 52),Z6806,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3758,Z7605,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7613,(R u1 Z5 1)⟩,⟨Z879,(R (R Z4901 u12 12) u76 76),Z879,Z879⟩,⟨Z1822,(R Z5521 u100 100),Z1822,Z1822⟩,⟨(R u119 Z2646 119),Z6813,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4114,(R Z7825 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u69 69) u86 86),Z5138,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R u71 Z2016 71),(R (R Z5640 u32 32) u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2938 57),Z6932,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1291 28),(R Z5278 u86 86),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z5770,Z2189,Z2189⟩,⟨Z3359,Z7147,Z3359,Z3359⟩⟩,⟨⟨Z679,(R (R Z4824 u12 12) u76 76),Z679,Z679⟩,⟨(R Z1600 u91 91),Z5401,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2423,(R Z6695 u52 52),Z2423,Z2423⟩,⟨Z3570,Z7383,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,Z7667,(R u65 Z27 65)⟩,⟨Z938,(R Z4966 u32 32),Z938,Z938⟩,⟨Z1895,Z5544,Z1895,Z1895⟩,⟨Z2719,Z6850,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z304 7),(R Z4334 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5201 u86 86),Z1129,Z1129⟩,⟨Z2047,(R Z5667 u100 100),Z2047,Z2047⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6978,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z483,(R (R (R Z4773 u12 12) u76 76) u86 86),Z483,Z483⟩,⟨Z1358,(R Z5318 u91 91),Z1358,Z1358⟩,⟨Z2233,Z5848,Z2233,Z2233⟩,⟨Z3417,Z7209,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R Z5439 u32 32) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2441 127),Z6732,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3613,(R Z7466 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,Z7720,(R u65 Z62 65)⟩,⟨(R u28 Z978 28),(R Z4994 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,(R (R Z5590 u32 32) u100 100),Z1924,Z1924⟩,⟨(R (R Z2821 u86 86) u114 114),Z6874,(R (R Z2821 u86 86) u114 114),(R (R Z2821 u86 86) u114 114)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4498 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5227 u86 86),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2083,(R (R Z5687 u100 100) u114 114),Z2083,Z2083⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7029 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4790 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1461,(R Z5344 u32 32),Z1461,Z1461⟩,⟨Z2259,Z6155,Z2259,Z2259⟩,⟨Z3470,Z7269,Z3470,Z3470⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4861 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1732,(R Z5466 u91 91),Z1732,Z1732⟩,⟨Z2489,Z6758,Z2489,Z2489⟩,⟨Z3663,Z7515,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3978 u12 12) u76 76),Z7800,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1018 u92 92),Z5081,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z1971 u110 110),(R Z5613 u32 32),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6896,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4738 u12 12) u32 32) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u86 86),(R (R Z5248 u86 86) u100 100),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2131,Z5712,Z2131,Z2131⟩,⟨Z3320,Z7077,Z3320,Z3320⟩⟩,⟨⟨Z632,(R (R (R (R Z4807 u12 12) u76 76) u91 91) u114 114),Z632,Z632⟩,⟨(R u62 Z1518 62),Z5363,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2319 u46 46),Z6427,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3517,Z7300,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4879 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1782,(R Z5491 u91 91),Z1782,Z1782⟩,⟨(R u121 Z2551 121),Z6787,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3719,(R Z7559 u52 52),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R Z7621 u52 52),(R u1 Z13 1)⟩,⟨Z892,(R (R Z4925 u86 86) u100 100),Z892,Z892⟩,⟨Z1829,(R Z5525 u100 100),Z1829,Z1829⟩,⟨Z2655,Z6818,Z2655,Z2655⟩⟩,⟨⟨Z267,(R (R Z4202 u32 32) u86 86),Z7837,Z267⟩,⟨Z1077,(R Z5142 u114 114),Z1077,Z1077⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5653 u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z2942 57),Z6940,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4760 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,(R (R Z5286 u86 86) u114 114),Z1313,Z1313⟩,⟨Z2204,Z5786,Z2204,Z2204⟩,⟨Z3376,Z7158,Z3376,Z3376⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4829 u12 12) u32 32) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5418 u32 32) u91 91),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2428,Z6715,Z2428,Z2428⟩,⟨Z3585,Z7388,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3829,Z7675,(R (R u65 Z34 65) u69 69)⟩,⟨Z943,(R Z4973 u114 114),Z943,Z943⟩,⟨Z1902,Z5559,Z1902,Z1902⟩,⟨(R Z2744 u54 54),Z6858,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z314 7),Z4414,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5205 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5672 u100 100),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6988,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4777 u12 12) u76 76) u86 86),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1403 28),(R Z5328 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2240 u123 123),Z6005,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3427,Z7232,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R (R Z5445 u91 91) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2449,Z6741,Z2449,Z2449⟩,⟨Z3641,(R Z7477 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7728 u52 52),(R u65 Z66 65)⟩,⟨(R u28 Z987 28),(R Z5000 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1937,(R (R Z5594 u32 32) u100 100),Z1937,Z1937⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z6879 u52 52),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4554,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1204 u32 32),(R (R (R Z5235 u32 32) u86 86) u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u57 Z2095 57),(R Z5691 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7054,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z602,(R (R Z4794 u12 12) u76 76),Z602,Z602⟩,⟨Z1472,(R Z5349 u32 32),Z1472,Z1472⟩,⟨Z2280,Z6269,Z2280,Z2280⟩,⟨Z3488,Z7274,Z3488,Z3488⟩⟩,⟨⟨Z794,(R (R Z4865 u12 12) u76 76),Z794,Z794⟩,⟨Z1756,(R Z5470 u91 91),Z1756,Z1756⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6762 u52 52),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3675,(R Z7520 u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z3998 u12 12) u32 32) u76 76),(R Z7806 u52 52),(R Z163 u12 12)⟩,⟨(R Z1022 u92 92),(R Z5092 u91 91),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z1976 u110 110),(R Z5618 u32 32),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u119 Z2907 119),Z6902,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4743 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5252 u86 86) u100 100) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2159 u46 46),Z5721,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3325,Z7087,Z3325,Z3325⟩⟩,⟨⟨(R Z646 u69 69),(R (R (R Z4811 u12 12) u76 76) u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1565,(R Z5376 u114 114),Z1565,Z1565⟩,⟨Z2336,Z6478,Z2336,Z2336⟩,⟨Z3524,Z7314,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4884 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z5504 u91 91),Z1791,Z1791⟩,⟨(R Z2585 u54 54),Z6795,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3738,Z7581,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R Z7628 u52 52),(R u1 Z17 1)⟩,⟨(R (R Z913 u86 86) u114 114),Z4938,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R Z1839 u52 52),(R Z5529 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2699,(R Z6827 u52 52),Z2699,Z2699⟩⟩,⟨⟨Z288,Z4274,(R Z7849 u52 52),Z288⟩,⟨Z1082,(R (R Z5193 u86 86) u91 91),Z1082,Z1082⟩,⟨Z2032,(R (R Z5657 u100 100) u114 114),Z2032,Z2032⟩,⟨(R u57 Z2947 57),Z6953,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R (R Z4764 u12 12) u76 76),Z440,Z440⟩,⟨(R Z1339 u94 94),(R (R Z5298 u86 86) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2210,Z5812,Z2210,Z2210⟩,⟨Z3384,(R Z7165 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4833 u12 12) u32 32) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5427 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z6719,Z2432,Z2432⟩,⟨Z3594,Z7417,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,Z7699,(R u1 Z38 1)⟩,⟨(R Z968 u91 91),(R Z4981 u32 32),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1909,Z5564,Z1909,Z1909⟩,⟨Z2755,Z6863,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z319 71),(R Z4470 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R Z5213 u86 86) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,(R Z5676 u100 100),Z2072,Z2072⟩,⟨(R u57 Z3020 57),Z7011,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4781 u12 12) u76 76) u86 86),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5334 u114 114),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2244,Z6029,Z2244,Z2244⟩,⟨Z3443,Z7243,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4852 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,(R (R Z5449 u91 91) u100 100),Z1717,Z1717⟩,⟨Z2463,Z6748,Z2463,Z2463⟩,⟨Z3647,Z7494,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7777,(R u65 Z70 65)⟩,⟨Z1002,(R Z5062 u86 86),Z1002,Z1002⟩,⟨Z1951,(R Z5601 u32 32),Z1951,Z1951⟩,⟨(R u119 Z2864 119),Z6887,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u7 Z339 7),Z4642,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,(R (R Z5239 u32 32) u86 86),Z1217,Z1217⟩,⟨(R u121 Z2115 121),(R (R Z5696 u100 100) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7062,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z620,(R (R (R Z4799 u12 12) u76 76) u91 91),Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5354 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6325,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3495,(R Z7281 u52 52),Z3495,Z3495⟩⟩,⟨⟨Z804,(R (R (R Z4870 u12 12) u76 76) u114 114),Z804,Z804⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5475 u91 91) u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z2509 57),Z6767,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,Z7541,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4014 u12 12) u76 76),Z7812,Z179⟩,⟨Z1044,(R Z5099 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z5628 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2914 119),Z6918,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z386,(R (R Z4747 u12 12) u76 76),Z386,Z386⟩,⟨(R u121 Z1268 121),(R (R Z5256 u86 86) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,(R Z5739 u114 114),Z2166,Z2166⟩,⟨Z3335,Z7111,Z3335,Z3335⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4816 u12 12) u76 76),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5383,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6606,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3545,Z7347,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,(R Z5512 u32 32),Z1808,Z1808⟩,⟨Z2633,Z6801,Z2633,Z2633⟩,⟨Z3754,(R Z7586 u52 52),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,Z7654,(R u65 Z22 65)⟩,⟨Z917,(R Z4946 u114 114),Z917,Z917⟩,⟨Z1873,Z5535,Z1873,Z1873⟩,⟨(R (R Z2715 u100 100) u114 114),Z6834,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4305,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1090,(R Z5197 u86 86),Z1090,Z1090⟩,⟨Z2038,(R Z5663 u100 100),Z2038,Z2038⟩,⟨(R u121 Z2953 121),Z6974,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R (R Z4769 u12 12) u76 76) u86 86) u91 91),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1346 28),(R Z5313 u91 91),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2220,(R Z5826 u114 114),Z2220,Z2220⟩,⟨Z3390,Z7182,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R (R Z5434 u32 32) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2437 127),Z6725,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3608,Z7461,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R Z7710 u52 52),(R u1 Z42 1)⟩,⟨(R u28 Z972 28),(R Z4987 u32 32),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1920 u69 69),Z5582,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2770 u125 125),(R Z6867 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4478 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R Z5219 u86 86) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u100 100),(R Z5682 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3033 57),Z7022,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4786 u12 12) u32 32) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1449,(R (R Z5340 u32 32) u100 100),Z1449,Z1449⟩,⟨Z2250,Z6078,Z2250,Z2250⟩,⟨Z3449,Z7265,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4856 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R Z5457 u91 91),Z1724,Z1724⟩,⟨(R (R Z2478 u46 46) u64 64),Z6752,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3654,Z7506,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R Z7785 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1009,(R Z5066 u86 86),Z1009,Z1009⟩,⟨Z1962,(R Z5609 u32 32),Z1962,Z1962⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6892,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4734 u12 12) u76 76) u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,(R (R Z5243 u32 32) u86 86),Z1228,Z1228⟩,⟨(R u121 Z2123 121),(R Z5702 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7069,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,(R (R (R Z4803 u12 12) u76 76) u91 91),Z625,Z625⟩,⟨(R Z1499 u125 125),(R Z5358 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,Z6386,Z2310,Z2310⟩,⟨Z3501,(R Z7288 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4874 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1771,(R (R Z5482 u91 91) u114 114),Z1771,Z1771⟩,⟨(R u121 Z2544 121),(R Z6777 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3712,Z7547,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4030 u12 12) u76 76),Z7819,(R (R Z191 u76 76) u100 100)⟩,⟨Z1049,(R Z5127 u100 100),Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z5633 u32 32),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2923,Z6925,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4752 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5269 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u110 110),Z5757,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3352,Z7124,Z3352,Z3352⟩⟩,⟨⟨Z657,(R (R (R Z4820 u12 12) u76 76) u114 114),Z657,Z657⟩,⟨(R u127 Z1588 127),Z5394,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2402,Z6639,Z2402,Z2402⟩,⟨Z3550,(R Z7375 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z864,(R (R Z4895 u12 12) u76 76),Z864,Z864⟩,⟨(R Z1816 u100 100),(R Z5516 u32 32),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u119 Z2640 119),Z6807,(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3759,Z7606,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,Z7614,(R u1 Z6 1)⟩,⟨Z882,(R Z4921 u86 86),Z882,Z882⟩,⟨Z1823,(R Z5522 u100 100),Z1823,Z1823⟩,⟨Z2649,Z6814,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4142 u100 100),Z7827,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u69 69) u86 86),Z5139,(R (R Z1073 u69 69) u86 86),(R (R Z1073 u69 69) u86 86)⟩,⟨(R u71 Z2018 71),(R (R Z5641 u32 32) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z6933,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4757 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1299 28),(R (R Z5279 u86 86) u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2196,Z5772,Z2196,Z2196⟩,⟨Z3372,Z7148,Z3372,Z3372⟩⟩,⟨⟨Z680,(R (R (R (R Z4826 u12 12) u32 32) u76 76) u100 100),Z680,Z680⟩,⟨Z1640,Z5408,Z1640,Z1640⟩,⟨(R Z2425 u63 63),(R Z6702 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3581,Z7384,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7668,(R u65 Z31 65)⟩,⟨Z940,(R Z4967 u100 100),Z940,Z940⟩,⟨Z1897,(R Z5545 u114 114),Z1897,Z1897⟩,⟨Z2738,(R Z6854 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z305 7),(R Z4342 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5202 u86 86) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z5668 u100 100),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6980 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z484,(R (R (R Z4774 u12 12) u76 76) u86 86),Z484,Z484⟩,⟨Z1359,(R Z5320 u91 91),Z1359,Z1359⟩,⟨(R Z2236 u123 123),Z5850,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3418,Z7221,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R Z5441 u32 32) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2443 127),Z6733,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3620,Z7469,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R Z7721 u52 52),(R u65 Z63 65)⟩,⟨(R u28 Z981 28),(R Z4997 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1925,(R (R Z5591 u32 32) u100 100),Z1925,Z1925⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6875,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4506 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5229 u86 86) u114 114),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5688 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z7032 u52 52),(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4791 u12 12) u76 76),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1464,(R Z5345 u32 32),Z1464,Z1464⟩,⟨Z2269,Z6207,Z2269,Z2269⟩,⟨Z3471,(R Z7270 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z4862 u12 12) u76 76) u114 114),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1734,(R (R Z5467 u91 91) u114 114),Z1734,Z1734⟩,⟨Z2498,Z6759,Z2498,Z2498⟩,⟨Z3665,Z7516,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3982 u12 12) u76 76) u86 86),(R Z7801 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,(R (R Z5089 u32 32) u91 91),Z1019,Z1019⟩,⟨(R Z1972 u110 110),(R Z5614 u32 32),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6897,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1233,(R (R Z5249 u86 86) u100 100),Z1233,Z1233⟩,⟨Z2136,Z5713,Z2136,Z2136⟩,⟨Z3321,Z7078,Z3321,Z3321⟩⟩,⟨⟨Z635,(R (R (R Z4808 u12 12) u76 76) u91 91),Z635,Z635⟩,⟨(R u62 Z1519 62),Z5371,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2320 u46 46),Z6469,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3519,Z7301,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4880 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5492 u91 91),Z1787,Z1787⟩,⟨(R Z2556 u114 114),Z6788,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3733,(R Z7562 u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,Z7623,(R u1 Z14 1)⟩,⟨Z904,(R (R Z4931 u86 86) u114 114),Z904,Z904⟩,⟨Z1831,(R (R Z5526 u100 100) u114 114),Z1831,Z1831⟩,⟨(R u119 Z2658 119),Z6821,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z268,(R (R Z4206 u86 86) u100 100),(R Z7838 u52 52),Z268⟩,⟨Z1078,Z5145,Z1078,Z1078⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5654 u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z2943 57),Z6941,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4761 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5290 u86 86),Z1322,Z1322⟩,⟨Z2206,Z5789,Z2206,Z2206⟩,⟨Z3378,Z7159,Z3378,Z3378⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4830 u12 12) u32 32) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5421 u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2429,Z6716,Z2429,Z2429⟩,⟨Z3586,(R Z7390 u52 52),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7676 u52 52),Z35⟩,⟨(R Z964 u91 91),Z4975,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1903,(R Z5560 u114 114),Z1903,Z1903⟩,⟨(R u119 Z2746 119),Z6859,(R u119 Z2746 119),(R u119 Z2746 119)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4454 u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5209 u32 32) u86 86) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,(R Z5673 u100 100),Z2064,Z2064⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6990 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z4778 u12 12) u76 76) u86 86) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1409 28),Z5330,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2241 u123 123),Z6006,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3428,Z7233,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,(R (R Z5446 u91 91) u100 100),Z1706,Z1706⟩,⟨Z2454,Z6742,Z2454,Z2454⟩,⟨Z3642,(R Z7484 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,Z7770,(R u65 Z67 65)⟩,⟨Z997,(R Z5015 u114 114),Z997,Z997⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5596 u32 32) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6884,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4566 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,(R (R Z5236 u32 32) u86 86),Z1205,Z1205⟩,⟨(R u57 Z2100 57),(R (R Z5693 u100 100) u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7055,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z605,(R (R Z4795 u12 12) u76 76),Z605,Z605⟩,⟨Z1484,(R Z5350 u32 32),Z1484,Z1484⟩,⟨(R Z2289 u100 100),Z6270,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3489,Z7278,Z3489,Z3489⟩⟩,⟨⟨Z798,(R (R Z4866 u12 12) u76 76),Z798,Z798⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5471 u91 91),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2505 u128 128),Z6764,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3677,Z7533,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4002 u12 12) u76 76) u100 100),Z7808,Z164⟩,⟨Z1023,(R Z5094 u91 91),Z1023,Z1023⟩,⟨Z1977,(R (R Z5619 u32 32) u114 114),Z1977,Z1977⟩,⟨(R u119 Z2908 119),Z6909,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4744 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R Z5253 u86 86) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),(R Z5732 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨(R Z647 u69 69),(R (R (R Z4813 u12 12) u32 32) u76 76),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1574 u32 32),Z5378,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2339,Z6577,Z2339,Z2339⟩,⟨Z3527,Z7326,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4885 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1802,(R (R Z5509 u32 32) u100 100),Z1802,Z1802⟩,⟨(R (R Z2586 u52 52) u54 54),Z6798,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3739,Z7582,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,Z7637,(R u1 Z18 1)⟩,⟨(R Z914 u114 114),(R Z4939 u32 32),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1842 u52 52),(R Z5530 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2701,Z6831,Z2701,Z2701⟩⟩,⟨⟨Z291,Z4275,Z291,Z291⟩,⟨Z1084,(R Z5194 u86 86),Z1084,Z1084⟩,⟨Z2033,(R Z5658 u100 100),Z2033,Z2033⟩,⟨(R u57 Z2948 57),Z6955,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z459,(R (R Z4765 u12 12) u76 76),Z459,Z459⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5301 u86 86) u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2212,Z5819,Z2212,Z2212⟩,⟨Z3385,(R Z7168 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z705,(R (R (R Z4834 u12 12) u32 32) u76 76),Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z5428 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2433 127),Z6720,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3595,Z7428,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,Z7705,(R u1 Z39 1)⟩,⟨(R Z969 u91 91),(R Z4984 u32 32),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1911,(R Z5573 u114 114),Z1911,Z1911⟩,⟨(R u119 Z2757 119),Z6864,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4473 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5214 u86 86) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2076,(R Z5678 u100 100),Z2076,Z2076⟩,⟨(R u57 Z3021 57),(R Z7014 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z509,(R (R (R Z4782 u12 12) u76 76) u86 86),Z509,Z509⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5335,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2245,Z6030,Z2245,Z2245⟩,⟨Z3445,Z7259,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,(R (R Z5450 u91 91) u100 100),Z1718,Z1718⟩,⟨Z2472,Z6749,Z2472,Z2472⟩,⟨Z3649,Z7495,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,Z7782,(R u65 Z71 65)⟩,⟨Z1003,(R Z5063 u86 86),Z1003,Z1003⟩,⟨Z1953,(R (R Z5602 u32 32) u114 114),Z1953,Z1953⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6888,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4674 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1225,(R (R Z5240 u32 32) u86 86),Z1225,Z1225⟩,⟨(R u121 Z2117 121),(R Z5698 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z7063,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z621,(R (R (R (R Z4800 u12 12) u32 32) u76 76) u91 91),Z621,Z621⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5355 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6326,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3496,Z7283,Z3496,Z3496⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4871 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5476 u91 91),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z2512 57),Z6773,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3707,Z7542,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4018 u12 12) u76 76),(R Z7813 u52 52),(R Z188 u76 76)⟩,⟨Z1046,(R (R Z5115 u32 32) u100 100),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5629 u32 32),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2916,Z6919,Z2916,Z2916⟩⟩,⟨⟨Z387,(R (R Z4748 u12 12) u76 76),Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z5258 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,(R Z5741 u114 114),Z2171,Z2171⟩,⟨Z3337,Z7112,Z3337,Z3337⟩⟩,⟨⟨Z652,(R (R Z4817 u12 12) u76 76),Z652,Z652⟩,⟨Z1581,Z5388,Z1581,Z1581⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6622 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3546,Z7364,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),(R Z5513 u32 32),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6803,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3756,Z7599,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3805,Z7661,(R u65 Z23 65)⟩,⟨Z924,(R Z4952 u91 91),Z924,Z924⟩,⟨Z1879,(R Z5536 u114 114),Z1879,Z1879⟩,⟨(R (R Z2716 u100 100) u114 114),Z6835,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4306,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R Z1098 u54 54),(R Z5198 u86 86),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2041,(R Z5664 u100 100),Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6975,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,(R (R (R Z4770 u12 12) u76 76) u86 86),Z472,Z472⟩,⟨(R u28 Z1347 28),(R (R Z5314 u32 32) u91 91),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2222,Z5832,Z2222,Z2222⟩,⟨Z3412,Z7185,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R (R Z5435 u32 32) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z6726,Z2438,Z2438⟩,⟨Z3609,Z7463,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7713,(R u1 Z43 1)⟩,⟨Z973,(R Z4991 u100 100),Z973,Z973⟩,⟨(R Z1921 u69 69),(R (R Z5587 u32 32) u100 100),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 Z2800 126),Z6869,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4482 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5220 u86 86) u91 91),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2080,(R Z5683 u100 100),Z2080,Z2080⟩,⟨(R u57 Z3034 57),Z7023,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1450,(R Z5341 u32 32),Z1450,Z1450⟩,⟨Z2253,(R Z6095 u52 52),Z2253,Z2253⟩,⟨Z3451,Z7266,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4857 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R (R Z5458 u91 91) u114 114),Z1726,Z1726⟩,⟨(R (R Z2480 u46 46) u64 64),Z6753,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3656,Z7508,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R Z7792 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1012,(R Z5068 u86 86),Z1012,Z1012⟩,⟨Z1963,(R Z5610 u32 32),Z1963,Z1963⟩,⟨(R u119 Z2874 119),Z6893,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4735 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u86 86),(R (R Z5244 u32 32) u86 86),(R Z1229 u86 86),(R Z1229 u86 86)⟩,⟨(R u121 Z2125 121),(R Z5703 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩,⟨⟨Z628,(R (R (R Z4804 u12 12) u76 76) u91 91),Z628,Z628⟩,⟨(R u62 Z1507 62),(R Z5359 u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2313,Z6423,Z2313,Z2313⟩,⟨Z3503,Z7293,Z3503,Z3503⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4876 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1773,(R Z5484 u91 91),Z1773,Z1773⟩,⟨(R u121 Z2547 121),Z6780,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7549,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4034 u12 12) u76 76),Z7820,(R (R Z192 u76 76) u100 100)⟩,⟨Z1060,(R Z5128 u100 100),Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R Z5634 u32 32),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2930 u128 128),Z6926,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4753 u12 12) u76 76) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1282 u91 91),(R (R Z5271 u86 86) u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2186,Z5759,Z2186,Z2186⟩,⟨Z3353,Z7139,Z3353,Z3353⟩⟩,⟨⟨Z663,(R (R Z4821 u12 12) u76 76),Z663,Z663⟩,⟨(R u127 Z1589 127),Z5395,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2403,Z6654,Z2403,Z2403⟩,⟨Z3564,Z7377,Z3564,Z3564⟩⟩,⟨⟨Z871,(R (R Z4896 u12 12) u76 76),Z871,Z871⟩,⟨Z1817,(R Z5517 u32 32),Z1817,Z1817⟩,⟨Z2642,Z6810,Z2642,Z2642⟩,⟨Z3760,Z7607,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,Z7618,(R u1 Z7 1)⟩,⟨Z885,(R Z4923 u86 86),Z885,Z885⟩,⟨Z1825,(R Z5523 u100 100),Z1825,Z1825⟩,⟨(R u119 Z2651 119),Z6815,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4182,(R Z7828 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u69 69) u86 86),Z5140,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5645 u32 32),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z2940 57),Z6938,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4758 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1300 28),(R Z5283 u86 86),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2198,(R Z5777 u114 114),Z2198,Z2198⟩,⟨Z3373,Z7152,Z3373,Z3373⟩⟩,⟨⟨Z683,(R (R (R Z4827 u12 12) u32 32) u76 76),Z683,Z683⟩,⟨(R (R Z1653 u92 92) u94 94),Z5410,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2426 u63 63),Z6713,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3582,Z7385,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z7673,(R u65 Z32 65)⟩,⟨Z941,Z4969,Z941,Z941⟩,⟨Z1898,Z5547,Z1898,Z1898⟩,⟨(R (R Z2740 u54 54) u55 55),Z6856,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4374 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5203 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,(R Z5669 u100 100),Z2053,Z2053⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6986,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z485,(R (R (R Z4775 u12 12) u76 76) u86 86),Z485,Z485⟩,⟨(R u28 Z1396 28),(R Z5324 u91 91),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2238 u123 123),(R Z5858 u114 114),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3422,Z7222,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R Z5443 u91 91) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2444 127),Z6735,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3627,Z7474,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,Z7723,(R u65 Z64 65)⟩,⟨Z982,(R Z4998 u100 100),Z982,Z982⟩,⟨Z1928,(R (R (R Z5592 u32 32) u100 100) u114 114),Z1928,Z1928⟩,⟨(R u119 Z2855 119),(R Z6876 u52 52),(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4514,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1195,(R Z5231 u86 86),Z1195,Z1195⟩,⟨(R u57 Z2089 57),(R Z5689 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z7047,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4792 u12 12) u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1469,(R (R Z5346 u32 32) u114 114),Z1469,Z1469⟩,⟨Z2271,Z6209,Z2271,Z2271⟩,⟨Z3472,Z7272,Z3472,Z3472⟩⟩,⟨⟨Z787,(R (R Z4863 u12 12) u76 76),Z787,Z787⟩,⟨Z1737,(R Z5468 u91 91),Z1737,Z1737⟩,⟨(R (R Z2501 u110 110) u128 128),Z6760,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3670,Z7517,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3986 u12 12) u76 76),Z7803,Z141⟩,⟨(R Z1020 u92 92),(R (R Z5090 u91 91) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z1974 u110 110),(R Z5615 u32 32),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6898,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4741 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1234 u86 86),(R (R Z5250 u86 86) u100 100),(R Z1234 u86 86),(R Z1234 u86 86)⟩,⟨Z2151,Z5715,Z2151,Z2151⟩,⟨Z3322,Z7083,Z3322,Z3322⟩⟩,⟨⟨Z641,(R (R (R Z4809 u12 12) u76 76) u91 91),Z641,Z641⟩,⟨(R u62 Z1520 62),Z5374,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2332,Z6470,Z2332,Z2332⟩,⟨Z3521,Z7302,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4881 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5494 u91 91) u114 114),Z1788,Z1788⟩,⟨(R (R Z2581 u52 52) u54 54),Z6793,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3735,Z7572,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,Z7624,(R u1 Z15 1)⟩,⟨(R Z911 u86 86),(R Z4933 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1833,(R Z5527 u100 100),Z1833,Z1833⟩,⟨(R Z2663 u123 123),Z6823,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z269,(R Z4262 u32 32),Z7843,Z269⟩,⟨Z1079,(R Z5151 u114 114),Z1079,Z1079⟩,⟨Z2030,(R Z5655 u100 100),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6942,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5294 u86 86),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2207,Z5798,Z2207,Z2207⟩,⟨Z3380,Z7160,Z3380,Z3380⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4831 u12 12) u32 32) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5423 u91 91),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u127 Z2430 127),Z6717,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3589,(R Z7393 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R Z7680 u52 52),(R u1 Z36 1)⟩,⟨Z966,(R (R Z4979 u32 32) u100 100),Z966,Z966⟩,⟨Z1905,Z5562,Z1905,Z1905⟩,⟨(R u119 Z2748 119),Z6860,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4462 u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5210 u86 86) u91 91) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,(R (R Z5674 u100 100) u114 114),Z2070,Z2070⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7003,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4779 u12 12) u76 76) u86 86),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5332,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2242,Z6007,Z2242,Z2242⟩,⟨Z3430,Z7240,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4849 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R (R Z5447 u91 91) u100 100),Z1712,Z1712⟩,⟨Z2459,Z6743,Z2459,Z2459⟩,⟨Z3644,Z7490,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R Z7774 u52 52),(R u65 Z68 65)⟩,⟨Z999,(R Z5045 u114 114),Z999,Z999⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5598 u32 32),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6885,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4570,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u32 32),(R (R Z5237 u32 32) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2102 57),(R (R Z5694 u100 100) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7060,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4796 u12 12) u76 76),Z609,Z609⟩,⟨Z1485,(R Z5352 u100 100),Z1485,Z1485⟩,⟨(R (R Z2290 u76 76) u100 100),Z6271,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3491,Z7279,Z3491,Z3491⟩⟩,⟨⟨Z799,(R (R Z4868 u12 12) u76 76),Z799,Z799⟩,⟨(R Z1760 u100 100),(R Z5473 u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6765,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3689,Z7539,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4006 u12 12) u76 76),Z7809,(R Z165 u12 12)⟩,⟨Z1025,(R Z5095 u91 91),Z1025,Z1025⟩,⟨(R u7 Z1981 7),(R Z5623 u32 32),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2910 119),Z6911,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R (R Z5254 u86 86) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2162 u46 46),Z5736,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3327,Z7101,Z3327,Z3327⟩⟩,⟨⟨(R Z649 u69 69),(R (R (R Z4814 u12 12) u76 76) u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1576 u32 32) u63 63),Z5379,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6578,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3531,Z7336,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4886 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R Z5510 u32 32),Z1803,Z1803⟩,⟨Z2613,Z6799,Z2613,Z2613⟩,⟨Z3752,Z7583,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,Z7639,(R u65 Z19 65)⟩,⟨(R (R Z915 u86 86) u114 114),Z4941,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R Z1844 u52 52),Z5532,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2710,Z6832,Z2710,Z2710⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z4282,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1087,(R (R Z5195 u32 32) u86 86),Z1087,Z1087⟩,⟨Z2035,(R Z5659 u100 100),Z2035,Z2035⟩,⟨(R u121 Z2951 121),(R Z6957 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4766 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1343 28),(R Z5303 u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2217,Z5821,Z2217,Z2217⟩,⟨Z3386,Z7179,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4835 u12 12) u32 32) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5431 u32 32) u91 91) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6723,Z2434,Z2434⟩,⟨Z3596,Z7438,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,Z7706,(R u1 Z40 1)⟩,⟨Z970,(R (R Z4985 u32 32) u114 114),Z970,Z970⟩,⟨Z1914,(R Z5575 u114 114),Z1914,Z1914⟩,⟨(R u119 Z2758 119),Z6865,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4474 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5215 u86 86) u91 91),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R Z2077 u100 100),(R Z5680 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3022 57),Z7016,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),Z5336,(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨Z2247,Z6031,Z2247,Z2247⟩,⟨Z3446,Z7260,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4854 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,(R (R Z5451 u91 91) u100 100),Z1720,Z1720⟩,⟨(R (R Z2475 u46 46) u64 64),Z6750,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3651,Z7498,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,Z7783,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1006,(R Z5064 u86 86),Z1006,Z1006⟩,⟨Z1956,(R Z5606 u32 32),Z1956,Z1956⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6889,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4686 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1226,(R (R (R Z5241 u32 32) u86 86) u114 114),Z1226,Z1226⟩,⟨(R u121 Z2119 121),(R Z5699 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7064,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z623,(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),Z623,Z623⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5356 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6327,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3498,Z7284,Z3498,Z3498⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4872 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1765,(R Z5477 u91 91),Z1765,Z1765⟩,⟨(R u57 Z2518 57),Z6774,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,(R Z7544 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4022 u12 12) u76 76),(R Z7815 u52 52),(R (R Z189 u76 76) u100 100)⟩,⟨Z1047,(R Z5119 u32 32),Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z5630 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2917,Z6920,Z2917,Z2917⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4749 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5266 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,Z5750,Z2177,Z2177⟩,⟨Z3341,Z7114,Z3341,Z3341⟩⟩,⟨⟨Z653,(R (R Z4818 u12 12) u76 76),Z653,Z653⟩,⟨Z1582,(R Z5391 u114 114),Z1582,Z1582⟩,⟨(R Z2347 u125 125),(R Z6623 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,Z7367,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),(R Z5514 u32 32),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6804 u52 52),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3757,Z7600,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,Z7662,(R u65 Z25 65)⟩,⟨Z926,(R (R Z4953 u32 32) u91 91),Z926,Z926⟩,⟨Z1893,Z5542,Z1893,Z1893⟩,⟨(R Z2717 u100 100),Z6836,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4307,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R Z1101 u54 54),(R Z5199 u86 86),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2042,(R Z5665 u100 100),Z2042,Z2042⟩,⟨(R u121 Z2962 121),Z6976,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R (R (R (R Z4771 u12 12) u32 32) u76 76) u86 86),Z473,Z473⟩,⟨(R u28 Z1349 28),(R (R Z5315 u91 91) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2224,Z5833,Z2224,Z2224⟩,⟨Z3413,Z7196,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5437 u32 32) u91 91) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2439 127),Z6727,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3610,Z7464,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7714,(R u1 Z44 1)⟩,⟨(R u28 Z975 28),(R Z4992 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1922 u69 69),(R (R Z5588 u32 32) u100 100),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2806 126),Z6871,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4490 u100 100) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5222 u32 32) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u100 100),(R Z5684 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3071,Z7024,Z3071,Z3071⟩⟩,⟨⟨Z519,(R (R Z4788 u12 12) u76 76),Z519,Z519⟩,⟨Z1453,(R Z5342 u32 32),Z1453,Z1453⟩,⟨Z2254,Z6146,Z2254,Z2254⟩,⟨Z3458,Z7267,Z3458,Z3458⟩⟩,⟨⟨Z758,(R (R Z4859 u12 12) u76 76),Z758,Z758⟩,⟨Z1729,(R Z5459 u91 91),Z1729,Z1729⟩,⟨Z2485,Z6756,Z2485,Z2485⟩,⟨Z3658,(R Z7510 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3927 u100 100),Z7798,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1015,(R Z5076 u100 100),Z1015,Z1015⟩,⟨Z1966,(R (R Z5611 u32 32) u114 114),Z1966,Z1966⟩,⟨Z2878,Z6894,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4736 u12 12) u76 76) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1230 u86 86),(R (R Z5245 u32 32) u86 86),(R Z1230 u86 86),(R Z1230 u86 86)⟩,⟨(R u121 Z2126 121),(R Z5705 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z7075,Z3318,Z3318⟩⟩,⟨⟨Z629,(R (R (R Z4805 u12 12) u76 76) u91 91),Z629,Z629⟩,⟨(R u62 Z1509 62),(R Z5360 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2316 u46 46),Z6425,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3505,Z7294,Z3505,Z3505⟩⟩,⟨⟨Z811,(R (R (R Z4877 u12 12) u76 76) u114 114),Z811,Z811⟩,⟨Z1776,(R Z5486 u91 91),Z1776,Z1776⟩,⟨(R u121 Z2548 121),Z6785,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,Z7552,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4038 u12 12) u76 76),Z7823,(R (R Z193 u76 76) u100 100)⟩,⟨Z1067,(R Z5130 u100 100),Z1067,Z1067⟩,⟨(R u71 Z2012 71),(R Z5636 u32 32),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2935 57),Z6927,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4754 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5273 u86 86),Z1288,Z1288⟩,⟨(R Z2187 u110 110),Z5764,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3355,Z7145,Z3355,Z3355⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4822 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u127 Z1594 127),Z5399,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2406,Z6662,Z2406,Z2406⟩,⟨Z3566,Z7378,Z3566,Z3566⟩⟩,⟨⟨Z875,(R (R Z4898 u12 12) u76 76),Z875,Z875⟩,⟨Z1819,(R Z5518 u32 32),Z1819,Z1819⟩,⟨Z2643,Z6811,Z2643,Z2643⟩,⟨Z3761,Z7609,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36278 ok36278)
