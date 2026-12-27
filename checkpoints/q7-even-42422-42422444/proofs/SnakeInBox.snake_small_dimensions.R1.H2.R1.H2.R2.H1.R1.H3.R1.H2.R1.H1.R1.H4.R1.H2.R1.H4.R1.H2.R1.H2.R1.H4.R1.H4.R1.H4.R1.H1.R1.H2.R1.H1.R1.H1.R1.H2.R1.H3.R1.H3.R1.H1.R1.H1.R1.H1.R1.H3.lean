import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33519 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123154362794056) (lf 155653) (lf 155653)) (node (lf 1044931881915941000) (lf 954857685043019820) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 101553901350691461298454544) (lf 117656200593480) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326221) (lf 8781397851398063046664) (lf 3326221) (lf 3326221))) (node (node (lf 1155085) (lf 131948912394251) (lf 1155085) (lf 1155085)) (node (lf 132504104607913) (lf 963869283015376948) (lf 132504104607913) (lf 132504104607913)) (node (lf 1558297154224275482) (lf 117656200708182) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309887) (lf 7453277316283856453644) (lf 3309887) (lf 3309887))) (node (node (lf 12147925139) (lf 1008900885806055468) (lf 12147925139) (lf 12147925139)) (node (lf 11732696719620923899934) (lf 1008922871206674486) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 135805726941351) (lf 1130485979774369812) (lf 135805726941351) (lf 135805726941351)) (node (lf 3449251) (lf 7453367393773962166294) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 117659019280470) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874249) (lf 8855446063959214129210) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507191877809) (lf 1130514568956166192) (lf 132507191877809) (lf 132507191877809)) (node (lf 963869285632622644) (lf 7969930279830390702118) (lf 963869285632622644) (lf 963869285632622644)))) (node (node (node (lf 1204359) (lf 1008922874092453972) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 8855446056262632734764) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 8486466156383682871372) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 7969876220142187741192) (lf 3277079) (lf 3277079))) (node (node (lf 1216014782356914186) (lf 864776894657511452) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 12148170899) (lf 1035926877456089140) (lf 12148170899) (lf 12148170899)) (node (lf 52232909938767) (lf 1080990361923141722) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260747) (lf 8191120062033862934548) (lf 3260747) (lf 3260747))) (node (node (lf 117657878806662) (lf 105564391079990) (lf 117657878806662) (lf 117657878806662)) (node (lf 13624713411) (lf 131948912263222) (lf 13624713411) (lf 13624713411)) (node (lf 16175145129) (lf 1130511268676403222) (lf 16175145129) (lf 16175145129)) (node (lf 85766739034123) (lf 7010528444612839030810) (lf 85766739034123) (lf 85766739034123))) (node (node (lf 11476983971) (lf 131952670539876) (lf 11476983971) (lf 11476983971)) (node (lf 113263322349706) (lf 105560230395968) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 1130534361507938372) (lf 1859763) (lf 1859763)) (node (lf 9060286518) (lf 7453340386469849055280) (lf 9060286518) (lf 9060286518)))) (node (node (node (lf 2483200005) (lf 123151745499147) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 1035926877187260468) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 8486466160781729382484) (lf 1761367) (lf 1761367)) (node (lf 3227943) (lf 5534689831825006821388) (lf 3227943) (lf 3227943))) (node (node (lf 5435957257) (lf 954848889621086236) (lf 5435957257) (lf 5435957257)) (node (lf 7986405415) (lf 1080966172666970166) (lf 7986405415) (lf 7986405415)) (node (lf 123710025179345) (lf 131949851967588) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391835) (lf 8191291198819703324692) (lf 3391835) (lf 3391835))) (node (node (lf 32437673615379) (lf 1035930180151722042) (lf 32437673615379) (lf 32437673615379)) (node (lf 117111747289221) (lf 864793387868880954) (lf 117111747289221) (lf 117111747289221)) (node (lf 630829) (lf 1130525562596212762) (lf 630829) (lf 630829)) (node (lf 11275395144) (lf 7969759141945038684196) (lf 11275395144) (lf 11275395144))) (node (node (lf 810742502202319010) (lf 864785690750533676) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 990906280989769924) (lf 8486466149786613104704) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2015448) (lf 5460866824533992112136) (lf 2015448) (lf 2015448)) (node (lf 864793387331960843) (lf 8781623061066245931070) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 145136608681988) (lf 123153758814219) (lf 145136608681988) (lf 145136608681988)) (node (lf 1369155863667154988) (lf 98964502806580) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1777753) (lf 1080980466318524500) (lf 1777753) (lf 1777753)) (node (lf 3375413) (lf 7453160222693544607756) (lf 3375413) (lf 3375413))) (node (node (lf 82814444134824463330082835) (lf 1080949679992897564) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1126004372998078634) (lf 123151745351734) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731139018789) (lf 1130522262853320712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3441003) (lf 8560036930209727168534) (lf 3441003) (lf 3441003))) (node (node (lf 156132597465100) (lf 123156577386568) (lf 156132597465100) (lf 156132597465100)) (node (lf 1468229559387799618) (lf 8486421110491804434490) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 131957436235950) (lf 1130517866820010022) (lf 131957436235950) (lf 131957436235950)) (node (lf 864785690750451723) (lf 7231916401692590342182) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 1035923583082487942) (lf 837764097147093036) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14966989007) (lf 1080969471202197568) (lf 14966989007) (lf 14966989007)) (node (lf 3285391) (lf 7674521149379438624776) (lf 3285391) (lf 3285391)) (lf 963875882433953856)))) (node (node (node (node (lf 286731) (lf 9329000520) (lf 286731) (lf 286731)) (node (lf 10994736873683535806474) (lf 8855392013067104190508) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132506252353741) (lf 123152013983816) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260687) (lf 7674611221371986198536) (lf 3260687) (lf 3260687))) (node (node (lf 81000834017446539126980612) (lf 92369446158364) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855234388183685070992) (lf 963869284760207412) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101305045) (lf 1080981565830152278) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 7969876222341210996748) (lf 3547567) (lf 3547567))) (node (node (lf 14295474325) (lf 94569275310124) (lf 14295474325) (lf 14295474325)) (node (lf 105565935583406) (lf 116556688949302) (lf 105565935583406) (lf 105565935583406)) (node (lf 1108013067185963174) (lf 1130500273425743892) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3359103) (lf 7674755344256643710998) (lf 3359103) (lf 3359103))) (node (node (lf 15100780689) (lf 117659019493462) (lf 15100780689) (lf 15100780689)) (node (lf 58829979623499) (lf 1080966172667314234) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507124760752) (lf 1130534360165761072) (lf 132507124760752) (lf 132507124760752)) (node (lf 98965375451188) (lf 8781650069469870669862) (lf 98965375451188) (lf 98965375451188)))) (node (node (node (lf 1335435) (lf 117653784674315) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 94566456524844) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 112158642487372) (lf 14430134419) (lf 14430134419)) (node (lf 3195163) (lf 7674755336560062316552) (lf 3195163) (lf 3195163))) (node (node (lf 1695889) (lf 1035913683047727132) (lf 1695889) (lf 1695889)) (node (lf 3557187621) (lf 98964503085108) (lf 3557187621) (lf 3557187621)) (node (lf 105785658223678075989245982) (lf 131949851967578) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211601) (lf 7969786154746709934100) (lf 3211601) (lf 3211601))) (node (node (lf 1237129) (lf 11275026486) (lf 1237129) (lf 1237129)) (node (lf 15235375299) (lf 1080987063388209206) (lf 15235375299) (lf 15235375299)) (node (lf 7181262891) (lf 1130525562327777302) (lf 7181262891) (lf 7181262891)) (node (lf 85771235917852) (lf 7453340374375221149722) (lf 85771235917852) (lf 85771235917852))) (node (node (lf 15235113123) (lf 126455112515686) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 918839884214009920) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 1130531063375659082) (lf 8523800679) (lf 8523800679)) (node (lf 9328869430) (lf 7674755358550294872112) (lf 9328869430) (lf 9328869430)))) (node (node (node (lf 11074084997) (lf 126450683035659) (lf 11074084997) (lf 11074084997)) (node (lf 12819226795) (lf 8264979113515059462196) (lf 12819226795) (lf 12819226795)) (node (lf 6376054867) (lf 1080980466318393428) (lf 6376054867) (lf 6376054867)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 11879456909) (lf 963856088875843612) (lf 11879456909) (lf 11879456909)) (node (lf 171528109342772) (lf 954868679756480566) (lf 171528109342772) (lf 171528109342772)) (node (lf 15101305049) (lf 131949851967594) (lf 15101305049) (lf 15101305049)) (node (lf 3277151) (lf 6125012669280108625942) (lf 3277151) (lf 3277151))) (node (node (lf 85232590831888008332066826) (lf 954868685393788992) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 116561454579844) (lf 8265006138411358617658) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129856929871) (lf 1130496975964553252) (lf 62129856929871) (lf 62129856929871)) (node (lf 11275427930) (lf 7969849213937586257956) (lf 11275427930) (lf 11275427930))) (node (node (lf 810742502202318980) (lf 963864884029079596) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1695823) (lf 105559827890240) (lf 1695823) (lf 1695823)) (node (lf 2056413) (lf 7231754255613330292744) (lf 2056413) (lf 2056413)) (node (lf 954865381221548043) (lf 8191327254005001420868) (lf 954865381221548043) (lf 954865381221548043)))) (node (node (node (lf 145140366835721) (lf 7114358795) (lf 145140366835721) (lf 145140366835721)) (node (lf 97318524526761) (lf 8486421107193269551156) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287332425) (lf 117654455795798) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227961) (lf 7674539165976971395084) (lf 3227961) (lf 3227961))) (node (node (lf 12013723795) (lf 1035913684658733084) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 8456306742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029942616103) (lf 1130485979237498892) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162479) (lf 7453250300183650320406) (lf 3162479) (lf 3162479))) (node (node (lf 86322065875085) (lf 954875282463555660) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899512329) (lf 954865382698156090) (lf 4899512329) (lf 4899512329)) (node (lf 131407076245678) (lf 1130534359494672422) (lf 131407076245678) (lf 131407076245678)) (node (lf 94564040146955) (lf 7453340380972290916390) (lf 94564040146955) (lf 94564040146955))) (node (node (lf 128104447402149) (lf 864785693569187884) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040845519) (lf 105561572851776) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 7453178234893030866952) (lf 3383707) (lf 3383707)) (lf 1008911876090232843)))) (node (node (node (node (lf 548899) (lf 112156226453515) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 8486466138791496826924) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080987069898670284) (lf 131948912345160) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178773) (lf 7969786148149640167432) (lf 3178773) (lf 3178773))) (node (node (lf 7526974222789667537028) (lf 92369446535196) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 1080962874132348980) (lf 1466419) (lf 1466419)) (node (lf 14832803997) (lf 1035951066443415642) (lf 14832803997) (lf 14832803997)) (node (lf 3227975) (lf 7010438369321756573716) (lf 3227975) (lf 3227975))) (node (node (lf 99516339626117) (lf 963869287578779700) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592305) (lf 1035945568885194806) (lf 4362592305) (lf 4362592305)) (node (lf 62129454243941) (lf 1130525562193559572) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473791) (lf 8191291199919214952470) (lf 3473791) (lf 3473791))) (node (node (lf 123158188490896) (lf 11275157594) (lf 123158188490896) (lf 123158188490896)) (node (lf 99740291179273090748661770) (lf 1035930177333149754) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 1130522266477199422) (lf 2056439) (lf 2056439)) (node (lf 98965375500340) (lf 7969849217236121141290) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 7158066364012550996100) (lf 1008923973604081750) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1080958477025542188) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522515988) (lf 1080976068271964236) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3375389) (lf 7969930263337716285448) (lf 3375389) (lf 3375389))) (node (node (lf 1695879) (lf 864776897476165660) (lf 1695879) (lf 1695879)) (node (lf 12148162724) (lf 918836583665713206) (lf 12148162724) (lf 12148162724)) (node (lf 123160269340878) (lf 8855473106447699329120) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391829) (lf 7969849205141493235732) (lf 3391829) (lf 3391829))) (node (node (lf 1777813) (lf 11275157558) (lf 1777813) (lf 1777813)) (node (lf 46734412128323) (lf 131948912345142) (lf 46734412128323) (lf 46734412128323)) (node (lf 876645) (lf 1130494776270176282) (lf 876645) (lf 876645)) (node (lf 85770362912779) (lf 7453367395972985421850) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 10773348923200854310916) (lf 810742495758942252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121510062301387) (lf 8265096213702441074752) (lf 121510062301387) (lf 121510062301387)) (node (lf 7986798647) (lf 1130531063778312272) (lf 7986798647) (lf 7986798647)) (node (lf 9328951350) (lf 8191291214212866113584) (lf 9328951350) (lf 9328951350)))) (node (node (node (lf 13221601413) (lf 131950724382810) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 8855301945472603127860) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631447) (lf 8855446078252865290324) (lf 122609976631447) (lf 122609976631447)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867))) (node (node (lf 14026940553) (lf 1008892084881145884) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 105559827677238) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 1130488177992351752) (lf 6913040483) (lf 6913040483)) (node (lf 3440993) (lf 8191048005539336503318) (lf 3440993) (lf 3440993))) (node (node (lf 85772310036618) (lf 105564391374912) (lf 85772310036618) (lf 85772310036618)) (node (lf 5839118403) (lf 8855301948771138011194) (lf 5839118403) (lf 5839118403)) (node (lf 69826438324303) (lf 1130517866685792292) (lf 69826438324303) (lf 69826438324303)) (node (lf 126455112318987) (lf 8191264186018032074788) (lf 126455112318987) (lf 126455112318987))) (node (node (lf 161635054829607) (lf 1035922479140749356) (lf 161635054829607) (lf 161635054829607)) (node (lf 7449747535) (lf 105561572720704) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640382) (lf 7231790284410349322248) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 102261292744715) (lf 8781695125257353756746) (lf 102261292744715) (lf 102261292744715)))) (node (node (node (lf 106507) (lf 9060728932) (lf 106507) (lf 106507)) (node (lf 132503030849705) (lf 954862083089530932) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101272279) (lf 117656200626262) (lf 15101272279) (lf 15101272279)) (node (lf 3391803) (lf 7010510422517748121612) (lf 3391803) (lf 3391803))) (node (node (lf 7748434236364146507923) (lf 810742502201393196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 1008918473160097846) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024039) (lf 1130496974353940492) (lf 6913024039) (lf 6913024039)) (node (lf 3342703) (lf 7969786155846221561878) (lf 3342703) (lf 3342703))) (node (node (lf 14832345229) (lf 116559507570772) (lf 14832345229) (lf 14832345229)) (node (lf 7047159881) (lf 963872583295090746) (lf 7047159881) (lf 7047159881)) (node (lf 62129856913457) (lf 1130514568553513002) (lf 62129856913457) (lf 62129856913457)) (node (lf 94567328989228) (lf 8781505954281794551846) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 97318121808009) (lf 7896125292435443646508) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750395977) (lf 112157300195400) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260681) (lf 7674584199774221926408) (lf 3260681) (lf 3260681)) (lf 1035933476740448320)))) (node (node (node (node (lf 1204357) (lf 112157300195339) (lf 1204357) (lf 1204357)) (node (lf 837764100167843978) (lf 1035922479141044268) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1080987069898670224) (lf 8456585288) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293461) (lf 7969849198544423469064) (lf 3293461) (lf 3293461))) (node (node (lf 253969) (lf 774704903854850076) (lf 253969) (lf 253969)) (node (lf 3959840803) (lf 1035926877187637300) (lf 3959840803) (lf 3959840803)) (node (lf 69825498701915) (lf 7114358874) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408201) (lf 7674593213570546450452) (lf 3408201) (lf 3408201))) (node (node (lf 1252047977422446610) (lf 1035926881616838708) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1597507) (lf 123151745499190) (lf 1597507) (lf 1597507)) (node (lf 1621357445551800392) (lf 1130494776001740822) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 774704907143184412) (lf 6272640667264605274138) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 2886000675) (lf 123156577468512) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 954868679756546112) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 1130517868833275972) (lf 2056419) (lf 2056419)) (node (lf 102258474139659) (lf 8191264189316566958122) (lf 102258474139659) (lf 102258474139659)))) (node (node (node (lf 2483101701) (lf 1080981567373705302) (lf 2483101701) (lf 2483101701)) (node (lf 96768634470540) (lf 954862082686631988) (lf 96768634470540) (lf 96768634470540)) (node (lf 990910679573217476) (lf 1035940072937799756) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3227941) (lf 8191327221019652587528) (lf 3227941) (lf 3227941))) (node (node (lf 1140957193) (lf 85769021095964) (lf 1140957193) (lf 1140957193)) (node (lf 3691405351) (lf 1008908577555300406) (lf 3691405351) (lf 3691405351)) (node (lf 1585320401457315920) (lf 1080990361923141732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359063) (lf 8191237155624174780436) (lf 3359063) (lf 3359063))) (node (node (lf 1269787) (lf 102265856262202) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 126452293746742) (lf 55531042054213) (lf 55531042054213)) (node (lf 925773) (lf 1130511268944838682) (lf 925773) (lf 925773)) (node (lf 102265856778298) (lf 8781559990880253329434) (lf 102265856778298) (lf 102265856778298))) (node (node (lf 99517413531813) (lf 810742497637990444) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793849485) (lf 8855392024062220468288) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781975) (lf 1130534362850115672) (lf 16577781975) (lf 16577781975)) (node (lf 131950455947318) (lf 7674755366246876266558) (lf 131950455947318) (lf 131950455947318)))) (node (node (node (lf 1122439) (lf 123154362826848) (lf 1122439) (lf 1122439)) (node (lf 62126769446957) (lf 963869282075738164) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 116556689080404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244337) (lf 8559955859918876213260) (lf 3244337) (lf 3244337))) (node (node (lf 1204243) (lf 8486511165991677591580) (lf 1204243) (lf 1204243)) (node (lf 1414164371814563866) (lf 105561572507702) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007363) (lf 1130500272620437512) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 7231871356900223533078) (lf 3457381) (lf 3457381))) (node (node (lf 1286173) (lf 112161460944968) (lf 1286173) (lf 1286173)) (node (lf 1468220762757857346) (lf 1035930175722291258) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 13503584177088541540430) (lf 1130500274633703462) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 11275427966) (lf 7010528451209908797478) (lf 11275427966) (lf 11275427966))) (node (node (lf 127005338427555) (lf 7527109346167288709164) (lf 127005338427555) (lf 127005338427555)) (node (lf 778319) (lf 8855446067257749012544) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 6493929528659879837704) (lf 3195139) (lf 3195139)) (node (lf 102263642112058) (lf 8781650092559614853200) (lf 102263642112058) (lf 102263642112058)))) (node (node (node (lf 1155211) (lf 1080990363466727526) (lf 1155211) (lf 1155211)) (node (lf 132503030833321) (lf 954862084163272756) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777877) (lf 1008923972731666518) (lf 1777877) (lf 1777877)) (node (lf 3162431) (lf 7453250294686092181516) (lf 3162431) (lf 3162431))) (node (node (lf 46732801122309) (lf 918828893258481708) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823216705591) (lf 1080976068271767606) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726957799) (lf 1130517865075179532) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424627) (lf 7969849206241004863510) (lf 3424627) (lf 3424627))) (node (node (lf 4228112411) (lf 116559507701844) (lf 4228112411) (lf 4228112411)) (node (lf 48933166948361) (lf 1080966172667232314) (lf 48933166948361) (lf 48933166948361)) (node (lf 7583965233) (lf 1130531061228175402) (lf 7583965233) (lf 7583965233)) (node (lf 98965106786356) (lf 7969903258232626429990) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 792726454291169416) (lf 918828889097732140) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750363153) (lf 1008923970718318664) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195149) (lf 7010510420318724866056) (lf 3195149) (lf 3195149)) (lf 105562445430848))))) (node (node (node (node (node (lf 286725) (lf 123151745351691) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 954857685714108460) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461164236816) (lf 123151745499208) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3162383) (lf 7010528434717234380808) (lf 3162383) (lf 3162383))) (node (node (lf 42334217805837) (lf 131950724382826) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607889) (lf 8486466143189543338036) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224209946) (lf 1035945569153761366) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935))) (node (node (lf 14295408787) (lf 94569275097132) (lf 14295408787) (lf 14295408787)) (node (lf 11732696719070832541726) (lf 116554944118838) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1108016365787996386) (lf 1130488178797658132) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3187075) (lf 7674728322658879438870) (lf 3187075) (lf 3187075))) (node (node (lf 1581213) (lf 1035945573314510934) (lf 1581213) (lf 1581213)) (node (lf 99135754527527676485861384) (lf 1008908579568877626) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789224625) (lf 1130517867491098672) (lf 132506789224625) (lf 132506789224625)) (node (lf 98962086723595) (lf 8191291208715307974694) (lf 98962086723595) (lf 98962086723595)))) (node (node (node (lf 1335431) (lf 1035944471588290644) (lf 1335431) (lf 1335431)) (node (lf 3288703019) (lf 1035922479141126188) (lf 3288703019) (lf 3288703019)) (node (lf 14430150867) (lf 963882478899740748) (lf 14430150867) (lf 14430150867)) (node (lf 3293463) (lf 8191237149027105013768) (lf 3293463) (lf 3293463))) (node (node (lf 1187979) (lf 954848888547098652) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 8855473082258443518004) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 126452293746778) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293515) (lf 7231916391796985692180) (lf 3293515) (lf 3293515))) (node (node (lf 1237141) (lf 112161460944950) (lf 1237141) (lf 1237141)) (node (lf 14161584323) (lf 8456454198) (lf 14161584323) (lf 14161584323)) (node (lf 131957033582760) (lf 1130514567211335702) (lf 131957033582760) (lf 131957033582760)) (node (lf 963856087935844363) (lf 7453250302382673575962) (lf 963856087935844363) (lf 963856087935844363))) (node (node (lf 12013854883) (lf 11275321444) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 105561572573248) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1130517869235929162) (lf 1728691) (lf 1728691)) (node (lf 112155286749195) (lf 7969849220534656024624) (lf 112155286749195) (lf 112155286749195)))) (node (node (node (lf 4630683653) (lf 123154631229530) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 98963160481844) (lf 12819243183) (lf 12819243183)) (node (lf 6376071255) (lf 963886875604074580) (lf 6376071255) (lf 6376071255)) (node (lf 3260711) (lf 5682263784414951669772) (lf 3260711) (lf 3260711))) (node (node (lf 5436219409) (lf 954848890023739420) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 102263037575222) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321433) (lf 1080990361923174502) (lf 15101321433) (lf 15101321433)) (node (lf 3440987) (lf 8781587009179482718228) (lf 3440987) (lf 3440987))) (node (node (lf 50031738740763) (lf 102265856540730) (lf 50031738740763) (lf 50031738740763)) (node (lf 116561924366530) (lf 7822284280641524072506) (lf 116561924366530) (lf 116561924366530)) (node (lf 1957999) (lf 1130531060154433562) (lf 1957999) (lf 1957999)) (node (lf 11275427912) (lf 7453277329477995986980) (lf 11275427912) (lf 11275427912))) (node (node (lf 774711505958748292) (lf 94562832269356) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 990906280989769868) (lf 963875880487796800) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16510681304) (lf 5534653800828964536328) (lf 16510681304) (lf 16510681304)) (node (lf 864793392365174842) (lf 8781650082664010203198) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 1188989885118226436) (lf 123154631475296) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1369155862660481040) (lf 7896125296833490157620) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 53332287348821) (lf 116556689129556) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473717) (lf 6272586616372495335436) (lf 3473717) (lf 3473717))) (node (node (lf 10134659219) (lf 85770363502620) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 6711476278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134550210374361710628) (lf 1130525561388253192) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3457387) (lf 8781397859094644441110) (lf 3457387) (lf 3457387))) (node (node (lf 10537361557) (lf 11275108424) (lf 10537361557) (lf 10537361557)) (node (lf 5436416069) (lf 918836585679126586) (lf 5436416069) (lf 5436416069)) (node (lf 1080995317645164718) (lf 1130522264866586662) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 94562832187403) (lf 7453277330577507614758) (lf 94562832187403) (lf 94562832187403))) (node (node (lf 1035923583015338118) (lf 864785691287486508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 105561572802624) (lf 16040730831) (lf 16040730831)) (node (lf 3293443) (lf 7969669054559328321544) (lf 3293443) (lf 3293443)) (lf 963875879145439243)))) (node (node (node (node (lf 548875) (lf 131950455947336) (lf 548875) (lf 548875)) (node (lf 10994736881380184383498) (lf 954857687458938924) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123709085556881) (lf 123152416637000) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293455) (lf 7969759126551875895304) (lf 3293455) (lf 3293455))) (node (node (lf 81000834017453136398098442) (lf 963862689703706652) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8855301943827497320592) (lf 98962758123572) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101305037) (lf 117656200757334) (lf 15101305037) (lf 15101305037)) (node (lf 3178821) (lf 7969903243938975268876) (lf 3178821) (lf 3178821))) (node (node (lf 12147925125) (lf 98967321231412) (lf 12147925125) (lf 12147925125)) (node (lf 12886466734) (lf 117653784674358) (lf 12886466734) (lf 12886466734)) (node (lf 1108016365787996326) (lf 1130507970007253012) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3383707) (lf 7969903249436533407766) (lf 3383707) (lf 3383707))) (node (node (lf 15101075613) (lf 123156577386586) (lf 15101075613) (lf 15101075613)) (node (lf 58829979639883) (lf 102263037919290) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506722107568) (lf 1130511271360757822) (lf 132506722107568) (lf 132506722107568)) (node (lf 1035926879402246196) (lf 7453277332776530870314) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 1335443) (lf 117657073041494) (lf 1335443) (lf 1335443)) (node (lf 3288703013) (lf 8855473077860397006892) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 1008918473428697164) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 7969903241739952013320) (lf 3244315) (lf 3244315))) (node (node (lf 1433739) (lf 1080949679992520732) (lf 1433739) (lf 1433739)) (node (lf 3557187605) (lf 1080962875072053300) (lf 3557187605) (lf 3557187605)) (node (lf 123160269340878) (lf 1035951066443448416) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244369) (lf 8781442893991406600212) (lf 3244369) (lf 3244369))) (node (node (lf 1777815) (lf 123156577386550) (lf 1777815) (lf 1777815)) (node (lf 1017928978064244931) (lf 123153758814262) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61030076604459) (lf 1130531059885998102) (lf 61030076604459) (lf 61030076604459)) (node (lf 1035913685262712860) (lf 7969849208440028119066) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 1351717) (lf 131952670539882) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 8855355995265201438784) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 1130534361910591562) (lf 8523800663) (lf 8523800663)) (node (lf 123154362794038) (lf 8191264192615101841456) (lf 123154362794038) (lf 123154362794038)))) (node (node (node (lf 13221568645) (lf 126453166162010) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 837768493851426868) (lf 16040452267) (lf 16040452267)) (node (lf 6376054807) (lf 116556688998484) (lf 6376054807) (lf 6376054807)) (node (lf 3195179) (lf 6493920523659648335884) (lf 3195179) (lf 3195179))) (node (node (lf 14026940557) (lf 8486466129995403804700) (lf 14026940557) (lf 14026940557)) (node (lf 20938407988) (lf 963875879145439286) (lf 20938407988) (lf 20938407988)) (node (lf 15101305041) (lf 1130480481410842632) (lf 15101305041) (lf 15101305041)) (node (lf 3318163) (lf 6493947550754970746902) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897477251082) (lf 963875884648546368) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 116561924366468) (lf 864793389747929146) (lf 116561924366468) (lf 116561924366468)) (node (lf 69826572574823) (lf 1130500274499485732) (lf 69826572574823) (lf 69826572574823)) (node (lf 123156577706080) (lf 7969876235535350530084) (lf 123156577706080) (lf 123156577706080))) (node (node (lf 1368103) (lf 94564040228908) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1035933474257322048) (lf 5436465227) (lf 5436465227)) (node (lf 2048220) (lf 7453115184498247565320) (lf 2048220) (lf 2048220)) (node (lf 963872580610506763) (lf 8560262135479863541828) (lf 963872580610506763) (lf 963872580610506763)))) (node (node (node (lf 11342520453) (lf 9329000548) (lf 11342520453) (lf 11342520453)) (node (lf 106114751783085) (lf 918833287144243252) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549291054346977352) (lf 1035945568885227606) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3277113) (lf 8191048000041778364428) (lf 3277113) (lf 3277113))) (node (node (lf 14161207443) (lf 1080949679992946716) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 954875276826345526) (lf 1564735) (lf 1564735)) (node (lf 65427989127207) (lf 1130488178260787212) (lf 65427989127207) (lf 65427989127207)) (node (lf 3244399) (lf 8191120063133374562326) (lf 3244399) (lf 3244399))) (node (node (lf 121506572230805) (lf 112161461059660) (lf 121506572230805) (lf 121506572230805)) (node (lf 5973352521) (lf 954865384040333370) (lf 5973352521) (lf 5973352521)) (node (lf 1974385) (lf 1130500274902138922) (lf 1974385) (lf 1974385)) (node (lf 94567328858156) (lf 7969849215037097885734) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 97318121824393) (lf 94564711465004) (lf 97318121824393) (lf 97318121824393)) (node (lf 1071978771065200842) (lf 1080969472141819968) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3178761) (lf 7674539163777948139528) (lf 3178761) (lf 3178761)) (lf 105562176782400)))) (node (node (node (node (lf 9518817198302440800260) (lf 112159514902604) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 102815948431523) (lf 963864885371519020) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322190992) (lf 8456536136) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195157) (lf 7231979435594699227144) (lf 3195157) (lf 3195157))) (node (node (lf 7527046280383705464964) (lf 1035920283741765660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 98964502954036) (lf 3691421747) (lf 3691421747)) (node (lf 14832738461) (lf 123152416637018) (lf 14832738461) (lf 14832738461)) (node (lf 3260743) (lf 7453160227091591118868) (lf 3260743) (lf 3260743))) (node (node (lf 7822230220957683957892) (lf 98967321526324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 175926223028272) (lf 117654858416182) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273498697) (lf 1130534358286712852) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506559) (lf 8191327228716233981974) (lf 3506559) (lf 3506559))) (node (node (lf 1335331) (lf 11275321434) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1080966172667363386) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 1130525565012131902) (lf 2023651) (lf 2023651)) (node (lf 1080962875944468532) (lf 7453367404769078444074) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 1089541) (lf 1035945571099918422) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 837768490630168628) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 112158642569292) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3391773) (lf 8191291192222633558024) (lf 3391773) (lf 3391773))) (node (node (lf 1695919) (lf 1008892084880998428) (lf 1695919) (lf 1695919)) (node (lf 12148162708) (lf 954865381221548086) (lf 12148162708) (lf 12148162708)) (node (lf 14967029966) (lf 1080987063388291168) (lf 14967029966) (lf 14967029966)) (node (lf 3424597) (lf 7453367392674450538516) (lf 3424597) (lf 3424597))) (node (node (lf 14563844233) (lf 131952670539830) (lf 14563844233) (lf 14563844233)) (node (lf 55531042021443) (lf 8456536118) (lf 55531042021443) (lf 55531042021443)) (node (lf 876621) (lf 1130496975293464602) (lf 876621) (lf 876621)) (node (lf 85771236130844) (lf 7674755346455666966554) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 10773348927598900822020) (lf 7896017206044386557996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912724082829) (lf 954868680830386240) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 1130534362313244752) (lf 7986667575) (lf 7986667575)) (node (lf 126452897726518) (lf 8191327243009885143088) (lf 126452897726518) (lf 126452897726518)))) (node (node (node (lf 11074183301) (lf 9060728922) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 864790092957876276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068439) (lf 1035944469373681748) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326251) (lf 7674512144379207122956) (lf 3326251) (lf 3326251))) (node (node (lf 1450129) (lf 1035913683048022044) (lf 1450129) (lf 1450129)) (node (lf 34638576050203) (lf 1035933474257109046) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 1130493675550572552) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 7453223278585886048278) (lf 3490145) (lf 3490145))) (node (node (lf 102265051635850) (lf 1035933478686605376) (lf 102265051635850) (lf 102265051635850)) (node (lf 6912860227) (lf 102260621770810) (lf 6912860227) (lf 6912860227)) (node (lf 69826438291535) (lf 1130525563267301412) (lf 69826438291535) (lf 69826438291535)) (node (lf 11275427946) (lf 7969930278730879074340) (lf 11275427946) (lf 11275427946))) (node (node (lf 1324114369164140578) (lf 94565113970732) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 647243) (lf 1008911876358930496) (lf 647243) (lf 647243)) (node (lf 1720444884563509310) (lf 7453151213295266594824) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 102263910334522) (lf 8191327260602071187536) (lf 102263910334522) (lf 102263910334522)))) (node (node (node (lf 221195) (lf 9329164388) (lf 221195) (lf 221195)) (node (lf 132504104607919) (lf 8265096207105371308084) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777879) (lf 1008923970986836054) (lf 1777879) (lf 1777879)) (node (lf 3473723) (lf 7453232280287582666764) (lf 3473723) (lf 3473723))) (node (node (lf 1220629) (lf 94569274720300) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 112156897542198) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449927719) (lf 1130500272888872972) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 8781442895090918227990) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 1008922876038611028) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973286921) (lf 1008908577555562554) (lf 5973286921) (lf 5973286921)) (node (lf 62129856716849) (lf 1130517867088445482) (lf 62129856716849) (lf 62129856716849)) (node (lf 94567329153068) (lf 7453367402570055188518) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 128104984289445) (lf 8265060173910305767468) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843418185) (lf 116554944118856) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293449) (lf 7969732104954111623176) (lf 3293449) (lf 3293449)) (lf 1080969472745799744)))) (node (node (node (node (lf 1335429) (lf 1080976068271767563) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 94565114265644) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1080987069898653840) (lf 954875277900152908) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3162391) (lf 8781505937789120135176) (lf 3162391) (lf 3162391))) (node (node (lf 647185) (lf 774704904525938716) (lf 647185) (lf 647185)) (node (lf 3959840787) (lf 98963160858676) (lf 3959840787) (lf 3959840787)) (node (lf 53332690001999) (lf 131948912345178) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162443) (lf 8191102047635353419796) (lf 3162443) (lf 3162443))) (node (node (lf 1252047979033059346) (lf 98967321657396) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 565315) (lf 6711623734) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 1130496975025029142) (lf 16175145191) (lf 16175145191)) (node (lf 85765531074571) (lf 7010510430214329516058) (lf 85765531074571) (lf 85765531074571))) (node (node (lf 6644097059) (lf 123156577632352) (lf 6644097059) (lf 6644097059)) (node (lf 927853687049044106) (lf 963875879145504832) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 1130522266879852612) (lf 2056403) (lf 2056403)) (node (lf 102263909990454) (lf 8560199070791429079082) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 4630585349) (lf 117656804900950) (lf 4630585349) (lf 4630585349)) (node (lf 95119165653132) (lf 963869282075590708) (lf 95119165653132) (lf 95119165653132)) (node (lf 990910679573217428) (lf 1080976068272013388) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3309861) (lf 8560262102494514708488) (lf 3309861) (lf 3309861))) (node (node (lf 3288473613) (lf 918820092602056732) (lf 3288473613) (lf 3288473613)) (node (lf 4228309031) (lf 102261292744758) (lf 4228309031) (lf 4228309031)) (node (lf 193520556818520) (lf 126452293746788) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490135) (lf 8781532965983954173972) (lf 3490135) (lf 3490135))) (node (node (lf 32437673631771) (lf 963872586113663034) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042086981) (lf 131948912394294) (lf 55531042086981) (lf 55531042086981)) (node (lf 925741) (lf 1130514567479771162) (lf 925741) (lf 925741)) (node (lf 102265856811066) (lf 7231871364596804927524) (lf 102265856811066) (lf 102265856811066))) (node (node (lf 99517145063557) (lf 810742498040643628) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724033677) (lf 954868682575216704) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577798361) (lf 1130531064717836382) (lf 16577798361) (lf 16577798361)) (node (lf 131950724382774) (lf 7969903271426765963326) (lf 131950724382774) (lf 131950724382774)))) (node (node (node (lf 1237127) (lf 123152013983755) (lf 1237127) (lf 1237127)) (node (lf 62125695672337) (lf 98962757976116) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108004270019068054) (lf 1035944469642133588) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260721) (lf 8781316788803793485836) (lf 3260721) (lf 3260721))) (node (node (lf 1543675923) (lf 8855446047466539712540) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 112155286896694) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 1130507969201946632) (lf 15504007331) (lf 15504007331)) (node (lf 3228009) (lf 7453232285785140805654) (lf 3228009) (lf 3228009))) (node (node (lf 15944730714125) (lf 116559507521608) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229558850879554) (lf 102261695512634) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 13503584176538450182222) (lf 1130507971215212582) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 94561624227851) (lf 7453250308979743342630) (lf 94561624227851) (lf 94561624227851))) (node (node (lf 783718705347707014) (lf 837764094731173932) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 909391) (lf 1008911878103760960) (lf 909391) (lf 909391)) (node (lf 3219847) (lf 7010438362724686807048) (lf 3219847) (lf 3219847)) (node (lf 102263037575179) (lf 8781650096957661364312) (lf 102263037575179) (lf 102263037575179)))) (node (node (node (lf 1269899) (lf 126452897923174) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 8855392017465150701620) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843417) (lf 1035945568885309526) (lf 1843417) (lf 1843417)) (node (lf 3211583) (lf 7969759128750899150860) (lf 3211583) (lf 3211583))) (node (node (lf 10182836931262867980292) (lf 954857690277511212) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823216705567) (lf 112158642372662) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777063) (lf 1130525561656688652) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506547) (lf 8191210135125922136086) (lf 3506547) (lf 3506547))) (node (node (lf 6375596059) (lf 116559507865684) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 102263037837370) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454063665) (lf 1130534359763107882) (lf 62129454063665) (lf 62129454063665)) (node (lf 98960878764043) (lf 8191264187117543702566) (lf 98960878764043) (lf 98960878764043))) (node (node (lf 1044931881915957412) (lf 8855355984270085161004) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 101553310987325458780586000) (lf 117654455763016) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 7453232278088559411208) (lf 3244301) (lf 3244301)) (lf 116557292929096))))) (node (node (node (node (node (lf 548869) (lf 9060515912) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 8486457131592242069548) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 126450683035720) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211535) (lf 7231889363602151653384) (lf 3211535) (lf 3211535))) (node (node (lf 80999653353768227677749252) (lf 9329164394) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7084346957107568115856) (lf 963869283418030132) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1558295504352788506) (lf 8855473100950141190230) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408193) (lf 7453340366678639755276) (lf 3408193) (lf 3408193))) (node (node (lf 99516339626131) (lf 1035922483570327596) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565935583406) (lf 116555346772022) (lf 105565935583406) (lf 105565935583406)) (node (lf 9076870068535266394278) (lf 1130494775867523092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3219847) (lf 7969876227838769135638) (lf 3219847) (lf 3219847))) (node (node (lf 1843357) (lf 117659019329622) (lf 1843357) (lf 1843357)) (node (lf 1663051) (lf 1035930175722520634) (lf 1663051) (lf 1663051)) (node (lf 132507124957392) (lf 1130522265537675312) (lf 132507124957392) (lf 132507124957392)) (node (lf 98965375369268) (lf 8191327237512327004198) (lf 98965375369268) (lf 98965375369268)))) (node (node (node (lf 1597575) (lf 116556688949259) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 94565114347564) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 112156897656908) (lf 14295916739) (lf 14295916739)) (node (lf 3326231) (lf 8560172030501967134728) (lf 3326231) (lf 3326231))) (node (node (lf 1187975) (lf 963856087936057372) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 1035926878798266420) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451407) (lf 131948912394330) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342667) (lf 7453277320681902964756) (lf 3342667) (lf 3342667))) (node (node (lf 10134659209) (lf 116559507521590) (lf 10134659209) (lf 10134659209)) (node (lf 15235326147) (lf 123152013983798) (lf 15235326147) (lf 15235326147)) (node (lf 7449960523) (lf 1130517865746268182) (lf 7449960523) (lf 7449960523)) (node (lf 85767946993675) (lf 7453277323980437848090) (lf 85767946993675) (lf 85767946993675))) (node (node (lf 15235080355) (lf 126455112351846) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 918839883140268096) (lf 44535388921925) (lf 44535388921925)) (node (lf 1126035161941164210) (lf 1130522267282505802) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 117656804573238) (lf 7453367408067613327408) (lf 117656804573238) (lf 117656804573238)))) (node (node (node (lf 9463472261) (lf 6711623691) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 1080962874132054068) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 8855401042256591503444) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309863) (lf 6051198665889813790732) (lf 3309863) (lf 3309863))) (node (node (lf 9731940489) (lf 963856088204754972) (lf 9731940489) (lf 9731940489)) (node (lf 4362526773) (lf 105557948629046) (lf 4362526773) (lf 4362526773)) (node (lf 15101321425) (lf 126452293779558) (lf 15101321425) (lf 15101321425)) (node (lf 3490139) (lf 8191327227616722354196) (lf 3490139) (lf 3490139))) (node (node (lf 50031738707987) (lf 102265856704570) (lf 50031738707987) (lf 50031738707987)) (node (lf 954875284410613892) (lf 7896071256936496496698) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929895) (lf 1130534358689366042) (lf 62129856929895) (lf 62129856929895)) (node (lf 117659019567190) (lf 7969786163542802956324) (lf 117659019567190) (lf 117659019567190))) (node (node (lf 810740302977712260) (lf 918828887084285996) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 990904631520952460) (lf 963875881829974080) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1900760) (lf 5682227753418909384712) (lf 1900760) (lf 1900760)) (node (lf 102259413696523) (lf 7969930296323065118788) (lf 102259413696523) (lf 102259413696523)))) (node (node (node (lf 1188989885118226436) (lf 126452897726564) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11216124835161333661712) (lf 918833286070501428) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48934106603593) (lf 1080980467258097748) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522869) (lf 7010456379322219577356) (lf 3522869) (lf 3522869))) (node (node (lf 10403094675) (lf 1035913683316555804) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998013082) (lf 126450682888246) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 1130534357481406472) (lf 1892455) (lf 1892455)) (node (lf 3506539) (lf 6494019608349008805910) (lf 3506539) (lf 3506539))) (node (node (lf 10537361549) (lf 11275157576) (lf 10537361549) (lf 10537361549)) (node (lf 5973286981) (lf 918836587021303866) (lf 5973286981) (lf 5973286981)) (node (lf 131957436039342) (lf 1130525563401519142) (lf 131957436039342) (lf 131957436039342)) (node (lf 954857684640038923) (lf 7674638259462424887334) (lf 954857684640038923) (lf 954857684640038923))) (node (node (lf 97318121824421) (lf 7527136367765052981292) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972619) (lf 8855473088855513284672) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 8191029983444245594120) (lf 3318163) (lf 3318163)) (lf 963875882702389312)))) (node (node (node (node (lf 286739) (lf 9060728904) (lf 286739) (lf 286739)) (node (lf 10994736881380117200906) (lf 963864884297777196) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 132505178579089) (lf 123153758814280) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326223) (lf 8191120055436793167880) (lf 3326223) (lf 3326223))) (node (node (lf 112711552966797) (lf 92369446453276) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855301943827497287824) (lf 1035926877187555380) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101304989) (lf 1080981566769725526) (lf 15101304989) (lf 15101304989)) (node (lf 3162439) (lf 8191264172823892541452) (lf 3162439) (lf 3162439))) (node (node (lf 14295408773) (lf 918833291304992820) (lf 14295408773) (lf 14295408773)) (node (lf 12819316910) (lf 1008923970718318646) (lf 12819316910) (lf 12819316910)) (node (lf 1108016365720846502) (lf 1130514567077117972) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408255) (lf 8560199059796312801302) (lf 3408255) (lf 3408255))) (node (node (lf 1581201) (lf 11275108442) (lf 1581201) (lf 1581201)) (node (lf 58829979607107) (lf 1035930175990972474) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 1130514569895690302) (lf 679987) (lf 679987)) (node (lf 1035926879670681652) (lf 7969786166841337839658) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 1597587) (lf 1008923973335646294) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 1080958476085968940) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1035940071327170636) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 8191264170624869285896) (lf 3277083) (lf 3277083))) (node (node (lf 1695883) (lf 85770363125788) (lf 1695883) (lf 1695883)) (node (lf 3557072917) (lf 864793387331960886) (lf 3557072917) (lf 3557072917)) (node (lf 15034212566) (lf 123152416669792) (lf 15034212566) (lf 15034212566)) (node (lf 3342673) (lf 7231979442191768993812) (lf 3342673) (lf 3342673))) (node (node (lf 14563860617) (lf 11275108406) (lf 14563860617) (lf 14563860617)) (node (lf 1613893) (lf 126450683117622) (lf 1613893) (lf 1613893)) (node (lf 13355938164155175485482) (lf 1130534358420930582) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 85769020735499) (lf 8191210137324945391642) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 55528894341157) (lf 11275321450) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 7896161332227578953792) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 1130522267685158992) (lf 8523800631) (lf 8523800631)) (node (lf 123151745204235) (lf 8781560002974881234992) (lf 123151745204235) (lf 123151745204235)))) (node (node (node (lf 10000375941) (lf 7114276875) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 8486367063997741006900) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 1008922871475208276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244331) (lf 7010429357724455305228) (lf 3244331) (lf 3244331))) (node (node (lf 1187977) (lf 963856089278496796) (lf 1187977) (lf 1187977)) (node (lf 20938489910) (lf 105559156588598) (lf 20938489910) (lf 20938489910)) (node (lf 15101272273) (lf 1130484879457419272) (lf 15101272273) (lf 15101272273)) (node (lf 3375457) (lf 7010456384819777716246) (lf 3375457) (lf 3375457))) (node (node (lf 85232590957988797898440714) (lf 105564391292992) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 6912860233) (lf 8486367067296275890234) (lf 6912860233) (lf 6912860233)) (node (lf 69826572574799) (lf 1130507971080994852) (lf 69826572574799) (lf 69826572574799)) (node (lf 11275395172) (lf 8781532974780047196196) (lf 11275395172) (lf 11275395172))) (node (node (lf 161631833481250) (lf 1008900880973873196) (lf 161631833481250) (lf 161631833481250)) (node (lf 663631) (lf 105560230543424) (lf 663631) (lf 663631)) (node (lf 69826438225983) (lf 7674476113383164837896) (lf 69826438225983) (lf 69826438225983)) (node (lf 102260621656075) (lf 8781623064364780814404) (lf 102260621656075) (lf 102260621656075)))) (node (node (node (lf 756683911430455428) (lf 131948912345099) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 132503030849709) (lf 8855355988668131672116) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384981) (lf 117654858448982) (lf 14564384981) (lf 14564384981)) (node (lf 3309881) (lf 8781343810401557757964) (lf 3309881) (lf 3309881))) (node (node (lf 12013756563) (lf 85770363551772) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 963882476215304246) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047274535) (lf 1130493675819008012) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 7453277321781414592534) (lf 3285391) (lf 3285391))) (node (node (lf 10537312397) (lf 112161461141580) (lf 10537312397) (lf 10537312397)) (node (lf 7047094345) (lf 963872580879171642) (lf 7047094345) (lf 7047094345)) (node (lf 7584210993) (lf 1130507971483648042) (lf 7584210993) (lf 7584210993)) (node (lf 1008900883859898412) (lf 8191210143922015158310) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 128104984289447) (lf 1035922479140896812) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 112156897542216) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 8191047997842755108872) (lf 3211529) (lf 3211529)) (lf 105559827677195)))) (node (node (node (node (lf 1106053) (lf 1008918473160097803) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 963864886713696300) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1080978823360118928) (lf 126450951569480) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3227925) (lf 7453340364479616499720) (lf 3227925) (lf 3227925))) (node (node (lf 7527046286980976582794) (lf 92369446584348) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 1008905279289163828) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 1080987063388209242) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 7453178241490100633620) (lf 3293511) (lf 3293511))) (node (node (lf 1237015) (lf 1008905283852566580) (lf 1237015) (lf 1237015)) (node (lf 12953575601) (lf 1080981565829988406) (lf 12953575601) (lf 12953575601)) (node (lf 62129454243913) (lf 1130488178931875862) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539327) (lf 8781650060673777647638) (lf 3539327) (lf 3539327))) (node (node (lf 2617548835) (lf 123156577419360) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 102263037968442) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 1130531062570352702) (lf 2023635) (lf 2023635)) (node (lf 98964502642699) (lf 7674728333653995716650) (lf 98964502642699) (lf 98964502642699)))) (node (node (node (lf 872488965) (lf 1035945568885194763) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 864790088797044788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522401300) (lf 1035940071595622476) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3522845) (lf 8560226073697495678984) (lf 3522845) (lf 3522845))) (node (node (lf 927837190414745734) (lf 85768618442780) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 99517749035156) (lf 963872580610506806) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843297) (lf 1080987064327864416) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 7674728321559367811092) (lf 3490133) (lf 3490133))) (node (node (lf 1777801) (lf 11275321398) (lf 1777801) (lf 1777801)) (node (lf 46734412161093) (lf 126450951569462) (lf 46734412161093) (lf 46734412161093)) (node (lf 876589) (lf 1130500273828397082) (lf 876589) (lf 876589)) (node (lf 11275395126) (lf 7969903251635556663322) (lf 11275395126) (lf 11275395126))) (node (node (lf 99517145063587) (lf 810742496966901804) (lf 99517145063587) (lf 99517145063587)) (node (lf 121509793849541) (lf 8486457142587358347328) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023655) (lf 1130525566756962392) (lf 2023655) (lf 2023655)) (node (lf 126453166161974) (lf 7453367415764194721854) (lf 126453166161974) (lf 126453166161974)))) (node (node (node (lf 13221666949) (lf 8456454155) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 918833285130944564) (lf 1450033) (lf 1450033)) (node (lf 1108007568621101266) (lf 116555346903124) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3178801) (lf 7969660049559096819724) (lf 3178801) (lf 3178801))) (node (node (lf 1712273) (lf 85769021243420) (lf 1712273) (lf 1712273)) (node (lf 1414164371814629418) (lf 105560230330422) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913024067) (lf 1130494775062216712) (lf 6913024067) (lf 6913024067)) (node (lf 3514795) (lf 6272640665065582018582) (lf 3514795) (lf 3514795))) (node (node (lf 837755303000948874) (lf 105564391424064) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 6912925763) (lf 1008908577555415098) (lf 6912925763) (lf 6912925763)) (node (lf 13503521126143666995278) (lf 1130534359360454692) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 131952670728304) (lf 8191291207615796346916) (lf 131952670728304) (lf 131952670728304))) (node (node (lf 96218610196643) (lf 1080958476085542956) (lf 96218610196643) (lf 96218610196643)) (node (lf 6375989323) (lf 8486511185782886891584) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 7674512142180183867400) (lf 3162371) (lf 3162371)) (node (lf 1035930178205564986) (lf 8560262142076933308496) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 352267) (lf 126450951569419) (lf 352267) (lf 352267)) (node (lf 106114751766697) (lf 954862083760619572) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101272277) (lf 1008923971389489238) (lf 15101272277) (lf 15101272277)) (node (lf 3506491) (lf 8191102043237306908684) (lf 3506491) (lf 3506491))) (node (node (lf 46732801122323) (lf 864785697729937452) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823350956063) (lf 1035940071326974006) (lf 69823350956063) (lf 69823350956063)) (node (lf 7986798631) (lf 1130507969470382092) (lf 7986798631) (lf 7986798631)) (node (lf 3359091) (lf 7231979443291280621590) (lf 3359091) (lf 3359091))) (node (node (lf 990878240020267148) (lf 116559507652692) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047028745) (lf 1035930175722438714) (lf 7047028745) (lf 7047028745)) (node (lf 7584161873) (lf 1130522265135022122) (lf 7584161873) (lf 7584161873)) (node (lf 98965375074356) (lf 8191237165519779430438) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 128104447385737) (lf 918828888695078956) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192781) (lf 116555346772040) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326217) (lf 8191093033839028895752) (lf 3326217) (lf 3326217)) (lf 105562176995392)))) (node (node (node (node (lf 1597573) (lf 963886874261880843) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1008900881242652716) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 8486457149184428113996) (lf 5839167571) (lf 5839167571)) (node (lf 3211543) (lf 7453367386077380771848) (lf 3211543) (lf 3211543))) (node (node (lf 253963) (lf 774704904928591900) (lf 253963) (lf 253963)) (node (lf 12550840499) (lf 1080962874132430900) (lf 12550840499) (lf 12550840499)) (node (lf 69825498701911) (lf 8456536154) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195211) (lf 6494019607249497178132) (lf 3195211) (lf 3195211))) (node (node (lf 1252047979033116695) (lf 98967321821236) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 5033730115) (lf 126450683035702) (lf 5033730115) (lf 5033730115)) (node (lf 132506789404841) (lf 1130500273559961622) (lf 132506789404841) (lf 132506789404841)) (node (lf 864776894657298443) (lf 7453232287984164061210) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 11208532131) (lf 126455112319076) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532298) (lf 105559827742784) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056371) (lf 1130525565414785092) (lf 2056371) (lf 2056371)) (node (lf 105557411676171) (lf 8781559999676346351658) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 1409392645) (lf 117656200593419) (lf 1409392645) (lf 1409392645)) (node (lf 96768634421388) (lf 98962086740020) (lf 96768634421388) (lf 96768634421388)) (node (lf 972894631594852500) (lf 112158642618444) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162407) (lf 8781623031379431981064) (lf 3162407) (lf 3162407))) (node (node (lf 5435957261) (lf 8486421093999130017820) (lf 5435957261) (lf 5435957261)) (node (lf 4228309015) (lf 1035930175722176566) (lf 4228309015) (lf 4228309015)) (node (lf 193520556769360) (lf 131948912394340) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277145) (lf 7674755343157132083220) (lf 3277145) (lf 3277145))) (node (node (lf 50029725442067) (lf 102265856409658) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681079912863791333380) (lf 8456585270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827469) (lf 1130517866014703642) (lf 827469) (lf 827469)) (node (lf 105564391661632) (lf 7453232293481722200100) (lf 105564391661632) (lf 105564391661632))) (node (node (lf 99517413499013) (lf 810742499382820908) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301325) (lf 963875879414054976) (lf 121510062301325) (lf 121510062301325)) (node (lf 16510681304) (lf 1130534363252768862) (lf 16510681304) (lf 16510681304)) (node (lf 8456159243) (lf 7969930293024530235454) (lf 8456159243) (lf 8456159243)))) (node (node (node (lf 1368199) (lf 1035951068658057312) (lf 1368199) (lf 1368199)) (node (lf 62126769446929) (lf 1035926877187407924) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568621101206) (lf 8855473099850629562452) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3309873) (lf 6124994649384040972300) (lf 3309873) (lf 3309873))) (node (node (lf 1812111379) (lf 1035913683048103964) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 117653516124214) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806341) (lf 1130514566271811592) (lf 6778806341) (lf 6778806341)) (node (lf 3309929) (lf 7969741119849947774998) (lf 3309929) (lf 3309929))) (node (node (lf 156132597514252) (lf 117659019165768) (lf 156132597514252) (lf 156132597514252)) (node (lf 1468229559387750466) (lf 102263037689914) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 132507192058063) (lf 1130511269750145062) (lf 132507192058063) (lf 132507192058063)) (node (lf 94567328563244) (lf 8191120071929467584550) (lf 94567328563244) (lf 94567328563244))) (node (node (lf 8486285992611741450374) (lf 837764095402262572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449862223) (lf 1035933474257403968) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 7231799291609604079624) (lf 3227907) (lf 3227907)) (node (lf 102263910547514) (lf 8781695136252470034526) (lf 102263910547514) (lf 102263910547514)))) (node (node (node (lf 1400971) (lf 126452293746699) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 954862085505450036) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 117654858530902) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 8191120057635816423436) (lf 3244351) (lf 3244351))) (node (node (lf 10182981046450943836164) (lf 963864889532268588) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11732417495893935570974) (lf 963886874261880886) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 135805324288167) (lf 1130531059214909452) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539315) (lf 8560145016600784257046) (lf 3539315) (lf 3539315))) (node (node (lf 4228112407) (lf 117659019198550) (lf 4228112407) (lf 4228112407)) (node (lf 57730333810761) (lf 1008908577824047162) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192074449) (lf 1130507971886301232) (lf 132507192074449) (lf 132507192074449)) (node (lf 954862082686615563) (lf 8560199068592405823526) (lf 954862082686615563) (lf 954862082686615563))) (node (node (lf 1044928033423917192) (lf 918828890439909420) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 101553901283135817486237712) (lf 117654858416200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260685) (lf 7674593206973476683784) (lf 3260685) (lf 3260685)) (lf 117656804573256))))) (node (node (node (node (node (lf 155659) (lf 126452897726536) (lf 155659) (lf 155659)) (node (lf 10994520700901422022666) (lf 954857686116761644) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 132505178595533) (lf 8456454216) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244303) (lf 7453250292487068925960) (lf 3244303) (lf 3244303))) (node (node (lf 81000833945388945089052676) (lf 131950456062064) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8855301943827497320616) (lf 8855401024664405458996) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12765570287405265141786) (lf 1035945570495938646) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3506497) (lf 7674728317161321299980) (lf 3506497) (lf 3506497))) (node (node (lf 12147990677) (lf 94569275146284) (lf 12147990677) (lf 12147990677)) (node (lf 12886466746) (lf 1080980466318344246) (lf 12886466746) (lf 12886466746)) (node (lf 1071984270166999206) (lf 1130496974890811412) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3416479) (lf 8191237156723686408214) (lf 3416479) (lf 3416479))) (node (node (lf 12953297041) (lf 1080981569588297814) (lf 12953297041) (lf 12953297041)) (node (lf 50032947060803) (lf 102261695742010) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507124957360) (lf 1130525564072607792) (lf 132507124957360) (lf 132507124957360)) (node (lf 98962757812235) (lf 8560289140584953397286) (lf 98962757812235) (lf 98962757812235)))) (node (node (node (lf 1204363) (lf 117656804606038) (lf 1204363) (lf 1204363)) (node (lf 3020251149) (lf 1080958476085919788) (lf 3020251149) (lf 3020251149)) (node (lf 14295916691) (lf 112157300310092) (lf 14295916691) (lf 14295916691)) (node (lf 3162395) (lf 8781532959386884407304) (lf 3162395) (lf 3162395))) (node (node (lf 1433745) (lf 85768618295324) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 1080962874132480052) (lf 1482805) (lf 1482805)) (node (lf 69825364451359) (lf 8456585306) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178833) (lf 7674638249566820237332) (lf 3178833) (lf 3178833))) (node (node (lf 14563860629) (lf 117659019165750) (lf 14563860629) (lf 14563860629)) (node (lf 14161633475) (lf 1035951066443415606) (lf 14161633475) (lf 14161633475)) (node (lf 7449960491) (lf 1130522263792844822) (lf 7449960491) (lf 7449960491)) (node (lf 85768618082315) (lf 8191147086930162090010) (lf 85768618082315) (lf 85768618082315))) (node (node (lf 12013887651) (lf 1080990365681320038) (lf 12013887651) (lf 12013887651)) (node (lf 5436448843) (lf 918839883811356736) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543)) (node (lf 6040240139) (lf 7969876242132420296752) (lf 6040240139) (lf 6040240139)))) (node (node (node (lf 10000343173) (lf 126452897726554) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 98964502659124) (lf 11745452199) (lf 11745452199)) (node (lf 5973401623) (lf 116555346821204) (lf 5973401623) (lf 5973401623)) (node (lf 3326247) (lf 6124985642184786214924) (lf 3326247) (lf 3326247))) (node (node (lf 1187981) (lf 8265105201110486532124) (lf 1187981) (lf 1187981)) (node (lf 171528109342772) (lf 918839882200645686) (lf 171528109342772) (lf 171528109342772)) (node (lf 123709890961617) (lf 1080990362862747750) (lf 123709890961617) (lf 123709890961617)) (node (lf 3539291) (lf 8781650059574266019860) (lf 3539291) (lf 3539291))) (node (node (lf 85231410240267290920763402) (lf 918839888374759488) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 112163408068740) (lf 864793389076840506) (lf 112163408068740) (lf 112163408068740)) (node (lf 69826572574827) (lf 1130494776941264932) (lf 69826572574827) (lf 69826572574827)) (node (lf 117659019599958) (lf 7453340379872779288612) (lf 117659019599958) (lf 117659019599958))) (node (node (lf 810742502000967812) (lf 954857684640120876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 990906280989720716) (lf 1008911876090445888) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056379) (lf 6124949611188743929864) (lf 2056379) (lf 2056379)) (node (lf 102263910105146) (lf 8191291225207982391364) (lf 102263910105146) (lf 102263910105146)))) (node (node (node (lf 145140366778372) (lf 126450683117579) (lf 145140366778372) (lf 145140366778372)) (node (lf 1369155863667154960) (lf 918833286741590068) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 53332287348809) (lf 1008923970718351446) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178809) (lf 7453178237092054122508) (lf 3178809) (lf 3178809))) (node (node (lf 10403111059) (lf 8855473069064303984668) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 7114129462) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7449944167) (lf 1130484879725854732) (lf 7449944167) (lf 7449944167)) (node (lf 3539307) (lf 7010528442413815775254) (lf 3539307) (lf 3539307))) (node (node (lf 14832345243) (lf 11275321416) (lf 14832345243) (lf 14832345243)) (node (lf 7047028805) (lf 954865382295502906) (lf 7047028805) (lf 7047028805)) (node (lf 1080995317645164718) (lf 1130531060959739942) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 954857688331354156) (lf 8191147093527231856678) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 92919941079177) (lf 864785692495446060) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714443) (lf 1035933475868033088) (lf 16040714443) (lf 16040714443)) (node (lf 3350935) (lf 6125012661583527231496) (lf 3350935) (lf 3350935)) (lf 105562445135936)))) (node (node (node (node (lf 548883) (lf 963882476215304203) (lf 548883) (lf 548883)) (node (lf 96218878664867) (lf 963864884968865836) (lf 96218878664867) (lf 96218878664867)) (node (lf 132506252353681) (lf 7114358856) (lf 132506252353681) (lf 132506252353681)) (node (lf 3522835) (lf 7453277314084833198088) (lf 3522835) (lf 3522835))) (node (node (lf 6346382602072256233604) (lf 1008898685977493532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8855301943827363070096) (lf 98963160776756) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832804045) (lf 123152013983834) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 8781559983183671934988) (lf 3211591) (lf 3211591))) (node (node (lf 14295670933) (lf 954862088324022324) (lf 14295670933) (lf 14295670933)) (node (lf 1581121) (lf 117654455762998) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1130517865612050452) (lf 1908841) (lf 1908841)) (node (lf 3441023) (lf 7969930271034297679894) (lf 3441023) (lf 3441023))) (node (node (lf 1843393) (lf 126455112319066) (lf 1843393) (lf 1843393)) (node (lf 99739700883462732043010058) (lf 8855473085556978401338) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 1130517868430622782) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 98965107064884) (lf 7453340383171314171946) (lf 98965107064884) (lf 98965107064884)))) (node (node (node (lf 1597603) (lf 1008923970718318603) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 94566456573996) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522516036) (lf 112157300392012) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293467) (lf 8781559980984648679432) (lf 3293467) (lf 3293467))) (node (node (lf 1433735) (lf 837755299309240348) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 102259413696566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15034212558) (lf 1080987063388242016) (lf 15034212558) (lf 15034212558)) (node (lf 3375445) (lf 7453340371076686266388) (lf 3375445) (lf 3375445))) (node (node (lf 1220745) (lf 126455112319030) (lf 1220745) (lf 1220745)) (node (lf 55530236715075) (lf 7114358838) (lf 55530236715075) (lf 55530236715075)) (node (lf 925803) (lf 1130493676758532122) (lf 925803) (lf 925803)) (node (lf 85771235967004) (lf 8781505947684724785178) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 10773132750418740527108) (lf 810742494550982700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082885) (lf 954868680159297600) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 1130525566220091472) (lf 7986798679) (lf 7986798679)) (node (lf 9060515894) (lf 7969930285327948841008) (lf 9060515894) (lf 9060515894)))) (node (node (node (lf 11074117765) (lf 9329000538) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 864790091615698996) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 1008922871877861460) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260715) (lf 7231790286609372577804) (lf 3260715) (lf 3260715))) (node (node (lf 11879456905) (lf 8855401011470265925660) (lf 11879456905) (lf 11879456905)) (node (lf 20938489908) (lf 1008911876090232886) (lf 20938489908) (lf 20938489908)) (node (lf 1013431976714764496) (lf 1130485978969063432) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408225) (lf 7453178242589612261398) (lf 3408225) (lf 3408225))) (node (node (lf 85232590957989897410068490) (lf 1008911880922333248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6912925769) (lf 864793390150582330) (lf 6912925769) (lf 6912925769)) (node (lf 69826438324327) (lf 1130514568150859812) (lf 69826438324327) (lf 69826438324327)) (node (lf 126455112589414) (lf 7674755351953225105444) (lf 126455112589414) (lf 126455112589414))) (node (node (lf 161635054706722) (lf 94564711317548) (lf 161635054706722) (lf 161635054706722)) (node (lf 6376005711) (lf 1080969471202115648) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640414) (lf 8190984947447971807240) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 102263910252602) (lf 8781650085962545086532) (lf 102263910252602) (lf 102263910252602)))) (node (node (node (lf 1138699) (lf 131950724382820) (lf 1138699) (lf 1138699)) (node (lf 106114751783081) (lf 7896161325630509187124) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101272279) (lf 1080981565830021206) (lf 15101272279) (lf 15101272279)) (node (lf 3359035) (lf 7969732107153134878732) (lf 3359035) (lf 3359035))) (node (node (lf 14161240211) (lf 1080949680932519964) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244511) (lf 112156226453558) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808365607) (lf 1130494775330652172) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309935) (lf 7674638250666331865110) (lf 3309935) (lf 3309935))) (node (node (lf 14832345237) (lf 963886879764824148) (lf 14832345237) (lf 14832345237)) (node (lf 5436416009) (lf 8265105217603160948794) (lf 5436416009) (lf 5436416009)) (node (lf 62129856913489) (lf 1130511270018580522) (lf 62129856913489) (lf 62129856913489)) (node (lf 1035922481624170540) (lf 8560145025396877279270) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 128104447402121) (lf 94565114118188) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434573) (lf 1035940071326974024) (lf 62127843434573) (lf 62127843434573)) (node (lf 3227913) (lf 7453223270889304653832) (lf 3227913) (lf 3227913)) (lf 1035933476472012864)))) (node (node (node (node (lf 1138821) (lf 112156897542155) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 94564711612460) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8855446076609906966672) (lf 131948912394312) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3277077) (lf 7674701293364533772296) (lf 3277077) (lf 3277077))) (node (node (lf 139275) (lf 92369446748188) (lf 139275) (lf 139275)) (node (lf 3959873587) (lf 1008905279691817012) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 126450683117658) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342663) (lf 7453232284685629177876) (lf 3342663) (lf 3342663))) (node (node (lf 1252030385236402194) (lf 98967321608244) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12953567408) (lf 117656200593462) (lf 12953567408) (lf 12953567408)) (node (lf 13282160193960349040712) (lf 1130493676490096662) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 9060286475) (lf 7453223280784909303834) (lf 9060286475) (lf 9060286475))) (node (node (lf 2885984291) (lf 1035951070872649824) (lf 2885984291) (lf 2885984291)) (node (lf 113263389532354) (lf 1080966173606936634) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023603) (lf 1130534361105285182) (lf 2023603) (lf 2023603)) (node (lf 98965375664180) (lf 7674755355251759988778) (lf 98965375664180) (lf 98965375664180)))) (node (node (node (lf 1409359877) (lf 117657073172566) (lf 1409359877) (lf 1409359877)) (node (lf 96768634470564) (lf 98960878780468) (lf 96768634470564) (lf 96768634470564)) (node (lf 121510330671253) (lf 8855473095452583051340) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195173) (lf 8781587002582412951560) (lf 3195173) (lf 3195173))) (node (node (lf 1187857) (lf 1035913683047874588) (lf 1187857) (lf 1187857)) (node (lf 12148048020) (lf 102260621656118) (lf 12148048020) (lf 12148048020)) (node (lf 53332690018385) (lf 126450951569508) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539285) (lf 7969876226739257507860) (lf 3539285) (lf 3539285))) (node (node (lf 118757323341960) (lf 864793394311331898) (lf 118757323341960) (lf 118757323341960)) (node (lf 55530505183301) (lf 1080990361923141686) (lf 55530505183301) (lf 55530505183301)) (node (lf 925797) (lf 1130507970409906202) (lf 925797) (lf 925797)) (node (lf 11275427894) (lf 8560199061995336056858) (lf 11275427894) (lf 11275427894))) (node (node (lf 99517413499043) (lf 8264952087519248678956) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713566560397) (lf 954868681233039424) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023639) (lf 1130531064315183192) (lf 2023639) (lf 2023639)) (node (lf 9329000502) (lf 7969876249829001691198) (lf 9329000502) (lf 9329000502)))) (node (node (node (lf 13221798021) (lf 9329164378) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605713) (lf 954862082686779444) (lf 35737416605713) (lf 35737416605713)) (node (lf 999917878962176150) (lf 1080980466318475348) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211569) (lf 8191020978444014092300) (lf 3211569) (lf 3211569))) (node (node (lf 14027202705) (lf 1008892085149630492) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629402) (lf 1080969471201902646) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024035) (lf 1130496974085505032) (lf 6913024035) (lf 6913024035)) (node (lf 3375461) (lf 7010510428015306260502) (lf 3375461) (lf 3375461))) (node (node (lf 102264984453258) (lf 105564391587904) (lf 102264984453258) (lf 102264984453258)) (node (lf 6912925775) (lf 102261292859450) (lf 6912925775) (lf 6912925775)) (node (lf 13503584177088541573198) (lf 1130496976098770982) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 11275321355) (lf 8191327236412815376420) (lf 11275321355) (lf 11275321355))) (node (node (lf 127005338443943) (lf 94566456148012) (lf 127005338443943) (lf 127005338443943)) (node (lf 7449731147) (lf 1008911876761583680) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 6124994647185017716744) (lf 3187075) (lf 3187075)) (node (lf 102263910383674) (lf 8781623070961850581072) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 614411) (lf 126453166194790) (lf 614411) (lf 614411)) (node (lf 97318390276241) (lf 8486457135990288580660) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272277) (lf 8855446079352376918102) (lf 15101272277) (lf 15101272277)) (node (lf 3522875) (lf 7010528436916257636364) (lf 3522875) (lf 3522875))) (node (node (lf 46732801187861) (lf 94569274867756) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576148511) (lf 112157300195382) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608643239) (lf 1130514566540247052) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391859) (lf 7453340372176197894166) (lf 3391859) (lf 3391859))) (node (node (lf 2080595991) (lf 1035944473802883156) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 102261695660090) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161841) (lf 1130525563669954602) (lf 7584161841) (lf 7584161841)) (node (lf 837768496066019380) (lf 7674755353052736733222) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 128104984289417) (lf 8486421102795223040044) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192777) (lf 117653784674376) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178765) (lf 6272640657369000624136) (lf 3178765) (lf 3178765)) (lf 105561572507659)))) (node (node (node (node (lf 1138823) (lf 116554273030155) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 1008900881645305900) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 963882476483821644) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 7674728314962298044424) (lf 3227927) (lf 3227927))) (node (node (lf 647199) (lf 810733701947621404) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 98964503035956) (lf 12148170915) (lf 12148170915)) (node (lf 53332690001951) (lf 126450951569498) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244363) (lf 7453250299084138692628) (lf 3244363) (lf 3244363))) (node (node (lf 10256777044239291965458) (lf 102265856147510) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 614467) (lf 7114276918) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 1130507970141470742) (lf 15638257833) (lf 15638257833)) (node (lf 85770967253020) (lf 8191102050933888303130) (lf 85770967253020) (lf 85770967253020))) (node (node (lf 11476967587) (lf 11275157604) (lf 11476967587) (lf 11476967587)) (node (lf 112163810721930) (lf 1035933474257174592) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859795) (lf 1130531062973005892) (lf 1859795) (lf 1859795)) (node (lf 105562444922934) (lf 7969930282029413957674) (lf 105562444922934) (lf 105562444922934)))) (node (node (node (lf 2483134469) (lf 117657073336406) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 98962757828660) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573102740) (lf 963886875201421396) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3211559) (lf 8560289124092278980616) (lf 3211559) (lf 3211559))) (node (node (lf 3288473609) (lf 918820093004709916) (lf 3288473609) (lf 3288473609)) (node (lf 3691307031) (lf 102261695397942) (lf 3691307031) (lf 3691307031)) (node (lf 15101321437) (lf 8456585316) (lf 15101321437) (lf 15101321437)) (node (lf 3359067) (lf 7969903248337021779988) (lf 3359067) (lf 3359067))) (node (node (lf 50031738724379) (lf 1008908582387449914) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289283) (lf 131949851967542) (lf 117111747289283) (lf 117111747289283)) (node (lf 827437) (lf 1130522264061280282) (lf 827437) (lf 827437)) (node (lf 105564391694400) (lf 7453250307880231714852) (lf 105564391694400) (lf 105564391694400))) (node (node (lf 6641602578041397330052) (lf 837764092583657516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793800333) (lf 963875880085143616) (lf 121509793800333) (lf 121509793800333)) (node (lf 2015464) (lf 1130534363923857512) (lf 2015464) (lf 2015464)) (node (lf 9329164342) (lf 8191327250706466537534) (lf 9329164342) (lf 9329164342)))) (node (node (node (lf 1122313) (lf 123154363039840) (lf 1122313) (lf 1122313)) (node (lf 1369129474381414416) (lf 98963160629300) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1108007568553951382) (lf 1035944470984310868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326257) (lf 6272568601973985820684) (lf 3326257) (lf 3326257))) (node (node (lf 1812127763) (lf 85769021325340) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 6040387638) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806309) (lf 1130517864806744072) (lf 6778806309) (lf 6778806309)) (node (lf 3391851) (lf 8191102048734865047574) (lf 3391851) (lf 3391851))) (node (node (lf 1279038238836817932) (lf 11275026504) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1468229559387799624) (lf 918836584605384762) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 131957436235982) (lf 1130514568285077542) (lf 131957436235982) (lf 131957436235982)) (node (lf 837764098019508268) (lf 8781415882289246978086) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 1035920284480454790) (lf 837764095804915756) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027448523) (lf 105560230625344) (lf 14027448523) (lf 14027448523)) (node (lf 3252619) (lf 7453160220494521352200) (lf 3252619) (lf 3252619)) (lf 105562176553024))) (node (node (node (lf 1663115) (lf 126453166358630) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 963869282344288308) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275530) (lf 1080981565830103126) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 8781415867995595816972) (lf 3277119) (lf 3277119))) (node (node (lf 10182981059645083369476) (lf 94569275015212) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11732696719620923932702) (lf 116554273030198) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 131407143526567) (lf 1130534357749841932) (lf 131407143526567) (lf 131407143526567)) (node (lf 3252619) (lf 8781505945485701529622) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 1008923975550238806) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852041) (lf 8486511182484352008250) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192074417) (lf 1130511270421233712) (lf 132507192074417) (lf 132507192074417)) (node (lf 963869282075574283) (lf 8781559997477323096102) (lf 963869282075574283) (lf 963869282075574283))) (node (node (lf 1044931881915957384) (lf 7896161321232462676012) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 101553901350691461298487312) (lf 1080981565829988424) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293453) (lf 8191102041038283653128) (lf 3293453) (lf 3293453)) (lf 6040387595))))))
set_option maxRecDepth 524288 in
private def p33519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42446c448a584ea01b204ec8a5013a171c12a8237210b092418650618b8e419c829c30f060d22962e388a5049a0c32452d09b013a08cc6c488a52119284e509863c839341848338db307b20722452d09b013a08c46bd8d69033222940ac90871a8a04a46969053057e05dc84250a582ee045a851c165210d229684d809d04663624452908d99ca02fc1188d7b043a171c183830d061e09346b4819904be195432c85d70bbe18f42f781cd057e423469650a1806e0182846c12300c200dc68948a58b8e166c2c8908d1ad20c1c18680b30252060c09a818f1a5a36e425782bf1b7a116422288a4a11b426c0278059211a427e0f3806ca13b1c0c31e509b813a42668489094a12f1c1431450958b8e08e411e807d04920452846c09d0b8e028c053830904f6031c11c814d847a04560cf821a813b41c46bd809d212236241108cff018e41c46bd90911b1202741108cff00f2087c6aa804f011e05946a28159013a41c46bd90911b12088467f8079043e3554027808f02da344c049807501ba04540a68d2d02ee423408b861d0c3e176c2ef86290c0e05240508ff721270f646d58dbd21170f2c83d414d822a02748388d7b212236241108cff00f2087c6aa804f011e024c1d18075029a3fdc6d5847d1b7a3fac6d9908b0882113c6dc83cb063e0dac1ac868d0bae17ac35383fd0af601a46df8ff919c9422e2e384b3095a02cc0c583089fef0e8c1db83b31b4236cc1e6831b06c617846de83e5095e12cc25a84411fed420e381868c8bc30f340bd80a10c06181c2eb85df0d4e1a441fd849706b105366c4822119fe05b468980dd00ea05346d583b31b660f342f08dbd02f6052405086290d431c1430245e187ca0614257414d9b12088467f816d1a2603741d18075210636cc2c483cb21161a842f0862d029a0814652818304b22f32845c075063e0e3a841c3a31fd60eec6de8da107b205ec8454115a12236240618db31fd636f408a90831a5942462e3908f84860c541845083a106362208ac495013202748388d7b00ea166c2c8811520a6423408b861d0bb618a40a38149040a117c22588cd1916061424c8c74a11b171c15f830d049a35a2845c31d02920e3c31686ed0d414226022806ca10f171c03d8152a10b045c83fc1cd20fb18843768642a0ef045c030861b14271c0c2f54a0f8e0a184a04ec5c7060e0c3c8388d7b013a01d45079079048636248308db31fd636f41ec908320cd283e696830f20e235ec507809d00ea166c2c883151b1241846d98feb1b7a117c2258a0c941f41c46bd8a13141e14c451750718b8e01f48384a13a0ee0c3c04e8075142636f483c824320fa3622509c07520ee0c3c509809d0b8e41fc1865083817e04a4672507f87b202ac059824320d236246a2906708fa418405d907f1b5542061d9839ca0ff0e746d983b319fd284e5099076a0a7036406f90529427284c6de809d061e41e412182491b1235ec03a907da0c241ee7f58db2a0f3171c186500f80fe403a83bc5c7060d41d62f286449427128c24a8a0f0b36164422f853114251b7e38386dea0e7191405085e50c1541a62e39068a0e3092410b506f8b2241b625784c30b8107267f58dbc8383070400d81c8a0d701ec834409d8b8e027418648998332073204ec5c7015602cc1268243049241ac6b48d891af636f40cc84af060e027404c830f20da097c6a286550bae19240c58207028604ec44c506d8b8e062c0a9506b8b8e05fc0bd8d2d1a8a41a60738156a0cf097c832c0a10caa418e3818602a0c3030c12f86550bae180c1e680a0a0bf013404749098b8e02bc18649018b36164448488ff0946126447e890108e2116282ec5c7014e0c3282dc05d049a41660ce81daa0af16442df505580963fb2829cd4520a3171c818c07b02ad283e8188a0f1b7a130c2c885c0941f285c51485910946283c23785c0a063285c5148a1d093240c46de504f88ea1702826c2510611412e2478438a09311b42e041a5834606942d250478a3e16fa822c0d503211c2629082848bd31c242f486cd0975410e81a84ba8da312ec20e86d120831acc218503f8b6e11cc2e0503d809e070a81dc5ad0ba540e60839037853a0aca81ac6b10e0e1b3a087c10f056540ce20f8430a06312b424a8a1d05d6273c51485ad0ba61c242f486cd0b6e170423084ba8df31be42c746b38e021aca35fc6bf0e1618c2817c3e1205b035405a502b8a3640a62da85bea04f1b1436a8674a04b1abc35cc70b0d7d16f628d85bc88371c2c35c4283850609cc05a4411882202a420d502388ca408620e842e9d133a241148fa6a03f0b8c173807d033e092410a501da03a0db4718501d86d60dc471a501b8c7a4066381865485cf171c17346798e0619e280bc693202b1bb43105013853a0ac2808c0ad016200c2807c3e5074140362db84aca0170fa405a50098b6a170a803cfeb1fdd401624583c6a00713141f08418a003171c5ca4fff8a463ff62da85c09ff7016406781f100d93fe602c81f500d93fde1ac83fb1feb1a347f9c7030d4d117608081b70061115e22e859508ad3fc626585ca9fdf337423e8ce2873301fc19083989fdb0164068806c9fd713141f084ae87330ebc1ef83989fd3124c2e54fe78916172a7f2c70b0e113f8e212842700613f0e7e184f31ed93f860d0824703c53f7e24b842108fd) (ReplayFast.packedGroup 6 0xc1c88a825b216a43d468d50b584b6429c04e85990b22143489f90f51aad176e87a8d7084b742c488a8097214e01d482e90790156096c6918d5f03320afc44c863f0bb6192c104821d043e08846a7913919ed096e853911520f202cc055859120ba080c03a830f013a025c2cc83a10a1a00b482890b504b6346489990ef03ea0f6c8708cd484b716442cc850d04b616248408feb217a437489fc4f321d70afc59a50dd99d20f6c86f425ba1ba13cc661910704b6088467450dd857e44d285ac587226a437415f90b4a1bb359c2b884e71985414e0cc85c7041219242eb865520a6097a868c64b21a2098a85ac5990b22161c2828d2b0ae213a466150b1a1d602741eb9115012e171c183905d20f20c3c05582492162346c85a90df19d2437410e821f1a2e44e602791218306023a86ec077224142d604e911520f209248588d1b0a5602cc2e38307012e42d484390a30316425467484af044234a451784a7143542d604c809d222a41e412490b11a3614ac87583d700ee025c68a90bd1fd6162486e8d24a163445483c82490b8e0c1c8758097013a42d40bb82bf224642c485e852b1fd6162469e85731675448e0c19086a1bb15cc89150b5a14e41e412485c7060e0c3c875809d07ae0e1403b8097057e436c89c90dd19ae14ac86f8899163e332c32090a30bbe33443039007216a028286ed0790492171c183830f20ba0f5c0fa8237227604bc86e852b21be274c89ec21f19d9437686e8d49058e341a89dc183221d44e62cc85910b0e141489a852b1af244de2b884e9166d44d659e8b3b0a962cd2875c09d07ae01dc88a8097214e171c2c88d1921ea355c295830720ba41e418780b3226643bc87090eb19a9438605f80a120ce4384301821d19de175c82f85eb21423412877c17702fe34c46b290ef210d44ce6ab859d046e351c0fc82b1043e26ec156812f1a0944c62798d5ea25f1c142fc512d8b8e32a45cb8205028644ae8328262a253030c05d91279ac2420467751238332171c65291230bae19548298266a24b13cc69851238c0619240508143041944860cc852b0b8e082432485d70caa0c1c187856d04c1447e2798d56a23b032c88dc04f011d441e03a8199072643de104863f218f1c14325454da18e190212dc21f043a01d42b9910d04b608146628c9f220e1534065908121ee02840a184a71fd6350287bc07900ea181430385db0bbe1a7432083931abe351c18f8391009e43da883c0751ac234f41c983db220e190288cc5471945445e0599078a22b164409585c0a227180c38185f6a2230144049510f80f20114047510d8b8e2e442a38b8ca217171c6508b8f027e239a884c035220a01940e785eb0022175c346835aa1030f7c84051078bbe050c88045e78d2e02842f3860ca20b18f432285d70bca17ac34a90baa207177c880c607014143fe85a85c7216e34cc6b98cd707b615cc6508b8f028643f605086030c0e175c2ef85eb0d2242ee85d8064a1f702841ad860721f31bfc34850ed8462085a873c6450d961a52859c0750b8e42cc1e88573198632845c7820504c619542eb86030c7a02841c981431a6142ce6b0839307b619142f2869506b60d7c18f84411b460f9425949d18326086a1c9c199039d025e853809d13a242cc87681291ab243d46b5819920d234d405b809719b203046c18feb03f2361c02783930bb618fc874439380f20f6c325869d21ce42046c0852b08fa08241c9821d21ef0e8c049508180f24202879d0c30c8543b68538d5913a243d46b581991a3a42cc04c82bf2146073469a864301be430a871c31f08960d82859c9d100f2429c6ac809d21e643d46b590790166438c85990eca1c7066487490691a6a0f6c32086450bbe17943038695014205ec6c38feb21c6360a87ac5c7210943ce2e3807300ea34d46b59051049243c6015821aa1db34741ed80a10c0e177c32082bf0b8e073444c81931ad64396124821aa167428c85949d1813a0f6c8538d590b8e4254679907100e235ac18389d121da028418680b321ca3474859817f210e361c877c18b095d43960cc90691a6a05ec2798d87039e3fac8728d82a1db066430385df0c8243a627981ce93a342548388d6b19e6429c6ac809d0b2202e466c90e913a243ae0fa85be93a333cc6a5822509e6274415f81291a3943a62cc85910a19439e1ee83df1b0214ac18f847d072941a603d9068a1cb01c41e886450bca1a5431f85db0d3a438c1f28d810a560ea418f8390a1c70f4425784b3098611046c2836b09e60d7a870c035017242b286fc075044202ec83350dd81b2037c8288d32a1b702fc05086030c0e175c2ef85eb0c3e43660308001022d435e0248ff8a183030c1e890c0a17f42fc05050d5809201b2869c08504be17e4868c7050cad433e03f8ac187be02d24eac5c7158227541028b3aa19b432405050c5a18a0282865c6ff0c3d432630f90c78dfe181a862c6092187405408b50c1814215cc85fc60b04ca19762f2865ca17b42f46a0817f1a2942f60bb817b1a5142ee002835aa17314ac69150b780e601d469950b5818602fc66f50b39a6a05dc68e50b19a6605dc68d505f80f205b482f42c7855a0b1c08b8667215f1c0c30d50ad80c20284831d0630bd542ae376862ca153171c10289450a9e2502853c24d20f1426e2988962a11b406c12f409d813a)) (q (ReplayFast.packedGroup 6 0x1aee68a90c31a011ac635d86d50e250c7638386b082d305a4337831d2002275483890f720d2347c6be85c702ae054c851802b005a03940ac8cf51a1601c405d803d010a17e438286050cae448410d80b304960e841318d971b1a15cc1eb8d8f01423fac0bf8d92a243167411c89e90566274c16289baa1ef35f42e3830f02ae054c85180e502b233d46858071017600f48695071a1ee1c5618785c70e29400618e85c71a6e448418787158e2a41c48005121863a34dc33790f7862e292a80cc6492032097a525c5c71495340e2b98b9295ab43dc44c4a4b8e2a2d3a4eac07d00f208e43b846a38b8e22640e689d11a6519be0b490910d4619bc69b89d504ea1c524eac66f1a6e1a8c51782f913a51c5638a82ed05f22fa238acb3d05e22b52337d06900f6171c8a985910d4619bc56a8be905f21c5468f466f8d4619bc17882ed167919be2c886a31a3e292c4ea8b1f0b3a16441588d4d14860ab415482d70cde170423c870b08c22c1435790329497164438ac2bf22c2356a351c59d0b8e40044ef827504d22d3c351871520d22afc1798d1f057e0b146ad8a4b03ca0ac238ad1211a6d1a8e2e3830882d30c740b4426f8dfe190444c41698d4605a438a8d370b8e1f5c10e859d22422d3c13782171a6645548ae8d2f056208945258d0319d545562e38abea24340042e3907185e62afa38ad0010b3a16442e39069157e1c545a782f31a3e0b1415f8a4b1ab6459415847158b8e1f5c8a946a382d21a8c38a821d22b240042e38317169e2afc1798d7d22be35b238ac1690d46171c69b8d35062e0c445a746a3843a41c43518d331a6a087c1108d2f19d6013c8a885c70612171c3eb91208d4745442e387d722a90a6e2d5849d0ba505a618e829b1a6e414414d86a31a6e41a468f821d22b235b48b18d5b113219143658623167a05a433b86890e2a036408b811b02fe16ac2e95163843a45646b691631afa457e110915ea2c716740f28d4d0562290c0d68b2e8d470a6c3519163063a41a415f8d1ea2cf36341eb8d96a2b301ec2e39158a2c70c742c88d5b22c645946a65163a0a20c7403d821d0b22171c01582191ada087c8b08d7ca2bf428c67a46a3853634dc18ed15120f10a6e10e85c705d60a6c18e82f905da22145f486a31a66085c11f83168d47221410e85c720d21a8c8acc21900564142351c2bd1a350c7614d85c7167a0bc418e807b22a62b5218ec21d0b8e34cc18e807d0533064c10c416982d20a6c16d8299052e0a5418e807b0b3a171c52182b301ca055a18ec21d0b8e34cc03e8219042e006c017819f0342029c059823f04960e846978d311a6a351469d8229039a01dc1eb8ceb0c8a024c36583a30c161a8c1c8831d1a720eec69e8589018615cc05082fb19910a6e175829b22b22cf4178915f22c60c5c56a516583d216fa8b1c59113a9457e10e859d1a5e089467582b122bd45860f685be9a070874681515f9486340e156914f1a05456614d82f905da2fa48ac915d85d60c5c0f282bb1a6145662ce8d2f05622aa40d68cbe85370a6c17c82ed22462fa28abc5c722a7060c0a949d583e616fa14dc2eb167a0bc410e8ad5062e0a0429d89d482d30b5c16c829b052e0a540b4915922ae33440669151043a424469a822119d6443c2e39152a2b3087469b8cdb0c2633d40628165221d184e11282211a9a07c46be4169a2b234dc8518cf50172456c03085eb0bda1c0c382863d0c2622646ad816919ea08941108d4d03ca35f20b4c07b0b8e05a468580fb02b2054a0b4c07b0b8e05a28adc07b0b8e00d401b8cf51a1605a6072816902a945662e3915122ae0c2418a821d1a6a088410f8ceb1a5e013c03c9121818e44828abd1510b8e01ec8aac15322a7060c184515184a2090c04b514f818e417a8a6c6770d121b1c24051398c261c142f64903a272241c2988902a29734cc2958d3aa2933fbc66844a78286129c6a05147889628528a2cfeb07d2162c2b2514384a20c328a0c5990b2215a42b2851d0a1144fe1f180b4a27b0ab40d7513b87d212ba89cc255012e44de1289078a2670c7c0095129818a443a861c0e520a142fe2b085690ad60f2485f4553a186182432180a10aa6074a350c0a10d42192a830c7030c913486690913d19e1177e260845a8baf028430385df0c82180c2eb86550b8e0e4c83084e521520c1c4d6830f0a96099a877c07d0492171c10b821d20c143860cc84f303a5437e27981d0a1bb1bfc32050b1822e346a693c0bf0176332a690c22904423522454c6ff0bdd176e2958d5e84b70284864811e812f429c04e8097222a42c412d85db1abd1796220844b096635922edc3db1a3244a42e3830720f20c3c059824921de355c86f807519de028484086031ac2175c2b9865504cd096e12d9115013a025c85385c70b3216441839079015602cc12485db074214340168319064241444548d211a360f6c27983930c8a179434a835b06d20d9466781351a4d417606180a091530c3c2e382bf20ba34cc2798b1d157a04fc0c188a8a0bb171c44c863d0bae19542798b39157a151c10282608bb7429c88a90790492171c183830f20ba096c858809d012e348c2ed82bf0332073431e85d70caa42f486e80bf0176337467b81f5046e44ea86ec5c704be099c1028547158542f62cc85910b0e141489b8da8a16b1c2c337425b8b8e) (ReplayFast.packedGroup 6 0x1c142af86550c9615ac13192138a6a08328e7c3c1015e473a904c5c716ba12645aa43c188fa05141e083ed07c615942b485810afa1394903920924221ce61f185650b02481c2e380d5242602d402e91410e71484e6c085c7242d48260bd807323de35e41ec80b9238d481e2e3807d0436008c90343c18b920f0403f83e724120e721e0d21d242611f40bd814500e6479c6d180df01820f3c05086030c0a181c38187050dfe17ac35386290c961a440a3921b1b46030405680a906de47fc1e08206a43b11f40bd80730bc2473c03f83e7004a0e82909c47d028a171c02d921307c615942c09207241e35c46c080d5016a485e03c8cf7047208843af520f80fe483c1ce52078b8e01f410b821b016a067c903521380b605142e491cf242611f40bd80731b4603041e780a10c06181c38186ff0d4e1a4490b921b8aca15a42b584e524330f3c060836f0802125c1af521780e611f46d180c102f60f3c05086050e0a192c31486030e061a9c2f580ad01520dbc8ff82070782051c90ac00100c547fe0018064878305642e4821d23fe023c04a8051078147fe6d183cf0b92171c1e18cf701062d9424c83faa39f05ec8ff45e19b460f3c8fc4145828605142f091cf015e09448998d92a39f171c8e79201861a364a8e7c5c705a644cc6bb8023003e086a2f0c13f028601cc8e785e107da48041228251049646fc6b683d91afa02e401a822122260212900c5e107c61594900921180fe0e741d0840d241b009405a52018bc20f8c2b484e50aca15f42c0847d028601cc6c08da9017e0f648e345e1a39e01cc2e4920100fe0f9c1ce83a107460c6419083c70102483412885e1237d4836900807f07ce0e742e4920987420c841e38025241948068e7847d2421473e23e85c705a64804011801f004a02bc058821b239d44ce03985c705a635dc03e824b042e481410d8da70326067c6a98039226636bc1f19208a26703041e580a10c0a1c142ec9132a42701fc1f3839d074202d419080c7078d48462e391431b19483e20680b4a41b031c05a520ba1223602904c565016a1604903c0cb047948162e3920380fa092c10d802f07ce0e82900c2d308fa04fc0a1807307b247fc1f683e323fa35c48f7807f073a02e401a83a32226021a8ffc3d908fa01cc2e491f900fe0f9c1ce83a107460c6419083c7018e47ec05a824b1ae547e62e38d711b4601f412580c123f147f61f185990b2201f48aa824b0aca15a42be8508a3f701cc2f0c0c106de17828fcc21b06de067c6a79001814200e480051f79b7a112c69651f58b36164422f8d6d1a3635dc6bd844b0b9a31c28f9ccfb210236ba8e4c5c7239147c667f90811b6546fe6c98d8f19ea11f48df51ef9aee33c46b9847d210235c28a9c039032e454c10651ed85a6053a8f5c60d014147a616991cd8a56472c8e651e79a5211f469145dd8dfe17728f2c3a123a60c846c55121a16e171c8f28b7b029e037c89051e5a31e0b4c68d8d770b9a112c25451e383da16128f0c3a30739477e1b78062a3bb0e8c1fd51db806601928ecc153229635128ebccf719fe11f48eac52b0729474e30187030bd6474601d836900c9473e1d08d70a39b082c2a08390a3970b4c0078011029e0e3410651c9889617345b851c786ea43f28e2c2230411470e225825aa1270f6c84951c18c0602828dfd0811b1946f685b8d332377066483951b986de10028dbcd6d1ae2173423e8ca2a0e741cc0e7519fa33e028237bc7070dee163a8b2c08522ca19128dac2f1123d46ce2c1828ca343171c8d082ed05e62dea566c5c7159a2f4417c8b46a36300e403051af85a60bf28d6c8a90cb146ae22084b5095946a66bd917f1aa9469e15e8d8ca34b0af46b651a3a1b21b2c32281cd001a000c83b50d98be6188c86c454d8a9a07428d0c5c716460bc455b519f8c124676376867ea337160c14451999afa0b0c68e519781be05dc03a82d30586051c8bc9195a19618aa5a7c715169d464e305820723231b2c3284d4b8afe158208ac5c71a9635ac03e8114a31f463c6a2517f833e45fa8c7c2d31af51a060bc80730d0146360e2819f0471462e11f8d56a3131a0c34b518780f2171c11782168d030bf40a386810d9618ba889d1130141461630280a0a27344e407d51839ad60b4c6be518180fa45528bfc5c700fa08b410c517d81720214031917b915217ea8bcc0df022d45de1698206a2eb0174360517384860c228b8c075040d15762ae85990b22140a8b7c5c7047a08ec8b6c23f043545562e391548ce31c1c338516b8dda193a8b4c0cf00d9459636585fea2c700d401c8ceb1a5e457e06482330509457603c80c90466446a8abd0911a6945560d082470435454e32880130d96178a890cd290b9a34b288ac24103b543de2c8859b20e3117c0958454a0c70dbc82cc0a12003418c03149558b021592360c24120b11aee38681698e0e1b020a9c59d0b8e05a43a9815312aa1aec0ab80e512620b14159891a8d7705a44d685c71286054c4aa82f1060e34da0a9c15302d2171c35d90011a6e24c418682bf049a34c2800c1690ea6455a35dc5c702d2250c4d682f91261054e0b481531236167415980f302461aea68bc60b0141275669b90691a3d054e15385c702d2250c4d68753222a3454851815702a600ac00c80e51a020ab468b81bf0306255417890991a3d))) (q (q (ReplayFast.packedGroup 6 0x3fde2a3854b221a04fc4724d97813a365a662cb831ada41e4561807f01660e741d083a306320c848fd921e97072b0c03f83d902f601cc7fb80b307420c845c19181048235bc6b5803b06d202fc82c4b83958601fc7fb80b3074200bc2e38cc5047e08645c19231817e0304909d2232102360a5c1c21d028a164456185990a1a01fc1d08321073a0f640bd80730b8e166c05086030e0617ac8e985cd23de42049098b95172215145cb84091706125c8388b70a42701cc05086030e0617dc03f839d074604fc0458cef19e613cc90951ef8b92171c1e38589011a48c409f8b95172215145cb51d3a3a23682662cac300fe3fdc05983a106320e741d181451af647ec66280b923dd3fde561814507b205ec03992371fee460405092410732474c6b752458b8e2d72920d1811ae60dbc1ec807302f6028430586cb0dde180c38186a71af6173488884e509ce35e492085891ad615cc66492438a660ff2920c05d247f07b40f05111a222156a91bc07f0b8e02dc05f80b9018247bc10d8023016a0f7c6c1918719f13fde0a2859115861664286807f07b205ec03985c70142180c38185f71fee173466282170436087401783a1073e0f7c1d19237027e2e545c88545172e16248c39227247b00d404452378746087405086030e0617dc2c885990a1a022c9139187011a1624918c8ef11da1514474522799f233bc1b7920b89e643f2662c5cd028a0f64039817b0142182c36586ef0b2216642868d5709e63314888c52f0ab13fde03f80730b8e35ec10b821b043a00bc0cf839f1aaa0e8c7fb8039011233fa561c47d028a0f640bd80731b5644449138d7115863634126824322a2482c9184ac388fa489c6b89111028a36ac1ec817b00e60b4c2e68ac30482360405f80a10c121bb433f922f86220bfa561c14508fa36ac2e692271ae20b4c6af82bb0b8e2b0a916c2bb0605489e0a283d900e605ec888847d047e360405f80ab22aa36ac1248d8d0b9a44c4909c0a10c161b2c377856d0ab14446888814508fa36ac1ec817b00e6489c6b8922d245e363490580a10c0a1c1432590a72425482e05f920aa45f35c42e382d30b9a1f743ec902ca45b051423e8dab244e35c488883d902f601cc2cc85910b8e48bc05080bf1b0242446c682d30b9a2e549169237172e151491dcb910a0648e60f68944a46f171c2c1855d1b52139c5c8522f828a11f49138d712222171c91792358c161b2c37786090dda19fc6d583d902f60b4c2e682ff061e48d41888d80a46b48b40548dab246615ac2c1855909ce36a2919c5c7172a16642c8828d172e07b42a28503172148b66d585990b22171c91a5227828a11f46d583d902f601cc91680bf017236048c38cf6a223051423e8dab07b205ec0398da30182489c05086090dda19fc9198d7122223634126824322a248c66af85d71b01444623e8da31b56171c16985cd22220904918511188fa44446d552358a1a44c45c8523387b201cc0bd8da30182028430586cb0dde36ac124823f1b1a36042e685730aae14d4895522788fa368c06081451b560f640bd8073244e48b46b880a10c0a1c14325921300ba48cc8538d8ca467368c6d585c705a617343ee80b501a648c62c48d810ae62e5a909c5c7242648be1868d8ca427357c0cc807305a6484c103522d8b8e01f48aa821b1abe064c8989072a44f05141f5511185a605ec2e6830308fa0f0615d8d5e828b01cc0a283c1222201fc1f3839d240a0e841d18d7706320c846ce803b06d2489c6d7908119f602e49148245049e361c6b282210332081c915c06511521932914c07f07ce0e84012920fa41e1592913c07301820f3490082511b2605e482c5201879a03042b285690ad613941fe8ff5241144461e080731b4e44449008245049e09441258d871aca364c6bb80bf033205e41f183d320e61394276855f0afa36ea900d11107c60f046d380730b8e15942c0857d1b0e36ec900856909ca473e05f83d3238d44461e08da700e636bc06083cb222202cc122824f04a2092c6c38d651b2635dc0cc817920e613942af856b044644aa888c3c11b5e171c88891cf240305e490051cf8ad213941e08da7239e48961e5831f24130dbc1ad51118782369c6d785c7222248028e7cda70796030403985e6a2230f041b7831f015202b41e580c1028a01cc0bc84a51aee028430186050c0e1c0c38286ff0d4e192c348835b09ca15842b583fd07460e241d283a90416367467d8d9f843a4442252c5c70436067c8008d52878301cc0bd847d078202ac0598245049e094412591cf094a35b46c68d7d1ab60e741d783a1017e485c18c91031b2a13942be855e894b473c1f683c10496093c12280b3015611f40bd814500e612941ce9081075e0e8418c921f244648942be840924120dd41b48d9ea44b157c272910387b2440c9105223817e02e467952218d2219041ad83690726357290fc17b00e647bc6b780b9006a0f6490f44a58496093c12280b31ae236046af80bf094a15f46d49217817e0f6427691c6894b06642e3855f09ca073c8398641094a1bfc5cb864d0cfa081c12c82fea39f0f041278245016602ac23e817b028a01cc8e79217073a0e841d18319064247ec6c18d99017e0f6401d921f86d2416290ec6a707f9486e1b490fca42f368c6c08d5f01820f3c0cc80a120e6180c30284e50e06) (ReplayFast.packedGroup 6 0x15cc2c48b970a9e2e4a85dcd9d1b7a0f6c05086030e0617ac30386ff0d2242ec02e86050e0a192c35382411fee36bc896920909ca139c91f8dbaa25b01fc18c8011073e08341d192450a8e0ff285dcdbd07b6359427990baa24f001403150f5828a09c46de822b07b601fc0398d7722aa3594279912d21ea364c0bc9126a25b09c46bb822b017e48dc11f8d86a24f43f46cec36906de36741cc8dae845705141388dbd00e616642c885c71b4e08ac05f80b91b0e33ec8488d9307fe35dc29582d3224e44b42818dbb09ce2e32896c5c703da250a893c5c7172a02fc6c380b919f60ffc6bb80c11b5e36f46b28199041a193437f86410726152c2748b932217160c6dd4ac39aca36f42cc85910b8e2786286867f89e62e321ffc23f230d08ae0a282711b7a369c1eb822b1b2643d46bb852b07fe129e8538d6487ff05141388dbd21ea35dc03981390b8e42446c38097135a175c2538942845705141388dbd07ae01cc0bc80a10c0a1c14314864b0d3a08ac8c091e91aed08ae0a282711b7a0f5c039817901421814382864b1aca08ac6bb852b05a60664106422b84e205146de83d700e605e405083ff1b0e15b403e85c72256087410c819f0456354a1ffc07d0c0a1c142ec86030e0617dc13880730b8e08fc8c38217043633ec10e8193070f00d491e8085070e04f609e801284e3051456183ff04e219fc4f080b90182429c8df49e187fe051456182710cfe365c03f83d902f601cc05086030c0e182c38186ff0d9617dc35386910dde27848538d7d1706363c88591bea20708848814b83970615cc888855693c305141ec83ff158609c433f89e11b2d444603f836f1afe15148884d7f86de01fc89649e184823fdc039817b0d82028430187030d4e181c37f86910482278403f836f1afe43dc888c40107fa125c1d1835906320e7a87bc545183135fe05086030e061a9c30386ff0d22278430586cb0dde44424f0cff717061b068488d8e8cff05ec03982d30d820904918807f0d8202cc1d08321063200bc120820307b2171c05091270c06181c304860b0b9a1c0c37f86ed0d961a9c348867f0dde477417f91e3210208e44f08d7f0b8e2e5402e84e50a8a077c5cb85210b0d35fe2ac835b04b20da46bf46c180ba01fc36080b7017e02e406080b523e20f7c2e68d8321ee030403f805d016e02d41ef80bf1b06171c27392391b6143de2cc85910b8e48ea360c20307b2171c05086030c0e182438186ff0dda1a9c348867f0d82449c2e682ff23ba478c840839921ee08e45cb89e104b235fc1b48b5ca3c70c446c151dd8b8e2e5403f83d907da16245cb854506de44b6904835f0632125c8ee839ea24f0f6405086090dda19fc30386ff0d22180c38186a70bee36248938b83245d449e03f91f11b66442e11083df2207478491e46c187b2028430586cb0dde1824376867f00ba171c7fb91030b9a2e5417f830f0d8213942a281e123c62e5a360c05d0b3216442e38559172215ac281923303da0324360823b050d440e7fb83d90142180c38185eb00ba36cc1b7840b09ca078c0ce8d550fb300e4032440b86de43f2138c3ff1586051420582710fb202fc05c80c1237e090c90947d9828a2b0c1ff840b04e2365c03f80b307420c8418c83d902f601cc05086030e0617ac88184f323a23572138c07f01660e8419083190b221664286820307b205ec03985c705d60b4c1298271014202e406091f10b9a2e44279912684e316442cc850d02f6171c3ec85cd17222e542a28b9704e225123ecc6090dda19fc30386ff0d220f646b48da1245a0da4251835888172b0c3ec840b017e02e406091bf2122484a205c3ff028a1f646cb8ac300fe0f640bd80730142180c30387030dfe1a9c8fd840b225a442c1ef83a1004a40b2896c3d900e605ec6cb80a10c161b2c37786070dfe1a4430187030d4e44b427992190a5e156a896c3ed0b12365c0398d590ae644b4664440b8d2201fc24c8b8322160e641ef90f7073a0e840128319016a4884205854f0a9632ca8fdc14507b201cc0bd87d91b2e028430386ff0d22180c38186a715863fdc8858b8323f54836279920ca3f701cc0bd80a123f648368488d5aa3f7182c36586ef09e644427fbc07f1fed442e2e3830d1b1d1f660a285911586166428683ff02f601cc2e382d3221617345c88b950a8a2e5c87b87d9018247ea3ecc5cd0b8e2e542c885990a1a2e442a28b9721ee16241ec80a10c061c0c35387d8a1ef0f7c90847d98b9a171c5ca85910b3214345c88545172e1f6403f85c921ee0e741d080b5242247be19080c9078d43de2e685c70b2216642868b9107b20f7c2798d610b8e2e542a2836f0802125c87b8b70a217442c05c80c123e1442e6b4819900fe0f6405086030c0a181c30487030e0a1bfc37685eb0d4e192c348867f040e442c6c491d304420c8467f83b7073d442e03f83d9245a2e0c6d98ff787be035c90683a097070dbc03f84a309320d641fd831907460e7a1ffcb8307fe33168c090a71ad90ffe0a28b831b2e2b0c03f83d902f601cc66283ff0166092411f83a11ab635f419084f3017e486c6c543ff998a05145c18d97158648dc03f85c7043600bc1cf83a307420f7c10b821d0b22166428683d902f601cc05086030e0617dc353923d244e0edc8c3808d0b1247bc24c8ff722160ffc8fdc4f31ac1)) (q (ReplayFast.packedGroup 6 0x5141f48d9707ca0f8405980ad0b321644286813d16c62d848f88253212233d25b0c5c901020ea41e18b6096c7171c6b891311b1a085c886830904fa2e3a5b0c5c716c62d942a78b60827b094c0a283c900e6050c09f907b0d5204f48f8c3ff235742446b6413d84a605141f48d9707ca0f2409e8cf0a0f7094c0a283e91b2e0f941e4813d1ae11aa601a831f0752021c2fd85f90dfe1c1434886a91ae92d66161852b157d094e0a28253017203049138079017e488490d82d3016e16642c885c7235612bc916894120f647c42869081073a35841db84c309e6366c5ac522d80ba090405a51ab828a0f948d552279fd633e283dc9411fd6368c6d9852b20f548867f58d82a4373fac8ffccf907fe35ca8e6cd7b07fe33fa8d5c253018202e405f81450b8e0f841f48da11b46360c67c83ff1ae60b4c295907b16b602fc0608d830b8e0dd44a181ed1b6141ee2cc85910b8e27846b04d5d849e46aa253c535040d094e253814504a60f942578d5d07b60f3483d91cd049e36a491491aba35615928e6c07f07ca0e841908feb2399366e1b983691b3547366b08d9900760da403291b98bd61c0c31e8db6a0f741ec0a244a7828a094c1f284af0966110403f83a106420c641ce83a302f201cc05086030c0e1c0c37f86a70d22129a6d4c07f07420c84012839d04823fdc05a80c92009129e6ba835906e60da46cd84c11b31094e0a2825307a60f34910427182f201cc13842539aba01cc0bc80a10c0e1bfc34886050e0a1a74325862905a6051412984a71b5212cc25784411b4a46e41ac4da586e60dbc6d284c11b4546e632580730022149c1064da99aba01cc0bc80a10c0a1c14314864b0d3a094c25391b90c061c0c35385eb05a605141f08da306de47fc1068da91b0215cc9214da986de02cc02e807302f2028430386ff0d22180c38185eb224e482427284e703c207b46d451cb896a10028dcc2531aba01cc0bc80a10c0a1c1434e864b0c52129c6af908ba26246ea253c2d302f201cc8e642539aba0b4c0a284a704a6422c6d583e9049e159439c91ab8ad213ec2c5508b9aba01cc0bc80a10c0e1bfc34886050e0a192c31481452396486c059824f096612bc220835906e60dbc8454253894e357403981790142181c37f864104a6357c6dbc2bb1131094e6ae807302f2028430386ff0d221814382864b0c52180c38186a705a6080c1758145239646ac6d0917b096612bc129844106b20d841ba837309ca157c8dc84c10afa36da8dcc4c31b59129e6ae807302f2028430187030d4e0b4c0a284a70482486c6d583e90aca1ce4257856b1b4612d48dc521b9aba01cc0bc80a10c0e1bfc34886050e0a192c31486030e061a9c2f582d3028a171c8e5917b06de35d41ac83a307120ea422091db0fae082c259821d01520fa40498cfe894f05142cc8591243636ac1f484a6a437357403981790142181c37f86910c0a1c1432586290c061c0c35382d3028a472c8d58da122f612cc2578245088236cc1ac84c11b730dcc6dc51ab86de35d41ac838908820834259819907d235a28bdcda1096612bc220835906c20dcc2728569211736cc2608db89b430f841f48db29aeb0dbc1ac91ab07f535760bc814500e6171c845807f07ca0e741d083a3005e0c846ae8d75240a086410e83db079a36848f891d3007645ec0444d75879a3fac6b94d5d87ca12cc220807f07420c8418c8d7522aa481405086030c0e1c0c37f85eb0d22474c1ac836106d213cc6ae4d7587ca01fc1d083190bce35d2845c1452116486c1e883d724433fac6d1521ba11605e40a280730142180c30387030dfe1a9c348921b2302487e6b89181063e35d41f0921f1ae635ac2b9836f080246ac1ac4d75896612bc220835906e60dbc6ba521f8482460402e83e11ae6489427284e7247e35e290dd08b028a47cc03981790142181c37f86410c061c0c2f58ced1abe44c4909c1cf23f7000c0304ced80e6028430386ff0d220c7c67691f9016612cc257844106b20dcc1b78d639ac613046b051f980fa180c38185eb0b8e086c0cf91b11a8d33b618f807d0142181c37f86910b8e13cc1b08441096602cc10d819320e504f603e85c7047e45fc1ff8217043608740c9813c870f034c05a413d80e6028430287050bb2180c38185f7070e00e48968d5f19de0c7c09e43878c0a1c142ec86030e0617dc0398d4f070e33b209ec13d010947ce03981790142181c37f86911ae2355c18f84f306c248942208d73230f0f84259508b828a461c6d5908b1af605e403980a10c06181c38186ff0bd61a44876c31f21da0dcc1b78db91b6647a61f084c1095d43b603e85c706b201942208035007212cc67f8d55016643b28f1c6030e0617ac8d891a8a30f46fc8c351dd8586468a8dfc3d3079a35c48fe8da2a30f05e403980a10c0e1bfc34883e90966110425790f5063e0d841ac84e506e60dbc2b4824b1aeb35cc2608d74a1eb35c48fe91f8a1770fa44a0c5990b22129e12285650ad215fc284427181be08ae161825a828b16642c885c7028a09c46de822b21ea42ec6ce8d93094e050c84890a7012e359428684f31281129e6de84a707b601cc0cc912d89e641ca6ced0bb00e605e41698d9ca17702e406091f29b3b36f46ce83db00fe028430187030bee42ec6c390fd172e36bc84083df220633ea5cbc5c707da) (ReplayFast.packedGroup 6 0x16642c8836f1b7613cc286868d1946327c38185470d4e100290ac13d00e60fa41f28d971b1a13cc18f92250d2e4846347920b8e0a1a726bac3cd06aa35d4905520d80fa08fc05a520b896611044a0807302f2028430386ff0d2236ea8f8c07f073936ee1b78b969aeb05e41aa813d00e60fa41f280a10c06181430387030e0a1bfc353869d0d2247c46af8d69063e36ec6ba51f186de0fa403981790142181438286290c061c0c2f5813d235601cc0bc80a12416478a8d5c2d3226748540a75121847e09fa695c0a10c061c0c2f58065000641ca13fc5c700fa085c13f80b48d2f47541c78d6d07520ffc67a44a98b9a12a21aac13d00e616642c883cd06de1a5c4a0850d06aa364c6ad8d9702f613cc0508ca3193e180c30385470e061bfc3538691080212745cb43558d2e25041b783cd027a01cc09c81790142181430386090e0a1bfc37686290d221b245cb844101a60d5403f83a1004a00b405a823f024244821aac6070dfe1a4430287050d3a16442cc850d079a04f40398355241234ac89884f3071e36ee8ea83a91b33355c1ff8cee9a5704f41b785c723c634161698b5286ab0c7c1aa8da71b5633b62e68ca2972f0d641af8319063e358c8988daa8d2f0dbc1e6813d00e616642c886971b26356c0bd8b971b2e143427980a11946327c30186070a8e1c0c37f86a70d22100424e835e972f02cc1e6807307ce36342f3922509ca13b42b0857f1b29269667a83ff1ad91a5e1b783cd00e605e434b80a10c06181c38186ff0bd61a444d28b970246018c00280372412344c2798d04972f01cc0bc80a10c121bb436486050e0a18a405980ad027a04e42e3912123ee129410d844b032644b468c49a58c0e1bfc34886030e0617ac1b783cd19d91a5e0bc83cd00e6028434b83e702f202cc058836f079a04f42e386030c0a181c38187050dfe17ac35386290d22051490484e50ac215ac200806300022d4c603849d22651a5e1f3817906de0f3403980a10c1b181430387050dfe18a4348814506b1094e12984ed1aca112c68c42539b76112c695414582f204f4039800f063e053c16990f4827b0514129813d017e030449c909124410e5e05090c9023104f60a28253072e04f48538938827b0e5c4d2813d04a60514039860d1b2e0f6c4d386910dfe181c05081431fd616442cc850d1ac216242798b8e8c1b0e5c0a2813d095e094c30683d30d2e0dcc1b48da5235601fc1d08251064215949088d988d2f04f44d28397028a12cc2208253172e16642c885c70aca15a42b584e50a1215f46c78d8323960c241ae830f0d2d18361cb89a5028a04f42598441095e094c2cc85910b8e18341b991ab04a20c242b28569061e15ac27285090afa472c6c183610d2f1a5c13386830cbd472e18c831f1ac6368a8d5cd8f09823642306c397028a04f4259844100e6183405086030c0e1c0c37f85eb0d2233b689383588c1b094c0a281430c1a2e5e12889399fd6363a306c5c7228224e21cbc9a5028a04f425784b5096611041298073079a0dbc1cb8cc51b2e429c6be857308021aac35686ff0d061a44306835f0142050c5cb4cc5849e42ca1cbc36f079a26940a2813d095e12d4259844104a601cc87b8d97198a050c050907b072d33162c885990a1a33b466250f786de0f348598251049635b46ad819916b60d6418c831f1ac636325adc68d0d2a1c0c36586a70c8a10040e7856b09ca157a4d2c14504a61b044d28145027a12bc6d4825321ee04f40a284b3088212bc25a836f079a01cc2e3831f06b21a3434887030dfe1a9c30383fb071202840a18b5aa1670f342b285690ad63fd62728b94934b094c0a289a50d833fac36049a787b612cc22084af134e0c6418f8d63226236941af4d6380fe0e82484c9090169269e1ed84b3088212bc1ac836106e613cc6b149a584a604f44a08d97241a04f40a284b3088212bc25a82531282365c1b789a5072e0f6c2c885990a1a01cc4d38cc587b644345cac35f1fea10021cbc3db0c06181c38186ff0d4e1a441fd835906be0e8c18c8397226126961b78253027a25046cb83db0b2216642868145095e12d4259844100e60c7c1ac868d0d221c0c37f86a70c0e10041fd8389134a269e0a180a0934b15ac2e38b950a962e3a09ec253028a0fa46cb83e10b32164409e8d8f198a162485380971ac2143427989a5134e151c4d44cc584a605141f086c1027b094c0a283e91b2e0f941f083c900e6171c1b7813d198a162485990a71b1a35f429585731726050c05086030e061a9c1d3c3a707f942ce0a283e907c233142c482531b2e04f41b783e5079201cc09c85990b22171c28690b30a5641ec050814321ff2e3c5ca854b172542ce6c09131216541ee30386ff0d22180c38186a706de0c7c912835909e611046ac84ad0ae6472a662c253028a0f9487b907b04a605141f48d97027a0dbc662507b828a0f94129907b21ef42446c6507b879201cc129814507d2365c0a180a10c0e1bfc34886030e061a9c1b7831f244a0d6422084ad096a10042a590f6998b171c2958b5a827b094c662814507d20f8409e858906de094c6cb83e5079202cc05681390b3216442e3850d16c6085c10e8b6502862e3c676c4f3172e35625c7c5c7221a2e3a5b2c07319da36042b9912a96c7017c6b58d5709e643fa09ec253027a46048d5413d84a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc05086050e0a18a430187030bd604f409c8d2b00ca13cc0008d97231e053a1dbcd7d172e362208ac355016602b42e3813907da0dbc25286c1042e086c0cf823d043a00bc03980a10c06181c38186ff0bd61a9c3488115076e0fac5b290ed1b550ede1b7839f07460edc1fe857323a51b062c885990a1a16245b18d7a822b356408a8d89032a44b2252c0b30b8e0fa425284a7861a212a252c0b30b8e0c341f480b3015a0dbc09e80730b8e129c6c984a51a09129e1f380b3015a0dbc03985c70d82129c10d819f1b3e40046a64d9f86de04f4039860d8142180c423860d0e06139435385610ad610046c5c49d180d1b061f380a9016602b41b7835500e6028430188470e06139435385610ad610041fe89d1074636346be83a9074a44ac67a8d9f1b15129e05480b306aa01cc6b58d57014234ac30184e50e0615842f586550ad601941318035006e0874678905f1a0d0d561aa84a7079a0f2412083d307b217847fb8955212517866d78da31b5212ba253c5e1094e05e484886c110952e5e2e382d30b9a2dea253d0910bc20d541209181027a01cc2538dad0142181430387050dfe1a74348918b1b7244846ce84af1b522e5c6d2831f18da45ea6dcc07306aa09042f084a71b5a028402e813d0b8e36e41698b7b0f9e173405a80d71b6536b62b2856912aa15fc27291cb1b620dd487d44a78bc201cc25380a11b5a363c1f08d929b5b1814382869d0bc2324c1aa9181027a01cc6d68d9d07c20f946d08c6d1b45324e1f483e31b5d129e2f083550482460409e80731926028430287050d3a129c8c5cd6d1b1e365c7fb8c6d1b19129e03980a10c0a1c143258629027a171c6dc82d316ee053c00684a69b7317841aa8241230204f48f18d730b9a3fdc65385251ae1324e2e383e707c6368c6c792151ae517861aa824100ba04f403985c70bc2324c0bc909101a6212c05a807900fe1f3c67a8d8d02761aa2649d0910bc20d548c0813d00e60dbc6498db901421814382869d224235b46cb8d9318da12bc6d48d8ca243181c37f86910c0a1c1434e862906aa460409e80731b3a12cc25784411b520d645cb800f23d9367609e80731b7a35dc6ce8c6d1b4d36e61b78355230233146dc8d92998b0dbc25984af088212d46624db9827a171c682cd051aed324e2f08355230204f40398c9301421814382869d1b7235b46cb8c6d1b1a01fc8f24db98bc20d54120918100ba04f409c85c701a602d43e788570b9a463a409c3a91025324e1aa82410bc215a4272805d00e6034c05a807f108e02822f0d0910bc131b618f91d496a7329c649849d18d91a5e2e38b7b16e612745b645e18bc20d548c0813d00e6171c1b78b5302f2212c6b68d9707ca363418f852b0d2e2ddc34f813b0dfe1aa446a85ef19ea05b4685803700c52d4e2f0813d00e602845a986050e0a1a746dc8d931b2e0f946c6831f0d2d36e61aa85e100e6028430287050c52180c38185eb16a60dbc09e91ab1b5b46046bb83e5172f181c37f86910c061c0c3539181243e478a5a9c36f0bc20d54120805d00e6028430187030bd62d4c6cb840b09ca139c6ca81ed03ba06743ec8d4c96a70dbc09e85c71a0a0fb41aa8241248117861f485e1109705e40bd8d928bc301cc050836f07ce0fa41aa8241230204f403986030c0a211c381870509ca17ac35386290ac2476c2b583fd080217846c991ab1aed17861d183e7108e13942b086070dfe1a441b780a9015a04f42f089d11b1a0c7c1d4835919ea127442549d1827a171c30682d3093a2dea2f0c3a307ce211c272856106de02a405683ed027a01cc6b685e10c1a0ea424e8cf11097264c13c8092908f181c37f86910c0a1c143149225241205146c64355a1220d522a6c54d01410d5609e835513a2363c06b884b0792211a425c35513a2212c50cc9391b25212e1aa89d11b1e035c09e817b16a6211e4aa8d971ab616642c885c709e61434423884b193e2dd465180b50a8e08fc6508d6d04da081450c4955848a25525a9c35513a2363c6ad813d00e616642c883df07c636342868d97063e13cc0508c9f1946181c2a386ff19421a442c1835b06ea36524e8c35513a20f245cb8941079212bc09e81390b8e0f6c8498db31fee0e64260823f1b36463c5a94b97972e0f641ed8dbc972f0f244a049d193a20d546d6817900e6250405086070dfe1a444d384b3088212bc6d984c11b722e5a6d6c13d0b3216442e380ad01660f841f483e51b4235846d1850d09e6327c5ba8ca30a560bc42a391f31796328413e821693a30d5409e85c713a225046d68d651ac235a42e680d716f6214c42b80b505a6462a6d6c17900e627444a080a1027a16642c885c70a1a36b42798847193e2dd465182d30b9a151c6bb9121194136b630287050c9604f403985c723c60b4c0cc84a716ed27461aa8dad02f201cc05086090dda1b2409e85990b2214344e88d651ad2489e2e684a919460d3c60349d182f201cc05086070dfe190405980ad027a171c91384f316ea328c16982f90b9a35dc4e881d2a44f05e403980a1016604f42e38dbd1b66478c1ef9235242b0b4c2948b769b5b02cc0bc835500e60f9c1f18da31b5e358418f80a10c0e1bfc3488d7521c60d6c6928373025636b26bac4e509da15842bf8db086ab0f346ba8d5b06aa04f490a84b3095e250422084b51b2e) (ReplayFast.packedGroup 6 0x5148538097013a04f40a5c5990b22264c4c8854f131d051689b81278e72176c08a84a500e6049c05086050e0a1a7430187030bee04f40a28d8f1b2e31b46c6807f21020f7c8818cf4828b1ce42ed8115094a01cc0938355028a460405086070dfe1a4430287050d3a192c314813d0b8e0b4c5bb8b7b0f9e053c0a5800f001a03740ac8207043a088410f884710a2129c5cb854f1b3a0d8422084b2894f344c67f8d5500a6129a428c5c7027a0b4c3e78b7b00e602a41f083df1b3a475c2e6808f1a26014c6aa48478b8e2dec5bb8589108e36ca39cc5db022a1294039812706aa05148c080a10c061c0c32a813d1af635b418b8311179a2f442a382668bb704542528073024e051405086050e0a192c314824f0bb61ce46c783e30ad2139427d91c71b291ce6127805d022a0d5409e80730b8e0b4c3e7814f0296003406e8159040e0874110821f10a20f8c9148569016a1ce427284fb0196473c67e48519a1e33e46a88d5d00a602a404745db849e46046b983e30ad2139427d91c71af10e3e2ed8d68828b04542528073028a028430386ff0c821814382864b0c52180c38185eb024e0d5409e8b79071e21441698d5b1b2e269e279839290a316442cc850d027a01cc2e38b7716f61f3c0a7814b16ea003406e81590a9e081c68991d3043a088402a8cff094f032c047438f8b2205142cc850d022a1294093813d00e6171c1c78d5b1ada365c03e84f3193e41cc65181930a8e086410e912a871f04f408a81450b22166428684a500e6028430486ed0d92181c37f8691071e35a46ab84a7134e489c6b244a7816647e21c7c13d06aa04540a28b790b22166428684a500e6028430386ff0c82180c3818655024e129c6509207014e27442c885990a1a04f4428813d06aa04545bc807301421814382869d0c061c0c2f591d3073236ac18f838e9943171c6bd90df09e62dd417c8ca2894f04f41aa8115028a2de42c885990a1a129403980a10c0a1c1434e81270b8e02b405983e107be32842538216994335ec6ce84f3236d2de62c885990a1a35842c48db310a313cc4288ca0828b04540a284a582f224e44254145828a1294093813d00e6171c05086050e0a18a43258b791ab60b4c3e7814f029600340ac8207043a088410f8cef223a351a5bcc6070dfe190430187030caa0f8c1c984e509da157c2b5857d04ce46846ca44a586aa045409e85c71b1e0b4c18b91a1168d0516093813d00e62de41f191fd1ada05e405084a50c0a0dd41b487051af235bc314869d0afa0e640a2856521ea029c1c7c38f074610525bcc127022a171c6b98d8f00fa092c10b8179094f08745bc412786aa04f409384a71ab3429c6ac80971b1216642c884f3131f14344c744a7a26e049e1aa8d7d02f201cc09380a10c0e1bfc34886050e0a1a7408a8d83027a36b48c08d6b094e0edc1b98d9d23d236126d6cd891b0636a41f089a6824f0d546be817900e6028430287050c520d546be8179022a360c09e807323fa35ac8c184a7029e0dcc06e80df1b0a34240938d1c822b0f3408a4d8b85a60b0c55b4299843a0a625bcc073027a46848334b638ae6173465449d18ad64684133411587da0d5409e85990b22362c2c48115214e02742868dad0d8235642798851a232327a08ac3ed06aa362c2c4811506de04f45bc918113a221440bc884b1b2e12cc25785731b5a110425a8ff490a3362c5bc9181027a0d541f6858913a204541b780730142180c30287030e0a1a9c34e8b631b2e35b42b98c6d10a20ff48f08d8c96c7362c5bc918100e6028430287050c52180c38186a70bd604f41aa83ed0b12274408a836f1b720b4c5b14db99af615cc65484010b9a12d42578d7696f30fb41aa8d8b0b1204f403985990b2214345bc80a102f2365c6d68d7c96f30dbc5bc4dad8ae61b026d4c5910b3214346be8d591b12361c6cfc5cd09e6328a6c5c11506de0fb41aa813d1aba362c128914112bd362e1aa83ed022a35746c58179109612cc2578441096a43da6c5c36f00e634160508b798c061c0c5b2c5eb00d1129e03983550142181438286290c061c0c2f58203027a460c89944a580e6028430386ff0c82181438286290c061c0c32a85eb027a355c6b68d2b00ca139400080030abe053c0e6856b05da099a08ac3ed06aa04f408a9181094a429c2c489d1094e05e44258d971ada0f942b98d8d0a563292253c13d06aa04548c084a5214e0fb42c489d106de01cc05086030c0a181c38187050dfe17ac3148691094e2d8c1698d970ae6149c6524b63827a01cc89949d18b8e460c6c48b7716f6211e2a38b78894f0fb42c48d6d1ad635ec2b98ca9194a17342a78d77244a0f946b844a58166171c1f484a70166171c18684a48c1b361c2258d1c894b0f9c1f480a9016602b41b7813d00e6129405086030c0a211c381870509ca17ac35386290ac2476c2b5840107fa0e8c3068da71b260ea41698cfb02960564048460d8c0e1bfc348836f027a27446c6831f1b160d62252c3e707d204548c080b306de04f40398d6d0c1a35da08ac3ed06aa04f42cc8591094a1624286811502f2365c3608573222e35f2360cca9194a153c65041158166171c1868355094a04541018073014216442cc850d07da16241b78b630d8235946ad8d6907ca0b4c83d9131171d2d8e101813d0d82356c5cb8d688d83)) (q (ReplayFast.packedGroup 6 0x36410d83550172204c5b6852b214633da409c5910b3214346bb890910252de61e480b3015a04540a985c71a8a34c469d914b00ee0ffc10d8ceb032602e48964355879204540a985db00ea028430386ff0c3e27442958d5f06aa348a4e8cd2d06aa35a22edc3c9016602b42ed8d571a3601dc16180a1219242c22fbc36f01820f2405980ad024e176c6868075006e4162293c59104a6149c04580b10b8e02b40ab802b0b3202cc0f1822b8a0607b488a408b8b8e02cc05681570056086c06c9069022a054c04583e504560fee0be8d2d1a460e3e2958d1a845703041e4811502a608ac48480750142181c37f861f071e13cc69683558586045a115c5910b32143406083c9016602b40938dab1abe176c691819900ea0d52045d0690b22166428685c7016602b40ab802b04360364016908702b20dbc06083ed079204540a9859b02960fac22f839f0746154c11591f500ea028430187030bee1a9c1fe83fb096a1a5c102808b13a215145b6d0a319fd2746651849d18d5154e08a814b0b2216642868dbd1aee3594694807509e606641aac2c30aa62ce2115c36f018204540a98355121201d405086030c0e1c0c37f86a70d220fec88884971a5a08ac6b44909a23e35ea1aac5910b321434060881300ea0d52409cd7b1aae346c39cc5cd05862ce2293c11502a6351439c91810a4e34ca39cc1151a8a0dbc06083c902a616642c8850d1a6213cc39c914b07ca35041c68cec8e7304541ff910919d50e3608a8d451a6213cc2c885990a1a03041f683c902960fac6a085cd10fa0d5605086030c0e1c0c37f86a70d2235fa129c1150b8e09143608acd04a634dc6c7807b02ae00841c3811513aa34dc8ad83c907ce0fa46c68d93063e2422129c6c1048a04542e3825316f2094c1aa86c1022a0e344aa8940871b172403d807900fe33ac1e188131a75094e1aa86c1159a04542c885c70b3602b41e483e707d2052c1298d3d1926368c834815700ee0e346924253822a0fa40a583e7079202b41aa86c1159a09142c885c70b36094c2ed8d3b1b4e01d483481571a460e3622f80d9089631c45b682f904b5094e129811507d2052c1e480b1015a1b0456682450b8e0e340ab802b03c61394093438d80ee0dbc08a83e902960f2405480ad0d822b34122813d024e02841d183a5075213943018d3919d615843818051012617ac13c827d22c60192129c11507d2052c1f383c9015a1b0456682450b8e094c6af85db1a76369c03a873884a704541f4814b07920e34834831f00ee0dbc3608acd048a049c05084e50c0e158437f857f0d22094c1ac438d822a0fa40a583c90d822b341228d31024e139427685610afe350a1aac6c1159a091408a85c706aa34dc6c7807b02ae00841c3811513aa34dc8ad815307920f9c1f48d8d071a364a1aac6c1159a091408a85c713a20d545bccd3d16eb01ec0ab8021070d1786122838686ab09143608acd13a215942b5856909ca178403a8115079a0dbc4a08cc5029602841aa86030c0e1c0c37f86a70d2248641fe8d411b4e0e8c03d839c959b045405c80c119f2428c69e49d1822a0fa40a583e7079202b42f080750d8209142e380a10c0e1bfc30f8acd1a7a324c834815713a23492566c1150b8e0d5469d8da720d2055c69189d181b2263e2258118927b04541f4814b07ce0f2405685c706aa34ec6d38d5f0e7341a40ab8d2301b20b0c8e145e18d82091408a87390bc246046b98d33079a01ec49e895581a648b249ec1151a6641a468d85c700f6055c0728d07006e054c1f383e90bb635dc1c6c38d12130dbc225885180c60d64423d0830bd51b061f18954876f04542e38d371ada01ec1db45e192821ce41228115015a0f9c1f485e10bb6052c3604739817203048ff46c180ee0f2412281150142181c37f869106aa34f46498d7520d2438c69245e1822a171c69883b71aad176e08a85c71a7635c41dbd0f102ad0d5608a8153071204f20a5c17d030234a48348d40827b01dc1b781270142139430185610e0615ac90e412780ee179c9124115827a045405b80bf0182049c0a592231b0601e46ac825107c624220a5d091024f045406080bf027a052c2f0812724420edc6c341278bc204f408a80bf017203040a585db0b32164409382411fee0d546cb8d8d0a5626440f68d950a06139c64f43558bc20b4c09e81270b8e16441aa41278bc204f408a80bf017203040a585db024e33d46cb90811b1a14ac34ecd5b1b2e16642c8850d09e6327a093c13d0bc20b4c0a585c716f62ddc2cc85910a1a2dd42a781271ad1178609e8115017e03040a585e1244648846b5807922aa36a22f0c13d022a02fc05c80c10296176c2cc8591239a486c4d285e1230209046bb8ff70b9a264c0f68d790a06139c8db45e1822a02e46cc80c12436052c8e6813d022a02fc05c80c10296176c2cc85910a1a13cc64f8ca3180a151c2e6837522161b022edc5990b22171c6c18d8f1b6647fc1698b9716ee2dec6d7852b0a9e368c5ba83e50bc214320a5c14b07c6255408a80bf027a129c6be414b822a030405c80bf027a16442e38d831b1e47fc169814b06ab458449e414b9b1e171c6b0812785762ada08ac13d06aa0454093809d214e025c0a54127a26e045609381150bb60f6450c45db827a0d54253c317094b46845664145a40a46fa093c355024e) (ReplayFast.packedGroup 6 0x94e1aa81151a8a34d4698912507b602fc8de82531ac60c8469c83691a5644141c6c009039d094e08a8d4507b6449469885910b3214341ef83e504a634f41c6884886ab04541f392051ac600b419090511a7234d469890b71a6600ec1b480bf00ca17ac38186030c7a02841c983cd09ca13b469e855f0afa350a09ec13d045604540a983552302149c834893d07f6149c2e3807b02ae039484985db0aa635c46868075006e028430187030bd6018c1b78da5190e12ba2a9d0690b22166c4af80770142180c38185eb022a054c2e3807b02ae0394843815907c2321c2a986a90a562db22edc5270b8e01ec0ab80d920d2424c08a81530bb601dc05086070dfe187c1c785e50a5647dc08c45e5931e35da1c7c38f1a59176e6b88d231b4e01d422583968a9b36046b5852b1b110d5609e822b022a2dd48348355029627440458c8686ab08ac09e8b750b8e01ec0ab80d900561644834893d0b360d544af813d04562dd403d9069127a171c0ab802b01b20d5484988350142181c37f861f0bca04f41158b7520d220d42e3807b02ae036449e90930bb618848ac821d0a9920d62cd859108be166428680771b56348c6d39131089620d22a6c5910b3214346769067225613cc88682ed0a9918866c091991a3a183403b825a8bb72dd403d9069127a171c0ab802b01b20d5484985db1026188403a908a86ab171c059821b06a92dd62c885990a1a424c08a8d451a6a34ec69884f316ea052c7f585891a7a2e3c2b982fb198d2dd62798077022a34d405f8acd85761532129c07d022a171c059821b032641cc0e7814b220a0dbc64341899a6614a40a9413d827a08ac2e3825300f6055c01081891aba093c8164189827a094c83489d1045624f40c4824b0bb6357c8ee8d2293a304542c8859b0296257e2598b79095d24f685192228bb70c7c1e980770b8e01ec0ab80d920d2028430186050c0e1c0c38286ff0bd6176430f86410a12176c2f2cd190bca04622edc5c700f6055c07280d920d2066400980371a020b0c44c45098b8e01ec0ab80e52142341a0c4c5c700f6055c010802b210e41a42cc85910ad215948a080b50436139428480b70afa176c0c484ae8bb704542c8859b0296117c2ed8d5f1a46369c22582c3124d176e03b83d3024e35cc8dd8d6084a704f411581151a6a34ec03b82531aba093c2b484e509f6350c8e78feb0295094e18f83d30456045469a80bf1a62094c1258d330332176c257893d098634fa49ec4af096a12cc220811506e60d645ad85f79fd634f22edc1151a62094c1258d3303320f4c03b80bf02a6171c0a58d410142485c83986030c0e350c27287030dfe157c32a86a70c8215ac2be826304ce073469e820505e60dbc1fe838916f5094e18f811502a616642c885690aca4504284857d1a7a0dbc900838912bd04f611585c7016602b412981570056086c072811507d2052c1f180b1027a078c27284fb0bee36c46b98da31b0601d48e74553959a341c6b9803723bd04f62e380b3015a08ac12981570056086c07280d920d204541f4814b07c62b341e485db00ea028430187030bd6154c09e90a11a19154e56690a11a1d04f618f83c9045604541f4814b07c62b342e380b3015a094c0ab802b043641a406c80e50bb601d405086070dfe1a442c8859b08be421c0a9836f0bee24f409e835909ca468425283a90c1a42fc10290a303161a5c67d4253822a0fa40a583e3159a0f2405480b3015a34d469d8d3d00ee04f409383a3074a0ea42728d3919d60144049821d062242fa115c11502a6171c129822b1a6e27546cb807b02ae456c016855300ea14ac6c683a107920f7c1f28acd1b1e364c1b7817f20b1154e11583b7047e35b2115c2530b9208ac2a9918104822dd464f852707da01fc1ce83a123de48b243ed0a319e1188608a814b0b8e01ec0ab80d920d235ec6de89d100ea0f6431086ed0c123314050455384a608ac08a85530966110443e807f073a0e841d1802d06320c848288d391a8a449401d836907b60d8434687030d160cf408a853102a521f611585530966110425782530b22166c43e906916f3130c22d487da12604546a28d311a76149c279831f22fe0d846978695032a1b2c32281ce8aa7164412985990a1a08ac08a814b0aa601fc1d0802d06320c848288d391a8a3504892836907b617341ad887d0d221bfc30380a101722b348408cea8aa7164412985990a1a08ac08a81530b36424c2a98b7920d22dd422f823f102601d4676852b2262369c69185cd18d533b62e3807b02ae03648348115029634b48fb8d690586096c662c0b916d92de62c885990a1a045469e8d451a62350429380d70b9a13cc03e823f10f602d22a9c253212604540a5822b02a6171c0608b7900f641a40ab8b7501b208fc409855300ea028430386ff0d22187c6dd89d1089642e25bcc0c1212604546a28d311a7613cc0934b758b8e2dd2293c11523b108ae2938b79016602c41299181193e171c05681570056078c2cc85910455328603a825a993f04540a98d3d1a8a3fdc8a54b798a4e2de4643c0b3015a04540a985c707c236841f28d3d1b46055c295802b043635ca5bcc59104a616642868527016604542cd8b791fee36cc69e8d611b5e13cc83485cd1a4a117c635c44b190d2de608a814b04a602cc05681530b8e2de483481570056))) (q (q (ReplayFast.packedGroup 6 0x22c2e485910b361b041e1827f07d20fec6a08d371a7633446988d3d19d6149c1d48d1508be0b0c2258aec87f7045413f83e90b920ffc36083c30b8e01f411f821b0406022c2c8859b07f6336c6c68d8f134a364c29383a908fa347c22f844b183d09fe2e3807d047e086c011827f0ac90fee03983fb0d82045403e823f0b8e085c10e821b07fe45fc10190bb237e154c29385e51abe348c6d18cf71b4e0b0c06f85f7889602f412d45e5a1762504054807307fe1b042e3807d047e086c0c980230036085c10e917f0bca037c2fb847d0c2f229425245f79b5e354c67d85dd863e00fc1d480bd0112004c2ee85fa8bcb17241e185c723ce349467485db87522d7c61482f915dd154e045850919b9149e01580230b22166c090812d08a914260458cdf19a6332c01f83a9017a444c04441158b3216442e3811507f647640bc8d8d1ab635b46cb852b0a1a1a74279814317190fee1fd8d372176052a1fdd0bb10950ede15d85d6827b11f48f382c31ac90456284813d0b2204542cc850d076e36346ad8d971a3e13cc29590ea876f164409e85990a1a14248ec81150b8e0b4c1db8d5f1a4636ac89882c315790ede284813d23b204541db852707c20fea293c5910b36257a1fdc2d307f6171c2a98527156d154e2c885990a1a154c2ebc2bd1a31154e2e382c31a5a0e3c33f4527815202c42c885990a1a17242e38abf157a14ac1c48d69156213b41e18dbf008a07dc03643fb8116171c66a8ccf16b233921dbc2d30b22166c22f83fb08fa0edc6de4509827a04546b68d711aae346c1618d7b0b321644286890904a7149459a413d827a06260c48d3a827b045409e85910b3642ec22f82530a1236346ad8d931a3e112c23e82bf161514262cd85912176117c2e382d307f6479c2848d5f1b4e0b0c2258ab487f712940c783fa8a13166c2c8845f0b8e479c23e8d6505862ad422381351b690fee2e38ab70d2e35941618d2884a7022c2e38cd5199e336c8a48d8a827b35b46b88d571a360b0c68d85910b3642ec22f8d77089611f45854115822a04f48ec812904a50fe615d8d68876f14ac56143a183ee0e762c1852284a7022c2cc85910b8e335466d8cdd19ca0b4c29589e0827b2504045813d0252334209ec3e90116094c09e812919c5094e045812919b908ae137867c827b0f2408a90b704561c14302868f014204a423e83e907921b0404585c90b8e336c66f82d3063e2dec09e8b730256133a09ec49d027908ae094864b0116335466d819905a614a4106413d87f20d6208ac08b0252335a04bc207001a06640a78d5f08fa3592045c08b214e025a04ec3e91ab9025e04585c7045601fc04b8157005a445c1d04097811604542e38097210a34ca04bc13d022a34c41158253013e026404581530b3216441db809d012e143489290a9120a0e4c84a910521020dbc69e422b8116171c115807b02ae00ac87285c7045601ec0ab8019005604f4045811502a60edc04e80970a9a428c84a89031a4206fc153839d0a56088467b439d8b8e01ec0ab80d9210e056486182530132341c284803722710d5637686168457022c2e390850116171c115425381160d54853825286ab0fec045425384a601fc2e3835502ae00b41d080b307390d56129813d011604542cc85911a6234d41aa809d012e14341ed84f3237a1d4487742538116429c045825307f70fec848893c87f702fc045811522ad094e129808b076e0f6c04e43b7a26e022a129c08b073a0924129807500ee35c2129c11502a604f40458253073a0924128854d013a454405086030e0617ac284852b0bae357a1ced0790115094e09e81151a6a34ec12983d5079617dc6a04253822a34ec03b808b0b8e43bc115d1430a4d04f6848808b822a171c115808b1a6e35f44ea807b20d2055c49e802d01b204f46c683a1073e02cc1e483e707be0f941d183b71b2e364c03a817f0d4e028209ec077022a022c4ea8d370b8e01ec0ab80e51a16421c0ac822b127a456c85085ed0e0a17e409e817f1b2624e48518cf50752021a09ec22b011604544ea8d370b8e01ec0ab80e51a1624f485085eb0e06186c301807701b2028408c83c907aa11042598d92811708ac08a813d00fe022c8c0825307f6026404f814b07ca12cc2578d63073a2744220831906420e8c834844f1a6a35146cd84c506b234f43468ff30c410fee03f85910b8e166c2a983fb210e055c49e802d01b203941d0839f07920f7c1f283a308be176c2f286a7014201d4038887c8d4f180c30387030dfe1a9c30f86211a4a263c6d7462186de18362b983fc8bcb35ec6898db300ea00dc83145db82b204540a98d871a3a18346848d6b1b12360c2e691c9006e01d41b7820522fa28540468cf287f7045469a8d15216e351405f83db0142180c303860b0e061bfc36586a70d221bbc1fd8d6306320c8469c836906b2110422584b31a81154e08a90691a6a42dc6a280bf07b6028430186070c161c0c37f86cb0bd61a9c34886ef07f6358c19091d11a710fee08a8d4507b634d405f83df07ca34f42c48d4117062d8a129c05d07ce093c9078d5c811704f408a808b0132027c0a583e50966358c4e8844106320c84834844f1a72366c01d8850811708ac09e835500fe16442e3859b04a641a40ab802d0742022c1ef83e51a4a35846d98daf08be0b0c2e6844b162d) (ReplayFast.packedGroup 6 0x13ec6a68237228a087c4808d92840f022c66d829903d6017406691810742422411d409d8046164410381c90139081e1e582d304fe008c8c085c7013a0fe409483c1079e0fec103838b1a450fee2e38d2d06220af455643c1849e017425281e109f645141e0438ba34e0e2a1e0c5c70782247a1fcc27f062d02761e582d304fe008c8c0808b0b8e33641fc8317013a0c445a3409d81164524803809c87f3022c66c8cdd19ca14747f5858907f50f2e04580232302335c2c8814c84ff008c02e827f230205e41e583f903d60a641d0823b008a45a21d0c1eb01a6090402e82890742006c88a43f985a6460404585990b22171c66e8ce50a3a14ac7f583f903da161428190fe87f3022c672852b0b8e250a1e5c0232302022c2ce85c719ae0a646a481291a3604bc06f91a522f20ac4683861b00820ab43818a33147a184409f80fa874307ac069824100ba44540f0802907421574916427f84fe008a1e0c2bd23cd0a660f5917484ff415c12084fb1a9507260f785be827b1a841064023822a008c69b8d3b1a6a04f47f581c91a8a162418b8298839334d47f58d3d01860f2c69883e9095e12cc25a84c3088234fc18f836b21660d641258b5b033234ca09ec0231a6234ec03b81151a6e34d46a0813d1a8a173418b831104fd04f66a0808b19a234d46988d370b22166c09e8317094e0c4415d8ad9094612645658acf099a04a422c413d9a8234dc0a58d351a7a04f430386ff0c820c5c6988d3706220aec3cf86a31132092c6994023804616440458cdb029b04d42e04145849615a2011c073022a022c0bc8023028a3fac0a68cdd1b0236ac6d183d10186028430386ff0c3e04a469183c122f105360118115028a3fac0a681c885330c441fc8573053235821fcc5c716a22fac17c8ad68533292c2a3827f85762b620a6c317029a149438a425384a60bc457d42078b8e0b4c13f41c982f201cc2e38d891ad236cc1e580c30142181430387050dfe18a43258641040e01f41fc831103920a640e6420781163394066817900e635ec8c78199040e08741108cff221e453c0ac85531a250ffe59b854f22690fee04585c719ae337c169852b1a05051601181150a1205146c08dab1b4e17341e0831115b105162848023022a05141ff83fa8a3b022c66b9149172e338a284c115062d0ffe188814c879f171c2a69183169d05362928a4a828b14246de409780fa171c0a68216804704540bc80730b8e025c101807d0496085c10d821d0046067c11e80c7028a02d41ff83e31b020f3c6d143ff822a025c03e824b0b8e085c10d819f047a031c011821d040605e40398145016a0fa41fd84a708fa324c1e7c0c30622419a1d0c51d00d9025e08a85c7012e36046b882d3062e0f041c5c311155904f606183cf0141025e08a83a11fd60ffc304838b0a4e129c30482d301aa3fac0bc847d012e1c1433d83111fd605e48d781290279025e03986290c96175c04b45279fd604540459149094d0e2e169811502f201cc2e382390a4e088405d89db13be11f41c58d65014206648c946099fd60fea1ffcfeb07fd177630480a087f714246c343a1822a16441d083fb07d241b21fdc5091ac90e8608a83a107f60fa483745db879641721fdc17907f60ffc16981990a1236bc1e580cd00e6361c06180a10c0a1c14314864b040e175e10e910f229e0564688855381ba051a1ffc5091aed0fee2e485c704720f0c1fd82d30a4e0ffc6c18daf044211f44ed452799f6142623e84a687ff171c1d489d916be088423e8d8687f7171c6788d771ae611f42ed43a182f201cc0458cd519be335c66c80c307960b4c0cc80a10c0a1c14314864b040e0874110821f1996334c03c804f229e031c666808f01ba05640a3427f8a562d3a129c5c7157e2adc1c48ab0822b045403e85c7047e086c011808b04a6334406780b504fe35146988d3b1a6e0ffc2e485990b22143427983a11a2a0b0c1fd8b39078617341f08d408743164413f85990a1a094c6a28d311a7634dc2e3811500fa08fc10d802307fe1724293862107860aec2844253822a080c12989a522fe353401f8d5b04fe459c6cb8d8d00e6171c03e823f0436064c18f84f30742347c06f81770026176438286050d1e028487180bd14310e86045812919b5094e0bc807304fe171c08a807d047e086c01183ff0b9216642c8850d0aa6094c31083c30742357c6918dab22620b0c59a853315e90e862e483ff078601f411f85c7042e087410d85910b3214340c98203074214242eb85c907860b0c6928ce907522d8427982f91871142610183fb09e636642848d6087f70fec58e450987522bdc2a78afa87f72cd41c48af4874301cc6968db3239a46a406f85dc84a7164403981790aa609fc2cc850d04a6357c6918dab22621ce46d342538b8e045403e823f0436008c8bf83ff042e087413f807302f20fec06785910b32143405a83eb0742154c00d8253027a185a129c5910b3214341298d691aca359c23e84e71639094e2cd859108be094c58e8b0b09e647da129c47d1b7a13cc12943fba126022c66e85090c420fea2a9c27f2126171c08a807d047e086c0118217043a0ffc8bf85270c4204a42a9462181ae17961f080b48a4f09fc2e3811500fa08fc10d852707f716442cc850d0116335467291491b3e338a13fc5c7022a01f411f821b07fe)) (q (ReplayFast.packedGroup 6 0x37c0bb86150c3e03ec162917882af055c13f83cb1ed10f3e80c820887973ca40918eaf1f1e06640398fa10252385405f90a10bd61c0c32491c484ff055c1e785050aa60f2c7918e7902463a7c0ad8e07017e05e40398037214217ac2f685ef0e061c1437f86030bf21964050808707de09fc13343ef87460f242b583ef07823e5a1e5c12300ea0f2c74a8f1d1bd2399c0cc82210412193437f85ef0a110f2e03a812302f20b4c29283ca8abb374c0ad8dca879701d47398e97044203740ad820b0796051a282c5050aa73c947b18f8b0a9b01cc169852583321492282c3cf02ae14147038f5b017e01e4063812304fe3a7c15d90a10bd617bc38186ff0c7a19640e6825f032a087479f804f011e149e0b885ca8a4b083428ec64d0dfe1472282c075079e055c28281990246147437f864d041a0b4c6f48e952372142228ec6411b6d142605f90a08a0b031c03a83cf02ae37ec78e80bf02f20b4c0918e97006e037403085eb0e06189c324814702b20ffa1e7c12902ad08ae15d822a84af01d40bc82d3079e051a0abc15704ae3da47948f8f094b3bdc166c0df02ee0b3222cc64d0dfe190415f8898859b0afc137d0f31131095e12b8f251ec63e2c1378eec84af095c25284590599129e05d8195007e0d460e686450d96182c2f186230142004c1a8811e88b301d40cc84a708b23b3a253c19900ea0b0c253826f8586066403a82d304dd129e733822115a912967ad8f1d1db639cc03a817905a6037c110820b0ca21b2c317814702b612860978e9684af095c25082cd9e463ba416183890c361c0c333827f059912862508ecf02fa0b0c0cc8075018a226432286410d961bfc311864d022e082406d821d20be3a52250c19900ea1166169820d0c9a1bfc32083fb831222621c4c179058645e212bcf5b1e3a3b6c0bc838901863ddc09a8f7907f63b6c06f82d300ea031410583ff04ae05640c4868087f7037c32686ff0c3e04642208445230e3dea1c4cedb01be3d6c169838902b2062418886808713031488783ff043a192c38286570622097a0abc15707123ca20abc1571ec63d6c6fd8f1d1db606241fd43ff80ea01e4106820b032e087488d8f3c87f705e405f82d322f2186c38185eb00ea4364365865123f608321fcc4a30942467c18141578312055a1dbc4cd0831055e1db8de91e4a055c76743b780e60edc169819904df0834137864c876f3e2c0bc83b6879f08341e5d16b0c590f0606a8414876f3ba4703838f817e468a115c179045646ba1c4cf691f42385477b80bf058f05dc14cc2bf234509fe1888f8a840f2c7c0c4c2bb057a3b6a0abc0bf02fa468a0a6c6830d49052e38186268047022c2e38023027241a40a5831702a6053466e8d8d1b02348c8d3805906222ab40ab91811ae208140c48239046e0114062909e82af008c834814b062e171c0a68d23234e36046c68311155a05f40458cdd0272054c03d8d5f04fe428c843815719ee058c06c80bb1a1a081c1638d711a9e025c0fa824b217a36aa103c899040a42320a6c0230272054c0a5807b0116171c03b90a3210e055c0ac8163005600840a689d519b635f467a8d0b019a02ec01e8207230235b429582211b2e021412783d30bf602d40f186ff07d2139434890e31b25081e01190a3029a33d484381631a1600f409c89d5029635f40458cdb0b8e01ec0ab802b02b201dc2c885991ab60afc10382991ada456410d916f049607d46cb85870a0a36542b883ff167d0a6605d889904424592103c14d004604e44ea82bf0116336c2e3807b02ae00648518153040e24a41c489228313171c4e089bf05e2275a0a6c0230b22052c0a6818884ff0afc49042078b923fb41e1418980ee421c0b18159214641a40458cd9199e349c6658ccd02fa00f40c480850bf21c1430285db0142337c1ea8feb19c50626045821d0442456466b414b804641a409c807b0116171c0c49181040e19bc0f281eb19b633746678cd719a605f429582bd2146034c672908702ae052c0b180d9061e0b1c666420783120174011807b0b8e055c0159114839301ec3104189804604e403d808b0b3a171c851908702ae058c015829904fe06244ea8cdb1ab633d46858d6d03e2184c1598d4d22de0afc1c7418980f6171c0ab802b05320364843816301a6428c09c815320d217242c8859b03120edc0f8916f2246052c0e48feb026a116421d881307420f141038dab1a4633dc6a78da7044a17348a343a1805a00641a441c9876e07221c7c2ad135d0a662e3916c84ff008c851813902a6172413f89d51b1a356c67a8d6d0a56365c36082bf1b1e0f0c1d4892284ff171c03d81570032008484380d3214604e40a9906900da06220e4c5c90786081c6b88dab1a46368c67b807502fa045c1e880bd2199052e2e3807b02ae0364010813902a641a42e482450d8202d41e183c907d2052c0e48d711a46368c67b8da700ea17da0e4c1c9094906260c184a50116172466a8cdd199e335c16183890a56062467286c10785094e02c806c840f12941c7838903120b0c6ab852b1ad107261c4818984a62b1a04ec0491ff5008e01191810312008c0458591013a336c0e4809d0046081c6be91811ada36340458cdb025209fc6cb852b0532353411b838b843e241a14cc08b19b6033402e90d484ff35f48c08d6d00ba093c0ed81e1033a) (q (ReplayFast.packedGroup 6 0x1b40218e67033205c48a7821d0246082422c8ece82e3010c733806d0c9e37a43658f17009e031c0cc8e950a1217ac8308209043a023c0b88d3b0b95193e37e8045018e34ec0cc82bf113218fc863864f04111bf60948ece82e705cc2e546fb857e181237cc29505a91bd6247843a80db3c740368f5a877b032c0b983bd01211bce01783468de3112c08f46ed816a09447d646e98cd64872369c64b0b1d1b2612885668d8b066483086c1841a09761688304844702fc2848061006a3942021c25d008602fc03681990446048c3778221006a1b222fbc1231cc1088e021822300d90976021806d018e02fc04581990446453c0b68123026208743628209061e19344548069059a3c2c369837f06ad088e0cc82cd04ba17ac830822304110976284825d02563a4a12ec0bf0a1201a41b98ebe808701b402180bb04ba372c292c1290ddd0fbe0918e5084bb010c05b806d0bee0fbc292804f04ba193e10e8527011d09760ab806d0bee14940618e2907de026405b81990412193c86390ab0cae0b346ef81231ba6037412e8261061e1b4c0ac814705a20c1a12ec0c31c52026405b856b04ba1b040ac81850306051c16883050166105c04689e88d83013c1f786bd0121149636085251ba51b063608dee8bef030c05b806d02521ba40b885f68dd304a41ab8045012217fe1de85f686af0b34784404380da010c0cc80750dda372c1109107041219348c890cb0bfe1ba40918ddf02ee037c08c83571a2d1ba66e5855d0dd2374a376c12f02521bbc11086ec8ddf0b3473046ed833208248c885ff059a3a4c730803d02b60212374c03d0109010e0368043025e149609182cd1bbd0f3e8688208808701b406380431ba61b046f7804f079e087404781710dd10f3e3608def07de066403a83cf061e149c02783ef018e1492374c3ef0b951b8e128830a808701b4021821d225205c409485f7859a348c2e54577913241f43024043818e055c036819900ea08241e7864d218e185486e8657039a098c37182bf058a1ba406e86c101f6010c2bb81291da617dc78045778aee04a478646e982523a4a371c19900ea0f3c1879053008a031c0ac85248dbb031412946db85a20c3c18246c580ea097c1e7865900061b1236cc19700721b2234ec21d02b244a2044c075043e065c1e7406d80da39cc05d822101123a5c0ad803d0d3a02142fd88a90db201846fd46d99ce63a5c01e80bb02b602142fd90cb0c2a037409480fb1db60b1430240899ce602ec110812f1bf600d403085ed0be644bc32e80890a72098a36ac0a706151b4e7f88190864b0c9419185a48a0b3dfc1ee83d11ef63fac7bb406d80da37ec05f80c70d963cf402786d31d2e05b40488505026201840348f7900760dfc7b983bb1eed1b4e79e80bf1abe00dc03085270a0b17cc32e804f018e357c0478091043a097c18785048d9702fc01c821f032e1b26104864d0d8b22a4030406d9abe04bc74b86c11e7a04a476d806d01863ddc09a85e30b891b0610f80410d691af61de85ca8d6b065c1568209035e18e432641578046055a356c15b0d451aa632284b88d4f099c29d825e8d4b3fc420c46a381ba095a350d0e706b50bf6327919d05f90fe60c083f88d3b01c4869469b80ea454a34bc077239d049e1e9812688bb042c22e469180ea45da346c07718d912a61ee84a88d130f5487146838a1e4072340c5c7203d19fe06981908cfb0f34904467b80e248f233bc08b1fdd051e0398146811301c4044420980ea08220a4c0730291053e039814e810b01c4042439180ee0e42043c071010d083603a820c872b01dc1ca420b80ea082a337c7010df118ce38386328cdb1bfc36d46698dfe19a231cc6ff0c71185637f86148cd71c0c8e045d58e061752332c7030dd11946381869a81c31a24070464b8d1219da324c6890cc918d634486348c8b1b5436946418daa1b1231ec6d50d6918ee37986e28c6f1bcc36c45d98e161762317c6830de118b634186ac8c531b2c37746278d961b7230fc6cb0cd9186e365863a8c2f1bb436446138dda1af2307c6ed0cd5004e38280128c171c1431b458f8dfa163a304c6fb0b1d176637a858e81c3183c07040138bb2004a2eac5d50025181e169817905f9181606f90a48c07017488a45f98b6e41222fbc0571ff117be06a9002812701e404941db80ba076a1cdc07f07350e7e03f839e83c701740f141df80ba077a0eec05d03b9078602e81e0843701f410d421580fa085210bc07d042d086603e821885c7171c171412180b60482048c0790121023e03c808e812b01e404a42e98b8e0ba2172c5c705c90b862e382e082a301ec0a8415580f605522dec5b50b79178e06890d68bb701747f045d7811633922e4c08b19c5154e0458ce087df022c66e427f8116333a050c08b19b501b60ab8f1d018a3d6c036821d0a4e443a036c045018a01e40bb8f6300ea01b4187855302b206141f782090416000c168827f060a1bfc05982510c0e19647bf80a104c60f442b584191eed0fbe02c864d0c961bfc382827f0cae01041318f3d07de3fe47be4553808a0314292c079012214167f3819080db04d47bc8045018a016403c80df02ee3d8c03a83cf04be419c0cb865907923cf437f80b500da07d430f825102323dfc22290c11ef63ddc2c3900287df15c42bd8f7f1eee0f2e128913e84ff) (ReplayFast.packedGroup 6 0xd403085eb213a19ac1c9835102463aba1a6c07506990d4e021808302ae0fe4119819900ea453c75780dd006e01842f5909d0cd617541a9839287f3066403a82d3041a0d3632690c7115243748c28069069a0e4a1a8c0dd06a61752197c199058e3bdc169832f041a056432688a923620184769803522ba3982119c21d04661b647a34157808618740ab42cd891a172a12bc2cd1da508ae0cc80751a2e464436041578086034c04181571e5237a4115825706a21bf2165c6430c1e0b2a1a8c2bb02da3a540be826f81b609ba115c22b04af399c37e82c302fa095c17ec12f1d29095e0cc8075007a036c1a8422b833244a410e822a82af020c0ab81990102095c70a86ad232e0fe212bc25705f90fee122857f05110206040819902b60f7470a855d05a6083432690cb0712048c6ef43dd84ae04bc757425783320b4c106864d21ba04a41fd415782ae020c0cc83dd1c2a095c8cb80dd07f3377c0918dd287bb020c2a682fd859a04a477b4207a19604a4103427185a61474106422b8a3a08220abc15702b2020c0cc8075045638546e582d302f201e4106864d218e432c8c283890792377c12ec05b016908ae041819904563a14169820d0c9a432c1c481291cc108ae0cc9129043a082432690cb21ba04a41fd82078df63bda0abc1590106010c122819900ea08ac0c88157098a081c70a8e2f1c5a0b4c0bc83dd0279081e02182450322131403a812908063a147478e8d1cc20b4c0c4820707ba0fe413841578086091403a82fd04ba100c70a81571c5d100e894804504d2094a17ecfb91c520b4c094818905ca2afa115c199061e09ac1158e8505a605e415d82fd041908ae894822b1c29097603a8e851d1e055e169817907a204f2041c0430c3a020a0a5c14b04b9024e05c803500c1020e0ab8dfb1eb63da40498e730172020c1978f1c81073c747ad81571bf6024c73980b9006a010c03080d302b63a5c0ac8f6902f20b4c05c80730bd617d483086790cd618b4106820b032e08740418f3d0a0a181c142828b03e615ac7be84031eee16047bf83dd1ef613140c844038702100c25a81908c0f0c3c30381230311141612285048c2b123c2e5432f865e17ac03080010006095a197c2d3029641840a3800d0419024e02181571eb63c7434d80930c7103ee293915c812703246fd832f02da3a5c06e803704ae051c0c981970c563cf44548615009e08cc030806701f6024c06082a71eee06fc1dd81f31ee60dec7be414785a605e40a3469b8086055c7ad8f1d02b20cbc31ccf690c3b090c1ffc31506150cbe6fd915d1e7a00e40648d5f05a60ffc32688a900c2019c0608f77065e3a5c1dec04d07790cbe1ff864d0c7200e40cb80dd055a1ad434d81b3043a0cbc04780511ee5097612e8146877b0ef42e544a184861882111c045019e45741198fe90125055e0218f5b02ae1284739812f1d2e187401e82228c9f15fc2e2461d813a3cf2250c3150486357c0978e9709423cf40f8915e8943010435a8333843a149c89441579eb63c740218f6905a6055c73983331e7a07c4094818905ca247a199c1970d5a12820abcf1d1ed205e47ad82d3008604a40978edb03123a5c06f811702ae187479e909722ba05640a34157832e037402082570d3a1ad2021c0431e4a3d8c0ab83330c9e383a353c0e30241193e7c582cd1dda193c05b809b018202e47d48e8100f213ac7d684f3220e0e4c323862f0a761552327c19900e6193c740803500c217ac2f69061225e283c104822502463d0c75280dd02b6175407e8087063210ac1d183311f4a0d1602b83448c9f016c0cc8079018e193c3538fab01fe13cc7d646a7818e01e4039817b0d4e0f241ee86ec8d4f461433590c70bd60824030821d006e453c752464fa20e0e4c10e9075229e17cc8508ea489d7016c1e544a78092094a199c0431f163d8c79282cd02523bb2111c2250d69066e02082ad01f50526192834880db1974353404380da010c7918149018602fc7cb8e07044605c4302819b0c4641d40e681951e7e178c2768f9a829301b40218f2302920ccc73c8e07006a01842f6912f058e3ba40918e9f02b61166043854101090cce021806d1e46052470382c71dd2016c0ab8079018e116404f817b1f3203fc7ce81231d3e14242f5866509e615542b98feb1f2d03fe128900a802701cc019804d009e01440308e9f1e7e3e4c2f680dd032a0ab4507860b002603fc19981b288b3031c03c82c71dd2016c03981231d3e14242f5866b079202d412883db1f3905260218f2308b239e4253864f0291129e019804700923a7c79f80dd02b608a415682d5810a03ec30a85fa8293010c22c8e7900da3c8c039815705d604a40978ee91d3e037c15f860502b600f40a484a70c3a188c79f912f141e41d404280fb039a08741538193037d066e15f860520fa07420a4c03d02b6037403982bf0c0a129c30e86231e7e283c84b907503ea03ec07e8149028e07340e88f9b0556107c16a819b09d61b4a22cc15700da010c791822308b2193e0bb817088b304bc74f80dd00f20334039864f039a07440ca8f3f0d96440486584588d9701641e483cd016a3e5c12885e31f3a13a47cd464f8c86405422cc11702e1088e15f817182523ba2021c06d033205c411082090c9a437445480810086226415f8ecf0246088c0948de882e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149603e82490169147606d80df1c8514160769030894b015c0184487832e087c104448387b6139c1ad44598ae6099a201c0e702410a3e16f82ca850f0a3c053828687f33f942e743ef88f617121eec2bd1db90f3e20e846308610df620e837c877b1074231849d208610c21ddc463071b12742f4829a87131914389437d88c60a6c21886b30e1d0dee08382b286f3165c1594357891210e21a5c249061509c6138886686870d0c00e834a86ab16dc2e04353893212ea1a8c29d05cd0d362518486868b1074199c31d085d0b6617882d886630c7424e86cf09710c0e24c848285fb107c16dd0410d850b2e124830884e314c443a426f81ee057a12bc29d05c108ae13e8588844f0a5416d4223833e0852103c275062d0626039807102b903f607e8189057e3da20f8c41f090906ce12482df0619066e34a90f920ea0e34880417380ee0f5c335405180a202420b8c2d3060505be8f88d63064240120b6c16f02ee05b20b7c16f1d9a05fc796416f82fa05e40c08ed082db05ec0bc8efa82af0c7c1ba814b86b605064238064827b112c3449017023d04ee01d80bf06f60192092c36906e63e9a08bc4f31d1d0456022809081fb062477b40fb83e6466a071c2bd022d0326142828b0afe07f2040c0cf0096020204ac0e502c60552045c1c103860a7c159408786fa1462042c21f032e0f3a041c5eb00c9010e24885ca808305bc2e5403f80ea0b4c09e40138086020c00980b7013200fc6b880411c0e030405c8f971cf20ef47918d71010e3a7c6b8808504860c540a58ff102b20642042c1951d3e3e3c15682bb05960732020c12f002600fc0208e791e4602640218e9f02b6021412183150296055a042c03f1e46020c02181711f1e0b0c1c4862320ea07340ca8226808304bc0218083007e3c8c6b88e9f04463cfc02082ad010a05640a08611215e1bec0b84085832a04a48948ee9043a021437d408781f63cfa042c1af0c36188a01fc013013202dc0418043007e022c06080b9010a3ccc7338087077a3a52043c037010e090c18a86c50bd6019c1ba836906e63cdc7988f350b060eec2668410810f3ca401b808b0332021c76782bb113218fc83a90c70be60824033821d0a4e023c09580511e6a0de47984087858609ba042c013007e02e40418043010a021c04a861d1d0902560cc82d3041a193486583890bed021e728854d1d0a0c5412180370d8a17ac03386ef02560dcc7454085802600fc06080b701060214026816d024602442ff8356810b010c30e8013007e030404580b70106010c04280c9006e1534043804f1e8e1ad410e85270129021e05b852722ba023c0438f46812b022c35e8094819306641388eae810b06641388fb8807f004c04c8083007e37a417e8085057e1bf2042c8990c8640540948ecf01b6045a01fc0430c3a00fa040c1f704a500fe01f8083025e032201fc0830332010c01f8085022a038c09480810949038e0cc854d040e19341998208810b38543518dd2810306648cb813a807f05640648081007e4574292403f81920564040803f02520212064c19904e23852042c257010a1bbc0209129010f087435a40859c2a377c1618576807f0f746e940138106010c07e803f010e004c73c803500c217b489784588027021474f8d7102e6004a043c0851d3e3c8c0ac80131cf200d403085eb215e048c0924013810a3a7c7918d710192004c8ae808f01223cfc10e8195007246c42f585ed215e182c37d81af1dd20a9c071861502250216791803700c217b48978085010e116473c40879e4600dc03085ed141e02140a08f3f1ae203ea042c03700c217b4305815902b639e4064801322ba023c79f821d032a44f201fc0fd0106010c11582431c0e033c791819b1cf200fc18a8285025e3c8c73c8087043a3a7c01e80850bf604a486581258df63ba2043c15b025e3a7a01fc1f103ee3cfc7cd83311dd2049401f819500e60374156815b0282184430c83550baa186c2fe83190366021c27083a31f26012c1a3433183e23cfc0ca833083373c8c70381290689052e06e819b029618421a2ce071ae2088c79f81951dd20cc615f907f0df508ae07e8f8f0086381c79180830576089c15d8195039a190c80a838902e1089e79f81f11261055e04e8f3e828303740cd4125824a3a7a07ec0830086055c07e81410456089c733423381ae46ca113c035033201842f59061044e0822115c141011608ac2f591b100c23c5c01b915d02e63a52115c243062a1b120a0c233045605ec121808b00f20cc418a86c50bd601a40a0805b069a12841b78344869b03ec7a8434581f63d3a198c243033246c42f59061041a0b44186432f886e172a115c22b0467090c18a86c50bd6018401a803707de1bba115c243062a08ac36285ea84570c5406480790486022c8d8822b079202d402d814181f6095a07ec15701fa020c0a08f291cce00d48dc806082833ca40cc82bb113218fc83a90c70be60824030821d006e453c74a413b9cc21ab474940fd82ae020c0cc807500860cbc1a6817904663a1401a80610bd617b4830912f141e0834104813b0282089409180870baa3d1c75783a3063203f42158331068a3ed2119c17901160664119914f1d5e037401b80610bd617b48308a0f041a04ec0cd80fb1e8d0d36021808302ae0cbc0cc807506a60d3410682d31d0a) (ReplayFast.packedGroup 6 0x1c5465e853d18751c5629787148e3f152c2a38c148d071c7c34148678e3e38d41b58e3a90cb296c5f980f71169218e19d833912b1216604f81cd20fa047208ac19503990316062811490af067c0e1485185ce0c32427c0ef2061212e1f284ae8ac306740f1455f8abe02cc2b048498b2616642cf81ed034a09040ee45e780e6110c0bd85e70ebd201e02d880706d20dbc781484386c638ca41ac41f085d20c620f83328957130425544c7898e172a405c17f131d201e02d80591bba0d8c6f0472b86d20dd41b98fca8e3f0dcc1b783751fa91b461b28e248bff003c1b0450b8d2643e480a9101000e0462283c50b0b26141a22dc00b06c10f1e04683c686ff05dc2ff406380c61c7c1bf872b08b6147c2908473100e0fdc368480790f20d3c41c445b80c61c7c1bf872b0e9611cc22d88308ef30044001814a8e3f1de4031c06306fe02c4057805d00b60c2c40687a10fbe0bcc23984b10e09018e1bf847900c604c41bf46d18a6e2162031c0630e56009400a86d10692202a368c06306fe118440087fb08e61b443fe4063861e1cac40380c1006e060c41a80630e3e17c430782ce906b0dbc395471f8ff603dc38f480786fe20d423988070162017402c84ab1bfd201e3d080b100b6016415f8806906b0dfc239883501620164012801509620d24711483586c61caa405c36f00b20d8c6e848078962379222dc51f0a36116a3bcc72b00b216fc41a836f06da38fa3b8c5b70b7d0dfe1bf872b00ba016c02c88431c723c4c7c282bf06de1e8222dc74107ee1d521bfc05b06fe1d2c42184570e8a119c3a0437f8e56210c2e0805b08ae02c405785b50b8a14842b3845b0ee21de41bf880b100e152c406445b86d61ff2211c5b700b6108c22d4835816216dc258477180b6016471c84471bc91cae39587710b811de602d8fdb088e3c523b8c72b1086016c22b80b1014a16d42e288350a4210643bc87710f65210e0588355096120de0e9907d023d1e2e3b98f8709ce3e223b9c4ed09e63f72395c4730e561dcc05884b10ef2148427288348ef3139405880af014a017420c85671f0613cc7ec47738e5602c423c847309621dcc05880a500ba016c01280150ee2106428d8807104621941a483391eea0afc783477180ba016c3b843f987f21b32395c47320521cac41b87b28e5740a4058847309621184057805d00b61cac18587050ef21e2c2d8834f10851e2e40682f30fbd1de63f782f310f51cae239847908c216fc2cb85a70b6a210c3bc834f10ba208c25c86cf063a060c09883cf0e560acc07b878a8ef311e423087fb100212e4367831d030604c41e7871f056603dc3bc4843816212c402e883b105a20cc25c86cd1fca173c27984e71f0d20fe2e986a98d521c4a41bc7a10f4b0d3c3d248358e8220c63a7834f0e8920ae40585371009204e29b88648f63106c36647738f421e941a787b30a3e1cd23b8cf83057e3c423b6c01b03b51d9e88281ce8ebf0c6c1b283588ebb06540e74751892210e239cc32107351cce0d281da8e5f0c44133414f88fa053a394c17701be047a38cc17f1a2d0856120822f0342085238ac5330a6230c2387c533186d1c2e1f3832907351c1e02e81dd005202d235fc6bf02b91c062e385ca88ff126423f46ff811a08e236cc69d0d821ab2365c07900fa09d40dc82348d6b11e42e0469d8d3a1b643af46a39dfe0aec771469d8d3a1a8c37f86b508f617043b88679015a02ac2da876f0ad20c343b9854f05f23bfc362c2bf1ee11ad637f818b0cf202ac03e86b50e5e0814186873305f21b1235ac6ff0dde19e405680ab00f61b2c09f830d09661ad43808205106e128c442470180fa01ec78c82bb1e411b2e36587010e07081442747018dfe19e4055807d061a1b167ac82bf1dcd1a8e0c186c50e021a8c37f869d0cf240fc056807b105612ac38147018d461c1c81f87008e0f40fc41547019062126441f46a383061a8a37fc0ab0052078c37f90288d47110434e8679015a02ac014807b09561a8c2da81e3061a1c0435a870505f21b2c09f87328e0b3bec15f8f6c8d47170423c86a28e0704fc35aced1057e3c7a351c6790d3a1a8c2df86ff088202b425586b50e031c0442184a310c51c0624b849d10ad1ad633c80ab0d6a0afc15e830d1ed91ad603e807b1da23bac10286b48dff02ac01481db0a3e078a351c441015a12ac14b807b0eda1c643b3876b027e107c24b84811da20af435186c68dfb0fc419a8fc68ddf11bc1aa46b789161ada376cfe50ba11826304863d085d198e31e86088787124c1e146378c6e198a36cc53f0fa51ade03f807908120f0a35ac6b50e5d192632486b68da70be43fc46cb90ae0be43d4415787a6055a362c7190a7e1ca2360c07900fa09f411c46b5827e213a34ec69d0eb91ab635685370a62220a356c86b0a5e21ba351c64b05ad1a7629f87b08d3719bc3874679804e193681f81208c73091c0d081dc866f09040ce81e503b906a64ba8969066e256a0d3c1a703521692315c0751a2d18760ce81e903b918661e9831f06c248441ca4615898612c2308c1950ba9181e1eb831f09e60d822ffc0df072d17f603b83d50cd517ee0c09100835f06540d7410b82160ada2fbc2df02a915de02d845687530ea41d28e4e8abb3a94755852b1d39155e06a80c71ca505061e6836f02820d7a2a6c52b0aad)) (q (ReplayFast.packedGroup 6 0x278404684930b96166c2c8859908aa143414a8aa708de04e40a9446f82ea04bc84c85c90bae173405042959986305c1a78c88842308441c282951431083e29b8cac812f0514117808d092601fc2e5866f0a42025c059820f1ac645bc1e3c01d0389025e046821b012e006c017858306920f1a16dc27504790a56525849908fe05a436784bb08d2305c29b8c0e845f0514113c4930e0105160a28203070a08bc14a822705b614c42978c5711c21b845c442db8a6214bc64d4227828a08bc14a82db142a0a54113445588de0ece2db8454844f080c1c28ad5027e089c33a864103e226fa16dc145045e0a54108c21119490a5690189e104060e141d9853108e20a545b38c59118204fc11386730c7614b44618c52852b0ecc1c282030a6211c490189e1083e0b6c47188af052a198446e88c38a36141a330c4d30b5228ca16dc385040614c407b86e1083e2e2c10183850cde146c5c28b5705b614b2238c66f0a4226321d9c203070a0ecc3308b6918c6230c09f82270cea19041a683031886313c245840908e2133a330c66107651b9681381f08cc3080c1c2866f0a42225433086e1827e07c481382268cdf480c2c38585047e0f7c33746618a42250a1d9c9e104062ddc46a8c47194e03dc14a83b30cc242d437c82eb05e227a45e643b3855e06ac4c882790a4207ea117c14512be01fc11780b3041e08fc1258d630b12161c00e83b1076614840e2916f0b9508be10d801b005e358c054840707ce1624117827d069240140c8466f843617460178d6282df16a42a7852d02de18ec17585d082df107c26985a90a5a1b84372866f0c820a440b781f08ee7035420c456d87ce15920b7c13905c505160b780a90b8e172c245814503210bf623482fd08fd084629b8c98828b05bc1f383df028a084216dc6e10d6610cc1b28430842716a42a585ce8423171c2e5848b070a08441098a7513822744297853119363044470847f083e11a416d42138a5e14c454e42118b8e172c1da848b042608442b6902912be078c50c8a4b119a31846238bf518b612641fb87731f05233646688eb82621712466c8cd149515b62e385cb0916257c1da856d0b6a286452589bf119a04c42e048cd91d6233407b8537181e32641fb84991d81233646a88df117212641fb83391f8d15b62e385cb091628642e385cb0916257c2918275062e0bac81f8a4b119a03cc4ec837d0ad923364ec83bb119925a65508c608adb322429b8c7c84f7035c146416f9ac60ca40a28969042608442e385cb09160ee41d8827b02de09dc2e281e3026a07fc11681fc84ef16d4281416f9ac6009403f816f04ee2d7a0b7c9691ac600b400e81130a3e05bc4af8a7513a214c44e0852f193632e447084990a9e03dc763416f9ac600b400e811312d205bc50c8a4b1ac60c844b488eb134a276c07b856c91d732f460b8c61194a23ac5a34aa78a6e32fa13dc27b1ac6007410981c50cfe08f238fc30b05c515b62b6871e9543152c62d48eb91d603dc6304579858a24d22b6c5790ada3b0a13dcd63004a2a8413d920c9543358c0128317031a1492547c5470a9e31724c7c5470a9e2a8a38fcea31d563a9c1b1871e82df2a9c5548aa1151e2a5c52f854b09320fdc7ec4145828a05bc380848b12a111fe20f847e92a302a40c84867885e0d8c25c46838d06219a458c41f03e24094217416f828a2d3c117816f04f2263c6b1802d003a044c19088b112a214c4162892c96c30b1458d49518a622542458c8b1058a24c24c7c279131e14c448b498f870a263c5478a4f152e2aa420f849908fe1904521871312812d3e2e382131ac600745a74b5f842202d25adc2c516092d660fa858a96a3128c3824b4f8b9613e41dc81c504790b6e07b82da89f313e458948b191622f5c5ef8be9176e2f345d080f7168f126419c8eb8962714842c544f98762172a0b7c40902dd05162e3827d1626358c19383290e020ec42c4858b13d20b742d284f902892c7e1dc85ca9627101c56bc3e70b112b565c98537170d28ce519852c958f151462f452d89a6153c2964a758a6229d2561c49d09750f3e07b83ce956f0ce4811471f8e3e305a466c8cd191231d46458c8317fa03dc2a583f71d851c46298852f18fd174638885d095630b1459b4aad858a2c4a53ac52f1981292e65f8537199128ce33786e0943332b429b8cb293ab14c44ea4a1591be14dc4754a0f88d2118c52c49e984fa0c5a4f0c1a1048e086a4edc53711bd27665fa8c5b069e310a4eac52f17c127462978531195d2706297853118ad26fe63089a58a6e31524c7ca750a6229e24b4c24b0ac9257e4af8a9b0a5e2a724afc5370a622a9a01fc179007d179e1ec85e688b3030c22c41418182050209ec17f0279049e0608126829f05ec0a741af807206ba07dc0d701f5038e0be80e2869b10841a6468d87a61a32254c18109510f1e24983c692830bcc81d467b817219ea483c07300ee34ec03a8d33230234c49028d450b321644483484989ee2122211c46d08451b7602286dc927b3e541b48e08927313cc3b3491f80e601d4113490987d2092c05a490789e6143413849038a3e40a2480c24103c122d60158019038922a60ce81de914b0afc3d04883853a0b8a43ec1e522e921d61f3824b0ac51d9e3bc876690df06640e9486b80a6044a38ac71510d614e429b8c2e90d7) (ReplayFast.packedGroup 6 0x8a47c68e83044a3d12114ca57043e08a473d4a579cde08847a04a559f9217347e64a4b816602a41424a33833e0862516c32100612896295820892c309442b4437f88960dfa4adc95b06fa2582507c2f1155d251649a894505da255a429c853236a248249bcfa31e92087c7c8485f81d61692082c10500610a7e14f82a10061214e17982f9126d20ee42f8853092e20ea380ca0f0e0229ba1e1c08d0785286608382b6942b0bc41798ab492fb127424c897c940f2d0c17c8ac8878b124c1e24579923a15e44ab47b18f6229ba501cf0306de37724fcc5970b81276e20f841d18dd276620e897c937726ec15849d5977629f41628b0893a33a247a549cb88f617024e0c491087526fe0cf903c8d6300bc0e1458d8d621132240c58d09010e1618e8384937706d40dd80308b6716b42d98c789373198c21948ed89460d3435d894091bf3fa433748c18bd2174a0b7c16f0a5e14d42988a2687f30fe425d48bf8932127463748bb821211e421d489f97e60df45fd489d844e19ba44dc2c5164121b616289ca8f630b1457e471f858a253a380c46714ad1bf62d9844c8ddb1ec425d43858d9e1c341c246df85d61bb4357468b87ca47c2330c3df23e11906234833120450e162d5849d0709175624e8212864f0c9c5d745cf858a2c8a27cc2e706960b8a269c3e5073511fe19a9022867b1754345833c85470a8c170446d87ea0fdc52a42e585c60b9403e82a4876701ec03e82e4854b0a8c152803082eb01ec03c817484231244108439f8a1e40a2194c6a90b9d0c9e1628afe842311e410842fd8a3e40220b7c16f0a7614dc512416f997a14fc516414589121c0204bc097028a11bc0a291f107ce0f7c04b816f0456166c13c89c10a7a267a117cfc706d238ca108c109087d05be04b81450cc1025e04b816f091211d417e84ce82df025c11791f1073e0f9c1938329064209dc0b783df07ce14c41d9846d042211fc2a78fcf1fb214cc1b18bec88ff14cc616446d981231cc1a78caa8767320465d834f1825084624c821086770bcc14d41fb96560b145ed416f88da0eca0a2c22f012f07ec0a2809714f2171c0b784f912f107ee0a28097067629e41cf8329003a00bc8f883e70166071c13b8b0503c60b145db81fb12f10cee0a2809723e20f9c1ef8a79045605be5ad8bb6812f025c0a285351181025e04b816e83f7148414081fa82df051429985311835056619a88b0812f171c04b85ca828b134c0ac81450b8e11fc4dd816f031647c41cf889f113a237c45f83e70b3600bc00e8329064206b419d82810c06071c13b8f4d1e7613cc472447f89a605640a28701012e123423f44d382b2051438f886d0c76089c8f883df09a518ee44e853f11bd134e8f8839f015219042cd801d06420a0412984d30c761b7c37e84a3093240fc63a486d91da089c4df471f82b21c0404b91f1073e02a41ef859b003a0c9c190827904a626fc269863b0dbe1bf4251849918ea16dc83846fd9f8e388c1b789648dbf0cec19c8bf08c7732b46178c0f09321bf2269cc990a7a309a23fc47f11bd0e162e7886d09710a462348339085d05660a281590c76089c136c531113505660a28701012e0564246826c812f124c04b4159870a47c41cf83e7065209dc4dc85310a6630946158c2d093216a4148870d02b10bf61ef89d48523134c20f81690dbe1bdc0f882910a5905662a785a90b9d05160ac8145117603dc38f866102de0bf429f838513a10bf66568c99070a0bf460749d5881247c24e8ca1b143e0bf44f749bb8c823f9c8f8471f997e14fc51746738a7e26ea0acc159012e0e7c01691f101660f7c1f3822b0ce6051400e811302a20c844df846f01ee166c13c871f05ba267c4e0833b1d763ae42e68eac93832bdc1628ba8937f32fc29e8c3c8523080c14844f9850213e20b7c48b0e0105160ac816f012e05142e389bf1fce03dc29883850a6a285c50e82fd13d526fe0ac816f012e14c429a8a2882df18ec1cf8329005a47c41f383df016605641c2822b0ce6080c2988277137214cc612816f185926e62988533186522be24588ae852304e414882e68ce705444d2414582b2051404b8672934b0c2c17248dd8c4e1a5246ac01b0c05233624e85ce91870a4c2d885d8918314c4501486790ce14d429f8c5490cf280c2988a068c7b191431e841d093a219a44dc535113522ee4dd853f153522be20484ce8ce714c4339486d87da1c262a185848df3165c2df464181521902370c5210b7d19ce29a89b88cdf18ec330c6610a7e14f44fc4661944a1504617464181660f7c1f3859b0e12161231dc5330a6214d44fa4637809e02422ebc637055d032e06580908b370f7c56b459987be0e6a13bc51b04ed11fe29e88be88e309e42c5446f953614f4535426d8a6214cc45d41458a6614c45334097812e11bc38083b9047208ec136827906160b8417282a3028a0712237c5c704fa2c7c11c4457910214c443644558b6a1432117c48f0e01084624e8c68828b00640a84097828a124c046822f012e0a54818817503060614098812308ae08444e08203070a29e45b48bb7189e311c6218fdf0d8e192c37c82f118c508460468493052a40c40ba81230262115c0c28183042202342498295206205d40798a750a5e14c44ea89d10e222e24178837c852b00ac016821b0166358a108d2030422))) (q (q (ReplayFast.packedGroup 6 0x15cc06184d304c6139c1b6866d0a7e145a269c4e706da15cc06183cd0cb2195432f90f90cca18b4241835f0ab218342008319063e12741d18e5109a6395a3a3ce4b0ae6030c1b787471cb21d643b5c6950be6449c241475989ce1d2631385188e8f030c1b789391c8e15cc1e681e91c8a00e403285f30bea197431682630a82183239fc1351ca91cee39d81291b811cee1b9873782563952382c4f306360f6c1b047038e0638841b78fc48e070d8c1b48e308df314fc29e89fc8db32d345c882ed16711b4e5998be305da2e2a365c6cb15a20be45a546cb85e60bc455d4679969a0bcc1788abc875b0eb40f04569817e030477743ad8ac208021d4c3a91d690eae1d28ebd0756394a1d2c3ad074a394228ac055022514460258252885f18e419b823a88470e5c285800f06b10e7e2118704870b14fc4f1430985e6283a182cb0916d60bb45dd420596e22c5c1768bc483fb10741c2842e838f11ec23984ac82eb006c017834880df041c0ba401f873e01bc1a8801f0faa1f4c28987c6803f007c0378205073e1edc02f81c703fa1fc2102c3510d961a720e3c39f00de007c3db805f061e071c0fec0ab06a20c1401481e3015a01fc03e807b0a1e07f418481b90a2216fc2db84b30ad22d8c43f8fc308fa1c0c3b541c7815601bc1a8830f060a0e7c01481e3003e1edc02f850f0f6a0bb40fe81c703721dbc102887686130c24369879e8613145417687be838f01e403e8e77006a02e403f807d02ae3e3a051c5970b42140a037c7b7003e143c05183090a1e40a428780ab00be005c01481e303fe07f40e3806e8a2b0bc4179879a8a2313b478d406f8a1e028c0558511061619e4056856700de1eec16287928a231cdc3c6406f8a221454439807f00f201bc03d854b1e5e39b479c82f507a602e45a146798a1e028c36c83098ff21be43e180ab061202b401486790f3e16fc17c85b50b6e078c25987e516a21f9a36cc0ab0a1e028c37c8309015a00a436c873b0eee0bc433c87750b7e16d42db81e309661e045a887848e7702ac28780a30df20c24056807f00fa00a42df85b50b6e078c2b484b30e6e21fc5af87d7058a3f0c23e87a88e6f0b143da46d98db21e5a37cc0ab00fa01ec4d246d9858a1efa051c0ab00fa01ec2df8ba90b2e214200fc0ab0db201f403d850f061616fc2cb85b705d202b42598027024202ac185801f01462d6c39f87370eb21cec3a4874705da2d4236cc6d90156143c03e807b07661be442847038e061f3a43fc4e709da3d7a3dbc87f0f6d2216055869d060921fe28781350b891f762e2813306f30de42df44e19c8a138472747b7873e143c3db85be8faf0b4c3e1879b05e61f723dbc597015600a40f1807d00f62144174887f0f6e21dc44287d709da0be46fc487f8cf202ac01481e3015a01f42b48baf176e2f3427687b510fe0be43ea4bcd9bee14ac7004bb79c0614ac70d4baf815600a40f1807f1c2a377c6fd8b5f05861ed25c4c3b317112ea61d982070d390d4603e807b06a12e5e29b8c8097272c9429b8b28935f14fc4d74b8f8a6e2aaa5c6c537147d2e26360869c81b7036c08d4b85832a074a423c84700cd2e0e01581e28bc317842c2445981861162463c8c71202161a5bccb790a192dee0ed81a305612de6126873296ef0dcc6f846f380361bca2f0c3e90bc12d0e01a90588ba72d0c8d8458d8b5616342e9447788ee10fa5bac055087121d62bf887496e70aec0e84b6d80fa092c5504b4d97ce2d3417c8ad292730f6c49c4b698496086a5b3c5210b89170e23a85c296c72d7c7be84f31fa12d7e27684e71efd1a867278e4707b6065418d83650d412026295880896b702d401481da96af09442b24b4f9de20dcc6ec473987ca1ce25a3c65d04bd2d0e8d6825e965703ac0904afd80322bf214bc29705ad2c7e03a80731cc5116683284588113392c72280891c912bf6016834695ef0aec72e4ad79eb214ac7b84ac18342091c0ed48db8016004483948d78a7614d42aa48c7849e0782459c29f00620404159469b8d36174a447c88f11ae14dc46d890311b214842df85b711660d3c463485d80ae08a2172c05b05ca039c018483b80f60354560460d81861832416c19d03b5209e1e684470ebd179606880590bc9201e03e8247016920061e9831f06b11bc60bf86f08feb3b2c2258f26838f09e40e347b989a216be2d786088f5702fc032474b802a018c2db87f5093a1f82341c7af0a6e1ee2308c0c1097910d600a8435107515de02e805b1dfe13cc76b4435893a12644134423857a0aec76f408381ee10d2012c0390c22020a00ac063092a200400a8025105a11cc2bb4015802a017402d80591bae0dd42118ee0804b112c03140158f560afc3a584230f56017402c81ff016202bc052805b0576005420c82810b020c2c28386a31dfa139c42e40159002108c02c8025002a1a0c40384790691108e3a585210162029420c88010a3e21740128015100e0d3c1a4842310592b5613e858682e305e40b8438f857e0e3a1e2c08d078922ee24888ba819309140644ac985760452397c65d0e5d1a8627986a121d12ad632185f124252abe0dc82b0954f0a841594aa181aa44fa53ec1b9202529e624c903a94eb1cac71083671c75295e2ca859701e1140628085a48867107c2194a5582c613e2516ca551f6d08a603f8a2c844b) (ReplayFast.packedGroup 6 0xf6c17d840b1272391c0f68e5904ba078a205c0d30a320a34095856b1caa110c25b8b9485f7139c2798e591c8e07b4480420b86de14641ed80750cd617ac10582fb09e6391c19b857485f701d41ed85190815082e28c836f09ca43f20a1c24103da0a2410e854310920f3467383e504123944912868f0d2a431c90586290ade13f430b8e490a561a34093855b04160b4417d81431c9a390c4278b788c2f0f947289225231217d41b78519045a15d63ec8e448adf18e40ee85639c92064c51242098a3213940438dc106de158c723824103da0cdc31c870703ba0a247228e4907d20f940c9821d0072396c728852b245608222b1c4e509e6396c1f482450ac5142e28583588ab341d4437451981820ff2270c4e50acd03ee11680fa834f069c10d44c5817e0ff60438dc087a3185c34943a788960d7a12ec02b003e09340ce825d1c8a04841e4803908820e962738375108e0d7a1b3c0d304b907861e68039070211ac2fa862d0be6189c06081e11cb615bc27383fd0a7a145a0f0c3cd00720e0423585f50c5a03041f38e510aea0e9a0e9c1ef03da07a427d8dc11c8a10041278566839707ac0f78e4b06da396208ec60f0cb5045615e8e40810f04d42e280871c9a078472381d30229021e08e8e5b010e391c08a81f71c96072c1f185fd1ca5045608e8e5b0caa04543294087819a0d9c129824d019a01640f581ef1c96396400f80b5010e0f8c1d24087803e016472d808709ce15c4729902f026a0f7c72b8e551ca20dc4221880111ba14621b3c24d00b2005c024804b1c9e0d9c0f581ef1c96396418d80871ca62a8472d85710f010d9e00d824d03ba0d9c72c84fb023a396a1b3c04b1c9e0124270836712c5074e06690d71c8a2b2486e86590c7e431c0fb8e4b0622047472d81d31c92092c03e80cd00b22db472985fd0169074e06690d71c8a087c243852f04c1072e06690d71c8a06540e580590a4a39241e881f71c9608d40e9821f039a18fc863917105a2047472d8251110a02d21e8c059019a435c72281cb026a14441298e55002e02d412886a11cb5074e72382bf0ca5030e27280c31ca6091c724824f1cb602cc053862b094a18a487c81d30ab2156c2b5852b1ca20d8418d83af0829074e05985cd1cae131425840c3848e392403a82411c96093c72d80b301860f442b991eb0c5e15642e684b31cad00360be82c30012440412d90dd001a074a004c007001220da3c9c573018609341248e471c921d6472283932036134a3c6c2410486391c726819905861ca60e9907d0e511e1611a821f11ed1dde09080e910bd1db650980648db7087c2e986db22e11476220844b0a391d7e0bf8e4102521cfe2008dc082330dd472c400f801e004408c907d039d1aae3498695202a41d408c800d039d033e02c80cf016913061b783731ca6130472a465786de155a252c07522010c9619284a48bfb030c1f483e71cae17f4728412d825a39522fec077079a153432b90f9220205fc32944018a9a392c061803900ca17ac84184011c8e1bac72d83e907ce395c72885fd100205fc0bd84411c82100c72144018a9a392c061803900ca17d431685f30cba17ac841840109ca17fc72d83e907ce395c72888010c27112c306c4430e6e39022ffce4b01861d1c2b9863904c6087c72444018792030c9128e5107ce396c2b982f585ea10022f2c03902ad14760908e40874b021c729411b8732394208ac1e11c8e033409a85111caa393c15f81151c8a178c72988270d261a5480a9075023600340e64115857e065408a88590c8e46243af41e1823a396c12784fb03de078208ec613025239042ff8e4703de184c0948e410e7e392c2ff8e47026a39541ed80cd0a22393c1b2875f0d2643e480a86ab023a0af4726824d0ed9047602c811b023a14740be817f00f6393472b824d0bca02d472983e5074a18322ffc3db09e60afc0e886430c8e40548c485ff02351cfe30983db0102393c09a8e550ebe1a4c34a901520ea1cfc72384f3057e074c006811a8e7f03343bb46579002184e09a86131ca9195632a86530882111c2258e550c2a395a32ac3e91cae110c39f446b81820192043c73f003e033402c8655063e3944043846b07ce195c2768e47049e02d232bc54d079a195a043c54d079a396c27380870caf184c1af40878ade139c04346558a9a195472d84e7090615bc043c6950c4e021a32ac54d079a11ac1ac8613888e194a235c01f019a016434a90750caa1a4c309854d07d2395c22184b708d50ffe1ff8e4c8cab02d4125824f1c92391c0cc84ed039d194e0948e408a9b0dbc1b5873f1b81134e10f826285eb0dbc1ed867d244a0d7c2698e51093e195472b42658a5601d4243821f0ca6431c3178657230a153417a82648edb1db4129478189ce393c27083670906237428b477783d62354129461989ce0c7c295868d0c321a7c225844321f2390472a848306ea04b46e0477580ea46ea3b7c01121d11d661b68e590dd6370439cc0cd21ad1bae06186e986de24e21d7c3af1c9d19b60668524871f0e3c720465f99ce172a32ac57301860f3432a835b21f21aac20084b51095195618c900e89a70c7c728831b1c9e0014005857301860f348f586e90c5a0e8c26987391cad134e0618573080212dc72a813520b237021b6c5730186134c13184e7079a0db437588d686db)) (q (ReplayFast.packedGroup 6 0x391c01f8e4102ee13cc1ed820d05a2392c26281790586045472642d1841a02cc0518e4709e600fc720823f0486392472681990f1a0b0c2058441088e05e472b8e550a3212ac729420d8146391c279803f1c82083415f80f0841b00fc72080a31c8e0afc0bc413da44a3942078c03f1c8203640108027016e146405a8e5307c20f7c72b813d1ca1028e01580a301e21314725824103c503c605180f1007e3904106824d1c9a0af40b8420d81462e0a0f2c3e1095503c601583db1cb6093c0f140a3805603c412680a303b505ee01f8e4102ee01cc86d83fc814704e4078824d02f600fc720817700e6079472d80a3010e0f6c0f48dc10cd639142f591b083cb079472980f1049a18620f2c1e51c9604e4078824d02f600fc720817700e60f340e58d171cb6197427d8e590af6099c18786e283cb00ac0f28e530c0621f40f58e4506ce37020f2c13901e2093401f8021004e035c12e80a303da0c54119417b807e00ac26283d11c96079405140f1805603c472c817b098a392c0f2c1ed0c0505ee72680f11cb213ec72d80a902f30f6c0b8c03f1c8201cc0bb80d9218903c67268139007e0084013850f0146093c078814f87920f3430b40f1807e04e428780a3049e0f44720817700e603642ee901501521bc472b83e90bc9028e52b80a30a06167c078412d807e0afc7204115848609247258e49098a1dd207dc03f1c82008401384a101ae393491682c31c8d03ae15f8e4681cf41f443740a9822a00fe01f80eb1cb6093c72382511c9a092c7248db7007e03ac72d80e71c86091472584c5015202cc039802d21ba0f5488040eb81d618fc01f80fb1c96090472382431c9a08fc72482bb21c103ae0738e43007e03ec72582431c9a08fc72482d30482391c0cc80b3005a431c106852b01d503ee0738e43007e03ec723824d1c9a091c72482d30152131403983db0bba467418882ff08b2173407fce531fd6395a07dc3db098a02a401f80e71c8601cc68b907501f6393405480e71c8601cc17140fb8492269c72440a9807e02cc05380e71c860084013809902f605e472b8e4d01fe021c1268e5b1b82391c49c83731caa113c259403f807e396c0138021015202d40f28e47016e021c2ab80e98a9a24e46e0403f815200fc726802d12c213940758027004202a405a80b703ca391c1e980870aae15343b38dc0815302a472981e51c8e03ec0748e490792039c7218073025a396c1f483e71cae39440bd847d063e47ac0a68529072904b60cc83c901ce390c87484f30c8e1dd48c4817b025a395c18f83e51ca102a607d80e91c920f24054803f1c9a079472380e71c86009c27583e11cb6395c279817b0ee903ee0f28e4701ce390c28c83d11ca6396c1f083df1cae3944279847d010e370405f8e4b025639541b980fb180903a61e481e51c8e039c72180e902f6395c1f483e1010e396c7298dc109e615343b340e98792079472380e71c8601cc2ee8d17220242ac83a90f901d2396c0a783df1ca613cc3b7812d87920d6c33e836b025a37020a7c0e71c8601cc1e481e51c8e177485580e91cb6440487c8e5109e60c7c39d835a81d3036401583e907ce395c1688e50807f039c72180e901b200ac17581710c5642ac01f83e907ce053c72b403f82e20f440738e4305d6079472380e9005600fc27284a902f200b43ba83d587a603ae6b18e50807f00b40b883d101ce390c039817903ca391c07480eb004e008405a83d51a2e4644175802b040639240cc86910a6a00fa0a7ce51029e0b4c25443d5881e395c1ea84b7896e3942207cce7079a394c20783d31ca1103e2b3840d081e1c2c2d28453096118ae0b883d101ce390c0bc80730bba0f340b880e71c8605e403983d10bba009c01083c90c2d0f460108027016e146405a83e31ca505c60738e4303ca391c01080271cb605c405b8519016a394c1f083df1cae394423e83d10aa3110c39b44a9840639221e8c60707a212a20b8ce5b03ca391c279817085c713cc566417181ce390c17581e51c8e03a401582031c920aec0b8420385c6086a0b8c17905d601cc10182d310de0ba455f864321ba4674880855102e1186601080271541185e2ab80b483970f6c0e58dc10e8e0dbc0f690fd09ce39620f2cce701d603a401581e309fe396c27281db01ce390c30b80871b821864315817b1cae0f941f08e511ca607943a3461987b603640158519017e394c72583df07c207b47288e571cb20c7c23e837506b618643478e49212e0b460a782d1043518ae67384ff010e370472d83db09ca01cc315461799ce03ac074802b03c613fc72d81db0042009c05a86171b82072c0688e528c2f339c07580e90056078c27f8e5b0c2e076a315d0fd215a0dd401c8e590c5307a47224617804e008405a8557070e1d1a2f2c6f1023e395c2bac441088e12c42618e5483cb078c0ed887d09ca07940f68e451b82179472c455b807241da280c0d31c9513fe27f8500896f0f9c6b1440b889613cc394436783da396400f81e112a90976122913e81f7150c2838e4709ca021c6e0837307b6082c5b9875d072639347228e49048603ea105c647213a46242f5835b000a019a0f2c1f703d6141a03dc36f0a320f6c105818102fe05ec7268e411c86090c18a807b06ce0974272840b1272391c0f681e505f739640f08e4484bb034c121836f0a32) (q (ReplayFast.packedGroup 6 0x396203dc195007211ac0d8861b0be5019e04c803f89e6396a010c4e5000239640f68021073a394a010c4e5000239640f686391c92008472d82410e0e021c6e0836f00f6395c1f28e510a5607b44b2402183da10bc1fd4001810e370400f800109ca00fc723805d12aa0cdc72284e71cb60084074403f89da0002001cb8500721db2000c00100ba021c6e083751c8e016c4528e408003045428780010a0e045472d801f010e370491683750006394c1ef8e51063e00fc8c485f510fa391401c806680071464096811e8003007c0018e4712aa0cdc7228001025b021c6e0803902ae39441ef80e983c2394a001c1151cb6007c0438dc1025a02d407483db000504b60438dc107920004001c3750ecd00060438dc10006000208ac01f048a02d400f80211ca6021c6e083e71ca2489487c807707d2395c1e48519048a045208fc87d1c8904562fd83fe81f7391c07d8e45022a396c37583fc81f714641e480090eb2396c1f383e91ca2395c03b831f0a9a03ec0bf8e41010e15446e080c31001045612a85fd0e7d03fe12a8e5b07ce39441f48e570a9a0c7c03b8519079200240ce8e450ebe03ee88090f90a3a0d62078c1930db63922077c1a303c503b601c84c51272019472385eb00ba418424389391c92201c72340d9849e13ec38340d781aa035a04cc0991cb20fb42ab80d880db01b42f940d99c9615f41f180d71caa03b407780b500fa392406c8e4709f6159a077c05900b604da06cce5501da13142be83e301de42742f5808701b103be270839281db1314128824b049e39347248e4705760c4444c90dd213a19642f5825f043e39142f180d99b820dcc03440d78afa0f8c1db409b871e370204cce590afa0f8c67380d70d49003e20a848b0831000e02d805f098a392c28c8e53013602dc00f80e904ba188406c8e5b1cae1a5427390750aa20e940018039039e391443e8e468003007c2628e4b0a32394c02f80e906ea026c72080010896395c310805d1c8e13b415f820b03a10006720801f098a392c28c8e5300be03a41ba809b0132000472b862100ba391c276800f0d560d6a000ce4100be03a41ba809b000203641d3805d09da391a000c3750d26462480a85f51016000403340e99b821314725809b048a090411f8e5b1c8e3924274839306ea082a06cc0b70a32394c00f84c51c96097472d80b507be00fc18f8e508153176c2b08e491c8a01d401c90ac814702a40518e4881530f5c03e85db049a01748418ce709ca13dc27e831f06c20d6c22087771c821a2472b854d01e1028e830852b0146121c72281e920b5028e1eb8651063e14ac1c886651c96028c27285390aa9028e0f6824d20c215bc10e80d3062a0a1201fc3750905008606b825c80130024006c3d9079a03fa004c021004e002472b800d007e396c1f480b50aae00340048e570152021c2a68dc10146030e8c485f500d1028e2a6803f1cb6002472b814f07d200b440083591ca20c6c1cd8e4f076a197a01fc00d0012395c01080a31c8600fc72581c91ca6030c72380a9010e03a201fc0c31c8e002472b800d0042009c043902f1b821bac729400d829e030c723803f1c8203640768e5b09e6003472682430492392c72487930726394c32391890c0e1c1472883991c9d0366059814f0186391c0048e57007e390406c80990a3213147298e4b01f6091411f811f1cb6392431184f30ab103b60a780c31c8e00fc72080d904a2092c7268e4902fa0b0c65040c38012395c01f8e41022a02cc2ba80871b8205c4272803f1c8204541208e4b098a091c7248075049a39340be910121f2028c72180ef01da339c061835f0b720dd40964171810e370408a8241049e396c0048e570056077c3a38feb1ca504560518e4301de03b40158ce7022a396c27f81e2822b053c08a80091cae02a40438dc106de05c4272835f231217d41b7806882e3021c6e08021004e00ac0ee8747066e07b417d8386829f00fc72084471caa11040048e57098612b2096c5a509ee396208ac0091cae008401380f1a05e394a054c021004e02dc28c80b507c2394a004c0a31c8603bc076803f1c8200ac673844b0012391c054824d03c6076c27f8e5b01e21314725887d03da07ac7228e591b8200e41d240f18146390c054802b0012391c12681e319ce03bc07684ff0366392403a8e5b09ca076c01f8e4102fe00848f581cb2312394c344883b1ca102a60048e470042009c0158e4d0152045405b8519098a394c725825d0482396c07884e709ca39640f681dc822b393406c803f1c8202a437886252312432c0048e4702fe112c015825b094a002c7248361048e13940f140e789ca116a004c12d022a392c0a78e5b09e6039c01f8e4102fe112c06c80f10012096a073c03f1c82036411f82431c92393416180e70de1053e08a8e4b007e39040bf844b01b209141e88397005a01dc25b4115822a0ff209cc4f3019d0456262803f1c8205fc14c40cf8336236c1b040a38272045472d80a31c8e00fc7208177004e09141e8814f019e0a646e0414f822a396c01f8e4102ee01cc1e483e707d20f8c8f58e511cae394c8c4831f089615341ac4139807e39040518e47057e392c09c8021004e053c0bd8e4a8273131408a8e5b0146391c01f813914ae390405982511c9a0b0c0b883d9079a395c72984b3227610a42ef41158146) (ReplayFast.packedGroup 6 0x74484e85eb0c8e462401084c50ece0dcc72a8061000a0d84220812b1c8205fc0f28e568043002400fc01f00421104090402589e60092010c01f00b600fc1e983d91ca2008472b403f801e394c00080031c8e13140678139004b13b404c8e5a8043003c72983e1010e3704867802106d213041d784128043003c72980010006391c0438dc1098a24e472d8099049613b472483930c8e42748c485eb06ba00143d5401f8002000c72380870135003e00080031c8e021c6e084c50dd603ec1b783cd1cb6003c724807d049602d402d8e41003e1c5c682400f8006391c0438dc100020f34262836f0ece13943758e5b01f6003c4b08e4c803f002467381771c86172c0b38150801f000c7238199010e37041b780010006391c262800f039a42745b2400f80060aec72340038002000c1278e5b001e394c00f84e50041007e0438dc100021314001824f1cb6091c724824d1c9a003c729836f003e391412a87471151008612a80870042370200fc0750072087c0cb80650bd617cc830865d090e45c4269825f05de1524335400f8002000c1278e5b001e39642b8824d1c9a007c0438dc1098a0e64727813b0e5e17ca00fc0871b82000c1238e49049e396c728852b06ea139c4b281d71829003e012811b0006093472682471c92093c72d8001098a0954295800f03d20c44044400f8006091c724824f1cb614ac00f83db049a39340598001098a021c6e088a91c8a0994076856b001d0096001824d1c9a091c7248001010e3704727803b06d2009426280871b8207a40328e450be60c4410f8b46804b021c6e08e4f06d2007c00182471c92000412a88a90f0a391200fc003049e396c1ed8247049a3934055805d000213140438dc109ca13f40eb81d9003e39441cc8e4f00760c6c1b4814a803f396c1ed8e4900ea09540438dc10a5624c44b283691c9e007c72282350715007e262800919ce015c19281c503860a7410e894306220bdc833400380ba000c72990cf1ca2000c729805d0002009472b83e1100e02d4724801f0132396c295803f003e026472d8e5907c200040438dc10832130407686290e8500fe00f8e591c9213142b580851c8a07a43a940258006394c00080871b8200941ba83731cb2026472a8e5b007e05fc033c12b1c8100fe18f83d300ee1314004910121f200fc28e8360807f13140438dc102e617ac272861d23623912012c3d300ee000c729805d000213140438dc1004a396404c8e5b007e43f482c84e500721874722403f810e37040c08e4d01462d92012c001098a021c6e0801f016a0f8c72d84e70ae21d243b5400380ba00040018e59003e02d4012836d01fe078a012ce5909ca021c6e08381000213141b68e5b07ce394406192248007000412a80871b82000c27284fb1cb600863a38573004213140438dc1007e00cc00280390cfa391434a819d0cba070c10e8262804315cc1e680871b820dbc26285eb0bea420c31682f48007000412a80871b8218747228039007e17cc32e85ff0006077407f87068007000412a861d1c8a021c6e08039007e17cc32e85ff1cb613140e9856b09a6392402e800104aa021c6e08401100d000672580011cb2339c01080030b061a92007c0871b820dcc20c84cd1ca9000e010800f000239640438dc11ca614641b7807b1ca201fc724807d241a48b4723802500ce000a012c05b1c82021c6e0812702fa009203fc07b1ca2021c6e08e5306de00840008e5900fe391c0f680d9245a202472d407f801e021c6e092250d2a41d41c9407b80f6394a001c00f010e370411f920d0516016c1168e411c8a0afc001407b804201fc9168e47001e0f340438dc106de14643b340678afe038472d4021801e000472c80b3004201ec033811504660a3472d8e5301c2391c4248277085d019e007800100ce391c18780b3016202b418a8e4d05762dcc3218647233a46240648e5b01c2394c3108e570b9a060418040e1810e370428c86e88193021c6e0809907ce04f4729406780f600040078021085e000472c84fb1cb601ec13e821d001e00840338e5301920092033c3c9016602c4056862107be395c0338e50819300040078021079239640438dc10a320dbc0a18e570b9a06043ab90fc80f700040078021079202cc72c80871b820fec1448e5b0b06394c28c836f220a1de48748e4710fa391401c8141007e17ac84192251ca20f943098e5680cf0c7c30983610d1e431c3018ac10ac5008605980b1015a39640438dc103e607b47228e470072008472d875d0c8e42748c485eb007e394c31083df1cae3944344860d0c0d00fe1b7846a8043021c6e08039001202641f48e531cae14740a0400f8cbe003c00080211c8e03a40338e53010e370472c81f31c8a00e41b7846b0bd642745648025862a3932007c0871b82000472c80e903e6391401c80211c8e003c05983c900ce394c28c803f0516087427984f509e20dbc1048e5b08d601ec72b83e70bd617b472890830ca2182c03b831f100206bc012844908960aa42c780e10a6211f41ca400f8042391c0008e59007e003c72980871b82000472c80e903e6391401c80211c8e1394279836f0412396c2358e57019217ac11d9083241a21d402d8e511c82112c400400f800239642c1800e822b15fc122828c81d3008472380011cb203a401fc57f007d03a600084e50a46))))) (q (q (q (ReplayFast.packedGroup 6 0x78600a822883bb005414f41db802a14920ecc0152419075e00a828283a7005422e40b5802a02d2018c0150061073e00a8fe2839714dc5ff41c98a6214dc60b4199883a1ee203fc07f033106ce2908770836314fc4d841af8a7e270a03fc53f00fd0696098817882fb0bac103416b811a08ea082cc11020314bc60740b1820200544dd40af867e412a031c0150222041200ac01500c640fc21a405d8b5a0be44604015831e005202dc17d1df50166046823c8017112c0054015802a016428d85210e821d3c1a7903f0e890166415801500b2147c3a685370ea90166057830b00b606940d782f300b202c402e856702d621e42bb82bf06e60d3c7b58473107105ae0d282f3102601740b541af910e14dc438416b8a961b142bb405b8d0600542908734802b02bc18581a5036200540d7816b06ea016602e805b00b237e415f8dda835f017402d8059035e0af415d83751bad00560d280af061600543d741b1900a00560d887a1101a0bcc2e285bf0b6e1ff423c847b002a1fea0d8c5c50b7e16d42db81b1106621ec3d982f308f211ec4118015877600520d8c513036206bc3d241b182d61e920d2c7eb034a14dc3f941af80ba016c15e82bb1dc106a624484ce82d7017402d816b1edd069e20e8608834b1f7c0d386ef0fc206942da834f0fdd069e3a581a58b7e148439e40cf89aa033a0cfc17d1df1067651385411861066e02b808a821f043c2cb86b48333303c29a89ea822b092408a419781660c320cac0cd026a144421f41878a6e29ea0c0c1e7028d046e04180f70235002e211800b0a1505fe03880771ccd039603980e482fb112c2238fbe82f73b94779852b1dd901461df805082f306e415b417787ce0e6a03ec07d121105ce5708b27069e2c320b8c499092e30020b5c2bf1df9037618382a509f100f601e80bb044203740ad82d482af1b3425c414f8a6e2c0a0a5c30916b9051e06684a6828700b400e8112828304fc20f914d052d04f629b8a6c827703645f841398812162a096c5e91281049e59885311675047e57c82c514d9046e32482ae82331b2c36941158b2e16742d181a6821b308c29e8c808207040c086803081ab03541e540ff88ca18f2034c52100d103ee2d588cc815b1224056401f8916007a078c0590cd903b611889be81d709f411b40e982c600e2073c071163d03961ec837e81c72fdc603849d18050386072816b02a10366381837306d60d9470f40c3891211d426740b7893a20fa051c0c301462a5c05b8a4f207e2a145548a43093a17a419d40cf89a2135c19e40b792be2a6c05b80c3818640fc54240b792361b8429085b7150a028c54b8aa9093a19cc0518a97016e16b452140cb833e2da2064c499107d030e0518a9708ce297a05bcad5001e150c1f68328815b11d421d40ab891211d4054cb2b0d4e10ea052c3e90ac9028e4af846f014611ec45740a395361e3c3c8853d14d6102404485211235027e05c803500e205fc1ec90ac8137038c8ca81468133136c10d40898bc2162a043c1f9010b09340f1407f8a6227ba03dc9f9056101b68c681c080d309e42c340678e1a19c40b4848105ad0196032896d0352019419a896280cb218c0d4403f85da0be45d1403b809a032a01cc0e502a1009650a8aca804312641fc401f8b22172a008c02b0032070a007c27d0b15003624b8c8c8013325445f8ca8800f2c9429f89cc800b094405a4003842a000600680010aae004401085f30c4e19742f59061001e39040bb8e430006001c72380051c9602dc05380871b8200240128e49003e391482d856103d2139472c857b0702145c29f8262804b17dc0c3828e803f065c36d40118006001c7238011000a392c00080b7010e37048568033007600e400f8e4e8023002403a80731c92390c16f9030800f000405b80051c96001c187806d0041001e0028e4b000600040438dc10aae1bac3718e5a800700042808001016e021c6e0800f1c8239340be800323ba391a001c00f1c8239340be80871b82000405b80070cd617ac0018e4f002200cc01c801f9c8a067400080a7014a021c6e0800903c6076c27282291ca207a434b8e588023003c7208e4d02fa021c6e08001016e42b4003ce4d001e390400080a5001201d403b80071c9239440088e45033e217472780030bd642bc07140038002021c6e080030aad004672680871b82001c0078e4102fa000405b82bd0ab5003e00080d3003e391c0078441004217ac841909d007e019401281cf00220d72032c00f088200842f59083007e007c72380871b82000405b89391cb6427472983cd06b200440e6818d05761b8c726403f804217ac00f8e47001e11040438dc106de0dcc7298e55004a113c01f8e568043021c6e08001016e195c034401f800202dc05380871b82007c2f591b11c8a06740ed81e9023201a200fd083001e110400f8e57010e37047259061000202dc05380211c9a00fc27283ad0c3a176c0f180f11c8900fe1ec90830002021c6e0865706bd00861ec9083000202dc05380871b82060433580e70151007e00784410002029c673845108a606942ab854d03c60f34272835e801f0024090400581a60002001c03b06ee11aa000c0090002027c00f40018006391c0078e53004a00040438dc1098a1d9c1b98e5500ce001400180ea800b000c723800f1ca600940438dc10002) (ReplayFast.packedGroup 6 0x1a9c0c680f30b22063c2b5830f054e087436081d3000a02cc2cd803d0a6200cc609889f181100ce019806108c22d3c22382bf161d00ce1b9836b1bf9002e23085c10b2e0acc02980f302b6063c13e857f0b06457418a803510ae1a9c5c481d704ae025406c820d00160aec171400b88c203641e4803301fa0f940b6839f01ca002c15e8af71d923b6405c85e680672b5c15e86a30a563b5200ac013031e00cc2e0815b0b2e0acc0798053002a070c01a88570d4e00bc045831705d60b8c2e0859705661a9c0458317229e154c0c7856b061e0a9c06c857d0b96013c0708680809f1a9c14681971ac6013c06b82de8117160c18a80d9041a01fe03f82bf05763be203fc3dd1ed500562e085970566154c2b5830f054e087413e86c113d2074c0c686a7000a02cc2cd82b101da00f41158015009e01860698260809f38447788fb3013e3a0a01ec5930b2a08c40a540058d8209f40ed80050472092c35e822a8067004c0c7856b061e0a9c052801102b604c481b808b1466066c00e8033009e01fc18b812b02aa0bac146830d032e358c12880eb0136045406d806105c638346e7803d1bd9045674d8f671e3e39d401e8f5c80c302fc13391ad00c103ae05e80db059e199c33490af0cb2099c05f80bb0531036e2ae817b057e0b2433390af0c0a1fd406d40bd85ba02f406bc0bf04ce034e08e82ce817b0da47b0407f80260294098808b009e066c81b8a3300220c3c1538583211e00060958155000201fa005ce711dae02e40054001838e0002052c01304fa1b040db81bd13d2063409881e50566168c2ce85a1022a172c07580bd04720ee41954013802601e606082af0fb9004e0098079050a01ea03cc0d30025015e60c83bd1815004e0098fff0b89004e00982a4806b1ac41a44013858601e402b8035061e0a9c2918343069216d426c847b074600bc016831906460c840e1821d02f205540a4859d0b96056c06b83bf08aa2da405e801304d6423c052856502560f241c8869f029a19a430082c9073e00245a9847d02a6083c04d41539cd219ec0b8414986920c8423d85b50292054c0e3867716a6172203cc2c302de01e40bcc131206d01e6291815b037a06dc03c41719c6637ac23e8b5280f316d409882b30b420a842868079062e09ac2b281ff2021056e43e905b062d038e8a7822481a706e40b7403582f2030401a82d08183051c1544035806a02d615b813100f5026e10480e302e2303203cc19716ad00d601a85b50b82063c03c809b026204ac15985a110fa115412280d301821ab405a40c187d214bc004839f0a622cc204dc31500f10246297828a80f300d42da85c102f20c5c09882b3022a426c2da85c102620acc2ce8317031a40dc2d0809b017a065c0de821d20b6063c144812b09ca0c3c153823900f202442e580050772056c16786670cd2183c84e86590be2074414b83770182097c7b041d1956a074415f8568852f3d942848e9882b70b5c14b828b07ee265419c8972817b0d0c2e583bf0471026e82d869d032e001422a403582f2148a000c09b05a600dc01a80008137039c172809b02b602f4164861f053d056e1b182d4813724f46f08deb1c2e37540ad809a85cb37241b18dcc81cb371c6fe80bd01c90b8e4b3895b12b90b7e7058e3d0a5638aa072cdd71bce03946ff42dd979a37ea16bce051c4e14ac70e42d594060af470942d3859e183c2f88061012603041b48e86810f021c18b405780aa015c15b42d18b8a0b0e2df859702620aca158c03910a10abe0fa82a980f604cc15b4289862e04c481b8288854b04c415b429f86c60f3450187191c450a666e18dc70df6371214bce371c5214ac704417982f205ba006c72b0da100260068008851f03cc81b400998ee32d42518008801b22fc0068008851b065c258428b8a622682144c19708310a160d2816e841f0fdc10740d781ae1dcc05987330a190a0e29f89c684771b74040823c843f087c11d42778a6e2ee2136c03905cd09a64cf8537135507760ee82b084cb0fc4536426384060ba2058c29d016105fe039817e822b0b7408a40df817e42b204dc0df013508ee05f85d284370ecc1724201824e07e629b852f165d05e60bc8a7d037209d411b89e1025e07e20b5c16b00b209a410d41ff8b42165c2d1832b0ada1432044c4090d6e0222058c0b1206d06ee2a38cba81d708ec07541b58cf21b62088c281040207fc2b0824d062d018e08881bb036a018a088c2b1056e04440ee406383ba018c159425d84ba273c29889d284bb14d429f8b2e84b709b431d40d58b0e0c5c06a858a849708ec11b4247935a26644a1889500ce26420ebc1d7062d0906120870f198509062978539186908fe05380b3082d08ee31b82388467051c09b400f95aa003c06a89e88463103420380b4845b14fc4f64031845200c20e7c3450e19040e24781cf087610e419f8102839f123c21281cf02060d0421f422996ea10ea044c089115d088629d8a22842b1274460413f85d62302033c2f914f2126409f8066841b14c4571420b8a7a2b6a104c0e30932128c5fc4105839204120a5c343065500fe0a58ac5029600fc5a0414b82960bb41848ae883e71afc24241eb814e06420f3c53112c901f616289c2802b005403e4103802a040a06ec01501b9035600a80d4811300540444005802a00120f2c0151165)) (q (ReplayFast.packedGroup 6 0x3c6495871f122903b607b805681d303c408980ed0b8a03a47ff40f181e2018c49f40e98a4203a2089c93f0a42044c07685c48227018c078ca4915720b145a440eda07e03b42dd893f0dc203a2076cb6f08f2015c0008a4916aa40a455c8b7f01e21abc07640f196de015c20e88c309a22df2076cab716f903a65c0853716f9038e35a84790302165421e40dd8a8e068a065c5b50a3e170a05fc335039500ce26584bf00661622009c4c9097e004a057c90b11e606b44964031815e00c204ac5ab083a26e2049c93300c62912047cb2d161e0d3c57140498a7e275a022c1ff0675010652581d880530114014822f1b2201040148045045e01240978e18809300a403d8045045e3dac04780491f45023e022822f01e600a403d82550246025403f8ef91e56248444486050626405434285f10c66024c0b04049817e048c04a8ef9058e3caa022c029110603a481b4029860e00a414e837b206e0d2c136402f9232254c162892e805300a436a806f01e20c2c1218253008a0124065402986160924121802901ba023c00c802e811f00a41858243049203b4183830b0492090c01486d5037e051c112889d011d037606e80ed037e038c0a340ed838a08da06ec053009a032e11a8176805f0d540a940298056006c185830706aa054c01481eb028a044a014c02f0052006c0b180dc80f701ec126830a80f7032c03d80cb01da2b0409d8937046e051a09dc22f029204ea0bbc225028d052656082a2828f23c447982c511e904ee7fe81de81db3ff448040cb9ffa22a202bc05712e6032c5d8882101a9032e58082c514e6018c4b940c1858a243a02cc05901961bfa04ec48908ed00ce0098063035222bc06080328027133c24681a9115e067c04e80330026219429880a317ea03dc45c403386860522009c4cf033e12340d488af02761714290857f068622d40bc81c1002621ac0768177006504ee0cf809d035222bc09d834302922fb204ec09d16b2051a09dc3430a622d9c0a3813a833f07542e2824b115e258c29e895880b7016c0cf424b899e15fc45781a90686123406c80c5047a19ba0eac64f1625068e24e86a901f5036e0ea81a301b5091e2ea87130c8a2b0a080c537020107260e48c108397072c1238a5883972fec1258add12ba0b145cd81cb02232d9c290813502210946290800481ab0a0429080d48497240c4ae424780c62572007c00f06d62dda122c911058a249a10bc89d042d08fe2318239893a17a407d4023860e008a118cc3315e60bcc5d3405b8886016a117c853128908ae47e894b04b2261a050c5c7060e009405041cd839a268a111c1f5047908761f4850c842745cc11c4011845e0dbc008420f86a640d4819420d88ce2302102c49d07ee0812104c49d040b12e41c4821283ff03fc38941d791c6075c54f41db8a9632fa0ebc0f718b1074e231897a83a314c44c2419b83362ada0e7c46308d225720e6c5311359070e29889aa837714c44cc41b9893226220d2c3f7016d06760e780fa83370c743678ac2832f10742d7419587e219020c9c47905f906364c780a28303053409b417b80960d220bcc02f078d05c629f89bc82db1344461416b8a62028a0adc53f136504f609e8a9d0a72299a057c425015d05560978194816f16ac05b413d8a7a04f201fc5410a7228c2012c025007e0d3c0da4153824204da0a6c0cd0a21052e29e853f13890526006857d01b1050611f827a824b107c4ec411d9606045629b8b0681d714f4491406780ce03aa07ec181026d03ae657853b1439039629e853f13e5038629e853f13c9036e18582e081af11e45b340678a7e14dc510406380ce018c14e8aaf113901be059830a80c7019c06d806300de124c06b871481b7019c06b80da816302c4547896881b7019c38a802f02de06e40b540d78dc2165c1bd4025840a009417c8a15168902c66328ac718c5027e1c28b9c80cf019c1a880b1005a0a74000809e81a740dc14e85c709f203842e540c795d614f4581406780ce06e403d81a500cd02f629b8c72817707dc11e406780ce05bc05cc47b16cd02d61828a0705e20bcc55940678002043c05a811904b6097443380670a6a285c5148a1d13ba12640a04067970e32fc6568067193102d612d825d0a6214fc4ef8a1f1436019c51740a59f763e442958fc0813f054427c409b8a8a06ea048c0910a7614e429b89f48123067429e853f13f5000681f800081172c8429b8b1a80c314dc624405798a214dc626404f8a6e2c9201ec09104d100d629e8afa801b29d41b8800c80670eac1d48eb28003060c000401586721902000c10f0001004e11c80c7049500464218e22801f37cc1b78f52801701541a4400180020de400088ea800b1b04007400180021ce415440018026148405a818f000a000418b82eb001640dc1238930801703cc4bc898513320df44d6400180260c3c153827d0b06457413980110446002c81b82b3211e165c0cd80010b81002e009827d031e00140798053006a002c5fe805717e9002e2c1813101b10016009818f002a11842e0815b0b22165c15980f300a6002c18b86a705d600140e1803510ae453c017819305c611842b5830f054e03642be85cb006602f401e82cf0cce19a484e8659039a099c15f80bf0176370a01ec461024a0d9416b403387621662002c31705d611842e085970566) (ReplayFast.packedGroup 6 0x18d432580bf123e024c063881d116209bc02482270e45031e81f800908f2021c0b486cf08c2031c1a98824818f108481f800908f2021c363864b123e024c31a86c30d6601cc038826f018e09c41a781830e41031e8158105052211fc3938227102d02fe04386c30d661dfc3bd877d08420a443c34093810e1b0c35987c90f8a107c14887d0810f01cc03b81f11fbe2072028c84110c2014481f882e80a300240398077069a1b0c35984791006015c55b885a809340fc05f880e806b2a941a78a608067134404a402380922cca00fcb8d012500462e38022801f154c223827e80130d542e28009001e148400080111221003e000800f0a6e002400f835500272a041a78146801f0004004816b153900261aa801301c6170401a801f0012003c00881c9188a31fc19c84d10526169c0b08c6e8023007c0718013018d003e00980e3024d0026009800f01c617042ca835503920d5c825803308220024256801080271714290801f06aa004c0a3834f1301004e2e28521039a17042e2801f0a42063c0a485a706aa06ec290853f002603ac0e84013869e23f2007c5c10b22003c1aa85c50a420534013815303060a9c076400f801e038c00f8355028e0d3c63f400f86aa038c028800f162a031c00f400f80a20a9c2e085a70b2217141aa800f00261484493893501d624aa007c3550b8a14840a68051003e134419682a70a1e17042c881c1015e138c36b8fe5010e0c5c493893502920bac007829b1fe224aa043c5c500a214840a682a7038202bc2c1800f035d014615385c506aa0144290814d030603ca028c293003e134419680350b8a143c02885d709c5014601e81ab02de17042c880510b960efc16d405184ea17042ca8ffd06861bcc043812f019a270421d8051047903ce01381530b821644076c32f0a29009e0138afc81c715ac00f835501c603b408281030a6e1c4463e40ed803e0d54067cb970ad6033a071c56b003e0d54082818f069e02f2019c12f0879007e7fe80ed16ce007c65d8537198d007e1aa8ffd0b82169c00f80ed16ce038c019813f0a6e288c63d8147040e0bac079413f990a28ac0e4849d08ce04fc10340f388ce0692019c0331955038e29f80e281db3ff4076853f133903b600f85c10b4e3ff41aa8997135224144c1803d01d712744f4814905d60832071c53b197100ce29b8cb08027172c13e84cb0026162200fc0e30b8216447fe801f006603ac4fb853f185903ae29e8541144500ce2e580eb0a7a32e413e8033028d03ae61b827d00662fba071cffd0a7214dc616801f803e170201ac0350b82165c07982b31ffa038c0b58a9881c7038c01a8ffd01d6060c0ce40eb8316038c01a8ffd01d63074076853918b903b607180eb1ffa00d42e2852112ed03ae0c7818b01c603ac01a8ffd01ee060c45b80ed02ee22f20c5c0e3006a17047fe818b032a007c07641959ffa00d4071818b032a067647480f718bd03b607688d8832b038c0c580eb006a3ff42e28195033a03dc23188e70472151c472419d8b8a3ff401a80e30316065462e853718a50656290897701ee224a0c5c5c10b223fa2071c0f301c617042ca80f30dea00d47fe824081d700d42e080f30b2a3ff41aa80eb18821bd461080e30a723212075c5c10b2e03cc15983551ffa00d454180f70306232a01ac5c506aa00d4075818b0a4225bc0c580f301c5062e1aa80eb006a170407985c50b2a3ff40c589c10dea10f42918afd032a07d406282db012106560798152831731140c0c537187d03e62978c6281d703ac5b380cf869e041201ac0cf01ee00d42e280f90a42060c44b40f9819e03dc01a85c10b2e03cc1598183085623bc29b81d6819f00d42e0859701e60acc48e8b67155614dc54f4035831e17042cb80f305660d5401a80cf12220d545b380f5950e14dc54040cf806a0d5407b80cf16ce060c4648537119d033e07b803506aa060c4454035806a033c075c34f0291033e5b380c7869e0722056c6ed089900d62e0859701e60acc01a81c5027500d601a85c10b4e03dc07a80f903060a4c447854b083a118c2ea8103033a082438683f50dee1c840674035818e060c075803501ee22ac2e0859701e60acc29b81be806b00d4063811c806b031c07985c10b2a3ff437a803515ea14e459b40358b82165407986f5015a031c01a8355032a060457c85331675060629c818115d903ae2e0859701e60acc0638a450b82165c1598b8c818f17042cb80f305661714290890b01e6031c071c5c50b82165437a843d15fa14841aa80e30252054a063c5c10b2203ac0638fe90386228a063c0c701d7171429085c10b220d540e580eb15da14f458740eb8b8a148401a80eb0416051a075c0f701d6229c579818b02ee2c920e5c0f71fd2222201ac5c10b2e03cc15985910b2a291c5998035161203dc29e88ad1fd22bea01ac6f5006907162a5823e838717042cb80f305663ff41aa81c3147629041a78a36838703dc5818531160906fe51f80f7114d06b66f1844b1c7106a647c8259128d067e2908470832b2bc429e8b24830314dc0a3810388ce0812013c02b004e040c1d04033899200ca09cc52104f204e20bbc3350329058e0e189a082c3107c33184328293079c0a3c149028e296a0a4c06312c5051e5718105058a2e744b18145a056044209dc16b1529044e4db853f1529))) (q (q (ReplayFast.packedGroup 6 0x4402280630a6e2a42022c53702c6004601980111fd201c401980111fd20184031853d14c90046022830f0066171c008812b033e01a413c80590cc10116024807300c2018c05c80d7207e044c03e8a71008a29fa030c2c516c224a404180b900c1020e0418aff16c2012458c903f00fa025c585408392522d8406b80618a6e226a021c3f300f900ce030853f010614f429b80330086022c0438ba5179e04e44a6408b827e010c5488a650272244a043c2c5113624a409c8aee810700cc09f89b510da279a030c033027e2a2c5b08bc8808701f4021813f00c2020c53880d71225020e09f8061147a012409d8083008a40fc53f406181062d840248083008600cc03082c5207e24a403e8b0b01ae025c19340838066010c03ad02b179640fc03a807c80c30b1458c4043827e01840218a9080c3022c0198061058a2f22030c061058a022a030c0330a6e2f3a019c00908f600ca021c537151500ce03e813f012640fc019804314e229fc0308a9107ee2a2c00a804880c340ac1a78a8c8087018403e8043207e31a464d902b069e325a030c07d0066010c81f800908c20fdc0248c6901ba3262021c0930086018429f8a0104a225c2021c07d0a6e0ce481f808300862314446834f1206234a021c0490b5a0a4c00484610086046c09284df0c11020e0438b20808714fc004846101061abc07b8049052616b408d84df0bb202544ed8251141900ce049903f00fa04fc09d88d11632015c633829301ee262c4818c91191e0ce40198042827f018c093812b8a622642093c0631319045e031892882230dcc03e410b837e2c0a082c36f00f9040e19c807c82030af437e40ff8286002a04fc09f0a9e1514660409b996e026c65c409f83b632f203ec10100fa2b9404f8b9f00fa0b140a4806314b9027e0a3807d020a0524128822c80fb01f404f814904a2041204fc147013e14c408180a2813f051c2988ae7058a2e8203ec149028e042c04f80ff00f9042e03181b0813f027c0a4810509ca0442080c10120560722066c0cd0275040e031814881ff14fc0a340f3914203dc51a40ed88ce02da075c98301da2f0403180eb150503b60768a110a7e31ea076c98304a2321429b8c7a81d70b1458840df976609dc8158bb512921b842db8bad069e2e62001c00301bd03a600190ac81cf0fa425840e3905a2dea066c10508da0992063c53717a502fe05f81dd036e079205fc1bd021502667de82bb1f01025e233819a812711e4004408d9eae0ab47624087a0562c7456f903f069e2c2a03bc537179101d61a78bbc80e714fc47f40718a7a25aa024cc070087264c64e80430a6e32a2021c0631526010c06b85210ee240ac6258b2318e2328c19c82930331010e4c980631526118400485cf17a1000e021807300ee01c40018855011a1cc2001c09300e601dc04380491082000c02b80750c621ae41a685f9105d01d60c4808680072104001807300ee01c421581f101c61b1c31a826f02be0a3c09d4049810e01cc03880490dce18d40ae404980ee01d4024852f0a5a025c22b404980860124434853d1fce2062043c043010d024e021800301261c743988725019a1c6a049c09300e601dc0c486310d720c0c42285311099024e039807700e22154046c1f3083e108441285f91079021e39685310e4d010e0018087018e0264073804306aa031c04c8093011a02fc074875b0a82089c3d140e9819a0b143ca40cd85e6033205fc07300ee21843d688ed105d010e04985c7008602fa073c7a7058a1e0a066c07300ee0c0c35d8a78817f11840638099012602342398227019a02fc3b48541102102fe0398077017e039c2a0876502b21d8a073c2c50f45033603980771082015c40181591029031e049829d0566024c14e8a54813302343b0853f0fd9024e049808d0022237a049c84b0125025e8158270812701d404c8097012601c40b28e7c8133024c0b28093012e02640388075018e0c1c73b40c7818e0bcc17c87c0818f1e741788798813301c403a816501320c1c0798e7681331f6c3fb807100ea39fc82680e91ced025e049808d22b203b2049c08d0126085c10c80b30ba1024e07389070a4d0236046809300ee01c40bf8cf701d9024e04c8097011a024c063807100ea413473b807500e2039c8358e5f1cfa033422580ea818f023404b821300e2023403a8e7f013239f407380971cee03340634093812e480c16580930132025c046807300e239ac7368e6501e717343fb87db01d30bb43de40c78b9a03ac430849710a9026604b808d1096403403b807119ee05fc282884f0b4a12bc038807700ea39e405983e9013203a41384097844e171c2e58097011a059c0bf4097a0721a2c04b80c681db059c2e540eb8fc620f417887ca81d3045c2ed8e72811b023407488170a622062074c5330a7a21a2071c07300ee01d43f4884101d2015c37282d8819b41ac2db884f08bd031e06385390a662202063c81b0a5e2062043c0870599024e14a9030810f01dc03880750b8e241c0498cf1010e33da049d0a3120d021e14a90508007000c028c47b0011012684389068007014400080490f06002423c881f0ffe40fc414807100ea21542568177093a03fc40886750e26247c14d87cd05d6089c18b81310f4e1c94095839f01ee000c7504049801211e481f846100e601dc03880870d8e) (ReplayFast.packedGroup 6 0x2f4033903f002e03ac2a5801d001211840108010806f019c006818f002e00242308037195601540be838c806f1074033903f002e0074006800908c2091c2a5803f006e10c436f820680cf40fc03380cf002e14dc65d4067801200a481f80170006118459f8cc719823234032c2930b62040c26881a680ab005c0048461048e0882028c051141614fc62c40518126014429d89fe80a3024c00b800908c2091c29d8a04806f063c0338029828a003681f800d0006024c4b78055002e03ac2d88293001211844c0810309a2182420f8010801b024c028803712f600f40068028806f01440c180370d5e10740288055002e0024230805d00b226a202ec41b1fca1274068405180aa024c0288017000600242308997007e015c20e84310d5e05b44ca40558092013600b804b80b224ba01bc0030012118401b4049a07e249a00bc903002d011e049903f0006233c07b8c44807f01440c180030126015c07b888e806f40841e78103112100a647d853f12e900762d485ab01d5006e02c8aa28007000c000801b20562a74001903f001211840008a81153e014409d801501ba028a00dc0030002006c3c480d5122d006e001903f00121184000818f02762a0454e8a99048e2a7a006c00908c227a4175838c800705ac000d03f003a000409086a7154d000600080630006003403d8131056e22a400bd02b007900360018001001a118401f80a70322041c07e8a1880070034031810f002e006c001804d008d000e00d8063002e000408780491dae00a481b8e91000600dc4b7893b00960174008404b802e3a440318461085a04dc0a68ef4806f018c00b8001021e012476b801b00523a4406c800392ae24d44c4897b0582118c20e8ef9026a376c01b80ad093e126c00183130d0e191430880e88053006c024801700c6043c000800d020e04c44a8802909623bec02581d31311012e0878063093a073c4b7401b8092005c76b8063021e0004006897f1256015c15c801b026201c4014401b80c600344bf810f00ae10744cd85b3002e3b5c15985970b42006c24a80e709621a6c351821d09de265a00dc01b1df501260068063002e0154025805500920004006807f12a218541cf801b8036004202ac04900c60034087804d00022544258839f088a25bc020897e809b249c49584631249012603181071432012423082328093003403180170092012e023892a8093003400b82bf002212b400d8f6c808f249c1c68934807f018c071401d80020072006c017001900ee01d808b01223862006c0790002272c23d800d060e164408780631fce0d0c032803b9f6e0444709401d801a0c1a00dc063003606e44bf401b80c6125c251899a802f00340008063045d003600080d2800b171424785f9021e001400d85210b8216540068017068e10dc57e81790476054a00dcfff000a17042ca8017086e124424785f915fa054c06280810445001624485f90012006c00e84ad000a253c00485f900660044244848f092e021c01d85bd00b22f7201dc009082200ec7e940058bf2004424484ad021e00242478049000a1044143804700c200fc7e98fb1010e08aa01fc499007d001602485f900221224256810f091e07040258005015e0b1448b40059eae044404a8df5000a3d52025c49900a90126244810f001203c2023c11f00120a1c0d480150a763ebc04389f08077018400a8baa803b0044244848f0bf2002429f80e50df2038429e814b13e21264043812c8037123c024401786ae1d4482580170036171402280c503ea02ea00dcb670821005e1ab904b087a1d440068017007600242e2801b047a043c036401b8b06050200bc43d025e0112006c2290912006c00b8019003a012c21e80470019012e114804b086e00640264055892e0432029cfd3022238ca026c5f902a5003602a8053009a011411e84110b06003206cc5ab010e0852068c101053502fe0208834813f17e406f409d810e068a04dc49d010e12ea03ec38300f9025e1b1807c812b0dac03e409186d201f2045c36500f9021e233807c808311a403e402980c600a2018c1a101b500762478030802b0fdc03e4005a0aa3fb402381350012001404e82112089001682a8005205600542c185e3026a1b7400e807d069e26744828977067211944e8401d800a40fc47e853f1301005600280d107da00543b885bf0b8a165c230813308f601f425382b50af203c404382eb045e01040d1854300390106019898905e6249a00ec58700820b8200ac13500110016048800501221dc4048808b2056231c06884a7003a1b7411e858107da171c2638133206e11e400881c70af203c44be80150f1603aa00ac07d092e1e2c2bc899d002a25da045c0910b89007604880d107da01f41298771002e00742e2847b017e022a048c5830bc61b7411e4087810e03c2045c57901e208bc043c0ed048a00ca02ec49900b9020e17980b680ef027c04d400d801a01f203aca9f00c6268a039c33500f901c6232807c80c30fc403e4059869e01f2024c5210121011606c807c80672efc2988bc28023011403e8011006601240c28bc707ee01d45e74049808a00445e48059179e0044022894d0092011403e80110a4202e43b880d7178e2ef400a80de80b301140088076808b060c01940118022049c00880611515004600881170022018451e401180c2)) (q (ReplayFast.packedGroup 6 0x40758037007e040c20e800b0ee6001c81086af00ae008416280418a6e2cda010c13b002a2a8a005c2fd01d600045b385c5007e00dc081800d004206140058007008204bc0fa80430916026a021c34300863adc1568f4a8083000409b80ff0089002e0c2800116ce0bf42e2850f007e107401b8103001a0fb42f783330d3201f402f81370286002c782844b1f91008609481230242009c02287730bde061400880211d6e02447e48059094606745524021804200fc0818059006f01740254021813a040c010400d85fa2d9c0008095000e00342208071007e02640438030801b02442fc86ef00620054020800d006d00c609d8031009e14dc033404f858a013a018cb29058a00c204fc071007d02460488537013b00cc58782c51501024601980911629026e25984ce813312cc061409596ce1dcc2e085911fce0f02049c099012a024a04cce1702223ef2049c1051c3102461628a8680a7014c08280951c7101ee24b84a3003501e61228032805f01e4081807a8007000c017402580060092044c00301e50216001823080df000c03740818006254203dc003023101e600180b480ef000c27c407580062f52019c003006501b600180de80d3000c5d5406780062f4a031c003149901460018a50809b000c529404b80062f72024c00317c9011e0018ad0806b000c567403180062f62014c00315b1008e0018bea803f000c5f1400f80062f9a003c0010062001c01182c5001e0074179903f003e00a409d401f94de1c0405b400f8062008c00f82c50002003a00fc01f032617e40188023058a000401a8a888047001c011801f029e2c1c0cf80508047007c06b8200803f000c01880010af2001c023800f058a000c0188001000e011c00f80f10bf209144e585b50095007e00180010062001c02385f9048a007c23c8579096a021c05b83110cfe3eba00fc479000a17e408488bb084e05540a94007a07e000c018800700020b1400f891d05e6244403880b701e2272c2da80591231007e0188007058a000400f89030092019c0008031000e0b1401185ad05e61bbc09d804101920042024c031000e0b140008062804700c400382c500ea000400f8031000e0b145c7401f8062001c1628001207e14842e2819f0172118409d801f02e201d200fc2f3016e056c54040078002001c485801f033e26bc51f401f8002007c003c1f9000e01240038023207e067c587853f1391008e003903f1629001e038841d009a0fbc0348007167e2ca42d583bd093a0aac25c86cf063a1bdc81084dd1661001e1f7819f000e01c42c285430346008a034c00307de000401e857901e21c240d1404d809a148428f8059166d019e5518059150d017659682c5153100c6001805d006211cc033803280bb000c018847901be11cc23d8461000216d402e904701e10176001803300d216d420e800100ba411c2bc4069800616d4823892080633ff4001806d006217e4019805915a601dc7c080690b8901de00285f9057e02a478740318006037c1aa803080d301dc03685db03de07a40f68f9f1c623d4c10f8fae8063000c03c807700da01a4019805915a601ec0188fd70ace1b2412780988063000c569807b006610740408fbd00623e0415f858d09460042018c003060e00c404240818b9a12cc7e9407b800602cc0378fbd036a0af415d8f0f1f02100c07785db05d101e6001806917d614dc5f1407780d200f2036c003000201b42da82fd139603c40438041013e00ca036c00300d201b42fc86ef01be01040638bd880db000c019807101be0014043811100b2111c5ea89cb0b2a02a421d812f1bc101a6001902b207e00cc0338b6700b2254a033c00308c211e423d80df083a019c5688be317a6017602e849d02ad019e20e810320421abc02c805780062f9c5ea805d15a5015603b81030161006e000800303f604ea007c5f900aa015c23a801b0112148448885f908ea123c05580890a42055400785ca803700f42fc80f500ae032c00d80638a5e028a02bc05701ae257a02bc95f205604ec02b809b0d9a3f9407d80a30a9e246202bc5f9122101562fc805500ae018c0338a630a7a2a02033c13b0146019c04e854f14d214f454c406780c22432031c05700aa000c2fc848902aa02842e5405780ae02e409e404394d2010c551405780aa17e423c8b67019a04ec02b8087031a068a02bca630a722a1a02ad02b02790026004802900ae007402a8003093a037c043812d000228e202ac00300ae037c162809b0d9a3f9407d8543124a0474034805185062c0a023c0c1124900a601480470002243a014c029008f002403180b908f60bf401fc00301be0474162805914ed00de62b8c3f036625d2014c00301be0b1449240218006037c00086ef0f610076001800113a9003608a800301be0b140c340098006037c000903f0f61000e049903f000600740c08093031e000c02b801d207e0144049800d031e000c02b800908c2007400a820705d602dc07c401d812600340c780290006015c81f800908c231146328c57071a14fc17582071411000e0338029207e063c0c1800908c200740018c77008e083c6374003803a019c014818300060024230841d0042127425d86cf063a40841e7810311c100860c7801700060024230803f195e2ca4658843102da1aba00ec01d0a6e00da00ed03f031e) (q (ReplayFast.packedGroup 5 0x460038059000a11840088cb9165a00540414011800a11840008103002200545588020800f0014230801300b2001c02581030021004e03a8067003200d2001c009002e003c0028473001a000c23080130066006c00e807500ce019401a401d803a040c02c804a803b14840fe401b8002016403140138002004c0b5800508e6003400b801b058a05ca00dc013000a0024081800f08e61184001852103fa14c45564013802e0014239808f002e00142398001058a004c54c4009801211e4002400f801e2ccc2988b3c801f003c162800102d62a7a007c00f207e00ca007c017000a11840008029001e013400f829309a211e40368103032d006620e800508c2000426881030a6e408402888c30d5d0046198902080070014000847300f200f48158002801b11ec002c355000a00047fe807900070164001400b80020242003c049002a01d2002c2fd16ce157c008832d00160034040806f000a0bf45b3800707be10441e2808b00aa22740178fc0800f004404b80068023002c006808100022d9c00e82fd000a006c0188061002a00941f6801900de157c00883e5004500960668af9058a01a2011c3c302dd00461f58a2d064205ec008849900a5006e00d801515562cfc1628022803b0064005800d000a2d9c17e8001000e17bc1f18025003a006c25e804f0d9d009601884bd0d9e0c740088499017e02c47ed4019800a2d9c00082fd013e40fc048400d8b82165c377800b00de001405982fd16ce0004048809f001a061400c802702ea0d0c326815303c6122c202806b00fe133c0a881e107d2080c131802500b2029459a4019830a00340008b6705fa171400286ef0122027c01f800b00de00640818073005607dc0f7812900fe042c0238ea906223ac2015c00b00de011401d8405010900660c2800d00022d9c17e85c5000a1bbc048809f007e002c0378fb7006e04840158019005a086c01240379d6e000409b8f0503ee0af47d38311011100360008005001a1bbc09785c10b2e002c03782fd030a00ec012803900ed00361d081850a29001600582fd16ce00042fc800500de015c006904f0b2a10ec21c812f006e024401280930bde016a006c057001601bc00685f90b8a2d9c0008041026e12b40f7809100fe110c1cf40418212020201bc057026e413c2cb80270212054403b400d85fa17e45b380010122016402080368017002c00689cb0b2217e42598ff1018500362e282fd001617e40068b6700021dcc258800700ae17e40828043012200840d6812f03ea004403d808c80af00142fc80a8801740fc005404f90620042005c00b00022d9c021c0590121002e00682fd16ce) (ReplayFast.packedGroup 0 0x284730006002c006800f0006002400b8001000e004409d82c51725)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33519 : (runProg 6 (evenMask 217) (s33519,get4 s33519 0) p33519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h35 h46 h54 h64 h76 h79 h80 h91 h94 h99 h100 h109 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s33519 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4486 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1022 u92 92),(R Z5269 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2055,(R (R Z5679 u100 100) u127 127),Z2055,Z2055⟩,⟨Z3380,Z6817,Z3380,Z3380⟩⟩,⟨⟨Z247,(R Z4711 u117 117),Z247,Z247⟩,⟨Z1226,(R Z5384 u114 114),Z1226,Z1226⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5806 u114 114) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3611,Z6986,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z469 76),(R Z5066 u20 20),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1578 u23 23),(R Z5466 u91 91),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2657,Z6104,Z2657,Z2657⟩,⟨Z3861,Z7266,Z3861,Z3861⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5159 u20 20) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1837,Z5569,Z1837,Z1837⟩,⟨Z2914,Z6512,Z2914,Z2914⟩,⟨Z4280,Z7623,Z4280,Z4280⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z5295,Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z5720,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,Z6859,Z3427,Z3427⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z4953 u91 91),(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨(R u121 Z1271 121),(R Z5408 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2412,(R Z5829 u109 109),Z2412,Z2412⟩,⟨Z3666,Z7115,Z3666,Z3666⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5089 u20 20) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z5485 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2710 124),Z6204,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨(R Z4075 u100 100),Z7334,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5180 u20 20) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5594 u100 100) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z6628,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4322 u91 91) u100 100),Z7699,(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4623 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),(R Z5322 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z5756,Z2189,Z2189⟩,⟨Z3501,Z6884,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z341 7),(R Z5015 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1350 28),(R Z5428 u91 91),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2485,(R (R Z5861 u114 114) u127 127),Z2485,Z2485⟩,⟨Z3735,Z7164,Z3735,Z3735⟩⟩,⟨⟨Z611,(R Z5110 u20 20),Z611,Z611⟩,⟨Z1756,(R Z5509 u100 100),Z1756,Z1756⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6284,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R (R Z4142 u20 20) u100 100),Z7508,(R (R Z4142 u20 20) u100 100),(R (R Z4142 u20 20) u100 100)⟩⟩,⟨⟨(R Z912 u114 114),(R Z5209 u91 91),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1971 u118 118),Z5620,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6713,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,⟨Z4371,Z7793,Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z4671 u127 127),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z5362 u100 100) u127 127),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2242,(R Z5783 u117 117),Z2242,Z2242⟩,⟨Z3563,Z6911,Z3563,Z3563⟩⟩,⟨⟨Z410,(R Z5044 u114 114),Z410,Z410⟩,⟨(R Z1495 u94 94),(R (R Z5447 u91 91) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2576,Z6016,Z2576,Z2576⟩,⟨Z3805,Z7225,Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5131 u20 20) u100 100),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u35 (R Z1791 u3 3) 35),Z5537,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6432,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4203,Z7580,Z4203,Z4203⟩⟩,⟨⟨(R Z968 u91 91),(R Z5234 u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u71 Z2012 71),(R Z5640 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3324,Z6759,Z3324,Z3324⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4500 u100 100) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1046 u23 23),Z5274,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2070,(R (R Z5687 u100 100) u114 114),Z2070,Z2070⟩,⟨Z3386,Z6824,Z3386,Z3386⟩⟩,⟨⟨Z270,(R (R Z4906 u20 20) u91 91),Z270,Z270⟩,⟨Z1231,(R Z5389 u127 127),Z1231,Z1231⟩,⟨(R u126 Z2386 126),(R Z5811 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,Z7012,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5072 u20 20) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5472 u91 91) u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R Z2663 u99 99),Z6128,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3880,Z7278,Z3880,Z3880⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5164 u20 20) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1879,(R Z5574 u114 114),Z1879,Z1879⟩,⟨(R (R Z2928 u118 118) u128 128),Z6532,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R Z4292 u114 114),Z7631,(R Z4292 u114 114),(R Z4292 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4591 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R (R Z5302 u114 114) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R (R Z5731 u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3443,Z6869,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z322 71),(R Z4961 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1290 28),(R (R Z5414 u117 117) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2427,(R (R Z5836 u109 109) u127 127),Z2427,Z2427⟩,⟨Z3690,Z7124,Z3690,Z3690⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R Z5094 u20 20) u91 91) u109 109),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u65 Z1704 65),(R Z5491 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2729 54),Z6224,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R Z4100 u114 114),Z7364,(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5186 u20 20) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z5604 u117 117),Z1928,Z1928⟩,⟨(R u57 Z3029 57),Z6668,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4340 u91 91) u109 109),Z7718,(R (R Z4340 u91 91) u109 109),(R (R Z4340 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4631 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1169 71),Z5333,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u35 Z2200 35),(R Z5765 u109 109),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z363 71),(R Z5023 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u60 60),(R Z5433 u91 91),(R (R u28 (R Z1417 u12 12) 28) u60 60),(R (R u28 (R Z1417 u12 12) 28) u60 60)⟩,⟨(R u80 Z2493 80),(R (R Z5870 u117 117) u127 127),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3754,Z7175,Z3754,Z3754⟩⟩,⟨⟨Z621,(R Z5117 u20 20),Z621,Z621⟩,⟨(R (R Z1762 u100 100) u114 114),Z5514,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2828,Z6356,Z2828,Z2828⟩,⟨(R (R Z4160 u20 20) u109 109),Z7535,(R (R Z4160 u20 20) u109 109),(R (R Z4160 u20 20) u109 109)⟩⟩,⟨⟨(R Z916 u114 114),(R Z5213 u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1977,(R (R Z5626 u109 109) u114 114),Z1977,Z1977⟩,⟨(R u126 Z3198 126),Z6723,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4383,Z7812,Z4383,Z4383⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z4679 u114 114) u117 117),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨Z1209,Z5368,Z1209,Z1209⟩,⟨Z2253,(R (R Z5790 u109 109) u114 114),Z2253,Z2253⟩,⟨Z3583,Z6927,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z427 65),(R Z5050 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,(R (R (R Z5453 u91 91) u100 100) u127 127),Z1499,Z1499⟩,⟨Z2620,Z6036,Z2620,Z2620⟩,⟨Z3818,Z7232,Z3818,Z3818⟩⟩,⟨⟨Z683,(R Z5138 u20 20),Z683,Z683⟩,⟨(R u35 Z1822 35),(R Z5547 u117 117),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6448,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4223 u109 109),Z7599,(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩,⟨⟨Z1000,(R Z5243 u117 117),Z1000,Z1000⟩,⟨(R u71 Z2023 71),(R (R Z5649 u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,Z6773,Z3341,Z3341⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4523 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,Z5280,Z1051,Z1051⟩,⟨(R Z2077 u100 100),(R (R Z5695 u100 100) u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3412,Z6835,Z3412,Z3412⟩⟩,⟨⟨Z295,(R (R Z4915 u20 20) u114 114),Z295,Z295⟩,⟨Z1235,(R Z5394 u109 109),Z1235,Z1235⟩,⟨(R u126 Z2393 126),(R Z5818 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3645,Z7044,Z3645,Z3645⟩⟩,⟨⟨Z483,(R Z5079 u20 20),Z483,Z483⟩,⟨(R u28 Z1611 28),(R Z5476 u91 91),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2667,Z6160,Z2667,Z2667⟩,⟨Z3884,Z7284,Z3884,Z3884⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R (R Z5168 u20 20) u109 109) u117 117),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1894,(R Z5580 u127 127),Z1894,Z1894⟩,⟨(R u121 Z2954 121),Z6588,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4300 u117 117),Z7656,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5311 u127 127),Z1108,Z1108⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5740 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3451,Z6874,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z329 71),(R Z4987 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5420 u91 91),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5844,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3708,Z7141,Z3708,Z3708⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R (R Z5098 u20 20) u91 91) u117 117),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1717,(R (R Z5496 u91 91) u114 114),Z1717,Z1717⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6244,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4119 u127 127),Z7371,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨(R Z887 u20 20),(R Z5196 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1952,Z5610,Z1952,Z1952⟩,⟨(R u57 Z3033 57),Z6684,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4348 u91 91) u114 114),Z7724,(R (R Z4348 u91 91) u114 114),(R (R Z4348 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4640 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),Z5349,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2228,Z5771,Z2228,Z2228⟩,⟨Z3524,Z6895,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z367 71),(R Z5029 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1447,(R (R Z5437 u91 91) u114 114),Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z5968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3760,Z7185,Z3760,Z3760⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z5121 u20 20) u114 114),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u35 Z1776 35),Z5518,(R u35 Z1776 35),(R u35 Z1776 35)⟩,⟨Z2839,Z6384,Z2839,Z2839⟩,⟨(R Z4171 u20 20),Z7554,(R Z4171 u20 20),(R Z4171 u20 20)⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5217 u91 91),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u7 Z1987 7),(R (R Z5631 u109 109) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6740,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R Z4399 u114 114),Z7842,(R Z4399 u114 114),(R Z4399 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4690 u114 114) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1215,(R Z5374 u109 109),Z1215,Z1215⟩,⟨(R u76 Z2275 76),(R (R Z5795 u109 109) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3591,Z6962,Z3591,Z3591⟩⟩,⟨⟨Z436,(R Z5057 u20 20),Z436,Z436⟩,⟨Z1557,(R Z5457 u91 91),Z1557,Z1557⟩,⟨(R u35 Z2629 35),Z6056,(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3825,Z7244,Z3825,Z3825⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5149 u20 20) u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u35 Z1826 35),(R Z5558 u127 127),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2885,Z6472,Z2885,Z2885⟩,⟨(R Z4240 u117 117),Z7604,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z1008,Z5259,Z1008,Z1008⟩,⟨Z2041,(R (R Z5659 u100 100) u117 117),Z2041,Z2041⟩,⟨Z3355,Z6801,Z3355,Z3355⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4539 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u117 117),(R Z5287 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2081 u100 100),(R (R (R Z5704 u100 100) u117 117) u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3418,Z6852,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z304 7),(R Z4929 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1253 57),(R Z5403 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2404,(R (R (R Z5824 u109 109) u114 114) u117 117),Z2404,Z2404⟩,⟨Z3653,Z7102,Z3653,Z3653⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z5083 u20 20),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1659,(R (R Z5481 u91 91) u109 109),Z1659,Z1659⟩,⟨(R (R Z2691 u20 20) u60 60),Z6184,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,⟨Z4056,Z7320,Z4056,Z4056⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5174 u20 20) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u109 109),(R Z5588 u100 100),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2958 121),Z6612,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4315 u91 91),Z7675,(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4610,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5317 u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2183 u122 122),(R Z5746 u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3491,Z6878,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4998 u100 100) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1343 28),(R Z5424 u91 91),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5854 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3716,Z7149,Z3716,Z3716⟩⟩,⟨⟨Z599,(R (R Z5103 u20 20) u100 100),Z599,Z599⟩,⟨Z1726,(R (R Z5502 u91 91) u127 127),Z1726,Z1726⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6264,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨(R Z4134 u20 20),Z7387,(R Z4134 u20 20),(R Z4134 u20 20)⟩⟩,⟨⟨Z901,(R Z5202 u114 114),Z901,Z901⟩,⟨Z1959,Z5614,Z1959,Z1959⟩,⟨(R u121 Z3058 121),Z6700,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4358 u91 91),Z7782,(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4650 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1197,(R Z5354 u100 100),Z1197,Z1197⟩,⟨Z2238,(R (R Z5778 u114 114) u127 127),Z2238,Z2238⟩,⟨Z3547,Z6899,Z3547,Z3547⟩⟩,⟨⟨Z387,Z5037,Z387,Z387⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5442 u91 91) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z5988,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,Z7219,Z3780,Z3780⟩⟩,⟨⟨Z652,(R (R Z5127 u20 20) u100 100),Z652,Z652⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5527 u100 100),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R Z2850 u23 23),Z6408,(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨(R (R Z4188 u20 20) u127 127),Z7569,(R (R Z4188 u20 20) u127 127),(R (R Z4188 u20 20) u127 127)⟩⟩,⟨⟨Z956,Z5224,Z956,Z956⟩,⟨(R u35 (R u7 Z1995 7) 35),Z5635,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨Z3319,Z6753,Z3319,Z3319⟩,⟨(R Z4418 u127 127),Z7847,(R Z4418 u127 127),(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4698,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1221,(R Z5378 u117 117),Z1221,Z1221⟩,⟨(R u124 (R u76 Z2284 76) 124),(R Z5801 u127 127),(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3606,Z6976,Z3606,Z3606⟩⟩,⟨⟨Z460,(R Z5062 u20 20),Z460,Z460⟩,⟨Z1566,(R Z5461 u91 91),Z1566,Z1566⟩,⟨Z2644,Z6084,Z2644,Z2644⟩,⟨Z3837,Z7261,Z3837,Z3837⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5153 u20 20) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1833,(R Z5563 u109 109),Z1833,Z1833⟩,⟨(R u54 Z2894 54),Z6488,(R u54 Z2894 54),(R u54 Z2894 54)⟩,⟨(R Z4266 u100 100),Z7619,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨(R Z1017 u92 92),(R Z5264 u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2048,(R Z5673 u100 100),Z2048,Z2048⟩,⟨Z3373,Z6809,Z3373,Z3373⟩,(R Z4468 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4487 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z5271 u114 114),Z1023,Z1023⟩,⟨Z2056,(R (R Z5680 u100 100) u109 109),Z2056,Z2056⟩,⟨Z3382,Z6820,Z3382,Z3382⟩⟩,⟨⟨Z267,(R Z4712 u117 117),Z267,Z267⟩,⟨Z1228,Z5385,Z1228,Z1228⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5807 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3613,Z6988,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5067 u20 20) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1579 u23 23),(R (R Z5467 u91 91) u114 114),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R Z2660 u99 99),Z6108,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3866,Z7267,Z3866,Z3866⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5160 u20 20),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1844,(R Z5571 u127 127),Z1844,Z1844⟩,⟨Z2923,Z6516,Z2923,Z2923⟩,⟨(R Z4283 u109 109),Z7624,(R Z4283 u109 109),(R Z4283 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u54 Z1080 54),(R Z5298 u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2112 121),(R Z5724 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3428,Z6860,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z318 71),(R Z4956 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),Z5409,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,(R (R Z5831 u109 109) u127 127),Z2413,Z2413⟩,⟨Z3668,Z7120,Z3668,Z3668⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5091 u20 20) u91 91),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u65 Z1694 65),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6212,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4087,Z7337,Z4087,Z4087⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5182 u20 20) u114 114) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R (R Z5597 u100 100) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z6656,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4327 u91 91),Z7701,(R Z4327 u91 91),(R Z4327 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4624 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R (R Z5323 u91 91) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u35 Z2194 35),(R Z5757 u117 117),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3503,Z6885,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z344 7),(R Z5017 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R (R Z5430 u91 91) u127 127),Z1358,Z1358⟩,⟨(R u80 Z2487 80),(R Z5863 u117 117),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3737,Z7166,Z3737,Z3737⟩⟩,⟨⟨Z615,(R (R Z5111 u20 20) u117 117),Z615,Z615⟩,⟨(R (R Z1759 u100 100) u114 114),Z5511,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2825,Z6288,Z2825,Z2825⟩,⟨(R (R Z4144 u20 20) u100 100),Z7516,(R (R Z4144 u20 20) u100 100),(R (R Z4144 u20 20) u100 100)⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5210 u91 91) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1974 u118 118),(R Z5621 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6714,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,⟨Z4372,Z7795,Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z4672 u127 127),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R (R Z1205 u20 20) u23 23),Z5364,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2243,(R (R Z5785 u117 117) u127 127),Z2243,Z2243⟩,⟨Z3568,Z6920,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5046 u114 114) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u94 94),(R (R (R Z5448 u91 91) u100 100) u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2584 u58 58),Z6020,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3806,Z7226,Z3806,Z3806⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5132 u20 20) u100 100) u114 114),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u35 Z1819 35),(R Z5538 u117 117),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R Z2874 u117 117),Z6436,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4207 u100 100),Z7582,(R Z4207 u100 100),(R Z4207 u100 100)⟩⟩,⟨⟨(R Z969 u91 91),(R Z5235 u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2013 71),(R (R Z5642 u114 114) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3325,Z6760,Z3325,Z3325⟩,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4502 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1047 u23 23),(R Z5276 u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2071,(R (R Z5689 u100 100) u117 117),Z2071,Z2071⟩,⟨Z3388,Z6825,Z3388,Z3388⟩⟩,⟨⟨Z271,(R Z4912 u20 20),Z271,Z271⟩,⟨Z1232,(R (R Z5391 u109 109) u114 114),Z1232,Z1232⟩,⟨(R u126 Z2388 126),(R (R Z5813 u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3632,Z7023,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5073 u20 20) u91 91),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R Z5473 u91 91) u109 109),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R Z2664 u99 99),Z6136,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3881,Z7279,Z3881,Z3881⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5165 u20 20) u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1885,(R (R Z5576 u114 114) u127 127),Z1885,Z1885⟩,⟨(R (R Z2930 u118 118) u128 128),Z6572,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨Z4294,Z7637,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4592 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u54 Z1089 54),Z5304,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2136,(R Z5732 u114 114),Z2136,Z2136⟩,⟨Z3445,Z6870,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z325 71),(R Z4963 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1291 28),(R Z5416 u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5838 u114 114),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3691,Z7127,Z3691,Z3691⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5095 u20 20) u91 91),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1706 u99 99),(R (R Z5493 u91 91) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2735,Z6228,Z2735,Z2735⟩,⟨Z4102,Z7366,Z4102,Z4102⟩⟩,⟨⟨Z864,(R (R Z5187 u20 20) u117 117),Z864,Z864⟩,⟨Z1931,Z5605,Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z6672,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4342 u91 91),Z7720,(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4632 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1171 71),(R Z5336 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u35 Z2207 35),(R (R Z5767 u109 109) u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3519,Z6890,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z364 71),Z5024,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),(R Z5434 u91 91),(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60)⟩,⟨(R u80 Z2495 80),Z5956,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3756,Z7177,Z3756,Z3756⟩⟩,⟨⟨Z623,(R Z5118 u20 20),Z623,Z623⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5515 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2830,Z6360,Z2830,Z2830⟩,⟨(R Z4162 u20 20),Z7542,(R Z4162 u20 20),(R Z4162 u20 20)⟩⟩,⟨⟨Z917,(R (R Z5214 u91 91) u109 109),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z5627 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6725,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩,⟨Z4387,Z7813,Z4387,Z4387⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4680 u114 114) u117 117),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1210,(R Z5369 u117 117),Z1210,Z1210⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5791 u109 109),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3585,Z6929,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z428 65),(R Z5051 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z5454 u91 91),Z1553,Z1553⟩,⟨Z2622,Z6040,Z2622,Z2622⟩,⟨Z3821,Z7235,Z3821,Z3821⟩⟩,⟨⟨Z685,(R (R Z5140 u20 20) u109 109),Z685,Z685⟩,⟨(R u35 Z1823 35),(R Z5550 u127 127),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2878,Z6452,Z2878,Z2878⟩,⟨(R Z4224 u109 109),Z7601,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨Z1002,(R (R Z5252 u100 100) u114 114),Z1002,Z1002⟩,⟨(R Z2024 u99 99),(R Z5651 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3351,Z6774,Z3351,Z3351⟩,(R Z4446 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4524 u109 109),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1054,(R Z5281 u117 117),Z1054,Z1054⟩,⟨(R Z2078 u100 100),(R (R (R Z5697 u100 100) u114 114) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3413,Z6848,Z3413,Z3413⟩⟩,⟨⟨Z296,(R Z4916 u20 20),Z296,Z296⟩,⟨(R u57 Z1239 57),(R (R Z5396 u109 109) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2394 126),(R (R Z5819 u109 109) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3647,Z7047,Z3647,Z3647⟩⟩,⟨⟨Z491,(R (R Z5080 u20 20) u109 109),Z491,Z491⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5477 u91 91) u117 117),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2669,Z6168,Z2669,Z2669⟩,⟨Z3885,Z7287,Z3885,Z3885⟩⟩,⟨⟨Z811,(R (R (R Z5171 u20 20) u109 109) u127 127),Z811,Z811⟩,⟨Z1895,(R Z5581 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2955 121),Z6592,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4304,Z7661,Z4304,Z4304⟩⟩⟩,⟨⟨⟨Z35,Z4602,Z35,Z35⟩,⟨Z1114,(R Z5313 u91 91),Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5742 u114 114) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3452,Z6875,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z332 71),(R Z4995 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5421 u91 91),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5847 u117 117),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3710,Z7146,Z3710,Z3710⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5099 u20 20) u91 91),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1720,(R (R (R Z5498 u91 91) u114 114) u127 127),Z1720,Z1720⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6248,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4120 u127 127),Z7383,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨(R Z888 u20 20),Z5199,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1954,(R Z5611 u114 114),Z1954,Z1954⟩,⟨(R u57 Z3034 57),Z6688,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4350 u91 91),Z7727,(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4646 u109 109) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1177,(R Z5351 u127 127),Z1177,Z1177⟩,⟨Z2234,(R Z5774 u114 114),Z2234,Z2234⟩,⟨Z3525,Z6896,Z3525,Z3525⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5031 u109 109),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1461,(R Z5438 u91 91),Z1461,Z1461⟩,⟨(R u57 Z2518 57),Z5976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,Z7209,Z3762,Z3762⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5122 u20 20),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u35 Z1777 35),(R (R Z5524 u100 100) u109 109),(R u35 Z1777 35),(R u35 Z1777 35)⟩,⟨Z2842,Z6392,Z2842,Z2842⟩,⟨(R (R Z4176 u20 20) u117 117),Z7557,(R (R Z4176 u20 20) u117 117),(R (R Z4176 u20 20) u117 117)⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5218 u91 91) u117 117),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z5632 u114 114),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6742,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R Z4400 u114 114),Z7843,(R Z4400 u114 114),(R Z4400 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4692 u114 114) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1217,Z5375,Z1217,Z1217⟩,⟨(R u124 (R u76 Z2278 76) 124),(R Z5796 u114 114),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3594,Z6965,Z3594,Z3594⟩⟩,⟨⟨Z440,(R (R Z5058 u20 20) u91 91),Z440,Z440⟩,⟨Z1560,(R (R Z5458 u91 91) u114 114),Z1560,Z1560⟩,⟨(R u35 Z2632 35),Z6060,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3830,Z7247,Z3830,Z3830⟩⟩,⟨⟨Z696,(R Z5150 u20 20),Z696,Z696⟩,⟨(R u35 Z1827 35),(R Z5559 u109 109),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2888,Z6476,Z2888,Z2888⟩,⟨(R Z4252 u127 127),Z7606,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨Z1009,Z5261,Z1009,Z1009⟩,⟨Z2042,(R (R Z5666 u100 100) u114 114),Z2042,Z2042⟩,⟨Z3357,Z6802,Z3357,Z3357⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4543,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u117 117),(R (R Z5288 u109 109) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2082 u100 100),(R Z5711 u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3422,Z6855,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z306 7),(R Z4931 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1254 57),(R (R Z5404 u114 114) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2406,(R (R Z5825 u109 109) u114 114),Z2406,Z2406⟩,⟨Z3661,Z7104,Z3661,Z3661⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5084 u20 20) u117 117),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R (R Z5482 u91 91) u109 109) u114 114),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u124 Z2697 124),Z6188,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨(R Z4063 u91 91),Z7323,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5177 u20 20) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1920 u117 117),(R Z5589 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),Z6616,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4316 u91 91),Z7676,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4618 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5318 u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2185 u122 122),(R Z5747 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3495,Z6879,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z337 7),(R Z5006 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1346 28),(R (R Z5425 u91 91) u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5856 u114 114) u127 127),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3722,Z7151,Z3722,Z3722⟩⟩,⟨⟨Z602,(R Z5106 u20 20),Z602,Z602⟩,⟨Z1729,(R (R Z5503 u91 91) u117 117),Z1729,Z1729⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6272,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨(R Z4136 u20 20),Z7493,(R Z4136 u20 20),(R Z4136 u20 20)⟩⟩,⟨⟨Z904,(R Z5204 u117 117),Z904,Z904⟩,⟨Z1963,(R Z5616 u127 127),Z1963,Z1963⟩,⟨(R u124 Z3105 124),Z6704,(R u124 Z3105 124),(R u124 Z3105 124)⟩,⟨(R Z4360 u91 91),Z7783,(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4651 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1198,(R (R Z5357 u100 100) u114 114),Z1198,Z1198⟩,⟨(R Z2239 u99 99),(R Z5779 u117 117),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3548,Z6900,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z389 1),Z5039,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5443 u91 91) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z5996,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3795,Z7221,Z3795,Z3795⟩⟩,⟨⟨Z657,(R (R Z5128 u20 20) u100 100),Z657,Z657⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R Z5528 u100 100) u117 117),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R Z2851 u23 23),Z6416,(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨(R Z4195 u91 91),Z7572,(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩,⟨⟨(R Z964 u91 91),(R Z5227 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z5637 u127 127),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨Z3320,Z6755,Z3320,Z3320⟩,⟨(R Z4419 u127 127),Z7850,(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4706 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5379,Z1222,Z1222⟩,⟨(R u124 (R u76 Z2287 76) 124),(R Z5802 u114 114),(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3608,Z6978,Z3608,Z3608⟩⟩,⟨⟨(R Z461 u12 12),(R Z5063 u20 20),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1569,(R (R Z5463 u91 91) u127 127),Z1569,Z1569⟩,⟨Z2646,Z6092,Z2646,Z2646⟩,⟨Z3840,Z7262,Z3840,Z3840⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5156 u20 20) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,(R (R Z5565 u109 109) u127 127),Z1834,Z1834⟩,⟨Z2897,Z6492,Z2897,Z2897⟩,⟨(R Z4267 u100 100),Z7620,(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩,⟨⟨(R Z1018 u92 92),Z5265,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2052,(R (R Z5674 u100 100) u114 114),Z2052,Z2052⟩,⟨Z3375,Z6812,Z3375,Z3375⟩,(R Z4474 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4490 u100 100) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z5272,Z1032,Z1032⟩,⟨Z2058,(R (R Z5682 u100 100) u109 109),Z2058,Z2058⟩,⟨Z3384,Z6821,Z3384,Z3384⟩⟩,⟨⟨Z268,(R (R Z4720 u117 117) u127 127),Z268,Z268⟩,⟨Z1229,(R Z5386 u117 117),Z1229,Z1229⟩,⟨(R (R Z2320 u46 46) u61 61),Z5808,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3615,Z7003,Z3615,Z3615⟩⟩,⟨⟨Z472,(R Z5068 u20 20),Z472,Z472⟩,⟨(R (R Z1600 u79 79) u91 91),(R (R Z5469 u91 91) u117 117),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2661,Z6120,Z2661,Z2661⟩,⟨Z3868,Z7268,Z3868,Z3868⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5161 u20 20) u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1871,(R Z5572 u114 114),Z1871,Z1871⟩,⟨(R (R Z2925 u118 118) u128 128),Z6520,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨(R Z4284 u109 109),Z7627,(R Z4284 u109 109),(R Z4284 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4587 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5299 u114 114) u117 117),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R (R Z5726 u109 109) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3430,Z6861,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z319 71),(R Z4957 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R Z5411 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2415,(R (R Z5832 u109 109) u117 117),Z2415,Z2415⟩,⟨Z3670,Z7122,Z3670,Z3670⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5092 u20 20) u91 91),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1695 65),(R (R Z5488 u91 91) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2722 54),Z6216,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R Z4091 u109 109),Z7347,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5183 u20 20) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z5600 u109 109),Z1925,Z1925⟩,⟨(R (R u121 Z2964 121) u122 122),Z6660,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R Z4334 u91 91),Z7706,(R Z4334 u91 91),(R Z4334 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4627 u109 109) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),(R Z5324 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z5758,Z2196,Z2196⟩,⟨Z3505,Z6887,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z361 71),(R Z5021 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1395 28),(R (R Z5431 u91 91) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u80 Z2489 80),(R (R Z5865 u117 117) u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3739,Z7167,Z3739,Z3739⟩⟩,⟨⟨Z618,(R (R Z5114 u20 20) u127 127),Z618,Z618⟩,⟨(R Z1760 u100 100),Z5512,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2826,Z6292,Z2826,Z2826⟩,⟨(R Z4154 u20 20),Z7518,(R Z4154 u20 20),(R Z4154 u20 20)⟩⟩,⟨⟨(R Z914 u114 114),(R Z5211 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1975 u118 118),(R Z5624 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6715,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩,⟨(R Z4375 u100 100),Z7808,(R Z4375 u100 100),(R Z4375 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4674 u114 114),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1206 u23 23),(R Z5365 u109 109),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2244,(R Z5787 u127 127),Z2244,Z2244⟩,⟨Z3570,Z6923,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z418 65),(R Z5047 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u94 94),(R (R Z5449 u91 91) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2613,Z6028,Z2613,Z2613⟩,⟨Z3808,Z7227,Z3808,Z3808⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5134 u20 20) u100 100) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u35 Z1820 35),(R Z5541 u127 127),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6440,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4215,Z7583,Z4215,Z4215⟩⟩,⟨⟨Z997,Z5236,Z997,Z997⟩,⟨(R u71 Z2018 71),Z5644,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,Z6761,Z3326,Z3326⟩,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4510 u100 100) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1049 u23 23),(R Z5277 u109 109),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2072,(R (R Z5692 u100 100) u127 127),Z2072,Z2072⟩,⟨Z3390,Z6826,Z3390,Z3390⟩⟩,⟨⟨Z293,(R (R Z4913 u20 20) u109 109),Z293,Z293⟩,⟨Z1233,(R Z5392 u109 109),Z1233,Z1233⟩,⟨(R u126 Z2390 126),(R Z5815 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3642,Z7024,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z481 76),(R Z5077 u20 20),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5474 u91 91),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R Z2665 u99 99),Z6148,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3882,Z7281,Z3882,Z3882⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R (R Z5166 u20 20) u109 109) u114 114),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1888,(R Z5577 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2947 57),Z6580,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4296,Z7639,Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R Z5307 u117 117),Z1103,Z1103⟩,⟨Z2151,(R Z5738 u114 114),Z2151,Z2151⟩,⟨Z3446,Z6871,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4965 u91 91) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1302 28),(R Z5418 u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z5839 u114 114) u117 117),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3696,Z7137,Z3696,Z3696⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5096 u20 20) u91 91) u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1712,(R (R Z5494 u91 91) u114 114),Z1712,Z1712⟩,⟨(R Z2745 u61 61),Z6232,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4107 u117 117),Z7367,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨Z882,(R (R (R Z5189 u20 20) u117 117) u127 127),Z882,Z882⟩,⟨Z1937,Z5608,Z1937,Z1937⟩,⟨(R u57 Z3031 57),Z6676,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4343 u91 91),Z7722,(R Z4343 u91 91),(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4635 u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),Z5347,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R Z5768 u114 114),Z2212,Z2212⟩,⟨Z3521,Z6892,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5025 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u60 60),(R (R Z5435 u91 91) u109 109),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u60 60)⟩,⟨(R u80 Z2498 80),Z5960,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3758,Z7179,Z3758,Z3758⟩⟩,⟨⟨Z624,(R (R Z5119 u20 20) u109 109),Z624,Z624⟩,⟨(R u35 Z1771 35),Z5516,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2833,Z6368,Z2833,Z2833⟩,⟨(R (R Z4166 u20 20) u114 114),Z7545,(R (R Z4166 u20 20) u114 114),(R (R Z4166 u20 20) u114 114)⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5215 u91 91),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R (R Z5628 u109 109) u117 117),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨Z3231,Z6726,Z3231,Z3231⟩,⟨(R Z4391 u109 109),Z7814,(R Z4391 u109 109),(R Z4391 u109 109)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4683 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1212,Z5370,Z1212,Z1212⟩,⟨(R u124 Z2271 124),(R (R Z5792 u109 109) u117 117),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3586,Z6931,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5053 u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,(R Z5455 u91 91),Z1554,Z1554⟩,⟨(R u35 Z2623 35),Z6048,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3823,Z7242,Z3823,Z3823⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5142 u20 20) u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u35 Z1824 35),(R Z5551 u109 109),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u54 Z2882 54),Z6460,(R u54 Z2882 54),(R u54 Z2882 54)⟩,⟨Z4228,Z7602,Z4228,Z4228⟩⟩,⟨⟨Z1003,(R Z5253 u100 100),Z1003,Z1003⟩,⟨Z2030,(R (R Z5657 u100 100) u114 114),Z2030,Z2030⟩,⟨Z3352,Z6776,Z3352,Z3352⟩,(R Z4447 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4527,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),(R Z5284 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2079 u100 100),(R (R Z5698 u100 100) u117 117),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3415,Z6850,Z3415,Z3415⟩⟩,⟨⟨Z297,(R (R Z4917 u20 20) u117 117),Z297,Z297⟩,⟨(R u57 Z1242 57),(R Z5397 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,(R Z5820 u109 109),Z2401,Z2401⟩,⟨Z3649,Z7062,Z3649,Z3649⟩⟩,⟨⟨Z493,(R Z5081 u20 20),Z493,Z493⟩,⟨(R u80 Z1640 80),(R Z5478 u91 91),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2672,Z6172,Z2672,Z2672⟩,⟨Z3886,Z7291,Z3886,Z3886⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5172 u20 20) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R (R Z5583 u117 117) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z6596,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4311 u127 127),Z7662,(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4603,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),(R Z5314 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5743 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3458,Z6876,Z3458,Z3458⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4996 u100 100) u114 114),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5422 u91 91),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2454,(R Z5851 u127 127),Z2454,Z2454⟩,⟨Z3713,Z7147,Z3713,Z3713⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z5101 u20 20) u91 91) u127 127),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1723,(R (R Z5499 u91 91) u117 117),Z1723,Z1723⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6252,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R (R Z4130 u20 20) u91 91),Z7384,(R (R Z4130 u20 20) u91 91),(R (R Z4130 u20 20) u91 91)⟩⟩,⟨⟨Z892,(R Z5200 u109 109),Z892,Z892⟩,⟨Z1955,Z5612,Z1955,Z1955⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6692,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,⟨(R Z4352 u91 91),Z7770,(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4647 u109 109) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R Z5352 u100 100),Z1182,Z1182⟩,⟨(R Z2236 u99 99),(R (R Z5775 u114 114) u117 117),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3545,Z6897,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5032 u109 109) u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5439 u91 91) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z5980,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3763,Z7215,Z3763,Z3763⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5123 u20 20) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u35 Z1779 35),(R Z5525 u100 100),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R Z2848 u23 23),Z6400,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨(R Z4178 u20 20),Z7558,(R Z4178 u20 20),(R Z4178 u20 20)⟩⟩,⟨⟨Z944,(R Z5219 u91 91),Z944,Z944⟩,⟨(R u7 Z1992 7),Z5633,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,Z6743,Z3317,Z3317⟩,⟨Z4404,Z7844,Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1219,(R Z5376 u114 114),Z1219,Z1219⟩,⟨(R u124 Z2280 124),(R Z5798 u117 117),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3595,Z6968,Z3595,Z3595⟩⟩,⟨⟨Z450,(R Z5060 u20 20),Z450,Z450⟩,⟨Z1563,(R Z5459 u91 91),Z1563,Z1563⟩,⟨(R u35 Z2633 35),Z6068,(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3833,Z7257,Z3833,Z3833⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5151 u20 20) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u35 Z1828 35),(R Z5561 u109 109),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u54 Z2890 54),Z6480,(R u54 Z2890 54),(R u54 Z2890 54)⟩,⟨(R Z4256 u91 91),Z7609,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨Z1012,(R Z5262 u114 114),Z1012,Z1012⟩,⟨Z2044,(R (R Z5668 u100 100) u117 117),Z2044,Z2044⟩,⟨Z3359,Z6803,Z3359,Z3359⟩,(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4555,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R Z5292 u114 114),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z5712,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3424,Z6857,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z308 7),(R Z4933 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1268 121),(R Z5405 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2407,(R (R (R Z5827 u109 109) u114 114) u127 127),Z2407,Z2407⟩,⟨Z3663,Z7107,Z3663,Z3663⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5087 u20 20) u127 127),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z5483 u91 91) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2699,Z6192,Z2699,Z2699⟩,⟨Z4071,Z7326,Z4071,Z4071⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5178 u20 20) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5592 u100 100) u114 114),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2960 121),Z6620,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4319 u91 91),Z7677,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4619 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5319 u91 91) u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2186 u122 122),(R (R Z5749 u117 117) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3498,Z6880,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z338 7),Z5007,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1347 28),(R Z5426 u91 91),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5857 u114 114) u117 117),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3729,Z7158,Z3729,Z3729⟩⟩,⟨⟨Z606,(R (R Z5107 u20 20) u109 109),Z606,Z606⟩,⟨Z1735,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1735,Z1735⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6276,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R Z4138 u20 20),Z7495,(R Z4138 u20 20),(R Z4138 u20 20)⟩⟩,⟨⟨Z907,(R Z5207 u127 127),Z907,Z907⟩,⟨Z1965,(R Z5617 u109 109),Z1965,Z1965⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6708,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩,⟨(R (R Z4367 u91 91) u127 127),Z7787,(R (R Z4367 u91 91) u127 127),(R (R Z4367 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1202,(R Z5358 u100 100),Z1202,Z1202⟩,⟨(R Z2240 u99 99),Z5780,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3550,Z6904,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z392 1),(R Z5042 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,(R (R Z5445 u91 91) u100 100),Z1484,Z1484⟩,⟨(R u54 Z2566 54),Z6008,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3799,Z7223,Z3799,Z3799⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5129 u20 20) u100 100),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u35 (R Z1789 u3 3) 35),(R (R Z5531 u100 100) u127 127),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨Z2857,Z6420,Z2857,Z2857⟩,⟨(R Z4196 u91 91),Z7575,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩,⟨⟨Z966,(R Z5229 u114 114),Z966,Z966⟩,⟨(R u7 Z1997 7),(R Z5638 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,Z6756,Z3321,Z3321⟩,⟨(R Z4420 u127 127),Z7852,(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,(R Z5381 u127 127),Z1223,Z1223⟩,⟨Z2310,(R (R Z5803 u114 114) u117 117),Z2310,Z2310⟩,⟨Z3609,Z6979,Z3609,Z3609⟩⟩,⟨⟨(R Z462 u12 12),(R Z5064 u20 20),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1574 u23 23),(R Z5464 u91 91),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2648,Z6096,Z2648,Z2648⟩,⟨Z3841,Z7263,Z3841,Z3841⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5157 u20 20) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1835,(R Z5566 u114 114),Z1835,Z1835⟩,⟨Z2910,Z6500,Z2910,Z2910⟩,⟨Z4275,Z7621,Z4275,Z4275⟩⟩,⟨⟨(R Z1020 u92 92),(R Z5267 u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2053,(R (R Z5676 u100 100) u117 117),Z2053,Z2053⟩,⟨Z3376,Z6813,Z3376,Z3376⟩,(R Z4478 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4494 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1044 u23 23),(R Z5273 u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2059,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2059,Z2059⟩,⟨Z3385,Z6823,Z3385,Z3385⟩⟩,⟨⟨Z269,(R Z4726 u127 127),Z269,Z269⟩,⟨Z1230,Z5387,Z1230,Z1230⟩,⟨(R Z2321 u61 61),(R Z5810 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3618,Z7011,Z3618,Z3618⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5069 u20 20) u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z5470 u91 91),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R Z2662 u99 99),Z6124,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3875,Z7269,Z3875,Z3875⟩⟩,⟨⟨(R u80 Z798 80),(R Z5162 u20 20),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1876,(R (R Z5573 u114 114) u117 117),Z1876,Z1876⟩,⟨(R (R Z2926 u118 118) u128 128),Z6524,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨(R Z4291 u114 114),Z7630,(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4590 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u54 Z1086 54),(R Z5300 u114 114),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 Z2119 121),(R (R Z5728 u109 109) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3441,Z6862,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4960 u91 91) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,(R Z5412 u117 117),Z1288,Z1288⟩,⟨Z2417,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2417,Z2417⟩,⟨Z3689,Z7123,Z3689,Z3689⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5093 u20 20) u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1703 65),(R Z5489 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2723 54),Z6220,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨(R Z4099 u114 114),Z7350,(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5184 u20 20),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u54 Z1927 54),(R Z5602 u114 114),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩,⟨(R (R Z4339 u91 91) u109 109),Z7708,(R (R Z4339 u91 91) u109 109),(R (R Z4339 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4630 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1167 71),(R (R Z5326 u91 91) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u35 Z2198 35),(R (R Z5764 u109 109) u117 117),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3506,Z6888,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5022,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z5432 u91 91),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2491,(R Z5867 u127 127),Z2491,Z2491⟩,⟨Z3741,Z7171,Z3741,Z3741⟩⟩,⟨⟨Z620,(R Z5116 u20 20),Z620,Z620⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5513 u109 109),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2827,Z6352,Z2827,Z2827⟩,⟨(R Z4156 u20 20),Z7533,(R Z4156 u20 20),(R Z4156 u20 20)⟩⟩,⟨⟨(R Z915 u114 114),(R Z5212 u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1976 u118 118),(R Z5625 u109 109),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6718,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4376 u100 100),Z7809,(R Z4376 u100 100),(R Z4376 u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z4675 u114 114),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5367 u114 114),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2247,(R Z5789 u109 109),Z2247,Z2247⟩,⟨Z3581,Z6926,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z424 65),Z5048,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u94 94),(R (R (R Z5450 u91 91) u100 100) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u35 Z2619 35),Z6032,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3809,Z7229,Z3809,Z3809⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z5137 u20 20) u100 100) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u35 Z1821 35),(R Z5545 u114 114),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2876 u127 127),Z6444,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4216,Z7585,Z4216,Z4216⟩⟩,⟨⟨Z999,(R Z5239 u109 109),Z999,Z999⟩,⟨(R u71 Z2019 71),(R Z5646 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3328,Z6766,Z3328,Z3328⟩,(R Z4440 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1050,(R Z5279 u114 114),Z1050,Z1050⟩,⟨Z2076,(R (R (R Z5694 u100 100) u114 114) u117 117),Z2076,Z2076⟩,⟨Z3410,Z6833,Z3410,Z3410⟩⟩,⟨⟨Z294,(R Z4914 u20 20),Z294,Z294⟩,⟨Z1234,(R (R Z5393 u109 109) u117 117),Z1234,Z1234⟩,⟨(R u126 Z2391 126),(R (R Z5817 u109 109) u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3644,Z7026,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z482 76),(R Z5078 u20 20),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1606,(R (R Z5475 u91 91) u114 114),Z1606,Z1606⟩,⟨Z2666,Z6152,Z2666,Z2666⟩,⟨Z3883,Z7283,Z3883,Z3883⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5167 u20 20) u109 109),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1893,Z5578,Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6584,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4298 u117 117),Z7654,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R (R Z5309 u117 117) u127 127),Z1105,Z1105⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5739 u114 114) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3447,Z6873,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z328 71),(R Z4973 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5419 u91 91) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5840 u114 114),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3707,Z7139,Z3707,Z3707⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5097 u20 20) u91 91),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1715,(R (R (R Z5495 u91 91) u114 114) u117 117),Z1715,Z1715⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6240,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨(R Z4108 u117 117),Z7369,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5193 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1951,(R Z5609 u109 109),Z1951,Z1951⟩,⟨(R u57 Z3032 57),Z6680,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4346 u91 91) u114 114),Z7723,(R (R Z4346 u91 91) u114 114),(R (R Z4346 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4636 u109 109) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R Z5348 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,(R Z5770 u117 117),Z2222,Z2222⟩,⟨Z3522,Z6893,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z366 71),Z5026,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60),(R Z5436 u91 91),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60)⟩,⟨(R Z2501 u128 128),Z5964,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3759,Z7182,Z3759,Z3759⟩⟩,⟨⟨Z625,(R Z5120 u20 20),Z625,Z625⟩,⟨(R u35 Z1773 35),(R Z5517 u117 117),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2836,Z6380,Z2836,Z2836⟩,⟨(R Z4170 u20 20),Z7552,(R Z4170 u20 20),(R Z4170 u20 20)⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5216 u91 91) u114 114),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u7 Z1986 7),(R Z5629 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6728,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R Z4392 u109 109),Z7816,(R Z4392 u109 109),(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨Z194,(R Z4684 u114 114),Z194,Z194⟩,⟨Z1213,Z5373,Z1213,Z1213⟩,⟨(R u124 Z2274 124),(R Z5793 u109 109),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3589,Z6955,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z431 65),(R Z5055 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1556,(R (R Z5456 u91 91) u109 109),Z1556,Z1556⟩,⟨Z2626,Z6052,Z2626,Z2626⟩,⟨Z3824,Z7243,Z3824,Z3824⟩⟩,⟨⟨(R u80 Z691 80),(R Z5148 u20 20),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u35 Z1825 35),Z5552,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2884,Z6464,Z2884,Z2884⟩,⟨Z4236,Z7603,Z4236,Z4236⟩⟩,⟨⟨Z1006,(R (R Z5254 u100 100) u117 117),Z1006,Z1006⟩,⟨Z2033,(R Z5658 u100 100),Z2033,Z2033⟩,⟨Z3353,Z6800,Z3353,Z3353⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4531 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u117 117),(R (R Z5286 u109 109) u114 114),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2080,(R (R Z5702 u100 100) u117 117),Z2080,Z2080⟩,⟨Z3417,Z6851,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4920 u20 20) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1248 57),(R Z5399 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,(R (R Z5823 u109 109) u114 114),Z2402,Z2402⟩,⟨Z3651,Z7101,Z3651,Z3651⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5082 u20 20) u114 114),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5480 u91 91) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2689 u20 20),Z6180,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z3927 u100 100),Z7314,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5173 u20 20),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5585 u127 127),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),Z6600,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4312 u127 127),Z7673,(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4608 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5315 u91 91) u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2180,Z5744,Z2180,Z2180⟩,⟨Z3489,Z6877,Z3489,Z3489⟩⟩,⟨⟨Z334,(R Z4997 u100 100),Z334,Z334⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5423 u91 91) u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2459,(R (R Z5853 u114 114) u117 117),Z2459,Z2459⟩,⟨Z3715,Z7148,Z3715,Z3715⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5102 u20 20),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1724,(R Z5500 u91 91),Z1724,Z1724⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6260,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨(R (R Z4132 u20 20) u91 91),Z7386,(R (R Z4132 u20 20) u91 91),(R (R Z4132 u20 20) u91 91)⟩⟩,⟨⟨Z895,Z5201,Z895,Z895⟩,⟨Z1957,(R Z5613 u117 117),Z1957,Z1957⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6696,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩,⟨(R (R Z4356 u91 91) u117 117),Z7772,(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4648 u109 109) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1196,(R Z5353 u100 100),Z1196,Z1196⟩,⟨(R Z2237 u99 99),(R Z5776 u114 114),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3546,Z6898,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z370 71),(R Z5036 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5440 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z5984,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3775,Z7218,Z3775,Z3775⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5126 u20 20) u127 127),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u35 Z1782 35),(R (R Z5526 u100 100) u114 114),(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R Z2849 u23 23),Z6404,(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨(R (R Z4187 u20 20) u127 127),Z7561,(R (R Z4187 u20 20) u127 127),(R (R Z4187 u20 20) u127 127)⟩⟩,⟨⟨Z950,(R (R Z5221 u91 91) u127 127),Z950,Z950⟩,⟨(R u7 Z1993 7),(R Z5634 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z6751,Z3318,Z3318⟩,⟨(R Z4408 u117 117),Z7845,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4696 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1220,Z5377,Z1220,Z1220⟩,⟨(R u76 Z2281 76),Z5799,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3596,Z6973,Z3596,Z3596⟩⟩,⟨⟨Z459,(R (R Z5061 u20 20) u100 100),Z459,Z459⟩,⟨Z1565,(R (R Z5460 u91 91) u117 117),Z1565,Z1565⟩,⟨Z2643,Z6080,Z2643,Z2643⟩,⟨Z3835,Z7259,Z3835,Z3835⟩⟩,⟨⟨(R u7 Z716 7),(R Z5152 u20 20),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R (R Z5562 u109 109) u117 117),Z1831,Z1831⟩,⟨(R u54 Z2891 54),Z6484,(R u54 Z2891 54),(R u54 Z2891 54)⟩,⟨Z4260,Z7618,Z4260,Z4260⟩⟩,⟨⟨Z1015,Z5263,Z1015,Z1015⟩,⟨Z2047,(R (R Z5672 u100 100) u109 109),Z2047,Z2047⟩,⟨Z3372,Z6806,Z3372,Z3372⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4559 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,(R Z5294 u117 117),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z5717 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,Z6858,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z315 7),(R Z4948 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),(R (R Z5407 u114 114) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2408,(R (R Z5828 u109 109) u117 117),Z2408,Z2408⟩,⟨Z3665,Z7112,Z3665,Z3665⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z5088 u20 20) u91 91),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u124 Z2701 124),Z6200,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨(R Z4074 u100 100),Z7329,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5179 u20 20) u114 114) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5593 u100 100),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z6624,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4320 u91 91),Z7678,(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4620 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R (R Z5321 u91 91) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u122 122),(R Z5755 u114 114),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3500,Z6881,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z340 7),(R Z5008 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1349 28),(R (R Z5427 u91 91) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u80 Z2484 80),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3733,Z7159,Z3733,Z3733⟩⟩,⟨⟨Z609,(R Z5108 u20 20),Z609,Z609⟩,⟨Z1743,(R (R Z5507 u91 91) u127 127),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6280,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4140 u20 20),Z7506,(R Z4140 u20 20),(R Z4140 u20 20)⟩⟩,⟨⟨Z911,(R Z5208 u91 91),Z911,Z911⟩,⟨Z1968,(R Z5619 u114 114),Z1968,Z1968⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6712,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩,⟨(R (R Z4368 u91 91) u127 127),Z7791,(R (R Z4368 u91 91) u127 127),(R (R Z4368 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨Z141,(R Z4670 u127 127),Z141,Z141⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5359 u100 100) u117 117),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R Z2241 u99 99),(R Z5782 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3551,Z6905,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5043 u114 114) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R (R (R Z5446 u91 91) u100 100) u109 109),Z1487,Z1487⟩,⟨(R u54 Z2567 54),Z6012,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3803,Z7224,Z3803,Z3803⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5130 u20 20) u100 100) u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5534 u109 109),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6428,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4200,Z7577,Z4200,Z4200⟩⟩,⟨⟨(R Z967 u91 91),(R Z5231 u117 117),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u71 Z2007 71),(R (R Z5639 u114 114) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3322,Z6758,Z3322,Z3322⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4708 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,(R Z5382 u109 109),Z1224,Z1224⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5804 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,Z6981,Z3610,Z3610⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5065 u20 20) u109 109),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1577 u23 23),(R (R Z5465 u91 91) u109 109),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2652,Z6100,Z2652,Z2652⟩,⟨Z3854,Z7264,Z3854,Z3854⟩⟩,⟨⟨(R u7 Z723 7),(R Z5158 u20 20),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1836,Z5567,Z1836,Z1836⟩,⟨Z2911,Z6504,Z2911,Z2911⟩,⟨Z4279,Z7622,Z4279,Z4279⟩⟩,⟨⟨(R Z1021 u92 92),Z5268,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2054,(R Z5677 u100 100),Z2054,Z2054⟩,⟨Z3378,Z6815,Z3378,Z3378⟩,(R (R Z4483 u100 100) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33519 ok33519)
