import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s36424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 12349341800) (lf 57349)) (node (lf 2886000675) (lf 85767007469592) (lf 2886000675) (lf 2886000675)) (node (lf 954873085387358340) (lf 900822188511789114) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500509225) (lf 6272559592575707807752) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79791760533807327459983364) (lf 109960491499544) (lf 972878685722574886) (lf 79791760533807327459983364)) (node (lf 837765199679471754) (lf 125351037157400) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113263322349706) (lf 109959619117128) (lf 113263322349706) (lf 113263322349706)) (node (lf 2040053) (lf 7674737322161552801800) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 864785690750451723) (lf 972888582535184458) (lf 9731940489)) (node (lf 12953460909) (lf 1116978477548617756) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 9150621013826612281444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 7969903243938975268876) (lf 3162383) (lf 3162383))) (node (node (lf 10404224882845128286218) (lf 9060401228) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 69823350956079) (lf 1117018059967332392) (lf 69823350956079) (lf 69823350956079)) (node (lf 14966964382) (lf 134704671227992) (lf 14966964382) (lf 14966964382)) (node (lf 3391803) (lf 7674611229068567592982) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597573) (lf 3244399) (lf 122056528953438) (lf 1597573)) (node (lf 55528357437477) (lf 837764092583575576) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 1026922976736215098) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742765) (lf 747685508200841224) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155211) (lf 85771235426332) (lf 972868785957175334) (lf 1155211)) (node (lf 130304007577771) (lf 900805692213231644) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 1117002666804592712) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 6124985642184786214924) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403094675) (lf 94567060717612) (lf 7453376426261984362564) (lf 10403094675)) (node (lf 20669825044) (lf 954857684640038952) (lf 20669825044) (lf 20669825044)) (node (lf 5973401685) (lf 134702523547656) (lf 5973401685) (lf 5973401685)) (node (lf 3424537) (lf 747685509006147604) (lf 3424537) (lf 3424537))) (node (node (lf 1279038238836817932) (lf 1026937272601968724) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 7822284272944942678060) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1103478677137915946) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 8191246163922941165590) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7674638258362913259556) (lf 1409392645)) (node (lf 10846892702916925472774) (lf 102261695397912) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57729259986953) (lf 954868679756578880) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407076245678) (lf 7453223270889304653832) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 774704907479523466) (lf 1035913683047514123) (lf 909820590197129258) (lf 774704907479523466)) (node (lf 3288719403) (lf 837755297698627612) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1117018059967332428) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 7969669056758351577100) (lf 1941693) (lf 1941693))) (node (node (lf 1946329093) (lf 102261695397899) (lf 8191327255104513048646) (lf 1946329093)) (node (lf 1107989974287270054) (lf 105558888153128) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8120901705) (lf 134699570495500) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 8191102047635353419796) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939732) (lf 1035953265466703883) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 1116987273641558060) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820014244) (lf 118759604838488) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342667) (lf 765699907918315546) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 9060728843) (lf 8191327236412815376420) (lf 1105927)) (node (lf 57727112224777) (lf 109958276907032) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013063) (lf 1116998268757917760) (lf 119311039013063) (lf 119311039013063)) (node (lf 1007667) (lf 765686710423339016) (lf 1007667) (lf 1007667))) (node (node (lf 1433739) (lf 5100601355) (lf 972874283515314224) (lf 1433739)) (node (lf 16040452267) (lf 900805695837372444) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 1026937271729553492) (lf 1728707) (lf 1728707)) (node (lf 3350935) (lf 7453232280287582666764) (lf 3350935) (lf 3350935))) (node (node (lf 10256777027746147745798) (lf 1026926274868150283) (lf 999917871512141912) (lf 10256777027746147745798)) (node (lf 855787295844221098) (lf 126450682921000) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967005339) (lf 1103478675795738646) (lf 14967005339) (lf 14967005339)) (node (lf 3391789) (lf 891800697216483350) (lf 3391789) (lf 3391789))) (node (node (lf 12819095707) (lf 126452897923174) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 9150620983040286703660) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 1103512763877933126) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 909817295420342308) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548869) (lf 3457383) (lf 107762877792324) (lf 548869)) (node (lf 11476967587) (lf 1116978477548142616) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276696404100) (lf 1035930175722324026) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282196222757367775272) (lf 7453151213295266594824) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 110510650499205) (lf 116557561364504) (lf 7453376409769309945894) (lf 110510650499205)) (node (lf 24741897609229) (lf 8456421400) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 9150539933640156676168) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523817079) (lf 8781541966586139164680) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 954857688331354156) (lf 999913478834339920) (lf 10805715081)) (node (lf 1466419) (lf 9150611967044938924060) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1117018060370149476) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293455) (lf 5682272796012252938260) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 126450682920971) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732696719620923834398) (lf 136347495776296) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 23623090256) (lf 134702523777060) (lf 23623090256) (lf 23623090256)) (node (lf 3522875) (lf 7674638250666331865110) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3482023) (lf 7674593222366639472676) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 954857684640038936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177416278150) (lf 9150620990736868098106) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941733) (lf 882793497022201864) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 864776894657298443) (lf 828759099868315690) (lf 1155085)) (node (lf 103915728511141) (lf 1026906483658653724) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 1026937269984591948) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437688) (lf 7010429357724455305228) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12013723795) (lf 864793392365174842) (lf 936856481612562500) (lf 12013723795)) (node (lf 12819308711) (lf 94566456066088) (lf 12819308711) (lf 12819308711)) (node (lf 5973401673) (lf 1103500665089097736) (lf 5973401673) (lf 5973401673)) (node (lf 3195163) (lf 855771900063236116) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682651) (lf 1117009263874179079) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691323553) (lf 900814488574951468) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 1103486374122078256) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 7969903249436533407766) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 891813892295540772) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 105558217064472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 105560230428736) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906513073) (lf 8781388844198808289288) (lf 15906513073) (lf 15906513073))) (node (node (lf 253963) (lf 1116978477548142603) (lf 972878686393663536) (lf 253963)) (node (lf 3154468903) (lf 864776895462899740) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 126452293746764) (lf 5436448841) (lf 5436448841)) (node (lf 14093884496544902529118) (lf 765699906978791436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117108525670533) (lf 1116994971498381370) (lf 1071965570348154950) (lf 117108525670533)) (node (lf 1107989973884518550) (lf 105561572507688) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103972048106303450790821912) (lf 87970863341588) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3309863) (lf 972878684514615316) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 125351439925259) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 8486457131592242069548) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1103500668712976446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 6493992588950267789338) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 9060024344) (lf 828755801064947750) (lf 581639)) (node (lf 1400875) (lf 5771984920) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 9150611986836148224064) (lf 114912455598217) (lf 114912455598217)) (node (lf 13651140118577370775602) (lf 7453277314084833198088) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695879) (lf 9060401192) (lf 104465953521726) (lf 1695879)) (node (lf 8781505959783715651750) (lf 1035913683047907356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 116556689129556) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 828759097855049740) (lf 3178761) (lf 3178761))) (node (node (lf 86871553228934) (lf 1116998268757737483) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 116554004594728) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060556353690) (lf 134700241584150) (lf 122060556353690) (lf 122060556353690)) (node (lf 3522861) (lf 7305649325995941199894) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 136347495776267) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 1116987274044571692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108012517094375590) (lf 134704133898320) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 891803996422455334) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3342697) (lf 108862389420102) (lf 286739)) (node (lf 12013854883) (lf 5100601368) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 954865381355978810) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133265261609034) (lf 828744803935240200) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 109960357789828) (lf 125353654517784) (lf 8781541983078813581350) (lf 109960357789828)) (node (lf 59926403915789) (lf 125352782102552) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1117002666804428872) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523800663) (lf 8191327221019652587528) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 1035922479140667399) (lf 118759604682840) (lf 14027071633)) (node (lf 1532083) (lf 1035913684658733084) (lf 1532083) (lf 1532083)) (node (lf 52232641470487) (lf 136347898544234) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227925) (lf 7969669061156398088212) (lf 3227925) (lf 3227925))) (node (node (lf 12550660251) (lf 136347495530507) (lf 12550660251) (lf 12550660251)) (node (lf 12953575599) (lf 837764093791649836) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 134702523793446) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 972878684648833046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3375481) (lf 828755800930730020) (lf 1597587)) (node (lf 125355869642914) (lf 1116987273641295896) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964805) (lf 900825483691229248) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324327) (lf 999887087334047752) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000833945388945089052676) (lf 85771235721244) (lf 936849888971980842) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 774704902915325980) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 116556688949324) (lf 14027448523) (lf 14027448523)) (node (lf 1007723) (lf 7674512144379207122956) (lf 1007723) (lf 1007723))) (node (node (lf 7748434236364146507923) (lf 954865381221548043) (lf 7969903275824812474438) (lf 7748434236364146507923)) (node (lf 16577405095) (lf 102260353220648) (lf 16577405095) (lf 16577405095)) (node (lf 48934106505241) (lf 1103466580496564236) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326235) (lf 972865490375082004) (lf 3326235) (lf 3326235))) (node (node (lf 88521223348365) (lf 116556688949259) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 900814490588217388) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134568224772871192612) (lf 1103500667773452336) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293511) (lf 7969930271034297679894) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 7969885242734605287460) (lf 13221568645)) (node (lf 26940786663461) (lf 105560230330392) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852041) (lf 8412670166292385923136) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973613744) (lf 7010510420318724866056) (lf 15973613744) (lf 15973613744))) (node (node (lf 647215) (lf 94560953106443) (lf 7674737344151785357360) (lf 647215)) (node (lf 7449468967) (lf 9150449837458353291292) (lf 7449468967) (lf 7449468967)) (node (lf 114912791167120) (lf 1026937269984608340) (lf 114912791167120) (lf 114912791167120)) (node (lf 3162371) (lf 6272631652368769122316) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 900825487650652224) (lf 8781587038866296668234) (lf 116558232961156)) (node (lf 34638576115739) (lf 1026930672914726952) (lf 34638576115739) (lf 34638576115739)) (node (lf 16644776148) (lf 134702523645972) (lf 16644776148) (lf 16644776148)) (node (lf 3457321) (lf 7969876226739257507860) (lf 3457321) (lf 3457321))) (node (node (lf 4228112407) (lf 125353386295396) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1026915279752052780) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 1103496271069052996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 891813891624452122) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 102258473893895) (lf 7969786164642314584102) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 136347495530520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 1116998268758081600) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007219) (lf 936849886690279432) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 9329000488) (lf 107764488405060) (lf 7600842271574581133446)) (node (lf 11215841098488869093392) (lf 954848888681562140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531270608053633044) (lf 1117018059967332438) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293449) (lf 891813890684928012) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 109960491614280) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 1117009263874179112) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 1103492969715548186) (lf 1810645) (lf 1810645)) (node (lf 3309873) (lf 6494001593950499291158) (lf 3309873) (lf 3309873))) (node (node (lf 88521290514576) (lf 136348502573176) (lf 88521290514576) (lf 88521290514576)) (node (lf 117111478853827) (lf 864793391492759610) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 5460866824533992112136) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490145) (lf 891806195445710890) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 972891879459455056) (lf 1106053)) (node (lf 8338730055520019054755) (lf 126450682626072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 9150539925943575281722) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176132714901618730) (lf 675614717875765256) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 106507) (lf 136348502523928) (lf 7969930279830390702118) (lf 106507)) (node (lf 11068532859376786243596) (lf 8456585240) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531337228) (lf 9150611991234194735176) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023655) (lf 5534689831825006821388) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 94565113888779) (lf 7453376422963449479230) (lf 1543675923)) (node (lf 12550824083) (lf 837764092583575592) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 134700912934920) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 7305604288900155785236) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 8456339467) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 8486340038001930223660) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 1103496269055787046) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 7674728322658879438870) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3473785) (lf 828759099465662500) (lf 872488965)) (node (lf 125355869642884) (lf 954865381221548056) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874311) (lf 8486403099391829803072) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538449985582) (lf 6493992579054663139336) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 95118293082253) (lf 85767678558219) (lf 7674737340853250474026) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 8486276978811053899804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 136347495612492) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 8781316788803793485836) (lf 2007277) (lf 2007277))) (node (node (lf 1946361877) (lf 1026922976333217803) (lf 7969930297422576746566) (lf 1946361877)) (node (lf 12013854871) (lf 1116994970222805032) (lf 12013854871) (lf 12013854871)) (node (lf 5973385241) (lf 134702523580428) (lf 5973385241) (lf 5973385241)) (node (lf 3473693) (lf 7453223277486374420500) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682637) (lf 136348502523990) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194036617376) (lf 94563771973676) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099008066820260036) (lf 134703463465030) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162443) (lf 972859989864153110) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 7969903257133114802212) (lf 11074183301)) (node (lf 57727649128487) (lf 954873077803057176) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527523827993837576) (lf 954868682575216704) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 974931) (lf 747672311913824264) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 105557411561483) (lf 7969903263730184568880) (lf 1302673)) (node (lf 12819243183) (lf 900805693153017884) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 116556688965716) (lf 5704933395) (lf 5704933395)) (node (lf 3252619) (lf 7969732107153134878732) (lf 3252619) (lf 3252619))) (node (node (lf 47830433718291) (lf 954868683447631936) (lf 972891875701358672) (lf 47830433718291)) (node (lf 11585104751532957843482) (lf 109959619084328) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967087315) (lf 972858891627593748) (lf 14967087315) (lf 14967087315)) (node (lf 3260715) (lf 891794097059708948) (lf 3260715) (lf 3260715))) (node (node (lf 10805829783) (lf 126450951569419) (lf 10805829783) (lf 10805829783)) (node (lf 42336097181763) (lf 8486529189186280128556) (lf 42336097181763) (lf 42336097181763)) (node (lf 127008828350631) (lf 1103492972668338246) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 7969930273233320935450) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852274697) (lf 105562176487448) (lf 882806693175001126) (lf 40133852274697)) (node (lf 6862972516324592599178) (lf 1035944469373550616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1026930672914759752) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 855758702970912776) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 8456044555) (lf 999907981276201030) (lf 5435957261)) (node (lf 106114751783085) (lf 9150539909450900865052) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 126452293746774) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 7453376395475658784780) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 109960223506504) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 136347495612456) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 134702926397502) (lf 8523604055) (lf 8523604055)) (node (lf 3473717) (lf 8191102048734865047574) (lf 3473717) (lf 3473717))) (node (node (lf 105563922071696) (lf 774704900767711256) (lf 105563922071696) (lf 105563922071696)) (node (lf 117111478853765) (lf 8412616119798322495546) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273269289) (lf 7305541231908302716936) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391845) (lf 108864000491590) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90117) (lf 3359079) (lf 891817190561988670) (lf 90117)) (node (lf 3422871587) (lf 954848888546885656) (lf 3422871587) (lf 3422871587)) (node (lf 1026930679425286276) (lf 954865381221695546) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 828743704423596040) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 79791760605864921497911300) (lf 9060319256) (lf 999900283486847014) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 126450683002904) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 954873077937373256) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 7969885227341442498568) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 900814492534374444) (lf 111063023288394) (lf 10805715085)) (node (lf 11879686289) (lf 85770363387932) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406036) (lf 1035953267077333092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 909804097522712588) (lf 3211535) (lf 3211535))) (node (node (lf 10404224882845061103626) (lf 5771984907) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956063) (lf 125352782102568) (lf 69823350956063) (lf 69823350956063)) (node (lf 6376071249) (lf 134705073881182) (lf 6376071249) (lf 6376071249)) (node (lf 3440955) (lf 7969759134248457289750) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204359) (lf 3285391) (lf 6494001601647080685604) (lf 1204359)) (node (lf 6778331173) (lf 864785690750451736) (lf 6778331173) (lf 6778331173)) (node (lf 927851487757353094) (lf 9150611983537613340730) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315693645) (lf 792721504474628104) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269899) (lf 774704900767711243) (lf 8781623047872106397734) (lf 1269899)) (node (lf 103915460059301) (lf 85767007567900) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 109959619362888) (lf 7449747535) (lf 7449747535)) (node (lf 206716307046488) (lf 6272559594774731063308) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12013707411) (lf 94566456066059) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 12819308723) (lf 1026915279751708712) (lf 12819308723) (lf 12819308723)) (node (lf 48934106603593) (lf 1103486371437723656) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490073) (lf 765699907515662356) (lf 3490073) (lf 3490073))) (node (node (lf 156132597465100) (lf 1035944471588290644) (lf 156132597465100) (lf 156132597465100)) (node (lf 21475369008) (lf 8412580083304722071596) (lf 21475369008) (lf 21475369008)) (node (lf 55531981545509) (lf 1103489672254357546) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195205) (lf 891795196571336726) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 7969786163542802956324) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1116994970222805016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 105558888251456) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960209) (lf 7674584199774221926408) (lf 16040960209) (lf 16040960209))) (node (node (lf 774704907278172292) (lf 1035913685531148316) (lf 7969930282029413957674) (lf 774704907278172292)) (node (lf 3288719399) (lf 8412553052910864777244) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 125352782102604) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 675616916899020812) (lf 1810621) (lf 1810621))) (node (node (lf 5704491029) (lf 102263910383674) (lf 972886378143219782) (lf 5704491029)) (node (lf 1107989974287270038) (lf 1026926274868150312) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5973286937) (lf 1103512759985618956) (lf 5973286937) (lf 5973286937)) (node (lf 3211559) (lf 7674611227969055965204) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939724) (lf 1035953267949748324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 94566456328236) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 134705074077790) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 891800697484918810) (lf 3391821) (lf 3391821)))) (node (node (node (lf 73735) (lf 85770966892568) (lf 972867686445547556) (lf 73735)) (node (lf 57727649128457) (lf 1117002666804314136) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614601) (lf 105561572687936) (lf 114912455614601) (lf 114912455614601)) (node (lf 811091) (lf 828759097586614280) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 116557292929064) (lf 8781623053369664536624) (lf 1695883)) (node (lf 12819226791) (lf 954848888547278876) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 9150621005030519259220) (lf 1728659) (lf 1728659)) (node (lf 3449251) (lf 828755799320117260) (lf 3449251) (lf 3449251))) (node (node (lf 10256777031044749778950) (lf 1026926277485690944) (lf 1071975465952804952) (lf 10256777031044749778950)) (node (lf 855787295844221082) (lf 7114162216) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14966939803) (lf 134702523662358) (lf 14966939803) (lf 14966939803)) (node (lf 3440941) (lf 972865490509299734) (lf 3440941) (lf 3440941))) (node (node (lf 14966579355) (lf 126452293746699) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 1035922480751755308) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846534) (lf 1103496271471706186) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424599) (lf 90170691747876) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 909835987118014534) (lf 155659)) (node (lf 12013838499) (lf 85770362912792) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 102261695545402) (lf 1630279) (lf 1630279)) (node (lf 13282196222757233557544) (lf 7674512142180183867400) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 79174032212100) (lf 9060401176) (lf 7674737338654227218470) (lf 79174032212100)) (node (lf 26941055082509) (lf 1035953265466703896) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 1026930672914841672) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147495) (lf 7969930263337716285448) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 94567328825388) (lf 114361558171728) (lf 11879456905)) (node (lf 483379) (lf 1026906485403975708) (lf 483379) (lf 483379)) (node (lf 52232775721031) (lf 1117019159479009382) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 720658413683654676) (lf 3326223) (lf 3326223))) (node (node (lf 10537361555) (lf 7114162183) (lf 10537361555) (lf 10537361555)) (node (lf 11732696719070832476190) (lf 8456585256) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 23623041104) (lf 1103500666968145956) (lf 23623041104) (lf 23623041104)) (node (lf 3244351) (lf 7969786155846221561878) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335435) (lf 3359091) (lf 747687705076613156) (lf 1335435)) (node (lf 125905692565667) (lf 94563771711512) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 1116994970223198266) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941677) (lf 891800696276959240) (lf 1941677) (lf 1941677))) (node (node (lf 42333143932933) (lf 900805692213133323) (lf 7969786166841337839658) (lf 42333143932933)) (node (lf 97318390243469) (lf 85769020833820) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1035944469373550668) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 7231790286609372577804) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 900822189384204346) (lf 972885278631592004) (lf 14161207443)) (node (lf 12819308695) (lf 900822184887795752) (lf 12819308695) (lf 12819308695)) (node (lf 8120901719) (lf 134699302060040) (lf 8120901719) (lf 8120901719)) (node (lf 3244315) (lf 882793497827508244) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 1117009263874179083) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 7822320301741961707564) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568226422340206660) (lf 1103489672657010736) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211591) (lf 8191264178321450680342) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 936849888569327652) (lf 9463472261)) (node (lf 15503515811) (lf 954868679756480536) (lf 15503515811) (lf 15503515811)) (node (lf 48933166948361) (lf 1116998268757835840) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973843152) (lf 6272640657369000624136) (lf 15973843152) (lf 15973843152))) (node (node (lf 385035) (lf 1116978478823964700) (lf 101166881767472) (lf 385035)) (node (lf 4228243499) (lf 7822284264148849655836) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 136347495776332) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529086) (lf 891800696545394700) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85771907383428) (lf 102263642112058) (lf 7969930299621600002122) (lf 85771907383428)) (node (lf 16711688377) (lf 109956263641128) (lf 16711688377) (lf 16711688377)) (node (lf 136903762026697) (lf 1103472078591655956) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326247) (lf 101165002719252) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 1117018059967332359) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 954857686116761644) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365639) (lf 1103503967247908926) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539277) (lf 7453223280784909303834) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122439) (lf 9328459800) (lf 765703203097755686) (lf 1122439)) (node (lf 58826892337187) (lf 125351037075480) (lf 58826892337187) (lf 58826892337187)) (node (lf 119310502109321) (lf 1026926276613275712) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023669) (lf 8191147077034557440008) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 125351036780555) (lf 909834889216999492) (lf 1433759)) (node (lf 1450033) (lf 85769021128732) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 1117009264277127252) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211529) (lf 7453277316283856453644) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 1116998270033264704) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559227) (lf 1026937269984591912) (lf 12953559227) (lf 12953559227)) (node (lf 122060556288154) (lf 1103475377529241626) (lf 122060556288154) (lf 122060556288154)) (node (lf 3178801) (lf 7453223278585886048278) (lf 3178801) (lf 3178801))) (node (node (lf 106113677910173) (lf 136348770959466) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 7822284280641524072506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 1103503968992739416) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375457) (lf 909818394931970086) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 1071965573703647302) (lf 548883)) (node (lf 15235080355) (lf 116553870016536) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 8412670162993851039802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609002) (lf 7305586267904576503816) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 109960827576454) (lf 126452897726488) (lf 7674755353052736733222) (lf 109960827576454)) (node (lf 11068262641749675245580) (lf 1117019159478976536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124497688531386436) (lf 109959619199048) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7986798679) (lf 972852293282758664) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 1035922479140667403) (lf 1071975470918910040) (lf 14027202705)) (node (lf 1466531) (lf 1116978477548781596) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 134700107522068) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 8191029990041315360788) (lf 3162391) (lf 3162391))) (node (node (lf 12550627475) (lf 136348770959436) (lf 12550627475) (lf 12550627475)) (node (lf 12953575583) (lf 7822257251347178405932) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 101166210834470) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 999900282413105174) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3408249) (lf 7010528450110397169700) (lf 1597603)) (node (lf 1026915284114751620) (lf 864793387331960856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 7822320312737077985344) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076833871) (lf 87970057879560) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017446539126980612) (lf 954848888546885643) (lf 972878685991010346) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 7822194192156302082076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 125351037157452) (lf 14027448519) (lf 14027448519)) (node (lf 1007675) (lf 7969660049559096819724) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 954865384912748602) (lf 8191264204709729747014) (lf 1220629)) (node (lf 16577405079) (lf 1026922976333217832) (lf 16577405079) (lf 16577405079)) (node (lf 66526426882073) (lf 87970326470668) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375389) (lf 999887088139354132) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638229) (lf 125353386082390) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118384) (lf 9150485875051465343020) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568226422339960868) (lf 1103503966308384816) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3342663) (lf 936831192845123606) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 8191246171619522560036) (lf 10000375941)) (node (lf 22542605918217) (lf 1116998268757737496) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 8486457142587358347328) (lf 57729796874249) (lf 57729796874249)) (node (lf 15839396016) (lf 7305658325498614562824) (lf 15839396016) (lf 15839396016))) (node (node (lf 81605370723245044590002182) (lf 94567328481320) (lf 7969885249331675054128) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 864776898818342940) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1035944469373567060) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 6493992581253686394892) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 900825483422728203) (lf 8191327257303536304202) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1035937872303685672) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006204616) (lf 1103486372243030036) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162411) (lf 882786897804951572) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 125352782102539) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 94565114232876) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 1103500669115629636) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342673) (lf 101165405372442) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 102263641554968) (lf 8191147093527231856678) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 8456339480) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 972888033719779464) (lf 105561572851776) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023651) (lf 972878683709308936) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 136348502523944) (lf 909835988728627270) (lf 1187857)) (node (lf 11215908654132681342992) (lf 8412670146501176623132) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531272257522401300) (lf 125352782102614) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326217) (lf 936849886958714892) (lf 3326217) (lf 3326217))) (node (node (lf 1261056275853262868) (lf 1026930675263766600) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953559197) (lf 116556688949288) (lf 12953559197) (lf 12953559197)) (node (lf 1810589) (lf 134701181567012) (lf 1810589) (lf 1810589)) (node (lf 3375413) (lf 828753600967917590) (lf 3375413) (lf 3375413))) (node (node (lf 105563922088092) (lf 136347898544139) (lf 105563922088092) (lf 105563922088092)) (node (lf 125907571876035) (lf 900822185156345914) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498665) (lf 5534653800828964536328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 909820593955225642) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 114359947558992) (lf 1138821)) (node (lf 1351717) (lf 7113867288) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1026922976333447226) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 720660611901636616) (lf 1941613) (lf 1941613))) (node (node (lf 221195) (lf 136348770959384) (lf 936839988938145830) (lf 221195)) (node (lf 97318390292645) (lf 136347898544152) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1026930674659786824) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 94567328989228) (lf 7674737351848366751806) (lf 1812111379)) (node (lf 20669939748) (lf 864785690750451752) (lf 20669939748) (lf 20669939748)) (node (lf 103367511432038939215151126) (lf 1103472077786349576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 7453178241490100633620) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 116557292945492) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 837764095804915756) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1103500667102363686) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 7453376400973216923670) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 7010555471708161441828) (lf 1409359877)) (node (lf 1368103) (lf 102260353220632) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 900825485704495168) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538181550126) (lf 828752500516749320) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6346382602072256233604) (lf 85771235803164) (lf 7969885246033140170794) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 774704904928591900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 8456421452) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 6124994649384040972300) (lf 2007261) (lf 2007261))) (node (node (lf 46731190542357) (lf 1026922978950807610) (lf 8191291226307494019142) (lf 46731190542357)) (node (lf 12819161239) (lf 900825483422728232) (lf 12819161239) (lf 12819161239)) (node (lf 66526426865737) (lf 1103490769752735756) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 7674584206371291693076) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 136348770959446) (lf 121506572181645) (lf 121506572181645)) (node (lf 869298094524989600) (lf 1026915279751970860) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099008066820260004) (lf 134703731900490) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195211) (lf 8781623039076013375510) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 8191264186018032074788) (lf 13221666949)) (node (lf 57727112241161) (lf 109956934729752) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 1026926274868330560) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 8781397851398063046664) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 105562444922920) (lf 8781560002974881234992) (lf 1433745)) (node (lf 16040468655) (lf 8412616103305648078876) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 8486529211176512684116) (lf 1745107) (lf 1745107)) (node (lf 3260675) (lf 738667311682322444) (lf 3260675) (lf 3260675))) (node (node (lf 47830836387863) (lf 105562176667712) (lf 8781623070961850581072) (lf 47830836387863)) (node (lf 11585104749883086422042) (lf 116553870311464) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967087307) (lf 1103503964429336596) (lf 14967087307) (lf 14967087307)) (node (lf 3309867) (lf 936830093333495828) (lf 3309867) (lf 3309867))) (node (node (lf 12819112095) (lf 1117019160485757030) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692867) (lf 1026915280154820652) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 1103496271203270726) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 747687708834709540) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40134926016521) (lf 105557411430411) (lf 891813892429758502) (lf 40134926016521)) (node (lf 783720904639398026) (lf 116555346771992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175202411205714526218) (lf 1035937872303718472) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859763) (lf 7305793433487435923464) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 9329164328) (lf 108864000032838) (lf 3288473609)) (node (lf 11879702701) (lf 954848891365916700) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 136347495776342) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260685) (lf 7969885229540465754124) (lf 3260685) (lf 3260685))) (node (node (lf 32437673631771) (lf 109959619084299) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356244527) (lf 8456421416) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376054815) (lf 134703329050692) (lf 6376054815) (lf 6376054815)) (node (lf 3506485) (lf 8781397859094644441110) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 837755296490422296) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 8486403096093294919738) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738633) (lf 5682263782215928414216) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424613) (lf 111063023747146) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 891820489096872004) (lf 155653)) (node (lf 6644097059) (lf 1026906483658555416) (lf 6644097059) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 102260353368122) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 7010429355525432049672) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605869319544422404) (lf 9328754712) (lf 101166210678822) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 7114244120) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 8412670170690432434248) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 8191246156226359771144) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 94563100622859) (lf 1071967774337515594) (lf 11879456909)) (node (lf 12953460881) (lf 8486529180390187106332) (lf 12953460881) (lf 12953460881)) (node (lf 9002984002601856041108) (lf 1117018059967381604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 8191327223218675843084) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 125351037075467) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705567) (lf 1117019159478976552) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520355442768) (lf 16442982504) (lf 193520355442768) (lf 193520355442768)) (node (lf 3473723) (lf 7305703369191469744150) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3309935) (lf 828753601907441700) (lf 1335431)) (node (lf 6778363941) (lf 900814488306286616) (lf 6778363941) (lf 6778363941)) (node (lf 8486430125394151096454) (lf 1026922978078392378) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 101165808287752) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 837755296490422283) (lf 999890383721447462) (lf 1400971)) (node (lf 95119232770189) (lf 954848888546983964) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1117002667207360584) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 6493920523659648335884) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 94567329153068) (lf 891820485338775620) (lf 14161191059)) (node (lf 12416606375) (lf 94565113888808) (lf 12416606375) (lf 12416606375)) (node (lf 66526426882133) (lf 1103489669972656136) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522841) (lf 792721505279934484) (lf 3522841) (lf 3522841))) (node (node (lf 88521223397525) (lf 116555346771979) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 864785693569187884) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430971973) (lf 1103490771766001706) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227973) (lf 8781541974282720559126) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 8191147092427720228900) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 102263037575192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874309) (lf 1026926274868248640) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960177) (lf 8191093033839028895752) (lf 16040960177) (lf 16040960177))) (node (node (lf 253969) (lf 85769020735499) (lf 891813893100847152) (lf 253969)) (node (lf 4228259887) (lf 837755299711893532) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 126450951569484) (lf 1712209) (lf 1712209)) (node (lf 134156258083004) (lf 738678309214519308) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 83418980732527781374738436) (lf 1116994971229945914) (lf 999907975907491910) (lf 83418980732527781374738436)) (node (lf 1107986675349635222) (lf 105560230330408) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8120901657) (lf 1103464382010146836) (lf 8120901657) (lf 8120901657)) (node (lf 3227943) (lf 7969759133148945661972) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 125351439925255) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 954857684774584364) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 16443179112) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440973) (lf 972865490777735194) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 85763786211339) (lf 999889284209819684) (lf 188423)) (node (lf 10920688686960707141640) (lf 109959619084312) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 119310502125705) (lf 8486529200181396406336) (lf 119310502125705) (lf 119310502125705)) (node (lf 811059) (lf 7010555456314998652936) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 116553870016523) (lf 1071953475720249392) (lf 1302663)) (node (lf 16040452263) (lf 85767678951452) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1035944470984310868) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 7969759128750899150860) (lf 3514795) (lf 3514795))) (node (node (lf 10256777031044682629126) (lf 1035933476740448320) (lf 1071978764487688286) (lf 10256777031044682629126)) (node (lf 855787295844155546) (lf 136347495530536) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14161633435) (lf 1103489670912180246) (lf 14161633435) (lf 14161633435)) (node (lf 3457325) (lf 999887088273571862) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 126453166358630) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1116987273641803820) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 1103512764146368586) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178841) (lf 792724804620124198) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3228009) (lf 936857584882286662) (lf 286731)) (node (lf 15235063971) (lf 102258474024984) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 1116994970222952506) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930564976683) (lf 7969660047360073564168) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 900799099506311300) (lf 9328836632) (lf 8191246172719034187814) (lf 900799099506311300)) (node (lf 59926672416805) (lf 125351439925272) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 1035937872303800392) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 8191291192222633558024) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 1026915279751708683) (lf 1071971072872398928) (lf 14026940553)) (node (lf 417827) (lf 1035913683316555804) (lf 417827) (lf 417827)) (node (lf 52232775720983) (lf 126452293779558) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 828744804740546580) (lf 3178773) (lf 3178773))) (node (node (lf 12550643867) (lf 7114162187) (lf 12550643867) (lf 12550643867)) (node (lf 12953575611) (lf 136347898544168) (lf 12953575611) (lf 12953575611)) (node (lf 1859683) (lf 134701181108260) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 8191147084731138834454) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3391859) (lf 8781397866791225835556) (lf 1597579)) (node (lf 125905692565637) (lf 1026915279751708696) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 102263037968442) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 936836692550746120) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217805837) (lf 900805696709787676) (lf 792726999885283370) (lf 42334217805837)) (node (lf 130304007577741) (lf 1116978477548240924) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 116555346772044) (lf 7449731143) (lf 7449731143)) (node (lf 136905573990584) (lf 7305577262904345001996) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12013756563) (lf 102259682131979) (lf 999906876395864132) (lf 12013756563)) (node (lf 16577454265) (lf 102259682132008) (lf 16577454265) (lf 16577454265)) (node (lf 5973401625) (lf 1103463281961631756) (lf 5973401625) (lf 5973401625)) (node (lf 3277083) (lf 891800697082265620) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186389) (lf 1117009265149542484) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 900814489246040108) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134568226422340206628) (lf 1103490772168654896) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227975) (lf 909809595080851478) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 101166076461092) (lf 10000343173)) (node (lf 15503581351) (lf 105558888153112) (lf 15503581351) (lf 15503581351)) (node (lf 57729259970569) (lf 105561572606016) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973843120) (lf 6494001586253917896712) (lf 15973843120) (lf 15973843120))) (node (node (lf 385031) (lf 85770967695388) (lf 855780693203468336) (lf 385031)) (node (lf 7449468971) (lf 864776896133988380) (lf 7449468971) (lf 7449468971)) (node (lf 14027448521) (lf 8456585292) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902398014) (lf 909815095054909452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 954848892909928580) (lf 102263037575179) (lf 8191291228506517274698) (lf 954848892909928580)) (node (lf 16644571321) (lf 954873077803057192) (lf 16644571321) (lf 16644571321)) (node (lf 136354006204616) (lf 738671711003901972) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375401) (lf 7453367392674450538516) (lf 3375401) (lf 3375401))) (node (node (lf 4228112411) (lf 1117018059967332363) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 134702925938750) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 828753601236353050) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 94567060045848) (lf 828759099599880230) (lf 1237127)) (node (lf 58827831877675) (lf 126450682920984) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013001) (lf 9150620994035402981440) (lf 119311039013001) (lf 119311039013001)) (node (lf 2007267) (lf 792708308187611144) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 125353654517800) (lf 936856486981271620) (lf 1695903)) (node (lf 35737416605737) (lf 1116978477548535836) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522515988) (lf 1035953265466703958) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227913) (lf 7969786150348663422988) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346069) (lf 105562176995392) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107373) (lf 1035944469373550632) (lf 12685107373) (lf 12685107373)) (node (lf 120960373571738) (lf 134702523695130) (lf 120960373571738) (lf 120960373571738)) (node (lf 3211569) (lf 7674584207470803320854) (lf 3211569) (lf 3211569))) (node (node (lf 106113677893777) (lf 8456585227) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681115941660810297348) (lf 8412580091001303466042) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 134704670769240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 999890387479543846) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 936859783905542218) (lf 548899)) (node (lf 12013887651) (lf 5771690008) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 8486457139288823463994) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 7674521149379438624776) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 109960827576452) (lf 126453166161944) (lf 909818391173873702) (lf 109960827576452)) (node (lf 11068532859376786292772) (lf 126452293746712) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531386380) (lf 8486529204579442917448) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16712130791) (lf 999873891047030792) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252833928) (lf 1035922481624170540) (lf 122058139566174) (lf 7674638256168252833928)) (node (lf 1466515) (lf 85770363551772) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 1103458883646619656) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 720660612706942996) (lf 3211543) (lf 3211543))) (node (node (lf 6862900449933387776138) (lf 8456339463) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 837764094462738476) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 1103489671985922086) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 101165136936982) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7969759141945038684196) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 900822184887795736) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 900825484362317888) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 6125057697579801018376) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321394720901) (lf 954848892238331932) (lf 101166479114282) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 774704903586414620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966989007) (lf 126450683002956) (lf 14966989007) (lf 14966989007)) (node (lf 1007725) (lf 8191020978444014092300) (lf 1007725) (lf 1007725))) (node (node (lf 1677893651) (lf 102263641784378) (lf 909835983359918150) (lf 1677893651)) (node (lf 12819259559) (lf 1035930175722176552) (lf 12819259559) (lf 12819259559)) (node (lf 5973385289) (lf 1103475376589717516) (lf 5973385289) (lf 5973385289)) (node (lf 3391773) (lf 87970863185940) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682645) (lf 126450683002891) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305118368) (lf 900814491930394668) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 125909316706469) (lf 134701986414640) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 8781587010278994346006) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 8781541981979301953572) (lf 11074117765)) (node (lf 57727112241189) (lf 105561572507672) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 954868681233039424) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007735) (lf 7674593206973476683784) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 102258474024971) (lf 891809490222497840) (lf 1187979)) (node (lf 11879702699) (lf 900805692481929244) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 116555346788436) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 828752500785184780) (lf 3195139) (lf 3195139))) (node (node (lf 116558702747780) (lf 105558217064459) (lf 8781623067663315697738) (lf 116558702747780)) (node (lf 11585104751532957909034) (lf 109958276907048) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16644776136) (lf 1103490770289606676) (lf 16644776136) (lf 16644776136)) (node (lf 3195179) (lf 7674737328758622568468) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 125353654730852) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1116987273641639980) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 1103503967650562116) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 7453376403172240179226) (lf 3375445) (lf 3375445)))) (node (node (node (lf 22541666164741) (lf 102258473893899) (lf 792724800862027814) (lf 22541666164741)) (node (lf 102816082665643) (lf 116554004594712) (lf 102816082665643) (lf 102816082665643)) (node (lf 972891882211819656) (lf 1116998269160849472) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2023635) (lf 999900281473581064) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 136348770959400) (lf 936857586492899398) (lf 1140957193)) (node (lf 11215908654132681310224) (lf 8486457122796149047324) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 126450951569494) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 972878683977744396) (lf 3178765) (lf 3178765))) (node (node (lf 1261056275853262856) (lf 109958276907019) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12684992669) (lf 125351037157416) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 134701986873392) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 7674593214670058078230) (lf 3391797) (lf 3391797))) (node (node (lf 864779649745649808) (lf 136348771008632) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377182403) (lf 7822320309438543102010) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755017) (lf 720652915320127496) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539297) (lf 891809493980594224) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 999917875270238296) (lf 1204357)) (node (lf 6778298403) (lf 136347495235608) (lf 6778298403) (lf 6778298403)) (node (lf 113812943986883) (lf 102261695627322) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315742821) (lf 6051225685288554807304) (lf 7315742821) (lf 7315742821))) (node (node (lf 352267) (lf 9060728856) (lf 8781587019075087368230) (lf 352267)) (node (lf 103915728511147) (lf 774704900767809564) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 9150620998433449492552) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264484952) (lf 720657313635139596) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 891817186803892286) (lf 1812127763)) (node (lf 20669939732) (lf 900814488306286632) (lf 20669939732) (lf 20669939732)) (node (lf 103367511405016791359471638) (lf 1103475376321282056) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326231) (lf 7674539170375017906196) (lf 3326231) (lf 3326231))) (node (node (lf 156132597514260) (lf 116557561380948) (lf 156132597514260) (lf 156132597514260)) (node (lf 175926223028272) (lf 9150422824656682041388) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 134701315325990) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 7674737329858134196246) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 7305703376888051138596) (lf 2483101701)) (node (lf 56627600613411) (lf 1026922976333217816) (lf 56627600613411) (lf 56627600613411)) (node (lf 57730333745223) (lf 9150485886046581620800) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911055) (lf 7010501413119470108680) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 1026906483658555403) (lf 8781541985277836836906) (lf 702640716170477700)) (node (lf 8707709976289488437388) (lf 9150359765465805717532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 1035953265466703948) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 7305586270103599759372) (lf 2007229) (lf 2007229))) (node (node (lf 1677893637) (lf 1035930175722176523) (lf 936857581124190278) (lf 1677893637)) (node (lf 16577454231) (lf 105558217064488) (lf 16577454231) (lf 16577454231)) (node (lf 48933972287513) (lf 1103492968776024076) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522845) (lf 7969732111551181389844) (lf 3522845) (lf 3522845))) (node (node (lf 6936696433977169445004) (lf 9060728918) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1035922479140929580) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 134704134553680) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244363) (lf 1071939182069088278) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 9060319243) (lf 7969930278730879074340) (lf 13221798021)) (node (lf 26940786647049) (lf 1026930672914726936) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125765) (lf 1035933474257289280) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007715) (lf 7010528434717234380808) (lf 1007715) (lf 1007715))) (node (node (lf 1695889) (lf 109960223064104) (lf 936845486496284720) (lf 1695889)) (node (lf 11745452199) (lf 8486403079600620503068) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1026937270387376212) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 828753600296828940) (lf 3293443) (lf 3293443))) (node (node (lf 10256524826167014998022) (lf 105558888153099) (lf 999913473465630800) (lf 10256524826167014998022)) (node (lf 105016045559979) (lf 5771984936) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832722075) (lf 134700107366420) (lf 14832722075) (lf 14832722075)) (node (lf 3326251) (lf 8191327227616722354196) (lf 3326251) (lf 3326251))) (node (node (lf 14966595743) (lf 1117019159478976523) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 9150611975841031946284) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941351) (lf 1103500669249847366) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 765702107344224292) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926082057) (lf 105562444922904) (lf 909828290939273254) (lf 40134926082057)) (node (lf 837765199746654346) (lf 1117009263874179096) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99740291179273090748661770) (lf 109958276939848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 7674728314962298044424) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 837764092583575563) (lf 1071965575314260038) (lf 5435957257)) (node (lf 12953460911) (lf 1026906483659030556) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237781) (lf 8456585302) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293453) (lf 891789699013197836) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 116553870311435) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 1035953265466703912) (lf 35738356244511) (lf 35738356244511)) (node (lf 8523604047) (lf 134703731703882) (lf 8523604047) (lf 8523604047)) (node (lf 3522869) (lf 7305676347593705472022) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 864776894657298456) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 900822187169611834) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738601) (lf 720657313366704136) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457381) (lf 118759605141592) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 936856485370658884) (lf 286725)) (node (lf 11208532131) (lf 85769020735512) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 1026922976333365306) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 7305577260705321746440) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79791760605869320014209030) (lf 116557292929048) (lf 1071957877524906022) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 136347495612440) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 8486457146985404858440) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 891787499989942280) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 94567328743468) (lf 972891881070067792) (lf 14026940557)) (node (lf 864788446912544912) (lf 1026906484061798428) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 125352782151780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 972854492306014220) (lf 3260687) (lf 3260687))) (node (node (lf 10671595675) (lf 125353654517836) (lf 10671595675) (lf 10671595675)) (node (lf 11732417495893935505438) (lf 126452293746728) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 23623090264) (lf 1103478676735262756) (lf 23623090264) (lf 23623090264)) (node (lf 3506491) (lf 7453277321781414592534) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3342703) (lf 7010510435711887654948) (lf 1597575)) (node (lf 6778298373) (lf 94563100622872) (lf 6778298373) (lf 6778298373)) (node (lf 1035937878814244998) (lf 1035930175990972474) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 855771899257929736) (lf 7315497005) (lf 7315497005))) (node (node (lf 1663115) (lf 837755301926486044) (lf 1071947978162110502) (lf 1663115)) (node (lf 130303739125925) (lf 85767678656540) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 116554004594764) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437720) (lf 828743704692031500) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10403111059) (lf 864793387331960843) (lf 7674755369545411149892) (lf 10403111059)) (node (lf 12416606359) (lf 1116987273641295912) (lf 12416606359) (lf 12416606359)) (node (lf 48934106603545) (lf 1103496267042521096) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162395) (lf 101165808386068) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 116557561544788) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 9150449846254446313516) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930430971941) (lf 134701583761450) (lf 59930430971941) (lf 59930430971941)) (node (lf 3342661) (lf 7674755344256643710998) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 792723701350400036) (lf 4630683653)) (node (lf 10847144907794660253702) (lf 900825483422728216) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535120437257) (lf 1035933474257207360) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040730801) (lf 738665112659066888) (lf 16040730801) (lf 16040730801))) (node (node (lf 647185) (lf 1116978478555529244) (lf 909828291610361904) (lf 647185)) (node (lf 7449485359) (lf 9150422815860589019164) (lf 7449485359) (lf 7449485359)) (node (lf 5436465229) (lf 1117019159478976588) (lf 5436465229) (lf 5436465229)) (node (lf 69826438225983) (lf 747685508469276684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670547) (lf 1116994970222805003) (lf 8781650087062056714310) (lf 117108525670547)) (node (lf 1107989974287171734) (lf 1116998268757737512) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526426767385) (lf 134700913033236) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 7969786154746709934100) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615890572) (lf 125353386131556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 8412670155297269645356) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1103489673596534846) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 6272631660065350516762) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 85771235328024) (lf 1071946878650482724) (lf 319495)) (node (lf 10920940892388331913224) (lf 116553870311448) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 119311039013061) (lf 1026926275271098432) (lf 119311039013061) (lf 119311039013061)) (node (lf 679987) (lf 7305703361494888349704) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 116557561364520) (lf 972881985465417790) (lf 1433735)) (node (lf 16040583343) (lf 1026906483658948636) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 1117009263874359380) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 765688909446594572) (lf 3383707) (lf 3383707))) (node (node (lf 10671546515) (lf 105560230330379) (lf 10671546515) (lf 10671546515)) (node (lf 846779546229620890) (lf 8456339496) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060556353738) (lf 1103496267982045206) (lf 122060556353738) (lf 122060556353738)) (node (lf 3506477) (lf 6493992586751244533782) (lf 3506477) (lf 3506477))) (node (node (lf 14966579351) (lf 136348502524010) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 94566456573996) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071983720075411622) (lf 1103500669920936016) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342681) (lf 101166211137574) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 999907979665588294) (lf 548875)) (node (lf 11476983971) (lf 109955994943512) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 102263037722682) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 666607518621007880) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 900799099506311300) (lf 125351036649483) (lf 891803992664358950) (lf 900799099506311300)) (node (lf 59926672416781) (lf 1117018059967332376) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 109958277021768) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523800679) (lf 936823496263729160) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 1026915282369413164) (lf 999917876880851032) (lf 11879587985)) (node (lf 417811) (lf 9150620974244193681436) (lf 417811) (lf 417811)) (node (lf 48934106488855) (lf 1117019159881777254) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 7674521155976508391444) (lf 3195157) (lf 3195157))) (node (node (lf 10671579283) (lf 9329000524) (lf 10671579283) (lf 10671579283)) (node (lf 106115691405487) (lf 7379535393577343860780) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913040483) (lf 1103478676869480486) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 792716004769005590) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3252619) (lf 6494019616045590200356) (lf 1335443)) (node (lf 94569074278532) (lf 94565113888792) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 1116994970625966138) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 972865489569775624) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 85767007469579) (lf 891813892698193962) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 85770363011100) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1117009263874179148) (lf 7449862223) (lf 7449862223)) (node (lf 1040507) (lf 7453151215494289850380) (lf 1040507) (lf 1040507))) (node (node (lf 14161240211) (lf 102263910137914) (lf 7674755370644922777670) (lf 14161240211)) (node (lf 12416508055) (lf 954865381221548072) (lf 12416508055) (lf 12416508055)) (node (lf 66526426882121) (lf 666609718919331852) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 909815095591780372) (lf 3293467) (lf 3293467))) (node (node (lf 121506572230797) (lf 116557293273172) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557105825) (lf 8412616112101741101100) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134550210374361710628) (lf 1103492971191943216) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260743) (lf 8781559988681230073878) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 855774096133701668) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1026926274868150296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 954868679890862144) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857723101360) (lf 828753600028393480) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 647199) (lf 85770362912779) (lf 7453376415266868084784) (lf 647199)) (node (lf 4228243495) (lf 864776897476165660) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 136347898544204) (lf 14027399313) (lf 14027399313)) (node (lf 14093884496544365527102) (lf 972865489838211084) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 116558702747794) (lf 102263910547514) (lf 936859780147445834) (lf 116558702747794)) (node (lf 1531963) (lf 109956934729768) (lf 1531963) (lf 1531963)) (node (lf 14564360392) (lf 1103478675661520916) (lf 14564360392) (lf 14564360392)) (node (lf 3408169) (lf 7674728321559367811092) (lf 3408169) (lf 3408169))) (node (node (lf 6375596059) (lf 1117018061242564708) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 954857687458938924) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1103490773510832196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 7453232287984164061210) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 94560952975371) (lf 7674638259462424887334) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 7114162200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972891882211819716) (lf 1035933475868033088) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007251) (lf 891813890416492552) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 126453166161960) (lf 972885284000301124) (lf 1695919)) (node (lf 91880723694654925561987088) (lf 85770363306012) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544182333624451366932) (lf 125351439925334) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260681) (lf 792710507210866700) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 109960223178824) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107357) (lf 116555346772008) (lf 12685107357) (lf 12685107357)) (node (lf 122059885199514) (lf 1103489671180615706) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244337) (lf 7969732112650693017622) (lf 3244337) (lf 3244337))) (node (node (lf 864779649745649808) (lf 136347898544135) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926681115943860034904068) (lf 9150449853951027707962) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 134705073422430) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440993) (lf 91270203375654) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 972888580924571722) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 125351036780568) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 954865382698156090) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288167125515646877738) (lf 8191029983444245594120) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1138699) (lf 7113736203) (lf 8781559997477323096102) (lf 1138699)) (node (lf 11068532857727317475340) (lf 136347495776280) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124496039062568972) (lf 1026930673317609544) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2040055) (lf 1071931485487693832) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 94565113888775) (lf 130854232637544) (lf 1204243)) (node (lf 12550824099) (lf 1116978477951549468) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 1103466580228128776) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227927) (lf 7010456383720266088468) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 9060728908) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 8412553061706957799468) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 1103490771497566246) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 7453367393773962166294) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3449251) (lf 765702103586127908) (lf 1089541)) (node (lf 1026915284114751620) (lf 102259682131992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 8412616123096857378880) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503516619794991923246) (lf 6272631650169745866760) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95117487743109) (lf 85770967367708) (lf 7453376411968333201450) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 8412490002516081475612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 7114244172) (lf 16040730831) (lf 16040730831)) (node (lf 25502367852) (lf 666609717644263436) (lf 25502367852) (lf 25502367852))) (node (node (lf 1946329107) (lf 102263910219834) (lf 8781560015069509140550) (lf 1946329107)) (node (lf 12819259543) (lf 102261695397928) (lf 12819259543) (lf 12819259543)) (node (lf 8120901717) (lf 1103478675124649996) (lf 8120901717) (lf 8120901717)) (node (lf 3440925) (lf 1071944682177413140) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638221) (lf 7114244107) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305052832) (lf 954857684640301100) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 130307497435301) (lf 134703329247300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490121) (lf 8191327228716233981974) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 7674755351953225105444) (lf 13221601413)) (node (lf 26940786663433) (lf 109956263641112) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877828) (lf 9150539929242110165056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974947) (lf 8191102041038283653128) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 102263909990440) (lf 8781541988576371720240) (lf 1187975)) (node (lf 11879702695) (lf 7822320292945868685340) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 1117009263874195540) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 7453223273088327909388) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 954868679756480523) (lf 1071967769371410506) (lf 1237015)) (node (lf 11585104751532957909018) (lf 1117002666804314152) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354006204616) (lf 1103500665894404116) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244331) (lf 8191246162823429537812) (lf 3244331) (lf 3244331))) (node (node (lf 10805829787) (lf 126452897759334) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 94566456410156) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 134703328591940) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 7674737332057157451802) (lf 3391829) (lf 3391829)))) (node (node (node (lf 22541666230281) (lf 102263909990424) (lf 855785095410728998) (lf 22541666230281)) (node (lf 102815948431523) (lf 1026937269984591896) (lf 102815948431523) (lf 102815948431523)) (node (lf 972891882211803272) (lf 109956934762568) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023603) (lf 101164197412872) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 9060728872) (lf 972886383511928902) (lf 3288473613)) (node (lf 11215908654132547092496) (lf 954848890023739420) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311307530389) (lf 1117019159478976598) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 101164465848332) (lf 3195149) (lf 3195149))) (node (node (lf 1261056275853246472) (lf 1117002667811340360) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 864795044787617948) (lf 126450683002920) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1826911) (lf 16443179168) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 7969741119849947774998) (lf 3424565) (lf 3424565))) (node (node (lf 105563922088080) (lf 85764591550488) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 900822185827434554) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500754985) (lf 7010393326728413020168) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375461) (lf 96767761514544) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1071975469308297304) (lf 1335429)) (node (lf 3020234789) (lf 8456044568) (lf 3020234789) (lf 3020234789)) (node (lf 127007083520195) (lf 1116994970223034426) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315742797) (lf 738678308946083848) (lf 7315742797) (lf 7315742797))) (node (node (lf 614411) (lf 85764591550475) (lf 8191327237512327004198) (lf 614411)) (node (lf 97318390292621) (lf 864776894657396764) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1035937873914544200) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 6051198665889813790732) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 7969930293024530235454) (lf 10134659219)) (node (lf 169328146415636) (lf 94563100622888) (lf 169328146415636) (lf 169328146415636)) (node (lf 1777753) (lf 1103478674856214536) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 738678309751390228) (lf 3408153) (lf 3408153))) (node (node (lf 156132597514252) (lf 1026937269984591883) (lf 156132597514252) (lf 156132597514252)) (node (lf 21475369022) (lf 864785691555921964) (lf 21475369022) (lf 21475369022)) (node (lf 1035953273856082082) (lf 1103512761730449446) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3547567) (lf 7969885235038023893014) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7453277329477995986980) (lf 4630585349)) (node (lf 56628003282983) (lf 1035930175722176536) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 900825487046672448) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 7305649318299359805448) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 1026906486276390940) (lf 7969903260431649685546) (lf 774698310208405636)) (node (lf 1433647) (lf 774704906270769180) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 125351439925324) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 7453160222693544607756) (lf 1941725) (lf 1941725))) (node (node (lf 5704458261) (lf 1035930178205564986) (lf 8781587036667273412678) (lf 5704458261)) (node (lf 855785096216887446) (lf 954868679756480552) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526426865689) (lf 1103496267310956556) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227941) (lf 828753600833699860) (lf 3227941) (lf 3227941))) (node (node (lf 8117288054694580748428) (lf 8456421387) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 94565114150956) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 134704671424600) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260747) (lf 747685509408800794) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7231862348606289805445) (lf 136348502523915) (lf 936838889426518052) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 1035937872303685656) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 105560230510656) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007699) (lf 7305676339897124077576) (lf 1007699) (lf 1007699))) (node (node (lf 1302667) (lf 9060319272) (lf 8781587024572645507120) (lf 1302667)) (node (lf 12819226795) (lf 9150485866255372320796) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 9150611997831264501844) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 7305658327697637818380) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 105562445103168) (lf 1071971067906293840) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 125351037075496) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967005387) (lf 1103512760522489876) (lf 14967005387) (lf 14967005387)) (node (lf 3375405) (lf 101165808402454) (lf 3375405) (lf 3375405))) (node (node (lf 10671579287) (lf 1117019160754192486) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 1026915281496997932) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 134703462809670) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 891802896910827556) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79790579942186610048679940) (lf 109960223064088) (lf 936849888703545382) (lf 79790579942186610048679940)) (node (lf 837764100167843978) (lf 116556688949272) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12175328513094792527882) (lf 1117002666804346952) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1108019663920054450) (lf 882780300735184904) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436219409) (lf 837764098019508268) (lf 936859785516154954) (lf 5436219409)) (node (lf 106114751766673) (lf 85769021210652) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 136347898544214) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326221) (lf 8781541968785162420236) (lf 3326221) (lf 3326221))) (node (node (lf 10404098780955983101962) (lf 116557561364556) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956091) (lf 125351439925288) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523603999) (lf 134704134357072) (lf 8523603999) (lf 8523603999)) (node (lf 3359035) (lf 7453250300183650320406) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 900805692213133336) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404162) (lf 9150485882748046737466) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731139051561) (lf 6124985639985762959368) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506533) (lf 122058140024926) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p36424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c06952e389fe155a23fc60f08fd4b8637687d08f5b098c22080630f594b7e38080d287170d4c1c552dd8472090a8e1d1c305e920b6423882d0cd14b6e1bc8348a5b301640a552d780c6094c01e807ea5ab0c041db52d386a60e1a968c6ed0edd4b3e07680d909a149762ef8640a473018c01f844d0101208e363863a8e93018c41187e90e92090400880072471208e03186f10e3649723c6c8230f194b361418306a47b005c069923d0da91d6e3f4875aa483029492052cb823e4b1a964c2db0c814b1e03681e702d14b06036811f25811e9641787a4a58b082415c52c380da4b060ec81688f671e443d952bfa5164af6905927c8dc31b8406952bb80aa0a9495cc209045d1c0e38180d2a47f0d4c069923f02f94ade1d8834ca56b0b6c32552b3a52a0e8a958c329076d4ab603180f525594abe34d834ca55b02bc04092ab8dda1be2954c11d02b909be1a9826ea54f0d341a152a585b20e62951c09d04dd4a8617683a2a53f0dfc1ce4781908e1e0290ac06b009a485294ed28b25370c2c90651c980d601348e452998fa61e4437f442380e212cc1e28422a52f1d6c3f486fca4c3028408282ab24c14a5641a8796940f281c09c813f15ed281e53d8143140d1b763ad80170fd21b72949c69f25231adc419884710891d464148750a51f18bc2f646e58dca1f72946d1d30b0d4a2e344869ea51318bc2f252878e2e1d5a942c62f0c994a0e2c391d30d4120d641b8834a5031c2406947d7908e1f5a93fc30b06391b3634885790d9949f6185831aa447040c911485190a62144907470f8e1e2104375527b823a49ca93cc4b701e11d4e41f8752a4ef08042e68248a4eb20bc3a246ed905e1bb2936c06704ae49b2939c06501a6494c0b2477f90a61dfa938c11103ed496e18d920b0d3d02fe05080be8eab1d5492d82f0a4df0134046526d807601fa37bc8410ded489e91382f0a4d71b9c36652698dce483a930c05501751b6606987050db21d14123524b90821d523a0c06724c11b86380883f0de91b7e3d980d30dc21c2a369c7410e921b4c36f86e90f62492a933c70501a51eb606987010e0a1b4c36c86e90f5a492e9258082a4cb034c20a870524c720bc3d652618402090a92fc3c30a2a106a92ec07f000a0572177c0af05de1bdc92dc8410ed9022e026808aa4b3029c92bc4b101e1495692880d28e2f20bc38b52538e2e20bc38252518e0e46d40ae524f81a61c24926c2f30ee31b7c3b8524b80121052911c0a10362488a389c83f0e25492603f922581a64894374472d90461cb2918c0672462034a923c0a1017948d691a8740a48b072c0ae5243907e1d02394c8410e51490610482808f5320fc3d4523f8e5248f64208702a46348c4384523b81b20c1a3a3c10101151c6638c88230e8d48e60ae807f246f1c4c91ac83f0dd148ce420870ea4630904917c6df0e9148b642a8815908e205211cc74901a61b7c38442318462007c11c522b88d60242914c2010481489e069876b244b20fc380522380a602ea048c06b012148868b9869ca43f01c41e28426a43b008490dc033045d46260289188a4331a3c90bc6cb0dcf2144373884390861ada90ac10901152f5e2978bd6a2eb1a248ba521381da0e628fad1f50efd084e10882130cfd1a9e340854b0d4d484627687dd0d421b96372883aa41f1a248fc51eda3da1dfa906c31d241720cc3bac8470ee91b8e41a86e30f2e0e72904c2eb07391f3636987cd0995481e08881f4a40b1a5c340834b0d5147ee35b858923f62112901c7f10dca1e6c1cf5201a35200d28ffc20900aa08ca8fec7d723f7211c3f651f98d5e1b323bbc777073e1b8c3cb51f790a247d64298772a3e70c748d5c6b723561dda8f8c4c50c9547be39b87d9906e1f62391c6e50e4547b64298830a3d71b041db51e9821e0c1a8f3c6810d4d1f5628c87d50fc3214c3f051e586c60d9418b827aa3c71cdc8f0c8370eed477e18282fd01e1477601780310b3d476e10b82e104f547661b986c484f30b7c13c51d785ba09ea8eac58523a720d441b87eea3a31a0c2dc86bf0a01148e29191cf89aa13aa8e6c36306ce029410482df04f50a8e10482a304f1472e03591c98216022a8e3cb5b195e17f465451c5a38a3a2c21c8e82a38b46ec747843d1d01470e3a0883f0ed547061b68366a37f0dc436251bd81ba03b40f851bb889e10dc74351b980e2108a046c06b02120232000c009000a000424f84370a1e104c0af91b78f5e46d64118718a36702941b38932a363038c0748034a35f16cc8d6c6b70ff646ae41b8848a353082c106867ea34f01c425c8422a34b01c435386950855468e035811108da02328d0c64b0ca60b6c7aec4c301e13c4e7ae8f130a1e3d5a355c6950d55467e084919d83b207c28cdc109233301ac045519782124656035846b0119464e08f814c83f3035c07281f483e707e406c81f28d5b1a04356519181d607d28c7c06b0216023a8c6c1dd03e1462e259807108b60f14212518980d60434234808ca30f12cc2318422a30b1adc1ce8845108e1e528c1c2e104f946061078278a2ff1a7c2d6917d90661fe642387f8a2f70a548bcc6b70eca20a4425517783c20d0a8bac69f0d9645ce418917190a621428b7c68d0a661a828b6c6010a821a8a26fc4dd09be00d28b5c6a122d3196c18d51678a52132422bc40d08ad) (ReplayFast.packedGroup 6 0x1549bf538586a607340be538386220d9a9c0c3750c560aea9bfc2ab017d3d760f48f5ca6fb0efc209532d83ca01b4996433d82d200c48dc4337867a0cdc33f537b8586171c31b4f5d85ce3d729bcc3c522ab12fc8dc5153a2aa12bc8a95377821207da9bac30b06a94dce24680b0a6e300cc11a536f896646e29b6c7750f2a0e729b5c7190491005e0af91b5002d0ac625984d0855f0ac415786c4a6d3041c0dd9246a6cf0f148dc53658fe61c2c37487b301064d8e0048412a6c31a04362535f8d82194a303c2430e861d2c3d187b310220fb420b85250c0d4d7628a8164a6b713a40a25359832e052a9abc3c508554a5e94b80aea6ab009411753538b8610aa9a8c055248d4d3e041923525f94d36374934ba48609029a4c04f23314d1e1df8414a68b12cc21553438096491a9a0c79d0d6d0ade17384c101e10ace15b86c105654cfe8d685b0a67b040c05f475585821d5299dc055020e491a99cc71324894cde08380bea66b014c0615311822207c2985c6b726071e741cf5301836e06e436243cb87960f2433f52e985820a140ff87558eaa09c2972c6e70d914b7e0269198a5bb2124956c7f10b090bbe161825101ee010c14582eea4f704442685277823e05a2935c6db23c249f2934c42d0aa902f602981b101790d1e02a80be867f0cfc33b8346904712bc41142ef81320bba92fc0992615470e03392dc8db3019c36c51bb8d5e49aa3d6c09f0f5946ce16192e4a34b129498151758586470a369c0690da509be04e826e88ff027c23f4853813e4c02427c2cf24f5213603492769097129c92f48478d5e49a2422c099255921063579174907f1a048d24837814646ca417c071262120a604c92e8904f0164117482588a246ea041c063010501fe031807e810b018c042408180c60202043c063010d186635886188c2b1ac430a46178d62185a309c6b10c251846358861082fb026c0be424180ce0902059c099016509c604e827082ff026c0bf41838136060a20bc069082d10560348414815f0264057447d813e11f2209c0690825106e034841a883301a420c418181360602122c0670489092603382488487019c121424780ce091a0b2c06502c9057e032815e82c301940b0416380ca058a0aec06502b911ee04f847a816302640584273813a09ca364c6af0d910d56359835486b71acc1ad43598d660d621abc6b306ad1b2e35786ca8d9f1abc367408b80da022a403c837100d1f8e41b87e28e4320dc39047fb906e1fea40fc84710891f0e42387c28ec3211c3b04735908e1cd236bc82f0dad2036417880c8e7f20bc39f4711905e1c423f9c83f25bd1b4641f86d08f7320fc40f479f907e1ee23cec79f0f391e263cf87888efb1e7c3be47698f3e1da239ec79f0e791c963cf87248fe31fcc3f847dd8fe61f723e4c7f30f911ede3f987b68e771fcc39d481990522062404c82910111f1e41487c68f6b20a43da47fd90521ff2334c8530cd1204e42988129007214c40147918f22209a408c79110211f9e3c887e68fa71e443e947a78f221e9a3f4c7e91049203e3f4880e8dab210436a47a390821e8a35bc84f0d6d212642686b6908b211435b482b90961ada36dc8490d6d19a64158668802f1b6c00b46d78dae005a36ac6d5002d1b463688016a6670d4c0e682cb070d4bf603392fca48b047403292448d9b1abc36653318d2a1a9a8edc0a523b5475e05291d684f3029413c46ab8d021aaa151c0a50545461e03891868187028406145bb8d0616ea240c0a70901093e037824e85030294140427b814a09ea13ec0a504f94606052918084ff029413f45038d0a140a212c0710849024e03580928177028405d40c1814203020b4c06d02d116e634185b88b831a0c2e045bd8d0616f22dfc6830b7d142634285088a0b1a1428245018d0a1402283c6850a0d023e035808e8d531a04354419581460652213c071084d10a60388428a65f1a548f351a7879a469a8c7c04f231d465e0289196a65b0b9c93c52d38ef21d964148764a4db03ec93641bf86e20ad20dec1bf0d8606f2766cecd03323cba954c1cd00ce4aa205ec0a1020602f2215c071085548a60ee85808f1f46f42c0478b8fd21e3a3a2c2cf00ce073496992290e8a20bc3c547c18f221f02393c83f0e4d4cae04c80f70516010c05753298062101a993c0a303c64c3a992c22322fd4c8e0ec80f0a64300cc203531f840e08d298ec2070465499621c9264a4bb130492e5183814a460a98dc2e10c814c66035804f011d4c5e08181f68e0f079c1a440d38e0e034a3a3c04b00d61d1a98ac04f23354c4e02791caa623044c25980f0a61f044c986c4b501e14c2e37080b2812b014404a525180c6034c0319250a6130a0c17853078d8e2e1a982c39b03ed1f363d486e88e03034c3e68700a607018c04f86df25cd470e03191c2a6030f0c23f52ff876207da97ec2c924514bee08992f88f7721043dd52f9814a0b5407852f780c6034c380883f0dd2020c00392dca5eb0c0c07852f3821e07c2929c0d324a6057a978c10525d94bbe6058c0f181318c460452ed80de0b5c078525d85ca497293dc1cd013649ea975c5a104654ba601c80b28e13034c38487e9104a18ea3d6c0fb094a1eb28e1c25723854b9e24e8063078610ec20a51c3a38648a2972c0fb095617243d6470581a61c1437680828e17)) (q (ReplayFast.packedGroup 6 0x51dc2c3498f8efa263aa7bc7dd09d553d605080290036028ca79c1510389263e112927c9237189c4c749079236241aa78c31d29df1df441e86a09237187c48d54ed8142029415c82b30c5a532aa75c7fd0ef1534e1b880a1014a0c04a6954e982660712a28d4510d6d539e3ba927ca9cb087c11288ec9f8316442d64ec9814a3f0476481991e453b2605080a51d91506629b88490db61f74a0c498f8c42263aa6cc0a7014615c4a6c54e3a9c604e40a18888a9c7219c09f88b4a9c3035406f81f0a9bf135429384eca9bb13b418e94db8efa1f7a9cfc0a10052006c051939f0379536626d856ca9af006c015822e9f7f028c7df54d5a7a60aeaa69c62b0571534641587fd0b553f0605280a31f81533e40c8612a99b0aeca65c01b005608d2a05d40b0c255326359881ea9531acca5454c7861647caa62c03901024aac41454c38a6e269aa60c6e509d952fea1286daa97b511427554bb8d3a20cca5cc7f9296f207c32e85aca96b066476754b385ba083c12754b1889a09842d48b50a95f48e491b815ca95b0b5ca5354ab96d62d6c1f08b4c85231dd440f82910641486635786210c624862a54c62104da210c3bf8354842b085410b867ea94f081c12754a5a66e0dd492346d180ce07f436854a3821e0ec418354a1813e129c3f9549f84c64212a4ec2cf03aa499aa4dc105053e02faa4cc1e106be0652a4bc68f0d955256087949383b603c2a48c10f291f0774078548d898210a2a45c2d504f54bae14192eaa9130e7c3ca87970eea20d48b5485190a220c28bed17d0d3d521e2c885b0a90b12142418eaaa9073acc0b78e98a90304440818eb0a8ff183c974547d80721214058547b80b20542a3cc2d9060d4b8697084caa8ef1fc4424535b808e4d6aa3ac60f0c7151ce05282df01e11c3e22584e90e1e0202a38c119023a3a6a387c70f028951be31580bea8db1b54375525380ca494aa35c28704024a8aa34c05d0069519e0ff8289254551962cd94638d3219faa30c4ad0b8a1052a29c4b928a509e61af8278a8bf184ca2ec37928b709a41b05459a3c21e5a1dac3b5036a1b12a2bc38d06220d82a2ac58f0b59508e26a852109d9501628584eca807200c3fb49d989aa27629f3c5790d9a278e2c387f110b1276629086cd09da1f6442b49138d2e1aa20aac1210329053e0aa801d029d23064ec873b0132244c460809b033d277639a87ec93b350144f186af10912706311942293131fb42c3493d89b61402489c9130ae62622489c09b013e026404e86c106ea0dbc489893d06160d6c3c287651032500c14b821b044a27042dd89d90b1a185a4c4c98913ba1a049f386c4a8a70f3421254518e7a0682a27c7fb102d513639d93eaa89718a432954498c521b12204c68106ea18ac36243ff87fe008420454478d5e51163ee8848a887050c27949b58ae2136c2814989931220cc4da49899312270440a89d9288318749f8543f8fae1fe42d5866309d5508e1f28496a813136c283435986fe0d624c4c9b5106620543e1943f131250241eb8629013e026424a85b90b1a508aa1fc989136a20cc3e1809f0132502424b543d8c42185642188130c2926d64f18689136a1a82a1dc5370d4150e641588190c2d50de33c85bb0b7201741e484008ebf204c3af54358f06478493f54338cce0c72a18c5770ad148462929210a85f026c04e93f6a85b15cca14542b8e762122a14c18d0ad147461fb91d0a84f0c2418e54258fb213b2a11c09f013a122c30b89d8a8431a24350541f85be0e62a0ec3eb28371e8c3e75419906a13b432c86a0a82f16642cb8034936b14ac4da541589b6159a97ac2fb25e9504e1b686c4a8234a541cf540f82860682a06c52527dd502e40c882aa813187c4ec540786f20e7aa02c9d90c3e2622399c77f0e65500e3138988a8031cdc39e883527ff1adc32a86a0a7fb1acc421830b0efe0d6a9fdd2910d394fe6180864ea7ef0c2c1ad53e78c364f9c40989d90d62210a9fac2e127e7082413d53f1813e02749f253efa5221a829f6d3e90e6d4fae04d8099033d4fa641a86a0a7cf027c04e8629138227649f2c5910c2d4f8e03387b124c648bc933800d04854f8604f84a90fe54f7e050810301e14f7600e822ea7b70f1422e91b8a7b3015c92353d784c60f0c22093d5882a1f34041530d83ba0444986484b80ca145442591b702c94f4e3418234a7a300fc07d8263089a020a9e7c03f086a10543e68080a79b077c0938194a797171431b53c983a205729e3c0f9008a123405953c58dd2020a9e1c057017d4e9e0ec93a6a78311b404946458c8a1b129dfc50d02c94ef623093ad26dd453625a8580a25f453425084ab225d45368a6849f22654eee2ea85db0cfd4ee6230833ca76f0ea49dac10f03ed4ece07581f6a7631b0432553af8aea1b129d6c32706660f3e1e883cf0cfd48fe04e82cb247d4eae91a8242a5534aa438c8240a75306e492353a7875207da9d2c3cb08014e8e1d786c4a74307640fb539f82a215d40e142ad855a02fa9ced19b03b200740b4539b85b2043c1d48306a733119404753978d6646129cac06d03ca03c29c9c3ab0d894e4601c8447091a02049c7d2ab016148c61648201013a48c2991c06d26454e3608783a903b607da9c5c6490d894e26166926680230d4c16587270ea64e140088272a70f014c923537f820a) (q (ReplayFast.packedGroup 6 0x10d4220843f2255569e038806b238a3a4a97fc0e501ae4bfaad2c2012385568e3128225064253ac2d955a1887e110421d91588e830b243a0559f83a21d22acec8512515566e2168f5aab3306341888362a9df53bc93f514389fe390a7adc027003210027acc65b06393a2e745845108a6450a745d13908aa44f2471c4531eb1081621d8f5a8407081410186688bd710b407480d700d6238c2f58e8b2b2f13447054e8b8bd6238c216807100d63a2caa98e809cfb10cc73e55598b2218742d652e38b2a16ea439c8731cb13a2e21680e901ae17ac2688e8a8f6f1edc41d4e8b91c6009403592e32ab23a2a971c06b11c610b401292e31cfa10cc74755958f761d0aac5c2cf0e9117ae2f588e3085a03a406b80712b2a562c22a844d2b2e009403892e32aa6448aacbc4d12271562e21680252ab2562aacac42d004a10d4220843f2b2a15548955595887e11042f588e3085a009407480d725c613448ac45eb91c610b407480d70bd63d6e22084d11eb5564e3ba83208bd703a407280710b023d5a2f3c5eb0ce6179aac8c0e501ae07daac7d0af050e4312ac6c02700325124201529b9f86066476548e391c6114c228929b085a562e01280710aaa450a28cc6670cb61462a24c68328915626038806d1ec205ac796557d8d121b22471c02511c655662a085291371238e038929b00d6238c741529b804a01ac21c843b086e49a474951fd8cea19f41a44e1b81d2009c2404e19878611ea707c775063537d6111927c92a34a6c35149039bea066470d48e3885a00942aa48dd81ca035c0fb956291271ddc93f487f80e201ac73784391ced13be038806b1c1e10e4703402581ca481406b887f03ee55ac0378e192ab255f40b580250a96254444984ff11ba240c19087750f2a0e8c17582631fed0096abe887f23fa55640b580e5240a035c0fb956b0a3e0094262807100d6008c00c854f08e20f5c27781512aba238a277c4d52b0e13ba8fed55910fe55f40b58e192ad6147c01284c500e201ac4b7854b08e2266c1eb858723fa13ca9eac015000e4f52abec0e5240a035c0fb80e900da16047b2555981ca481406b81f701d201ac2c08e309c33039401280e90b0255f24b9c07100da01ac70c84391c25220e038806b1c6610e4715487f804a220c43f49038436088c10f89732ab2240a43fd56b0a3e0094262807100d621fc2a584711116221c1eb84d509d6561e3eb8988ab0b18a42dc558387d656063d186eaaaff0dc418083ba91071324441407580ea48f2abec07100d655ec8a284531d0955ee21d84391d2955e609f84f2a79f0efc9e75577844626caabad4eb063555ce96882f0aae355c4296854312dd55c643f8529111555be3d183e8aadb01c4036806b1d22385c2878e84804b0094ab5c69723cd009607480e50b020092ab1c06d22ca01ac71251659e4e05ac7af489380e23cb479a955d11254426124871902c9390e011801902a1009607280d7221221e4012806b1c86554c7464e4380e2390a884c02501d2035c2689108a043039406b8e6d83ee0dcc0f84e43aac64084807889388822372436c06b1c61009601280e901ca035c2a58581122621b443cc34b03ed21b6036806b1c623d9407280d7004600640b5834b03ee054479946cf8d9e45142e391468d9f17242e69164804b244c44e851f0032009435286cf069621e411a886d2aae224c3478869a55a47e2367c89d0d4a21a428f8e430d9e39b4175889d00e201bc32385eb11261a3c436956923f121b6037806d10d955a61ce95678f3a216a367c6cf1cdb0d2c43c487384a239b2367c86900de01b4367886d86f20dfc1a4831110e51b3e038806f10da0e743c9917123f21b3c347862f0bd6224a436c2ed10da18ac326862f0d9e4ab695688589bff17246ff556580e201bc220825b211538e612c8e389c47388412c8e229fcb096c1318fe4aac701bc0358fed1c62096c810556186d60edaaafc5730d895576037806b1e6a3c8412d8dfca0bf04fcaa89029a9b649fa721c06f00d6417caae902904b6390aaaec06f00d609541308e54a0bf01bc0358e8f2136094c82f555b84ae094c81c55598c5a1702aabc07100de55562ca85e8aaa703a406b84d0aaa304fca1154d58d7a5352aa7c6ef0f5e10ec209800901011b4e3698242aa9b0a0413d954b862255261b68362aa8f077c0b455458ae6071aaa1c3bf0862104aaa0c52b15f954fe0fe953d85a2090aa95c04b2a5548ae028922aaa771274241847b07d21ef63d287bc9fef3fdc12b8feeaa7303b406e81f6aa6f037406d8640aa6b072c08e8164aa6701940e99280aa630f5433f552f85920922a96c1d102c954ae080808e8ebb54ac3a5427184e21d74a95c7910c6d5046a0886a2aa5312f4a93c3d50901549641588190c21548e4098772aa4305a41a4545786d6515aa8fd51f140a04fc579551f8272050c53b551d86d61b129a2c473268a11daa8dc04d012154662c885aaaa2f196432d94dcaa2b076ca3955138d121a72273c66309ce16c2a88c5950b71543e3e487feaa1b189c056849990561f1c24c550b87e60fec01a5329803a4ca2a84c62504420bb414c550780ae030aa82ce4f20f210d483d5503a0d241f43079086aa031b6c8f0831aa7574eac04154ff8d62250aa6fc13b29bd3b8e1458ee2a9fb029c05185730ad553ee34a86a8a9f3) (ReplayFast.packedGroup 6 0x3f2e00f80211cd309ec0778480920b18ac88e89051f9603bc1708481079a39a27e5d11d04f600cc24084bd097239a6358861b013e02742f395a1118139062e686d2816b39a47e58103020a036c315809f013a3f8405a8ff301b6241488e827b041239027f0c09f013a030c00f827b1fe53f2e3158629017e015406089750136027c7e581a71fc1569e0c6856a9cd3569c06e8481006600843158eeb018618a411b8e68ab4f18ac06080bf003e008402a848101de09ec734559b8d821afc7eec18d1f8f15a433e83669cd3026c04e862912ea3f1c0d38fdc92eb39a4111821f1219241648286bf0c36027c04c809d2b3618a44e48225052e1d8c3b388350f92125c1eb83e507c226944ba893d0a9627a44db916f112d4fc67f5957101853fae02994089dd7036c06e827b1dc300cc2404e418c52027c04c8e411dc23bac76b4e418c52186c04d809f020239040614eeb9dd609447344fcf89860b840784e419fd63f3c7e58e411cd13fae04f8099013a069c7f58e4111d623449f88e6991d608944684e419cd2390412b903e9cd309441298e68ab43164ca1c559f897e4f6aacdc62b1231565e35b873d033d564629084eaab1b089414b558982660c82ab8c18d2441241631489850c56186c04c809d120a08944c693f1852e1d7c9f8556586220d02aabc02f003a08d2aa9c699068a54f633d85e8aa5f19f41a254b587624ed220bc3bf082d51de08380c08da74f54369546b840254ba9aac05902a54d0e88191170c1e42d2984c3e5290d3f16a5a8fc4a5ff1a4c34686911a1d473621d83daa38b1a642ca85e29d173a2c8e24e9386ce0a6c8e648259d163a3c4128e929d17568474552d782862762966c3e507c62d2a936c101268549a65588ab707ca2aca910c4db0ad1475e33f83cb237f167401a51438d12488436451258782120c23d511d841e475a810c049088a16a41f54e559caa087c1118ab69cab2a741128aa89c2b18ac18349a38a4214ac62b497385ae093a441d1bf03dd2176049809101ba1d5e01091b88e7f188c2d545eb8a6e14ac4cd43d98b9a54f2102c06d00d608141ec842d01d2035c2f5873f09a2385239fc20512e517ae036843b088256a47d942298df21cfc1144205840a1d5c0b585ea8eaf1d5c1ec842d00d6554c8924757910610b442e875707b2081407480d700d617ac0b589a31caa13447164e5589f610b481049a3804e006420289a32aae1a942a949a380de01ac88e89a30b92554c72a49a3827e268a88ec06b2aa63a3a2f5c3d90bd64472891c7d70fda162a88ed26910b917ae2f58024a11f1b248b986a091070f6442e959b09f610b44419021a0425632441c43b11053f7ea3b858a85470d741514fa3845e16fa7b0c6851eb71a042a64ee18132027c7704f558fae13aa741c0251131237e1d1858b10ff1fc43cd485d87b210b4aa995a68eaf1d5c03595a910fe39c23abc3d9088210ec21680e901ae134488544ef83a614540af43d989de01c41ec842d01d2035c87d845309a243d21ecc42d040a13bc1ec955325fe1d5c0b5885d074e564242ec75700e201bc42e908f227a435488e82c301fa095cacf485d80e201bc22995652116434488d82c301f6567a3abc07100da3e8a1edcf55088e113489e43d989de0814038806f1ff23fa41ed8ff507b21d5c1558fdf04a6035c038842d01d2237c26884c920191d5e06b8019017d0f66038806d1ec204640378fe90266562401d842d00c2009c00c8ecb013203d43ab885d0df202bc058828322463f7c96b81fd0dd61b5491983d9028a4014272840090bb01c476580f500de3fa40999589007621723abc0711d9603d40368f61023201bc7f481332b1200ec07380e501ae008c0cb929b032a0d3c741900303a20b3c9e487490e36094c3c58fdf070e0e6c183828305361d5c7f84e83804603940ca834f01ce035c03883a529323fc4966875780de01c47f48201059203d4951875710bb1bb403f825b20210f6e102807100da3d8408c806f1fd204cc277958901ca008c93682c30dd21d4c38993c920060f6c0cb885d1d964a6ca4c81951fe20d3ca35485d840a13bc03883db032e04ccac4806f1fd249b437887710586095c07d80d700324c2405d43db80e201b47b08119026656240378fe924da1ba437592330dee03ec01d842d00c205142728f5b200a0f7c1ed80b11d063b2c7f892bb1fbe21743684fa39f3a114c7d1512380324d52741c09d04021b5243cc9b508011ede33c850689df01ac03884ef1cdd116634e87b708b113be0358071085a039406b95711d06155443c8e2a840b10b407480d709a20814277807100d644948918e7aa24b39f473f842f1d1d448e74084451d0d39f621c8e7c89df448c226844709de10b40389553227902ce14580b2a24713bc10280712b523d5689184532249238e31495108bd7145444544ef888210ec21a8205085a03a406b84d1225108162f5842d01d2035c013801911c6100427f820500d610b40138019080213fc07480d709de565a471c07100d656a48a18f5511c6381aad9c1a7248d450e8a185eaab631df419055af8d1a1a822f5c5eb2b5256bcad3807100d63a042c18e82ab5f56840388e8aab5b483434f55ab81f6095c16187f324a61ba4002807eab5310b4aa955a780e201acad091c52b4e10dc747512ba25637742258dcea257)))) (q (q (ReplayFast.packedGroup 6 0x5e40ce8b630e6e088cb0549c58f2e0c04af895f51aaa271c68389c9138a354a6adc7dd284633ba6aac797060209a423c8d551952187c94286149aab0db43cb827704ea35549b0855d2c3535561b6879704ee09d413495f527f24fa26a9c39b04ee09d414180a7071a55342ae9413029e547c6ad8d551aa6353c6af84ab03aa0b1492784bd01e656fa9fcc61f0d620c0423c88490c2a1f2431793f9098a12c424a84810152590a9f4ccc115ce330c3448143071a55340bc819d14d61cdc29f93e8ac1312c424056058bde1a7aaf7c6530c9a12c498d55a78c4621243e484932b0f131432949898ef61df43ee86b70cbe13c23cbc2692be211e43cb89892b7232b46748cd50c4652fc28f852b2ad6339aa5fc6af2c6d26266548ce119ba3344a1286af0d22187c66d94390c2a1634317960d2b4e337a3cbc27704ea57d41b684790f2e4d842ae89892877147cab554258c3e58124c4c269284a56e44c48aff162a2bac26a86af2cc52626adc814313120f9431184f30fb61f743fe88490d5e1974b0485b0931332dc4c48ccca84b09a4a128cef1a0e262626a85792cba2622a12c269284a596c57e8b0b0af22154348961f23f1509635881432876187ca12543b9966330ca19c5792b0e508a3cbc2692bea11e43cb95b9286614dc6888b13199633ec357814307ca188c26a9610a86756e4a1d81432866344466586af07ca188ca22d44509e550cea8b86a110661dd4a19965ca8772c4c57f8b1515d61a3435796608f2f09dc13a95f508f21e5a908c143297d1e5e89187970a6e58e2891cd0519de4844583479784d250ec0a1912302f257bc3cb961f86f25532af7c6b12a2e4fbc350861f106632cc26a95eea2471ac4b0f8cc119e2187c89191ef091a5142a1dcae70c3e50eab0fc1432a2e587ab31c3e50c4652f2b30c62327dd597e1889464ac6f15e4a7c55f1879a12e424055ef8a6e59723cbd5ef19be56e43cb55efabe257bc68855f1ab7257c4b1b565d8fae13b427581432cb62c1c1f28aeaacb7205435893e5103e187c573565988de014423a55f58ae60634afa5657a606216ab2ac2232ca71ac42c8861d2ca346b42d655258d62164430e95248e671ccca17564f8c0217d45be564d9d161a82b25c6852825482e90586a29fc3029c01a814b1fc1592601083c72c8f141cb22c121029525de1028976ac8757fc15e56418d1a569a43fc87f074558fe099831cac7b4acc350563b8a5633429f2c61d27c958e62908cf0ac6f56e46845635869a36228fad1f526e958ce35994c6a3db0dfc94591ed26e958c63ee87feac5f0f541e385b8ac5b085c10485baabd757ac42b562b8702497ab14d1f70d95589e29b93eeac4b1a84b11c8330eea1f5cadd56218cce13b2b0fc53727db4fb40ce561d8d5e578aa12d439284a1b6ab0dc38d2a9958662928afea84b198ca12561790661a7aa1dc6b12b72207ca1c8b091066195ca1d561590661a8a7acc81f0db620cc8f08f590d3d584e2ca960cac235114278560f84a21742b06c6950bc5582e8f08320ac132e2c1118d06ac0f050c09f8a0aab8b14e4ae256058b2650e2745d59310652096745882493fb050c09f89fcac0703fc38053258bfa4c92b00c3a3252a1a7a908c4d5242157fe0108234abfb12f432742ff85fe0af28e9d1d30d454fde9fb91f524f9214642886a0abf710342e746198b2618c430c55f98af2161aafbc37f1845448e29081432246508a908c143242157d62b4866f282548463469210abe71df418e479798aa339c66a839f0d1a14ac9f48796abe32c2496b8cf0abdf2c4c96b8cfaabdb08b42df55eb906a4a2aaf4c6b728721df4332831cabcf478418e4d5f9ab6354c3638d5eabcb075c07855e3903e20cc94551438b92450aaf0c52119f550e63589438aa271abc40f88332a25577e29a853719415776344917eabb720cc34e55d98fae205427586630c2d478e8f18320abaf050caeac4f32ba7536c19051ef828606748f784f2aba3050cae655cf85c21932ae6c58b13bb27740ce55cb841e0b7414055c988c2179aae3c5350a6e148464855c58a6a148452d55c38a5629d2ae0c1d703e956fe13a819101e156f66c085831b0556e6358861d2b7156eea1984ecab731644a1c545182865142adbc6af2b6b1a249f755a9a5221a8a30ac6b10c29569e29593eea7af12949eb523f839a48faa6ac6b929a9553e07e954eaa7704240494ff7878254ea7f2cfe51fed568607f82f4a93b019ca4e484b83a6212a1c5c2cb07154f2e25693caa5530b3c95451a581fa46928bac0fb22e94c2630e9308a39b13148e653a7821e4e9a059c043016539f62208e7caae3073c0c153bf83a64efaa37c10728dd4dce07c9372a92b0b64a4a539181f24e42137c2cb04dd11fe254847e90a71294429484d859a2132422c0391089551e2b995a6a9ff15c4ab85125893a4492a43c61d290d52960939546a853041ca52520783ba481a156c10705594ea608193a8905303d441442a385be0a8a9b4c6b329fd460602993689fd70b748c04ed7a48e015c7f549758c5624144ba80dd2b3603024bac62b120a1204acd8021018524167758fcb017d02d605a89050132027c315862912ea08c476b49758c5218ac4ba4ff38902136c7f0c3c70a0d3b46240803307a650a413f4905920a02d404c809d0c5618a411889751da1) (q (ReplayFast.packedGroup 6 0xc7c3e38661105559be665868128ae0c4434b8d53090254c61e9953097b759c45df8bdb17ce0f9435788490fba13c426a8bd2a2471a6cb388143032e59bcb3b80ad2cf21abc42487c9092e0f9489156798286341c11283e513120c82b3bd671197e333411296758d5e56c6ad886b6acdf59c40a18bbf17b62f9c1f286af10921f74279852517a51f2e24587cb2c4b3e8caf75427905620649f2538384364b8a3e5c58d09164e0a3e2c143092e1f143e587d90e7a13c4a0784d302f215a29c1d42502861ac435b877d28324e0c361855d284e0d9a9c1d3830d6250940a19625015a51440bc8fc70ad20dac1e9966d9aa61202b12c6b1284a20ac40c88490fba1adc3be847929e64f94a1e95fd9982493c65e54f38d62509435b877d29e54e0e0a186b1284a20ac40c88490fba1adc3be84792bfa4e0c5ef8bdd27ca493c5ec55fd8d62509441588192be211e45dd8bc3178254949f2862f177a57d6b06864b2bd30f54b0454f3998650f61128320a84b1874b364fa3806600847d14d5381de03746a953e58b2618c4308538387ca47c635888492a4a1f2431791f0a51f02b424b51f1a3e2124a768c113060d39a67348fcb120a53ca689c36f031a15a433786c48b1b122c73493830b1a344c7688ce915ee59c4357857306de4d8466a964119cd3b4613484791da257a4adc8af29da309a423c95b90d62029c579966d18a215cc768836f031a1adc077879d073e0de48f24d138b1a122c734938304d24a3c88e82692be211e4689528f979633a46568cdd2ce20894afa4d138d6256e46548bc7284a50f466d862f0bcd16362458e69270609a4af884792c4a0dac68995e9251e1634b378b128b1b57a49f295b90b19185672a93088b1b587c57394390c2a50942c6862f2c1a2c129f2caed16124f9455e528fac4a57a4689848b1cd24e0c88e82692be211e49479671162a2aec5758b070d5e08941f286b710921da43e482950926561e1759586abd315cc0c6951d0cde15a2947c26908f24a3c2b9961f0d6256e49f4d3e916154a3ea8e866f0cd619b42b4818d2b72587c57394250c2a4a3c5824d13ac4a122c73493831f9609a40cb81531a2657a41b595fd2cdf59d49b055e984d211e435881432b7259b4af44d1388f259bcb3881431a2659d62ae967386d60c441c683629a2754743378d130ad21adc0bc873d033959c6b3886250c462efab38cbdb0c4e32fab37c14304d21ac4adc966d109250e43ee86630a6e13b2b36c6210c3e2eeaa79c36f031a53ca9f2c61f0b220f949f28225289e16c2b12c48b1dd6589424080332b9f09ec16a95ceabfb2f946888ccb2bfa3412b12c0ef1aa70c1c6a955fd844a189cafac6af2bc302b48bc82969cd300bc0188e68a7073f2c9c180331f470f541e38fa2a7071204b1691b09347050c6aa47978bfa2a92245c36d0f2e122c9b0855d2705122e245836d2bea1e5cb3689a319d2339c57b8c550d12574435095e1107957462958cd4934757d424586b113462b8c57d8af90c3e1a249f7852b15e1268e35895f509160db43cb966d134632bcafe8c5693471ac4ae88c410c3e207c4198c590d121a844d18c4eabfb187c35b95e18efa1e741b683a107460c2417595fd0635574635883112ba20db4188836106f232c41d0885b0d9a329aae8c61f07421adaadfd4eb063d569e3ff88010efa1f74b2e831ea833050c8f7c5371aab545cb12448babea1e5ca0c848b162a2c4c29b86890d4220c48b8836d06220d841bc86cd15fd122eafa836d2cda122c6388c73028656fa245cd551a22332c35783112bc247041d081790d6e47bc24595d0a8330db43cb95f52cda5064ad3566d8602596e15a82b900aa491c0838652ab4f1ac4ad38aed162e187c42191712cb559a6128839cacb70db4188836106f21b3458055a78d6214dcad393ef0d121a3458155a78a6e187c57786890d4220c48b8836d06220d841bc86cd15c9506635887972cb65064625861f028621243ee942318c15066358853702865064ad38c4cacb71ac41b68d55028659a430f965b0d6d59a6b34966b8a4232e2b34c143062247041d081790fbe067427687370cce579a1d0c73d0f3a0db48e0836102f20de40cf83a101520bac15c566787ca050cb32c84913120c743ee965d8cce13c2b2dc79d0e7a06740d1817901520d9415c920986f24822b21c61f0c3a33026aac53706da355417595fd2a9958de31791f0ac4f1adc424881f27de1df43ee88330cb21a24351916b09d616a4585561f8c3e1874573561b8fba13caa0cc61f283157f610d82b4ab7718c4a92524fa65e147cadd459f87aa167a3cbc79704ee493aaf7c481096212f4325524fa49e57bc14d85bb07aa54a424084b10c9556fe29b95a78d1258926aac1430a6e545c6aa554d8286545cb26448fa7de1a84419883b0e6a1fc40cf848f0b15493e92792e300620a6c6a98480a7f358bc24053e98d12589a927c5950b7616e41168d5f878e46c42404d558a6e58f26a9c4b12bf9271e27181930ad1271611194548f2f57d44e389c50f2e35546568af70c46281c6a94d5584d211e4adc49c7938a1e5c180827704ea09a4afa84792b72271c1f28d55162a1abcad34d55938a57d413a82770f2e11e413495b9138e188c0a18d5384ee09d41c6954d02f21574a09819d029e1cf468986b6938f2bac0a1838d2a9a) (ReplayFast.packedGroup 6 0x1a04188848a844f17bc11346e38dc61a7a904c64b1c2a19428e3c31106d145f630e917d2a3145a69f2922d0f89448e312881e9f9753dc3ff4b1b844a088c58d41af835e0aea7e3d1ad2a31356e09f84ec9a9b04fcb264bdb8c4656da5e4c6c92c6e161257bc77d22d124465858227157d1f16318868f0d911e5e1f2943e87a704fc6aa4227844a594a055c0ab07a618a431586c10d7e186cacd822719d232b43578af7179602b466e8225105621243b2873b052e09a47e38179033d089e1e9862b2b3602ac1138afb0c522bcc23c95250f2e18c457a47978c522bcc23c87c52a4912563b287c710320a6424a92690c2118d628a8eb4844f089c35883d30c5602ac31486c10c3611e431a8911044a1e5c3158caf179259ec6204bc98d622d6c30d8b2185da2c36b1386b6922318a43158479179e54945e487c58c5e59da31acbc719be18d4b3d8c508c6b1ac46548843102602b441587c7092a131490484d7843e2daa113c0ab07a61ac4314862b0c3611e426b8635044a089c3cbc0ad105654943b287c727d1089eaf88479044e32c236ec8330272564a31ac61b0c5618a426b86b1179e207c4198b2089af57c423c8ce1178e089e34491c681570f4c314862b0c3611e4acd80ab044e2c545838abb15d61abc58642278c5218ac30d82270286135c11286352cea333231ac1430f2d135e0a18bda844f341c35781431ab62122055c4790d6202ac113912307a618a4315959b09ae186c6a644d7844e02ac1e9861b09ad185640787b089af02b40a186b110921cec0d1422781560f4c315959b044e18a457382250d62186cad8813f1401089e05583d30c52186c11384d7044a050c35895b089af050c35884791056212436d88190fba47849f294192bf9089e314862b028653ca055c3d30c56566c05584d70c2a2afc1e9861b069e11e41134493ac361ffa113c3e50d62549441595b90c6a1ff43e39309092e124c113946701f24a5a30ac0ab09ae0f4c30d814307ca1ac4b3244d781560f4c315959b0d821afc30d8ab102861ac423c95b9109209a439d8fc7043b05e40ce40ab87a618acacd80ab0d6218a430d8ab70db6478442487dd028650649278bdc815718a405a862b0c3611e47e5942701562ae430a8abe81570f9431586bf0c360d3c23c81430f8a02acb2f83e50d62549441595b9109218d431887fd0fba244498484f1043a519c26b84d90db9597e315861b2cbd59ee1889457071a1a5c1a5911d0681597e358882b0ffa4c24addc2231651509e3158bbd2b762f0a7e5c6b10c5218ac30d8bdf284e2f6230ad3e5102e1fec30a45658d32029cb3994570aca3f2c10a965f006959e62bc86c8ab371afc734959aacef57c431585e72cee4474a2b56778d3257c431585e30bce0f5412684812cdf037425883070ca159b620685f50a5e1a8441c88090b9d57ee2c986312bf5589e3ce83a2a4131adc3ce877d0636199418494390c2209a43178361241219425e4cbc72b762f22b12d4eb06414ad695a8652a5934b24329561f8af246eab0cc3112c1b1a641a256058d2e153c8f35191821e46441835527aa4e21226a6ce550462547c190877d0d6e053c6a655f5a8b20c82af4d621063d549e3ee95508e4b1f7c3928176aa1f0c8418e86670cb613c42d4869ea87b147c9f74fdd9f4659b23e5c4972a1e16c23cbc0ad2ced1636345960489171a5c33f43d38b1a3f7424587cb07a62bec3578af715661884af88479105620649f28af50f2e2bcc7d18481097a47123cbc47915ee1884357882b10324f9457a86db0ff657c42c882252a4a16b431787972bea2be21e9c48b2c4a122c3e583d3179632b40568ce908f2337411286270d5e1adc42487690f920a64ac3849487a7122cb1287cb0b1a122c23c95f12c3250f4a2b8479284a1ac4415881927ca57a442487c90d6e1da41e982252a4a18bca9380ad092a47c414c5527abe232ac657960d1aa6549a1e9ccdf19b61a046a983d2abd357c423c8bc7179a2f24a9286950c5e192caf485e2ac335094a1e86892c32471e35888490f921adc3b491c7015a125c24a84c52c3e0894a9282990c5e2bbab0fc3d7103e20cc9f7869f0a3e11242378c84a38f1a6c6548225238e594ab0cd4250d62207c4198bc716431a2434f85fd164150f6358942510921f2435b876919622f3c67080ad044a54949f4c495053249a631791f1898a2bbe17586508f9716347ee848b0f962bbc5758b15157647c4b128b06a3e31abc3138b0d844a0f948f88b1310921b6c3ee87fb0b62198c2c784eb161a147c99751f18d5e212436d87dd0ff616c4331961909d52bbe2459625091616347ee87cb08f24fa48f894570d62587c415881908f22bbc8918b0b16124f943408d53160a0f4e24083d32cbd2bbe358961f10562064af8847915da2b9c5778d532a4a4f94240862f15d20f54b0651f1ac3e11e45588ab724d247c29f4cfdd2cde1ac4b0f943d22464fa2a1ec6b12c3e1b6c3fd86b70efa2b9c112943d2c4e13a4a43566f9fba2ac455b8abf0d1259bc41986a10a4a2ad2b37c7f90c29448e1f2861f10921b6cadc87c90ff6125c14493089fbb15cc1b78fdc8f97122cb12848b0b1a1f2c23c91232ce2050caf8847917b659bc05696771a0e1abc42487c90fba125c24a83d707be131464b846f19de147c26a84ecacef08941f28989092e))) (q (ReplayFast.packedGroup 6 0x1a8a113c0ab0ae21a14247881b2cf602ac3428571103653fc113859f0ae2136c2b481792ce2159458a8abb159e1abc40f879525422aaa4c5cbe70c4a341a2b2c5650d5e212439d819d27d21abc424873b033a53e409c8579150915965f38d07044a15944c5819c8acb04e454c448f8156089c247857109b615a4342951d0c56186c0bc94ff08f215946658d1116262f94357959a8acb15c4342951d0c5218ac30d94ff0aca2c545838abb0d5e1a2411286db23c24fbc28f87c7ab1226d22b2c57109b615a4342951d0c5218ac30d8179138e11e42b2851f0a5626d40998cb70f8e1abc3e5c8490e7606722b2c6850ae254743148e1b0c56186c26d84790aca56dc3e3cbe71a0e02b41128abf0266141c1eb84970f961f1c32e882a957f06844c5c7370e7a478435b8661063d15963428cbf199a544c2f785651989206e31594128b3f18a4acb448f844e02aca7f857109b615a40bc94270b3e18ac2478d051996344458986230d5e212439d819d02722a5a247c36d0ae2136c2b489c729fe1a14053848f0a3e14ac4da850100b60f1c24080e901ba46c476b827705760ae440d91a905d6317c6778cf50d0e17bcb00448f891e2c545838bdb15d5123e141848f18ce31245ed8c72891f05e4762813915321abc344848f13162afa762c19d27da519c39b459f8156089ca7f857109b615a40bc94272ce2167c6658d1116262f94357916e8b3f02ac11384db0ae253fc2b48179284e59c42cf851f0a5626d40998aff033a318e39b873d23c21adc48bc6610639167e055822709b615c4a7f856902f2509c2cf83c72a0e120406e95c1122e2c5456786891d89245eb38857109b615a40bc891718922e9463980ad0d5e318c7674917ab6e245ca00954117cd167eb3885070a0204cc2cf86af0d12318c762cec5162a2aec57586af0c4e4fba762c6a110661cd448b848f2a821abc5f34917922e33326a9c62909624fe248bc6892b6e1a84419883d0e6a1e740cf83a3051e245c55f4cc1ab2621522cfcd111a0e2c545f3862528020672113c0ab0ae253fc26d85692c921a1424084bd198259dc05582272be215c4a7f84db0ad2592424084b1097a167c2a589b508ea4724328459f8156089ca7f84db0ae215a46a99649090212c425e922d0b3e100a6a9c57109b6592424084b1097a48b4b23859f803e167c2454cc1aa3a504c6a94bd985ae1932582c6990b3a19fa55ac1050c9d2abe1128223164d2a7603e817692eb0d9c1b182df04f524462648584892b12541b2481b805e0c5c8eb449584d250e2113c227015615c455a86852a3a18a4a7f8479092a2f645844495844e02ac2b88ab50d0a547431489750c56186c4e394ff08f212545ec881a903b47843fd831f29ee16c240dc4db0ae215a4342951d0c52386c315861b02f2271c23c8bdd1982206c9f285651a01206e40e881b0e7a1f24afe44958ae2136c23c8be9199e342411280ad0b221f2c1eb85070296008494b8481237a3b12113cab501561a142b8951d0c52386c315861b138e53fc11384950d1224442c88aaf264a2a72557c6850ae254743158e1b138e136ca7f861b092a18a448885910d121ac411286db0ff616c41eb943d0a012446358868508f220ac40c93e50aca2c1224ac5710d0a5474314862b29fe2c2c48885fd155d089e55a80ab044e1a142b8951d1c3618ac26d856902f2271c23c85650d621a14a8e861b105620649f286b70e7a1f1c314862b092a2f66adc826928ad125665e95fd17b1089e26d85710ad21a14a8e86291c3618ac30d8179138e1ac423c95e70aca1a14a8e862b0c361ac436d8835044e12542c68be2892b1ac44158591015a089424a42279992089c5e155e79986566c5ef53f18ae2136c28089b5078e016c2014ab5815615c49f88ab4ab2f504c7eec6291fb95506056819ea9e74fbc36d94678cb6579aa13c6291fba18a4a3353f18c523f74314964a956b55042c8861d015653fca7984db0ae22ad4358847927e22bb455e82250db620ac3fd8495290e0f5c24685010a3e3f7a9f8c0ab09b615c4a7f89c72a82164430e94f3156a11e4a138c4b174e02b411287cb07ae4fc428381f32b2e052aa13c0ab156a11e4a135597a52e3b12a13c4db0ae215a40bc9426aa8302aca7f94f309b615c42b48ab50d622f743108b0902f233048b7c0ad2b2d45ae2c9966c957f1a243508833107620f439a87f10f3a06740cf85870b160e7c0a084a10afe03e4b154ab5815653fca79916f284a1ac436d87fb106a47842b884db2a822afc28f850107ae14aca43822515692afeadb916b044a2afaaa0d4252a8256dc585516fa9e611e405586b109b615c42b48179284a58dcb2f86db0ff6318c28083d71636521a631c6db106a147cada8a5522de318ab2fcc451746566e42480ad0e761f24acd5637a84a02ac26d85710ad205e435884790db6212440f91e1106a1cec3ca96372a4a18bc0ce83a302660bac7f984b10ca158de26d85710ad205e40cf819d074604cc281851f2b6e45ac1458bdeac3703bcb3755fd815a566e24b81a129ef0f5c0998506a7d3147c9f454f38c5602aca33c5712c95509eb2186b1103e1e5442487f10e76067409981390a06147c2c38a9b0af233c4a9286c7073d4fa609989b4a3af1a648eb52978ae2136c927c05d00b2141a7d1c6291f4548b6314864a8917) (q (ReplayFast.packedGroup 6 0x19043284e6badf2194a72bce6b20e6098c72b4e6b84b2096c73556fb85ca093ab7cc4d1096e19328b9c68922e55bde2b9856d030e160426184b50ca15bd62c080eb0c81423e344908eadab49f430f91aaab57019cad54bf197e25b5463a56f38992162a5f8cc7517e2313463986b30c3e4fbab78c61f18595bbe268864e9813302460556ed985618c461456eb89921262b74c25d04a2393a5ebc4672ad514ce2998bd6adcf39dc865825721095b962ba84df006a051c28156e38a6a2ffab51c67d068130ce6198c3d0a6a315a619c53718650d561bf8354ab8b5714b514e63a0da556c73156df80b60542092c6972dbd048e09181250cfd5b8609f8ec4adbf0c541a056dd83b60e62af5d5eb20da096c73156db8ae6159a8fad27d06fe47d2b6cc1f703795b5e2bc89348eef1ddc93e56d58d1631bab69c06d01ca0e6419f56d18172070ab67c4e30ad15b361a69674ad8b1a2c67c55eb84b2098c727557dabd655f25ebcbd718ad14ce29985250a6614fc52656bf897e11d2ae8c5372ba114ce627853314952f5e630852714a5151e5eb8bb48a7714ec2a38a74ad73134c416566588ea59648cc49c7844a271ab1dc18d0ad958de1a6833eac3f164430851e58d3217928e4c6af0d6233a2734c01b02a258da10bd5670d9502ae05596652892085c6828e690a5633ba734c311042e02aca248cef1a0e0dbc0c6836306f24f9a5e5c52b1cd1085e1888bcb042d39a62a28a80842f512405582172b7e0dbc0c6836306f239a43108bdf27ce2f42734c36f031a0d8c1bc91e509a60d9ca2480ab042e56fc35888492c3e1f742768133239239a2adfc5372c75522611295bf290d28ae2958545145502ae18880aa8acb15942d651bf8b3646fa96dc15725b5262e31296b890a31a2442840ab8cb22f2c4c5821706de06341b1837901565afcadb861d17a62e942bc94890b4e5672b5fc52b0a6e2f12055c6250ae6063434491bb0aee02aa4c5cbcb131555d6aba9486ad73089436d95b98ff64784190831b02661994b5c8506842f085c5e5c4db23c9262e32c821728922f2c29b95b917ce262cb6255b9842e2f2c29b836f031a0d9c13486b10c3a56e423c8e69aa8e15dca7c4bcb86de06341b1837918b233a45e589d98d624c2a10bc311042e5994a2496931a1234145ee8621103e21541b7818d06c60de43b4c6cd19e1085e10b8659831a59ca10bd66525125a4c1b7818d0cb20d8c10b837917d2207c42a86cd17a9196633e91e4842f5994b4992890d6e1da40c6836f06ce09a410b8c712d7e2e2210bc18d06de0d9c4ba801f06c60de4b3292892d26085c36d87d90ae65b34734933d0aee04cc4ec8cb907ca46ec32c84f0ad9b0894b568ccead971d843ca56c987ca124c98452898c4a18745f24217acca5a4c675836f031a339c5e5881f10862154409831106ce25d4a2f8269223a085c67196b50d324a22b63c0ff09955b16112960aad8703fc16392269797189430e8bcaad8358c4984567b8a3e479aaddc2252b755996b3d966493c7278c8fc56bf844a0bb414a56bd8a7204fcb10c6db23e61f64b1056bb827e56c2b5cc3d70b615adeb2b86ccad6b16443095665acca4792055c0ab0ad539a62b9818d1cd215aa8f2c573031a0dbca16856d23ca59b2b0fcce119a21a44b0f4fc78d623f1ab59c2970ed22002b32c4db2cc93f06aba8fc0a99f20ac2c894ceace3516418e5425a84a59c2b58c653262611c2b57c3cf08555ab635891ad26115aae0298150ad5316e402e822ead475a8c641852d14b145ce35091730d955a9e40f8bc98fda21545e456a5a4661eaab51c5290a8629d25e4c6910af22f22b32c18d0ae60dbcb3256a180ae0712a4bc4c9292d5a7ea8585b8a437017490d8400ad3b4474b4dc32906c15a66b36856cad2f1a3c64656658cfa138c4ba801f2cc95a5606e8580ad271abc3588d10a89315cca24569189761202291c3df0a455a3e104948a87a714fc1e9540d8d1a5032b46c62925c55a2e1eb96898c5217029c1c62927055a1e8ea86a0ad0b5a14313861f17955a166568621176d4cf60e0933d03895a0e00f80330801518e341859528c5582e9ff877d2c160c6ab40c599045d59fe2a28a7eaccb0544b32567d85da0e72619c5411865479606f91e4acef0c5c1b055c7ab8e591c53e852d19ad59d60b4833eacdf1554280566d89761602b32c36f262e0d8c0ed81c0acbf0d8c1b280a5062d592e518852d17a9592605180a506c9591e2a2852b0a82296ab1fc0d501be07dc9cf4317862e0c6401a5637814602840e2562b83ee070a98bc1c1262e07129ffc83d27fd582e330865b27dd57f61e38480a3ef47dc18e55e78d1253c2acdd59b0c3e18845e1559b97ce189c66655978a56150464954978a863f7aa2fc5930c62517ca4b5569aad2187c3108bc0aad32f943138ccaa8930dbca24540189a6199ca00554186120c6aa90c62926c153de33a84f523cd53ceab486caa9d30e341889520a8cf087c18d545b8622516aa1ec5e90bca50ce26091b8a3cb03ac0f491e4a84f04cca785401ac7e141a9f6d1a9045d4f96b058762a64b050c0ce51c98ae624140e2516f815253a276bc79507453b3e63181a29d8b1484a194cc58b2a16f265fc28b06412b3e0bc9672957f53cc32a866129e1271e945859fa2fe20cc3328e0e8acb196caba448f9d16) (ReplayFast.packedGroup 6 0x15cc4cb89af239e50341eb85a30c3616fc4e849978a0e0fdc4cb89d10c465902785c0610a5656bc41987d70af215dc3358675285a2334b6d9423157e26bc30d85712a3917ae2bb80610cea17ac2bc820500ea429429595af10761c8c41987d72aa226bc2b88173026604e428388cd07ee50b44cb89d11296188c35996408bd701844de85770d0e19d42f586a110661dd48528f0b285a5b5c93f813f1336081403a89bd0aee15c42b490a51e160634b6b927f24fa04cc28383f72aee23a2785c0e501ae01b401180191e1622dab6dc139214917ae1028075137a147c2f5893d13020fdc4d988e90bfa5306311961ca28717348a14e1b9c365b6a894c435225143e61028074a14b22742bc888a80c31a5c030485f9c36159a03ac96f0af225e2030c0e901ca01bc03689b9214a01847b985812981018685288f3113201b403580611c22096c7ca40619372217c07480e500e201ac030815902b61a644ed85812ec608f411f8e7500ea43e2852c8f301d20394037806b2ed21604bb190a51cae0ec47f6576981d2039c07280710d32276c2c097630c821b3abb3c57523b101d6207841100ee01d2785c14b03e204e4785576587ee5612bb1c9f10af226e28d6d1ad0e7d5306038806f278b41ec28a90828da300f436893c4a8db51b404153a9a9821a72157d3a9055d5d8631583010c995d7e419975d8fae473abadc6992c3619ec1a447b78c5a1edc2df57598c525d5e1fb9510ae57177cb7d554f893e553aad0c2c72b410e2e0e6838aad6b15dcb95561f8c3a587ab1dc5732c75577e30e96b4aa331874a8c40b381ee02ca0c5c5730315495631695de985b1abc616493d8ae224f2411c2d310453b5e0329254876b0dcc1da4cbf888e00fc0404291997e0a3e35a828f05223b5a65fc81f0db61e548f08cbf07455d56026808eaea7050c93f575180b61002ba7c11124f15d2e185973f827253c2b38c2db29214b26b38971c9e934b243254e739e9239cc0b58f9085f30af415d82f905010bfe05c82fea087028c0509042ae6345848a084411d215c6e196867eadef18fc32856c58cea19dc0984101820202fab16c59707ea16e2b14c67b0ce60d0a2eec5dd0cfd586e34c85e8abbf166411585baab2f572c97f85e4a76758b414052ff8c7e0a022a3c54725bb0dd4b98521b81b64eca90cc5992e7547e697f96c4a1530aec15e82fb050140c62bc92dc8a8f151c47190310ae65cccb7b5031a436151a7eec37f2c5249f2619c3330cfd2fc6136829492ef413477b82892169151e0558bf112ee151cacb974e92ef2fc428f857312ee24f4ae349778d5e02acb998bf10a3e18a4341971b12ee55a47ee90a91866536426d83f507fa5b942cc974b06fe5cfc2dd961b0f2646a4aef91710d0e15dc8fc4c33986640c490c8c18ae37591c5f85165a2ca38920d6c4db0ada06b4283552384da5c2ca918612a0630dfc18590312d03087cb8d4bf197e215cc314975109b6141c2dc85c102925a02ba8d73317e215ccb7b4c2d8d661ac4616574f971a333c617821f0c4e49ae359926aadef586c26d95df0ada078cb7b97390b015d36313862118155d2e5908b38ae93086c93e561babfa12f4b0d5747ae721942b9fc37f2cfa0c2c818572f850a4dd2b7fc6270c4231227eecbef174e312c7ee927d0c4e46aab34c26926e958ae0ed970303ed52a605180a506cd42a6b7f8b9d174e2c9c5f08be506fe1a3c2c986310d96215442b885b0eea201c3ce927d2cd21742818cb3917120dfca544fdd843e2d1a5f8c629286e3f745f896932db615dcab494f89fbb5ccc7ee4ee3a1523b8c81850abaa6e1942821c0d501be58aa81ac0a72e5d3bb60f4836297e3486c5f88ee58c525cfa76cced921563bb414490429db33b64142828b1dc93b6676c828720695d160278090a7ff03540708306a56715348884bf185d62fc4959959b07461e749ff52b3a56650827d1c6010bea2e1a5f8d73324365ce47d180ab0c522fc4a10883b0fe250dcb6d96cf8aee161a0c5c18b2d9d5d0e2c0856a9f473e8c240573981de5ce290dc62911c6486c971574180a20242b9fce6b2e7b54dc326523b81d648eab9dc6290b755ce606e8306a6e701149b956a9841209fa105c67b04165aa2b9bc26d22f55bbe06d80ef2ddd4f7601793dcae6b01742dc573386e65cc631486832abd5cbe1e380349c5f38bc798572d8232057a7b1c301057938be7b1816b1c5d5cae253912eae530c0415a83b72e4f0b7c14057258cf216fab91c61f292d59be2ba966eae430b8c127571f85ce19025cac579172906160c281c103b204c2b8ec37f073d5c6ea73967c941b0d4c50657178ae65c5a889d0e7221e1b1c889571789c6062cb8b9719ad2215b2b8bc5732db615a4240818b2361061e0c385688eef0dfc3bb54e7a9ce1e52b8acb5709922d928fac26d23e9330666086caae271a64b7e867eae2332c430f8ce8ae1f15e460f570d8c4e0a62b71cc9f0bee2d62aadc21f27ed398e7318e3b2ab64092aefc4db2db5486629a95df24323272619cc3306fe5b8cb84570b843e49f2b84cc5706fe3062b83c3452e0b04ac33f570381b603641cc5701aa6e193a8aed1452af64572737c43908a639bab7fcbb317c217e459356fd86265bf2b74c057266d151e2a38be89cc75ba473156f789b65bdab7ec31500695be625a84d0a0e7))))) (q (q (q (ReplayFast.packedGroup 6 0x252e31086368b3f0f1cb4841bf8c5606fa2b2c5650b3e1a7a4a2c0fb2ae6020a479cbb911e62f0458f85f70bfa18045de8bbb1752238c1eb83f7176e22645e14935893a132a490c05d046d23ce5dc88f3176e289c09f8ec5178523ce4798b1f0a964cbc3538bbd0cea19cc2f991d1177523ce5d488f3163e17e49978bbc91e72ea448986a511e62ef458f85ff177623de2ca968d11c6487402e943d049608ba479cba90bf22c7a474d4bb0acb195c2b248dd8d1618c436443d58cf215a42b683d52d2123363ef87d70f3a1fb41d195870b151c9639284f2918f0dc496a48b780ba40d244ec62b2a392266292975f284101b6036965f024e00d2445c4a7094212bc8a848879a0a21b63118cca90c7075c051811124ad1c16031870490c3089c17084bd1dc20a0242fc0a501420acc469470f89064082368c1d30a1a5cb2367c4ab2a851a1e05282dd01e117b625283c30825172e22d93788b4700ec38745138396057a247c1d326b9103e7618df304b63aea1abc571244105662b9936081d349fc072d4db284501d607d808280c314ac012d28d2b5d0066074806102b2006401280750a3e56bc41d87f110661dd434d80e500de008c2a88555069a53a4afc88f71296278493e970b044624844e8820587ee18b4a8840e980c2056400c802500ea147cad788330eea1a3434d80e901ca160403780230aa215541a694e9040a23dc44e894b0d660c2ca77927d2e1617ac099821b0446248446689d10aea0fdc3169725132d081628f95af106245c4346807100de01b435785790d9a423c1bc862f06920c24367807100de01b48468f790b96144c33440e78f4a0faa03ac51f00ea0814346869b01ca01bc036802301ce25e42a894e9068a252c33e8309113a1acca7785eb026623342ba899681cf56bc418917100de01b43668379067d01d6073806f00da168cb6940258032056428f8061004a04cc03a89bd0d120394037802329de53a449a4075937a147c037806d12b6579ca108309107a0d243ce9406804b056400c820512de26f434486af0d36147c2a884db0ae2141c1fb89812cc226ca00cc15900ea26e4012835721f2008c00c854b02a10d5e03a888b00ea26e4012815906ae04fc42f899a86af01d44de806101d203942c089b9004a039406b8357069623a40fb955c86af039406b806f00da008cab188dd067e0d140f8840f29d20de433e85732dae15a40bc943506ad01d62f6848f02b203a4072858100c201bc036806b00ea5d8c43188610d0e1b4470b8f791f260ec447982571f191b46430806f00d605ac73a83b111e6395c74a468790c227c4348807100de01b47ab8f410d0e0e9c368834890c301b4430486381ca035c03681f710c321b4799816b1ec901d607480e50b02035c012857910c207dc10288f700ea55742a5813f135d218607280d700de01b41a59563068a07c433e8e1a8bdb0564011801902a217b4bb1885f8a9643e22f6c023003205440a5813301d203942c0806100e201bc036802513e21a44a7f894524fe1dcc8b886cd0d920de431783490cf617b44ed87c513cd1b46038806f0cf60c444a2927f0ee645c4364862f0b9a17b44ed468793e201bc036833f068a0de418491f70d99168e1888344891f2264852802482b3056407480e50b0201c4037806d0d0e1abc36886890b4650844189171091e15e4366956d2282427c7db8f13059e144c8a1811903a205ac0ae820326d5123e36886870b46508441987d70d12056407480e50b02035c036806b136a266c4458e2f027e07c4a7784ed032e134c24745a38b461b4634386d110be15e42968e8290bf018442f46d18d0e056407480e50b020184368885fa3ce26e2368c07100da15e4012956d1f6e3c4c0b588988d0f056403089bd113a14b48f389f12b5e20cc3eb9551136a26ba0acc061004600640998159137a390c343814b0da2479c4f846d1937a03a407285810d1a53bca7f894a8d0f14b444e4159804600640a880e901ca1604343885f004a136c2b8856910c61b44463815910c1218e29584db0ae215a40118019029621860d2901c90bf009426d813313721b4424785a30616579a368c02300324d62343c0e901ca1604099806100460064368935909b615e4247830b2bce1a1a368c5a30d0f479cbb1440f81ca01bc011830b29d25b5a030c69700c2168c0308159137107e6ab3971c82b314b444c406180c2056407480e50b02009406b81f7069a3ffa0acc6972ec61a6c030806d00d6008c00c81590ae215cc0a981f9081e1544717440f90c650644434159881e0562247c8b7285a24d2207c6750aee217a0acc15901ca018434d806f004621441bc96cc82b326f403080d701ca07dc34380e900e201bc036806b0d3227844b6858110c222741028f651fda403c718963d02b21724207816b04ae03ec368848e905b0634288c36f06c50186416851100c21a1c941482d80c2168e29585451115144603086870cea14444de820500ea168cb6b830b214a15142f594f1116e04cc09f85731336141c1fb898117b626ca2d1c5110aee01843438675285a168a2f5c5452e7d168e45b80e501ae01bc0358023003223a4852814b03e2151409c8dfd2c9a094c79045118bd614442bc80610a561a1c3398675040a56bc03a88330eea1f5c785894b0d660c2c93e927f105a086c09996db119a) (ReplayFast.packedGroup 6 0x28c8cd92df037a232c4ea85c91f7e3c840cc8ec68f3309944ef802b01c2093c06a80a1003602940518e1d23364b7c76481bd11951d4613289df13d600ac070824f01aa006c05280a32ce6534c4a4891f04da466470e426591de006c015968d045e23bcb46821b0b2a586c44182eb121e08ec05280a329a6258c47a896b04ca1d3c3a887750f3249f41ce894906f2471a4b1d68d0552534c8e2864711c61654b0d86990b86037c05380a1012e00a400d80a501461aa4194832528c64ed4a7b939f02a2538c7028df11c02381c7048dfb1c16073416584a50786389a441c90f0d321a0c06f80d5014200a4052862911c65a3410d94d70f7a258ca6982b906ea27d435492d9064a220ca3194f71c6927d64a489f50eee25aa71ad4e31bf9387672f85c91c952796ac78ef093ab4a6c7964963814202943168962939f399c2e48e4c93871cb40c149659142230c2fc88ac92c70db415c494f8cee54f2114c0a1014606f40538f391e9a16a41148eae91e70284a4288f292773a7c2d48eaa91e702840528f3b1e863ac44798f4e91df243c47749159c2a192a487c0d500364662477c94f01c2037c487891513be279449f9205073225941bf80e1003600ac12788ef046a394412a8e3c922b243c4a78e3f0b9224542f988f501c2037c01592050732093c47d88d71c3a394248ac0e101be00ac4e789d5127648141cc896306fe093c728490f929e38fc070801b014a00ac0518311238208dc48a85c91386243ca72824f1c69270e71f85c9003600ac11b894f0be60384015824f11a6089471a4915803600ac05280a30622470411b945701c203544e18915044a093c47783071c6f38e471a494f929e0de405380a329b237dc2b794fd0cea19e42f483290d5227d44dd89ad25ae232a4a7c94f1c6d389e03480f924c937de07180df0b01253e05180a5238e481406f80d5003600ac11a8df7129e387449d88d7044607dc70f4e1d803600ac11a80a501460dfc4b18e1d11b5253e00d802b046a029405189d5129e23ec70ec2231c3937de00d802b046a028c05291c7014237dc72e8e3d0512389c9cb88d69c4f38f406f825f1cca4ed4713539791da236c42f85a705d64e5a71bc0a3014a471c4a489cf003600ac47a8235044638f470ece1d06a638da9e0c0a501464f02a06c0a501460db41b253c186d60d92478c8f110be09b446b4e3fa782028406f801b014a00ac90282351c7e503415993b51c5550360508df9014a397c14493ff11a6097c73353c193ea038c06f85811d0a15e44dd4e8b8bfa088c745928aa64318ac9b052d18d624aee30f881ea2fb54648be88010cb657ca807c5fd201d49361b6922104ee59da910c0350326597a852c62d07fa57b273ac2bb020a491a707c37f042f085cb8e4137861e04dc18e4d2389824c8a68ec7f91c1e19942d74d1b8c46159268cd2d105e9345e97685e482c304640b0424583fa094c122499799be088c5b847e584462ab237ec66506350e9e3d487e4827b4f04852854502e205b40999221027e04f44cb83a70df9345699082348dfb1aec35e8d19038d0e9e1cd86850d021a0c66f8b7104461af4a068d211a360e9c1d88d230dfa069c95d8d171cea347237ecd1f058a1a0c342868119be2dc41118d1b04620a0c0cb8d1501ee02bc92686fca81b4c546c649978d020d346b18d77132e3482910c13f244134663a38d18a7831a0454386850a6e29d23e6c7cd0bd940863129020a75f1ba403f536b8f9a02129aec7a90f414d6622d8dd6a62f163ca6852d581fa32fa946c209116d3f1e30e8fc6a4af089454752218d021a1453e813915f147de09f8af8a2af3edc32550a5a2ae1a0434290a519ad455e3408537027e2a1a8a8c4cf0ca5450e09f8a92a28318fcba750f98c7e1932852c6830d0a33442fe8b68a12f1a641a4435b861609b41ad509584464afa846c1d725e502e605c82bca1131a141ba93aea0eb1a14815c341068a0794b838168a04308942b2501da87e576a807c2230ac93ffe31685ba9fdb04240f84fb7898659c2776c1e31dd9391e34193010c5a4f0a439cfb710e6391a7dbcfb704ae094c8234fb7a056097483a4e1380c601940348e1284a3097c1288e58937303ec13189b8938f1a2431289c69f271a142b886c48f7b1afc36182b888fb0f0423e87bd07d5040602581009f1b015499b4f79972e088c58c4f6580b614023ead1cf09aa1f527abc053266d3d062ba85069e670294170974e9e270b3c1234f0b8cea5a8a770c1fb04f539062568e409d8700fc1e084872b063aea479c289090e23ca75dc0f501053a0e17082809ceb09a40bc835306ca306272bc4b30851390e721904d219609448424e439c86097c12a906c9c8740e412c90249c6338c484a91350b9a455a718ce312112171484b4e318b92171c89b4e2f828624ca45fc909044a2682114c8bf121e0a24764404380860a2c11480b293e300f44f84e1b84c6021a70bc24f0662084a6f9c039015d2ede08e815e93e3097403f49e784b61724369442388b6108a4f0c3c3094a10524edc0390101274625895fc937b02b451849218b6a24824dcc2c105e91e9e3d386fe936704349e049af809e08d4117899b8c5a16e24cbc1092741070698b81d903812606026815092f312e41e6842a92df171ca9f874b102218124b6d3e3082a256e00780152385)) (q (ReplayFast.packedGroup 6 0x153a0a8c05b023e0542306ce8d088244ea305c1432cba47ca1edc5370a562672191c0ad0286068a11bc0a7014a028c1b283690d8619f42b641bd828647ca0bdcfc51e6100aea6c817b00560284014801b014605440de94e3046e219c45a853f1aa908de00d802902a2182c0bd80a1014606f4a71802b1d920f6c191823729861ac4306881f109247cc36d88330fba0c2c8f0950f12660c843cc88be8c170c8c015817b003600a40a880a1014606f4a7194c30c16219c29f88b48c170f6c76480e301c21ac4307860d1e6e1b6c8f0832104365a3432043db814e02840518ecd1e350c8e0bd80a10146006c0148151037a538c0158323134e25fc30f8abe864735540154237912214fc4d04229814202949c0417ba9c215cc06f802929b2035419181f68057037c06a8029005653640bd8237045207c42b9832386e639a2114c89b29b226b429c822929b200a400d8150846f226ca6c89ad0a72037c06a8029003607dc0a882298142028c0de8f310276232a0bdd4d90aa100b607180df014e028cba1402b82f6038c016842b01c600b40bd91b9240a1a54353802b01be03540fb80a10146006c0148151037a538c053860b04520c8c18583db046e250a114c0df01aa07dc00d802902a2028405181bd29c63524114830b126e24cca9388768c17257c43e895920be24a2191c0a10146006c0148151037a538c18e877b0eea1cec3ca832307b7219c45d88b520be229a191c0a71d920674797839f0c1a0d4c4a142379d921834797422981be03540fb80a10146006c0148151037a538c8f9402b80564cbc2a580df01aa07dc05080a3003600a40a881bd29c61e64492890b1d8a2422015c17b01c6037c06a80a10052006c01580a305060f6c2ea932f08c2152c9ed81f702a206f4a719585046e08a44798987110a22c4112832287b705ec9978461276224fa1bbc6770cf6178a183c0390c163aec40886f284d70c2c964425188820f6a0bdc25101c2037c06a80a10052006c052802b0ea2481434b817b04b60984135830729da38549b082bb0d52479c11a93b5273e052c1bb94d929c63c821bbc01b00524e7c0a5851f01c2029c05080970056028c1278325065e0ca42e191c511c6191c1eb84fb29c60ddc36f88271d363c6c78b8f1d1e323c2425283c303a20b2c713482791de1b7e0528f2286ef575441b430782f6481406a80e1060e09841318063014e028404b801b014a00ac051822f112a40e481f8fc9207a3b4c817824f065e0ca425283c3088203d42e18f67207610540e582cb0dbd09ae0bd826104c61a5c90280e101aa006c052802b01461aa41358377060e08bc44a8fc9205e0ca41a9903a86ef1a5c06f80d506ea07bc41382a923ce0984131927d0ef61f74435801b0052052c8f380a101462754220837702723c92413c0df01aa07bc8f3826124fa1dec3ee882710d7219c03e88ad0a9622ecaa888b4904f006c014814b23ce028405189d508820c8c1bbc8810a962234a71942311110c8e09c8f1e84d7098413180df01aa00a400d826b0f320dd443b814b03de229c09c8f2505523c7a135c26104c6018c07080d5014e028404b801b014a00ac0518307045e22547e4903d1da640bc81f832f065212941e180f500723d9c8e3903b1286072c08e88ff059609ac91e417ba40a037c06a80a10052006c46d88ed12260c8c435890302f6235c1b787991142052c0f788fb11a604e435782911d3905ee902869711da244c194832323ce240c435837901be035405380a1012e00a400d80a3069e0ddc1ba88a1029607bc09c89d51d923c5474e8f2f1e4212940bd80f50b920b2436c43778d82038406f80d5003600ac18388d3045e0ddc47881f7104d240e07080df29520e62478c8d70616539418d87730efe23c49ba48eda40a028c05291c711ae1acc34b80df01aa00a400d830b120604cc0a5831d2c7e1df40fb86c106ea479c46986b7104e1894476490390d6037c06a80a10146240cb6c88a09207037c06a80a50146065c09c81ef1e2a3c8c477c3531e51225607080d5003600ac183822f1107096c131826120451d4612888f504c2098c12d80e101aa006c052802b01461d444a48883238e1e64183822f20460ca481c4883814659ca3a8c8f504a20984131875112d6539c1d1475193d61d4431094d3123d1d464f586b329a65cdc48f42658d662c32128c0e1005623bc1328751049e22544ef888311de09943a8889513be23d43148903129227ac01580e1049e029470e89cf04da094448f94d313e92256314890301be00a400d92050d2e243c32991e724e224ac44a8827814200a400d802b014606f44b1882702a213fc2e0493f862252a2481c0e3014a028c8e3971f0c99230e2e48e888ea3099407080df01aa00a400d8751240a1a5c4878307276a1e644958963112b052c48188c3112a04e46fe4903803600a40a5802b01c2093c481893f12c9258e1ba939e927f0284014801b01461a9c0a881bd1206538c45a80e9117524ae9b4893f1286235c43b85f912561a9c49b8933125e187ca934799814a028c4b1475181c2035405280a30ea20c1c3cc894912c70c448e047998ea20d3447a82eb04ca1d444b580e10f32277c015824f0146258c83d8fd104aa0d4c9b6927c92c7038c07085c50b92190484349038142028c4818dff13a9220e06a80a10036) (q (ReplayFast.packedGroup 6 0x24ec301869b256e3a9a695c1090816131428f8d2b08de024a695c0512335349e21d8437085e37c4692ceb3232e3aaa690c09b1d36027c757809d1d4634b42e48ea12b9644742ae881a99530cbc7534bc38b8a3aac49d843328c2185630a860484e30b341384abf8cfa19d469685c30b8a5abc7564a2986523a9a4fcd1a71d5927d622f809493bf0274ad249d784b23ada4eac0ff05a2095c21d8e40939f3a744d3c1dd1d6923be2e3894b11dd26860ea81cd1d6a26762b18e9a932f12847568eb5130f211c74e494b800600349d54847897e48a2406ce9929061d22007c987001e2034ad0400f801e2036131825f1be23a7c98a8e9c801f261c2e28439058e03fc24f80691a5e0bc400784150f62498c40787e90c0a18249e5863b1296448c42188551026510493383830afe483a007c2c701fe261c17885c50872127c034800f101a10643d89263101e1fa493386090c76252c1c1857f108d203600782c701fe261c17885c5093e01a4406882124ce18ec4a5857b0d220e0c8dd480d877e3aac00a8009058e03fc4c382f10506171421c86ed24ea203404182430c0a37c475085a100a24c7474f8285223a3a8a4c3c5c508720b1c24f876f0ed6498c3dc9461083218ec1de83c30af23abcb488eb492ff12b4a948eb892cb3adc12a93131d3d258eb3e945928cd25663128623178524a65b9837f165d247eafb8c68921f3ff4712816f1ebd23ee13792872a6923ce62b814315a11bfeb038a7e88fb11f409c813f156511f6514814313f1061e2b98186880b101481782c52065101616082cb207507be241847c830b0c040f788f30d020c041a686ff0d061a141808d771aa24c4c6c481851b7e465c4d98747132e25946e28dbd0b521234654813f14d5061637f8d511aee01ac0c2813d258635dc33586711ac60d0c287850d03b636e46e184bf08091bfe0c286fe91e30efca3046ff8d0a26020f7c68106020d340f786ff030a1a1418096ab123e243c46dcdbf11af1a04342855083df0c044cb88db03de0c0c1808283108a065c3408685069a053c46b891e83df23c407e88db0dfe00f4340830306020a0c1a6899703de02bc37c86ed010609846e241ef8d020d34342819703de053c48f816b1aee07646b148f191b61bfc01e86810d0a0c0414188f1069a265c6de80f51b8a098475d86eb0dee02bc0cb814f123e24a40b88dbe91e3236c340868506060c04141834d132e21140cb88f1029e247a478cd39108a065c46bc1991aee57046b646ff91b6258c180899711f6258c4ac829b11e21a0ca6588d7030a0c0c17d8301050625fc37f848d12cb1a044ce46ff81fa1a0434294c510521bfc1a6947b123e1f4c0b584cb1ac6126c99148fb92c6256414d88f10d061a144b288db12c6256414d88f111ae261c69f88fb2c1234f247dc6471a860a6c3368d411a6a1a0ca65866b05f6183c4d0882f1a76178c2e294ad13ae23ec266840493431aec33781d703ba15a24c3c301030a235c4ac89a1050603d44c394c493431a04342834d28f6247c6de816b1256358a4c3c9630602261c4cbc681069a34e24c3c96312b20a6c47886810602261c4cb8487133b0d346db49978d020d346dd49878d0258241a68dbc92ff1a0c342896580ba101a0a9c05b02a52566180895892c70c0415589598d0258d246bc30111ad2496241893491af1a0446b48fb8d061a0447d8c9d16a617f464a48ef85a2096c97b44058d061af4181862b25ea4be405094cc830b1a04180834d030a0c0c18081f71aed06160768185023e008c0148405292a35da202c66b0ce20d0a0c2c023005219ac33886810cde0c0c17d8301069a2564098818522ee03c20c2c8ef06021a041a6891f0d06555c6c481851b7e24a4018801d0d0a24942028db7296237124acc68106020d346bb81d906020c0c0fb492986021a041a688db1b8a0984494816b1ac635dc495c1d924e124a63418a17141e16a42338db6924b23bc0398031003a1a0c342862b124a101c23849258982192a48fc681069a35420c2c30306020612484ca13028627da0c2c6bb0ce21af4337890903ee06140f9490f921604f2484c6832aae1a04484890b2c6923be00e8303060223ba485c6830d021a14290852b132d242609e8d469207130421548ff99ee17f45bb48fb91f6171c2e48de091f7367c2e28d9691df466447948eda532132a46dc303085a23b447788fb11b637a46e88ddb0882025469348db91de23ec46d8dd71b9e10f42208dd31366349246dc42d11b523ee47d88ef11da10b4341868507fe374247dc42d06060ac2477c68106020d34477844d1b8923be18088ef11e71a041a68d2091e300cc01094d491df10b43a848ed885a23b422284470ea234aa476c42d0d061a141ff842d1bae114c3a88d2491b71a0c34283fe83df07bc46bc34d1aed234e16694749197004c20948bf9176413484282531ced22ee45d825b04aa38ea45dd02504c2393a45ad5eb2dcd22c67f28e231c6522b612a825b1c9122864508fdb04b6387a450c26104aa388244ac02d01e10eb608883ad111307740fb4883825a0652439c8731112220c71b4891821a5d52446cb1b16852226439825f04c20954726487f896a4b3c2c0487d8c4631da43bc6912d2d21ae3118ba890cf188c40f483790fe161a413c43b085e39fa408c6530ea3042c04946dfa9ee) (ReplayFast.packedGroup 6 0x3a8403381c90dd234aca50451382c63a8412d8dfb1d6a11542894e099c0e3abc04f81631d42096c6fd8eb51bfe10b42308eb30716144e04386e90dda1c4ca4e8ea903ca078474c8e9b0a1a51c42894e0782c63a8412d8dff0392469c216846108b63aac01f88ef1d723814695c2c31a5538161c581631d42019c0e4924901363a6c0ef880c91df096c16888ee9c0308541404dff81da37ec75a84ab094e3ab47578d41879a120258cc9791d5d283635f8652939f177c2308e56934f03ec411ce9d009237c23c8c2c705e91e3603f808501fa11342208eb11d56462c75642b383b2075c74c92451d3508460ed8e9c82c732a430382111d723a646f8807902c5084674c80eb04225cac75686071be23a7475381d703ba076c74d94711d6a3aa43c6848e8423036400f91991be23a744d382071d3e00f41078ea3013a08443c881c91d3a075c0ed8e9b06d23aa41a982cb0566191c75b8eb108a603f4250870485673a8c74f8ea505660a1458c478d8e2a1c7492587b30f1a07ec103820f1d3e3a8c1378283050a528c752478d849e5cac2e18ead1d6e12ac220878c82c73a740ed8ea903ba3ad40eb8e9b0f2203ac4e7824f02c6170c75c92450e361fa441149cf9d3a076c75481d71d361e44108820f141a3a8a3abc757011d1e466a180eb0c0e37c44e7807900fa3ae474e879103ae077410394a728e23ad4b9585c31d5a123c28a84ab0e3a1ecc20c49cf9d6e37c40e480eb04c2098c74f8ea71d4a0cbc1948e991d523a740eb94a31d3651c414d92451d461c541a9893b8e52060a0b1c0eb049e3adcb958ead0b86072406c89cf127637c42208dfb1d6a12ac6548e990a2a1e348db816292773adc8cc922b009e331449d8a16939f3acc6a089ce9bf7077474e4d41ae563ab42858a14941b0da450647919d3e098475b438b8f22520a03cceb71d4e0e2c75080791a81378625684a309523ab47588eaf1a7b11848d3438b8b8e096c1c54abf9d321e460ec8e9c87170b4474e81dd03b63ad475482470e961e4441140799d3a076c75481dd1d6a1b1c2578ea702ae520c032838b01fa01e47588eb7157e34f441092630f1a01dc5ac84611d591e3628a84188717076c75482d303ba3ad436384af03ae3a6c04d81c901a61c2c3c687910c76170ca59838b1d4534f60ed8ea905a6077475a86c7095e18ec55fc0ed01d634b42e18abf1c2d34ae3238ea49a4b018c16885c723861fcc00393ae856f01c401580f128e60afc17182d91d463a847528201056e090c3a5879126f6183caf88eae9a4703f43824bc3a33237c24b7c5df120518565148ea88c0f3a74024c6070c2a3ab40468eb700923acc6958eb123123aac1df8ea7262a466c49d801f065e3a64287896f2df62f0c75c496f998a2dd2303c96f1d321854756808d14523aa475b802b00d64c548cd86071d3e24ec00f825f1a7a3a9475882d70c8e26cc986824f1d723acc75a91c50a1e1b1c6794615811a3adc08486151d4e4c540498e9f08ca097c75283b10662479c1a6496f9952023247dc2e51a45185675b808d00d6042430a8eb503ba00ac25f80f105ca4bb404984630ca118560248eb30212160c75884630561181e8cb8eb300a20424047918908be3ac46958eac811b3a8475b8109011a3ae43038ea52626024c8cc8e9f085a014412a86148c0f181c7568eb704b204240499315085a117c430ce9f0c2b24ec4b7408d9d423adc08488611d4a181c756808d01264c5422f893b2d121852303ceb704b201247598d2b1d62462475583bf087a1724161810923324c5401b8e9f127607f430340499d6e04244d98093262a3ac42328e9f00923ab2430ceb7021223ec4d980931d6211944308eac91f73a8447d83b10752349247dceb300d63adc0158fb71d6a0b6c08491e90c8e0a0c75888611d5a130404694951b124c8c7518ea903ae3a641008e9b0a1a23ea692d39d067d01260248d2b1a490236260810900d60294a8a82e11d5203c499182cf03ba075c74c8eb528e2023438d922f1bc207f412082551d6d02369df8eb308ca02340109432856f00ac2e485c71d5a0adc75c4de1a62a3a7a6e7c00b001a442219dc33b1d31370e160828505e136f6094970486770cec7544dbba46a020a6dcceaf12f23ab26dbd4811d39367e1af95ca9b2f00ac75b4d8980d6042c0784d77813a0b2c9334d6d893e128475688471d69358e91a82469aab0b0c1648ea525f63a8a6a8c3cd230d351e1e594689a873a9c6a0c32f1d3134fe74c8d35a94a3a6a690c42f1d56014421680908e1f105431ac5c91d6d18567518e9f1d4a0acc142825f164501261df8d27093e00ac69a88610b523a9407f86150b923a841728049082618d425e8eaf124a506c3874635821201ac99180f11d32077431a40498b5201241df87ab0f461c3c6908eae9a7b098412f8df110c23a92690c7b30de61ec44078d271a7237c469a8861097a3a9469086049a7303f40414d218b8a3ae42e48ea105ca01bc3d986f324c600ac24f806901fe4f446908df1021203c40e481db24ce0b1475446158c2a1052430cea71a563acc8cb8eab26263a7c0248d3500d600ac7db8eb5077e349c24f806907624ed40eb81d91d363a6404d811d0a2a104c3d587a30daa1c3c0ff8eaf10c23a8a69acd2b1d66465c75583bf1a4e3ae400785c528c23a943d89313101e)))) (q (q (ReplayFast.packedGroup 6 0xe6c0f98e9c8e37126c24f89968ddf019c2e581790dde175c018801d004600a469684e32e251bbeb6283770bc619e4098435f86be3a8a2e5c0671d32019406581170062172c24d84bf097212cc75a8eaf1d62074c04f838b0e1649cc3e9850d1d661bbc213842d08ba249475546ef8b9612fc75a80671d32126c0e984b31d620e2c08b80cb09723abc04f927300ca4a043f484c11d72170c2bc863a8b9700c48dc8067085a1d6c8da86ef0c0e37c438d8ea10b963a9449d948308ba09be1378eaa9277269c70d8eb68e1f118422d94831d6e48e475545cb805e01e42e582d70e1d1c6e3038df10eb646d4377871b245e10b406588ef12763a9406385ca927710b4065842510c2020a477c25700ea218600382408eb7019c74c875b03a63ad403c85808eb72184754842d00ce3a6406581170062008c014815d0c0e10ac6f885c32906118474e8eb11d6e52541c58d6d0eb5218621680671d32032c08b803103a2057421585c30c0e37c4a4184611d3a3ac475b8d6d0716172c3adc75b1d4220be2ef86508eb7096c4a586d88b97019c74c80650196045c018875b05b60b5c16c82d51d723a847548ea303a202742e5926707163ac48dc84611d6e171ca35922f08c61c6c6f8948327911c6638c946a8eb7008c01480790e5f1784078470f905e3ae42ef824e8bc3043c74e45cba4ea4d4ca3543699be209be9e88eb684031cbc3c5875b0e5649d4100826f04820bb499940678bc2019c75c82e51d420da41708ea3003a036c16d8ea507b34bf412b8bc286d317840338eb9024e3a6c1738ea905c23a8c1a98d21022e01de49d874280cf17842e58ea505aa0b5c7518ea110c21d0c03385c30e8225942128df080cf21843a185e10b963a9416b8ea100ce049c74d82d91d520b547518353040204a41b48d210136032c387870311de3ab42e683d912ca37c403b8a3e91df17840778031085521860938e9b0bc2172c75282d91d520b5475183531a42045c49d45cb8b9632a475045cb93ae269c2e58eb5095e3492302c8ef1d6d172e4d380cb006200740178d35094612b4254870f1d623ab475785c326de172c6a8842d1d5637c475b93d110c21bc43b8880f05e24bac3024d35934e34964118d21024e3a6c04d80cb0bc203bc0188d251d5a173436c4d25885646e42e1842d25ed34862f080ef01b6049c74d80cb004600a406280cf039e073475a8e9d1d523d74024949505c63ae46f88ea51d42095c6198ead1c82275421696f91d6130ce03c82b71d6d2c6675785c312f12afe58c8eb68bc31784754832b1d4d17862f0872d024e3a6c1bc8129005e2afc0e6811706a6060a58cc07904b2096c7528d891be117862f087bf024e3a6c0e68ca91d42019c04d812b0252032c69680d31632127c24e8ead1d5e4eec4bc4b198bc2049c74d81cd0136032c6548ea100ce1efc0698029004601e424d89979b6e03c23dfc023005201e4079838b01e212dc75845e1824e3a6c0e683790252045c0118029005e01e475c85e101e60e2c0788eb1096612c47568eaf132e1efc4298abf8bba3a8a4cbc72d02fe065c8de8e9c8eb3171c75b470f895a12a46dc45e19d72049c74d81cd06f232a47508067013604a40658117005e1774751820106a61784139860f1d5e1c3c4e180d28e1f00c436bc49b0901178608b89c30eb11776140954904f50d762ec85e10cfd0c5e1a78280859f00bc12740cb81960b3c75c82d30c2905960b291b70bd90b4621d8d211be10b3e06582bf005e0b3c1408ea305961852167c029057e008c0658031003a00bc696831709c6093c164c5d70bb90336aa4911d06d1032e15f8023005200bc03c8ea105860b247528ea301964bd413d40cb9d420b2475182bf005e0a041688eb9097a3abc2608ead0786130c75a8023132e3ac41648ea305863a941678ea901a20334065811700620074014834f062e0d7c1ae8e9b2ae21cac9318e931d3e07f436b803d1be23484387499785a23ae403c84b71aa925b60e981cf1a7d213e0b48e98905f128c25684a91d623ab475780a7105d1d5e2298eb68e03128c16992668a273aa40e88e99039a34d2159c07902d101d612b807484230c540958c3282c70b6c93c408d821a024a03cc0791be2023421682b31d5a03b406c875680f3023403c8eb105663ab40768451088e382c759408d80f23ac404682b3132d023674e80791d620e2c10881631d42072404681d703b637c474d8ea901360b3c97b842584b63ada1c5c0fd1045084641185c305663ab403c8eb102c63a8403381c901da08441c5842528a60f14757809f290a1c02108c16304223a821c5c5c302c63a844278eb307163adc12d851300063812427c2b31d5a058c75081c908ba3adc755825b007e1c1404f8b188f1b10bc9be42b3957e3a7403c8eb1093e058c750808d03ae07740ed8df11d363ad475480fd0a2a213a03cc8231d6e058c750825b1d3a07640eb81db1d323a6c754807905664aa438d91b5000e48bc377878d0b863c4a03cc96d01f63a9403c86471d7125b66ff81631d42096c0e48d251d5a1724220896d04230b3c1088ea89a5748dc0434d2582c63a8412d8dff0392381c757809f1c12349403c8eb904223aa416786d90b865232692ce071d5e027c0b18ea104b637ec75a8dff039203b46928eb90a263acc69592391c174f6c7554d2b82c6) (q (ReplayFast.packedGroup 6 0x5423f8eae80230afc1728eb905ba3a8c1718ea900ce181c6f889a7095a12a42578ead1d5e3ad422d8eb71d564f4437486f10ee20bd474e839b240e065c008899c80cf181c6f889a7085a0274031860f1d5e2744755803f01061ba4753832f1d3207443f984ad2be23ab2007c00505ba3a8c1728eb905a2269c3038df11d6e098c0078e9f25d2370c307876f1d5e1bb44e893d11d55003e16880051d6e181c6f88263057e03bc03789a70046081c00788b71d564f44378877105e20a0c90e8480801f081c16886071be2098c00282dd1d460b9475c82bf01de038403780231d5e183c03393d11d56017401a83c51d5a11045aa400580de01e40028eb124b23abc0b2800f1d59060e1318eb682cb0014758806f00f212cc0b2400f800a3ac40378079001e3ad425a81659b2e03c2007c0051d6201bc75b82d10c0e37c403c802b01e212dc75c85c5058e25b43d6400580de0b4417586071be201e475b802b04c6114c078831704023ab40078eb9098612f475a8eaf0306350c28a81650bda00143d986f3059d0c5e75b82d1098a0bac18b882f1d590c5e2e186071be20b4413189a700f2003c75c84bd1d5e4b9c3d887711d3a07dc1cd89b905ee3a8c141911c85a3092475242cf887634e2122c245007a36ea109c213049d0ace22086d2849301e475394b51d3908e602891988407127c217934684033a944d384c109723ae4757824f040e083c74f8ea304be51fa0c1c1d303aa0cea0bec2c30dda49d447741639d32074440640cb88ce134203bc0230565019e03c806f0d0e3a8c37887710dd21ee4031802b01e24bb417282e31d4a3ae475489a704c612a49f087910706234a024c11302c5008e2e58ead00ee3a6c01184ab094a0c5c75a402384063a840be8eb50b963ab401189a704023a9416d82d51d723a8c2e6946b2b2a0b3a011c5cb1d5a019c74c82031d4205f475a80230052032c0e88e9d1d52012420d8df11d72060c9868eb113aa3a94a4883a92a71060e07792288197172c75682031d4205f475a823904923ae40c184c30c6a032c1018ea100522afc36c42498472080c750817d1d6a01dc74d85cb1d5a019c74c80650196008c2e6838b24ce1b64931927513ae0924752801503fa4c9c20a8e9f1d6210ec9898df0847305f475a80771d360e1c11c8ea501b6080c75080671d320194065801d24ce49d41688eb905c20f6475142d18b963ab406585cd13ae091a11cc2031d42172c75680671d32019406582db05aa3ae475185cd013a08e4a35420382fa3ad410182dd1d460b9475c809d01960b5c75289a700ce3a6403282e31d52074438587c1059f01dc74d85cb1d5a158c4298eae8407080c16885cb1d5a019c74c81170c0e37c421d82cf0b8610643d791b52a5a1852101c2d102fa3ad403b8e9b0b963ab40338e99019600bc28b815b0c0e37c42b18eaf0406469228bc82300ce3a640be8eb50402032c08b838b24a2074430a441b898648a21c5c17d1d6a01dc74d8387813e0c5e2b18eae85a305f475a802300523ac49868e9c8403008c014807901e60e2c07884b51d6105f60be8ea104020b8c0338e9903a6172c756851500ee3a6c065811705a249cc04e8d9f1d450b4601782d0840305f4750802f0402269c75282d705a31bbc101c5c3049d080675485cb1d5a045c0338e99091e1c5c0be8ea103a6145403280cb24e635dc75182dd030505f60be8ea50b963ab41008eb90b9a080c0338e9903a6145406581170dde373c93942038b963ab40338e99022e0b547518719091d08060be8ea500ce3a640e985cb1d5a1454065811705b61efc939818380ee3a6c017809d03063a8a0bec823134e019c74c81d30b963ab428a80cb04ae18d40be418383260a020bed3e312b6106a03bc07702fa0e1c03381792d8a172c7568183094a3abc4bf85e88307026c1c38ea100ce3a640e580771d4a269c0be85c30196275c36c407780ee3ae4011802900f20b6c3df872f00ee3ae40338e990396026c2e58ead00ca032c24d84bd098612dc3858eaf1d6a3ac43d983c30a2a0b44209417d9d4a060c2e58ead004600a403c871b1d4a05f475489a700ee3ae40338e990396026c2e58ead0196045c011802924e6145475a95371eb905f60c189a7005e080449d817d062e3a8a100c5cb1d5a008c01480790e35060e03b8eb9070e3a840338e990396032c08b82e705c23aa475183530402060a03bc0771d4a269c28b40778406172c75683871d42019c74c81cb022e0b5416c8ea31d520d4c03b884c8a2f172c75684ad00ce3a640e580cb0136019438587b3250248bc1c38ea10b9a045c76b86d90492275c00a81fd1d4a105474f842d00fa463c6f842038b963ab425683871d42173403381791d32072c04d80650196045c011802900f234bc18a813109a61bbc940870b1dae49cc36c922f0f66145428b89d704923ad4752801503fa080c98784150e9a3ac403e843904cd1bbe2e58ead00ce3a6408b8023005201e4079838b01e23ac425a84b11d6a212c7574387805e1bbc1c389a712e63a921c3c3870e060b741718ea312763aa2381c6ef059d0e1e2e58ead004600a403c84ad093e3ae475882e52e9e3a720bec0671d32026c0e5811701960194940878b0e061ca41c3875b02f924ee0338e990136072c08b80cb00ca4a043c587030e524e14999875b832e) (ReplayFast.packedGroup 6 0x43c7528003058a3aa41618a291d41000e00285e1000601c426280050c0e35b408a400380063a84514800a8007009c0018e9f03fa4d340018e9f0c0e37c401e802700ee001407980dd00fe520c74e948102b60b3c0078eaa8007009c00280d70c0e37c401180031d3a520400686e902b63aac003874b24ea48bc3d98067013a027c751928d1d5d019e3038df1000a01dc74c8e9d2902056c755948301e6018c933953300ce3ad4acf8ead08764d8c1674007804e00143038df11d3a520400686e902b63aac02e82410c0e37c40ad8eab000a035c06a802303f6001c01a82cf078a3ab2006c00b0c0e37c403b8e991d3a009c00280f300c6008c6969243001a1fcc0e5824125fa3a6c0fd8ea3293209e415181a9054e1b12006c00d0481000e013800501e60924752807507363464013800501e6181c6f8807f010e000c0644075804e002c03b8e99000a036c03c80750192072c74d80870dd2490c1cc92fd06bd021e00280771d323a74a4081d31d6a03cc3038df1197e021c7558d2708a23ab4acf8eb281930924752802700ee3a6400280f301ba181c6f880630fe6499c92495ab0dd249d40038087048610b420685c308523ab203ac0771d32001407986071be203243a44027800a037406d80d5157d003e9ed8eac80173aa4002800f1d42009c03a8eab1b6e008c04e8ea3041e027c757800501ae22dc74f809b1d36002c00180771d32074407980dd0c0e37c41248ea501c2520c0b186e90e264f6c756848f0ac63ad20b1c6071be2097400280f30eae020a070c15d246e27c203ac00500ea17847524075804e027c757809d1d46001407986071be201d437887711d6e098c17882831dd501d63038368804f01dc74c81d1000a03cc3038df100c61fcc37480710492009c1378ea480e336dc002402780ee3a640e886071be2001407980d701aa008c69682491d4a3a9c192833100223a7c01e825d0eae1c12008c2071a8d003e03b8e991d52074400280f30c0e37c400784252b15003e03b8e991d52074400280f301ba181c6f894831d3a52040878ea504ae004475593db1d5a10ec0078003001a4d3403a4011807e056c22387050dd200349a5400580223ab40138005097e25b475a4005804e00447568071000a3a8416886071be201e403b8e9903a23aa474e94731d464c148ba402781c23ac401380111d5a0b440028ea10586181c6f88257134e058c755803f088e1c144a5809f1631058e0be8ea3014a009c0088ead00e20b440028ea10586181c6f88257134e018c03c83c502c6499c04f8eaf097203c41708eb902ca170c4a58183885a469a0b2c0051d421d64460416380223ab40b191b902c6004475684b91d5e027c21385c302c905f601382d1000a3a843038df104ae269c91841638c0e37c416880051d4210b40be415b807e111c69c40e1804e0044756807105a2001475082c30c0e37c412b89a700c601e425980e11d6e00ac07882e11d4602740ad926713be1bb42e193d123163aaa0adc0e100223ab403884b300f23adc01580f105ce144a070c15b00223ab40c180e11d5e3ae40088ead096601e4038820102c651cc751860f000a3a8401382d10586181c6f882570eba1d02100c0e11d5e027c0b280111d5a056c0c1c5c31cad059601382d1000a3a8416186071be2095c4d386d882c73aa4259807903aa160475a415b9d72004475684b3004e0b440028ea10586181c6f88257134e01e4216817d0c0a3adc3b788210b8e0adc3c8863b07063aa2070c00505a23ae40708ea9004e3a843038df1134e056c21689a10c09056e00889f881c3004475684b3004e181c6f882d1000a3a8412b8c32804f0044756807105a2001475082c30c0e37c412b89a700f2126c03b802702c6520c75494731d460384758815b02ca3ae48c58eab007e01fc3748eb72486171c3a040e181c23ad416880051d420b0c4d386071be2095c03b802702c63aa40088ead00e2128c24e8eb91d5e029c7ae416580f20044756807102b63ae42548eaf09360b440028ea10586269c3038df104ae01dc01381631d5251cc75185c30e82469c92186e90e1d056e0708eb505a2001475082c3134e181c6f8825700ee009c0b18ea900223ab40388d971eb9038616880051d420b0c4d386071be2095c03b802702c63aa40088ead00e201e425084af094e3ac475c8eaf05ce4962013c0111d5a01c403c8de11d72009c75a84a1094e3ac4757846124b218fca2940278022261c7564011804601e401380cf0021019e011807902b6213a013c0051d4218d43038df105a2095c16189a705663ada008c16905a2001475082c30c0e37c412b89a71d4e009c2e18eb705661eb42558eaf1d6a3a740088eb10ac6156c1d681c52319009e16880051d420b0c3038df104ae269c0138eb90b9a12b446086d8804f004475882d1000a3a8416186071be2095c4d380791d6e12dc2e4844111821eb48d98eaf1d6a3a740138ea30e82490c374808727a2520c0658eaa804f3ccc013969080230b440028ea10586181c6f88257134e10ec24f86350da5003e03192670e0a49d44304005800a0b941688aef000a0b443038df1001e060c15f82e51d720b7475182e31d52019c4d38079002203843b582f51d3a0e6c93840e1813a269c3038df100c61d4c3cf87b90fe618e40ea81cd070a3ad474d82730ac6))) (q (ReplayFast.packedGroup 6 0x389608992ec9b7b36f40b44e23827e53ba710d0611d22094c84f4e1da36a553a4d1c53f1345386e2b894089c330dbcacc4e118c5a4222705c3750569382630f92929c0f163c15b4e05818a02023a6c6230e99380e311858f235937fe27f96de9bf707b4b684df380b65a820efd3cd024e077ca7445f18be237cc68085ff193937ce2fc85f3193117c65ab8b810be22e12413c8271d1e44a489e4827a39a209c743498993120c7433086672c2114262ba85089be319cc33a854b23a137862cc82070b75373e24288289b87513cb0f4db9814657926dbd1eb0c99367e1428ed484071234022842f077e080c9ae83ea883312b420c4d9786da0d826b6c4df0a0d090613982409aab35547cd84a71f41355625584a51f550606394818087db13a402383ec935f19fc270c4e309c200d203bc04f2332036ca538077040e35542eb89ae9aab3554027919901b635b4a534d55809e466406d94a700ee081c2ec89ae80ef35542db80769adb081c8e282349aab013c98f4153a6aa054c2df4d5180aa08d26a3c6af0d6630ba6a1c4ff029d34ae0b78d2b02bd34fe0a195b09a6b12f42404d2f814a3f3a65ecc7b19560f8c65e45af8b1e088c2d74d2da57a1a72693c36b06c1349611388909a43130c3274d198a7233aa689d6fd2e3532fe21a8cbe9a0b591c2968a62997f4df401f936a93e318b44f892552a15124e1f2849305a132a6b238a870a863242619c6770cf617925f8d28917ba18846824bc3912212041518ff2976f088c3488fdc8b5f17cc2d74b1986ea2bb41b88ad106da2b1c3598b011626187c40f88550b962c5a54ec54315392c1634585f70d3d2b2e1bf8a2893b703e44ed4abf8152067a514c39f252a4a2a4f8c9f10b711bfeb0386ff02722bea4fcc6230c7527c6a0b822d0b81277e92a969e93b7121424e925e93af050c631932493ab275409c91f693ab29f40a18a0893732cfc1118c50934f3cd46fe82631e4921361858223109926860a194c6933b14dc60149978cf60c54b4f498794ee187453d497f8c3a33324b9cc530c6231524b6cac50286305a171c34d05c52596a6d831e92b705e4a1842158cf619dc33e82152b2d123e247856c8f2f188c3cb470f82221c3a178c31505e1252e3489678904f10e4413493b8c422fc2490c5fd2129208e25196c6805f00bc41142ff86e60bfa478c257293d1eb62528e188cdb11843d643878cda0e1a3c6c49f0f1923be15291fe91a7028497848b7841a2482456c0f513b506fe18081be914300e475d46d182da1b42367c50b0d9d1fa634d87e88f8318ac3e048918ae25052434c46d1121218608393d890a718acb94484f862a5c1a17cc37105f1213630e8fc09097128cb61482f8c465ab2411c01d2e2d2086312958c901b03ec9eb41ad8ae606b23f4c68923f11f061b88f628f7f0c4c58247b98ae6344a3d8c5fb2c9d1eb6259927a8f4f040c9ec479188b60ac23c7c1032b651dbe02c92008ed7072c5db475d850e37ca201c057078e100a3adc43311e11d6633a952e8e13075436387088eaf18f421091c4870f19cc33d83868ea705240a391be8e9b0f9429b901c8e9715148e985868e9315e443447318d224a14b3c472f8c564222396c24f295a16642dd471b860a18a48a845a38c560c042d18f628e3311dc9ab84748e2f07743c7421984960862388c13b27511c3e25b80668c6f1fa431b417d86e205f22c6c58d299220ca381c61d0c4a2e9237dc0ad22f20a62377c36f02b114ee313881e8a5f14bc29d46d9a2ae194a369c36f031a25d2343d62528a90b8e1a1834505c6084a31dc2230c2918e602283e90f4e02c230ac82b0d6e1ff43be86148c6b189411294b88c2b1bf42d6460fa57a5082303c06b0bc9181629595ae8bc3148404345cb86fe1b322d5d1df001d168e11882350c564b122adc67b062a0c4ca8595848a2f04e409f8aca8a2717bc345925a891f06540f1856688ff11fc2478b5e89e702a41438ee289830f3c8dc448fa95611fc1ef8b5088ff4b34a55445182060302212c2610b520214ac083ec882b046c2d143d98db619742d543ada6365c7c1b0438b8c46187c683407f86e201fa1c3c3cf084d0e1609c819c86d32d642fe8c9a86bf07cc7fe42b784460adc190434784460c2c92d433b8c3a533a198c331214e419c1298e96866322b472d826120590c5e4508fe31c66094c7f742f1ace6515c1c6812729660d2216ec62b0602194a168c3e50e7d0b3e32e917e856f53ac2d742b386da0ad2153d4a5223a425a151c0310042052a139c54504e509e605384bb291d002e0058eef1db60a1477342738a5a14e466b426f83ae3fb2120c24114fa148454342499ce6092478681711c2109260b7816d1c05090629b95c28403299c29b8a7083f719d433e834282fb0c041d941658d2e058ea52834280df075c0f8401180de00420add02909e5041631395e081c30c4403c40d78c5a16fa064c711028901e61b7807881771494043c4d507ca13aa03cd42d00f258ea03fc62b1f2501e6776966c80ef4624989865280eb07a42c04071820e02ea035c67b0ce60d02033c2e72925009e0828346804701ac23596e4801f0dcc1db400d809a4e62004c4a101f212140bf87310e5a1f0437d847b001202c2005c00b215a0a24823400b85160a1c81b4007a66e0084b04400580ae40d2001ce9d000a) (q (ReplayFast.packedGroup 6 0x4cca1291f2804b1a6c1a6847f05961a6402f835d077a07a42ec85e70bc63e8428f83790aee21440128e488bb310842c043bd8d360b2c1a6805f0d320ef41bb85e3068619e4a5281e70b0215c425d856c877b1a6c1a68607049611fc1658ed500be1a1434c802b083e17647e08f3b07f219f41848571127a3eac283435d8d3200ac2668075077a160412584db0ae2079cb1483430bc60c5420f84611e7200d202fc47f00be03bc06e84cd2411017e34d847f05963b541a686991f220de44ba8fbf0ca20bac02f85e31f42147c350883d0f3a36fc4288579073a3d7202fc69b0056194423f82cb069a25d419a824b049a1a1420f85d906ba3f047b283f90056362474988d308ee08c427b805e9f7f3e4423f82cb0d360d344ba824d00563cdc0f0835692eb1a6401585e50bce30cc33c859d068a52940f28169023e3efc9d88651254a3a4c4ba4fbfab92116c2824f918d3611fc76a834d0d32181c7c88fbf0bc63e842fd8c2d0a3e4fbc30d864a9f7f1a6c1a68607049a3e443288f651f7d3f0634284df1d6d3efe015869908fe0b2c34d834d0c0e3e4420f85d9049a194476a86851b123a4c4698dbd04620d0c1848ea507f211dc02f8fab8a3e509a7c8c69b069a0b2c34c8f9106ee3eac1a14fb78af25a1a7d5d4a506ad3e6e02685049f2311fc165846108b624f2303c6990c0d3d9e70a8e729ecb036448a4f37899a133c0784ef5aeba2152713c52b16d136fe1ce8f4c859711fc34c869b0596133431e84211e6e178c2a88fa085970b2c34d8e27048215446df858103ba0c947fe4dbf8d3615441208e27059611fc77a8fa1069a36fc03a86991e753bd634d8e27049a0b2c23f86990056133c03a80f103ce4a9a713c2cb0d3601d41dec58103ce58da165c47f0d321a6c2a882cb099a18f42108f371f42178a19cce491eba45cc1bf8c1b0bfa2cc2165ced50d360904350883d0f3a20c43f08551069a443c7b29107094236fc23f85c300563e6c7b38311042a0ce419a90b31f22439c04e82cb03a23eac92e84752cb243dc3a38ea51dea0ef47134fab8ca2444c17583a31e993d9e6df86991ece497423796590796101a7b3c6991b7e3e8433f84d30056178c328840b1ece3a647fe4fa18bb2175c23a9659239619427cdc69b0aa20d341208dbf0d323e6c2f2884f0c7e40ac1888ffd2dba0cfc0ec96cc9f371a6433c867b0b360d14a5284810add3d8e360864c872b0e547b14f679daa1a641a1911302ae14747244f659daa1a6c12086a110761fc4262858a9ec70e5c0784f5f8d72194a76ac6891da917ee18885fa9ebb2d042fe8c5a9e9b2d242fe8c6a9dab1a34724ccf30bfa2dea23fc47f1c9218bc31e83691e9a19f418a83131daa15dc2c0908f0ae2078c28f8f390a02357c2b64ed59e9a0c2472483690d1218f423f8ed50a3e22442b894f102663fca7a6ce4906d218bc7a685772c8e423a76aced508fd3d0e63c881e9c9311fc724867d18660ddc8d38891097e3d0c7a7c58103c615b2724c47f0d321a6c7a685550d0a1a6c015834d2c8e0d7c7a78e490bc53d3e2ba86790ea6140a7a6c47f0d0a1a6c015834d0aaa591c1af85750316136c49e8f391d453d0e01586bf1e12192c9678e249e770d341a18c8583ce36f22fdc1630199154e15a8d51057111fe34d95c70aa611fa1b4c3690c0217ec5c1447f87fe1a6c1a690ef08fe17f43008a5d07a6321279ccf650a053cde31e84210bcd3cce295854515113cbe25984c09e5b07a40784f29acae1b2a792c1470edd1bee31386fa9e431a6416c82db0c0d3c7693e9459253d3c6ea5283489e33092cb0d4f178d0a136c3df8f4107f20fc401780349e2b1abc3588d0693c715e44f1496589aa050c4b284ec9e2715e4295908e9e1b15e403047118a7e1c42784c6bf0c99388e29f8e228ff7189459047838b2218943c187850ff61d9440c85b11042121c30b46d99d1a1b62777c6852ecd39a639780aa9c9312fc2604c799c9239a463c4eeb8bee3252435c86b175e189c63c48138fee204caef4ee79d060ae276dc3d70a113b5e1128b1c9dab4fc44484ecda94a0702764c52b19191b96aa886e50c093b1e34692929adb0b14b0149c58be6271200cc0191ad934be00c8d2e9b7300646dc49af803226ba270c01909c11dbe00c876e93e300644f84d138032344a4efc01913bd265e00c89968ea700643a9470f80321c3a36cc0190db1156e00c855a84f3006413c4ebb803246fa2d5c0190b55001600c80048093006402440678032019a75cc01924993ade00c97129d6b00649104eb38032505a44ac01911293ac600c91409d5f00647994ead803259da755c0192e9d218e00c88629d5300647db4ea780325b92752c0192df93a8e00c91d69d4300647f04e9f8032542a74ec0192a293a6e00c92f89d330064a4a4e9380324bd2747c01927bd3a3600c930c9d1300648ef4e7380324682078c01901e100d600c803489bf006426f4e698c3e325a733d5d32aa1397e1f28a569cbb153c9974e5187ca2b52726c521297903a60a180e8956b51dc55a80c09c93188c30e8c7c9c83341464c8c79192e187cb208c8a912704e44494e3f88f254923cbc7972bb521ae312886a9c7717f42f78b529c731e5cb0a4d058d5e1ac465140c38186541c029850685a30b44b188086995334146544e37a406162a71ac24b23c9) (ReplayFast.packedGroup 6 0x226419c82b9076e0d241708db92d8917d6013869b0aa217ec17c802500be061c90e83430ce656141eb83fb2572515c2fa45fb830e1a6c2fd42f9804a18a42dd867300be17041eb870f2432009c0c3871b05e24f6417c85f492eb093cb7d8bd88e1f18a401585c124323a7a1a1c02b0ab618a4387834306720e94a2541878a6e14ac0c34899a94e52ccb7d94ad01b63d8c44145f58fd21a8441987d7185a4fbcacd96852886226423f85f7154d061e66985f716d1009e012805f0c52544434c83fb0b2a00ac2ad86830d3617d4013834d2056092c4d740278c521d5cb4697590e360dcc0c3839303d6003c463802727ba51ecaa245f5804a017cbac869b0bea240e1a6855104820d7a2fac0250b2a093402f86292a221d5cbac869b0056156c38d818727b20e4c48182410be9240e314976105ba0c041b8925505d2177415c45f58c525444a31871b27b25d640a783fb2d1a1a641178de12aaa425c22e81df233a05ec2fa8a0b15f61b9458145f589a65d64314951107ae17d247fc52b1821093634c863f049a17923f0c45f00ee55523acc5372d0917d6a1095b710663d54b4245419206192a23fcab90c4e2ba202fc05f08fe150434486a10bea20ec3f887590bee57e46464759abf22d3a300c11f029601643f045418a8218042fb8ec88c0314ac5a745f58d1218042fa87591f6e2dda469d691044d220e9a882b890a3218432847598c0217d42648b608e1f00ac387958500ba3a943ac83488e1f18a433d870e8c0f19ec30347e1805617042dd83fd1d65082e33d820a8f635d14ba085c08eb318a46f096fb2ec208ba387c59906925beca56864c8c0f19cc1a145fb869a0d7a105c20b0b750fe6bb082dd0e1e05f21a1c34507f20d0a2ecc2d71c2d11fe7d196e287f33784b90405f804a18a4015869911c65a342ca805d00be58b4a1e824b1f81017e34d80250c52151c471968d2c8e155402f805d0d321004a1b83c52aaa518c192835e80bf238cb46805d0b2a1a64314802b07f258b4752805e87f3238cb46805d0d3218a42009437078a5554a318335064a05f410542cba80e3862153c26902090186270856e804b0094165847f054e01841fc447f804a0b2c35785d908fd0a9e153857907f10a9e2bc82a6846700cc01082328bb317bc2fe862316c10ba625b8647099e36e41db42cb85960ba223fd641054d0fe65ba85f719d90ef61ab84bb06d10ba65c185f71a050b2e2f785fd170d0a9e34d85ef11fd07ee28184670a0d01be3d88e3b0f623bac5a8402580de00940fd838d054e0ef4174802b2ec2231c1658eb0877b0b74174c0ab029d0a9e01281fb00fe0a9a165c393118e07ac0a741fb804a0ba416592cf077a07ea1b4c4db0ae2123c090856c85d3009416582e908fe50941fc836885d3133426782e90c56061a1fccc2d2c8e56d21aec3050ca50b2e01282dd03f750946168ed506ba4fba0c3c02b1d1243e4078406f830e0b2c01282a706d6515c1c6831100565d84315847f04ee231c75884cf03d601ba0c3c2cb07f2009434d8241030e07ec23fd2cf08fd0ba601583390bb200ac19c84cd0d323cdc7448eb1049a0ba42f2859d04fd061e01282cb077a50941fc81868bb313340158f371d1218fc6db43bd80560ce426783012ec20dc431588c71d6207ac1de8671062608542a942a786220e34b3982a728ad061e34d8241030d0b2e01282dd0d320b2c237d67328ae064c88e846e8b470364b4a446face60644a7442cb804a0fe434d824105950fe623783f9004a4b3c2ec847f88fe0c041b8862b003e168c0838e6a8bb350941fc83690d121abcb2393ee8a3b0dc42d1447f80560c04bb083710c56154c31f8eab25fe0e34463446f87f2591c1fc802505ba5094adb836887f3386c1fc846713690fe601282dd136a13ec27a851f00560fc41fc8ea50d0a1a6402f8ea307aa064c0fd43bd918e01bc0f881d90496425a1aec5450a562a042fe8a1486730e4c1c88f3680df0c04bb08553118e18fc03785dc859730b416e94251daa4fba0fdd425030f3b5461693ee80bf1a1426d867e804b009431e805f0b0207a416580250d3611fc02f863d0b02079c2bb8ed5069a061c19f962903f649741de851f2505061e02f869b08fe0b2c0128ed50c7e18f41a6869900563cdc0f381e309b615c41a1856d061227447f98fab1279017e23f82cb004a3b5431786850056017c1bc8339030e0d7412583350592137c237965886bb061c015847f05961a6c012863d0c7e0ce402f83791daa18bc1a6961b2aa619e40f2939502d2047c23784750a06042c506418780561a6423f82cb0d36009431e863f0672017c1bc8ed50c5e0d3420f925d0baa061cb819395068a1d64752835d08df147c3509173107a4c0c7a64187862241d202fc0250c7a0b2c342869900be092c2eb84db112215c433f831508de061c750850580421202237c69b08fe0b2c0128699069a017c2fd85d724ba0ce426d83bd0a3e1a1433f830906ae00ac76a8883284e3c5a1dec685005611bcb2c83f11d6d0ce6012863f0c7a0b2c23f802b1e6e136c2b881871785017e34d847f0596009476a862f069a1a1434c802b06820cfc78595650612253c10a8157185a102c20f8ea507f2017c1ae851f0d420ce441988310eea1f8428e857128010d761fc8f9b08ed017e1fc864708c23ce428291810f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc8ce88c69fa35a347e881be9fb72c0c2a34fd1aec20b747e7c4b7263538263588e089c771c6c9ec96889577050ca8b96230d392ac601295a893bf2ac455d410b82160af229dc53b1c762c9229dc6b50a76277a7e4c2a302a93f16358881e9f833414ad44fbf83c603c2778c28b1de13edea59969a9f572ff4b8e8c3a956b0304a9b8ab49c4f24a459f4a2f944e28ba58fc6230c4a2c7a5c8ce272e9a2e427d1c52d2bf12c8e591862716bd002e052800a9d673acc4d7400b80560284005485fa42a11d2005c00b10e6217a515ca2b2c953d763a3931305713ac67ae8a1d0a5a2de214ac2952d9659f2597d6cb0525204e4099558817318ac05c4b2d9d6239823a6cb2f0e9a2cb2443d643110d2aa6b358cae95472aa45528dc115453e8631580db05f60b7c4414cdfac72337a701c3e51c053e6e2a2852b14753e465ea80ad19713d9667d852119cd3d762a2852b14293d560c38b790a422dc27a6c11309a13cee75183b69e4b03b40ca4f21ad7e1c6248fc91f1a113c5e678942319bd3bce5e68caf015a2be219fc33f06c52e562a88b9492b325647794f0b8c461ada436d64310d93bce661862717bd3baea468e570c95193e320864e9ca3063c0984ad795ae394456d4e5f94b2397c52e4ed5adda30ba742c58f0b9e500c2d644e790565114a5e87fd09cd39d635792e48c1b1834229957b1d09246e73a82b4920f246c4834ec98ad215bc35f95ee9d7715e467d43db87b626b429089ba9d735a642b44d199a322a6a75ac0ad2e193ac6856825720d51e5e50b879714393ab631485990b7d0cfea52833e87f30fe4abf4ea18af22d6272dcead1c9d32a672d8ca887733a8c1dc4e5bac8e3a82729d08102de3dca691cd230e0a03d477945c99ca6171c2e490fc9ca741ec2e290869187230c72985c51cb53ab683d843b20fd349e17e83a504f6349a1fcd4d307f1230e2e388c29d47036c07581f09b870a6cb4748279b8655623a7c03b0072000a128c251104d1806300874e9d43150c2948a868e9f39dc885843b21f50d16b90834484cf1d3c1334e95986257ec6234e8989b639241e3856c9d03519475d8eb69cfb1a2c3468c5c8f6f1a348b5422984521eda1ecc69f106620d43fc83d88cc7198c2784229845a006205cc2291d2602e40784e7b93e2151a5c8c61f172139c630f95a892b7161c4ad819c8c671ac43194e6f8ae2206a724c4db2e320d5a723c5791221289e310861f144d292e30e861f14d527f609c832104ba05da3cbca130f2e284228bc9fd0a2e292a71dc61f163d38e60a481471d6538d612e8944973f187c5cf46338c42207a208c5930c6610442e74ab18c3e2ac2713d74d173537ee16b8f209b8314dc71c45f186e237ea037c06f0be1085633882148ebb03d43ae42cf8caa0b3a6dfc59d1c69222608888889b6f06d427e814e9b1301a49b24bd98d62502a0b2c34b02c92f0e0319248884b018ca36403d807a10921a3c5fd068d008e028802290a70dc442949e78882279a396c2d70e590cee358833a859f1ad416744f385d613ca20ac1710829091612982448013073c0044237846e3ad2081c1031c8d01b6b24806c9763503475c48ffac923ab2292c1d71d1d0ef647f85250a7e28ea1b4d12d228a10d474a415586d21204076815507792e561209110970f0f8c1f08a66958b30b4ad44711804a1acc32a865f0d622b1460b871114812d860998e1a85f31abc17c4b0387ee5a22574c14b006a0fc400c456b844e15aa2f7c5ef15010d76267835c95731acc3588b3695572a8c30f8aaa954f18a434191d8944314dcb3f4709895e1c22505c3e5189927de79b865093bf18845b1488391060ad244ccbad10a3087c5a7470f82060ae2372c6e51cd51b9e3738ba90c3e2ec2373c6210c4e31f2372c1070571183e155885084a3094473e8e7b088a3a02300ce6f1ce2110487a45fb829e000a2fac595005658b42dc943d049605ea157d4b3055d11fe10d960a883b1654aaa83c5287905ee1fa817a86871b9c4a542e380660b8a19cc62d13bd0be63588b8a85c700c4010921d0c5a009a157c24f05ae0ad20c3c5371c4d05ee2ca83fd1f81017ea5e8bce804f00ac74f8eb30b71009602f80250c521a0c015817b05c6009c1fb97652c5a19e43398f251e81009e01382e3043605ec012805f00560abc0c383390155061e3f481870d3615441a68dc100560be419cc9f1005f00c401742f985f2566c9f742af82f6017c012802b055e59cc055818913e10abe0bd837305c6017c01286290d0600ac1a1976105ba0c0492a822d1d060ce400782af05710d0e012805f0e361a6c2a880270fd2061c171821b0c52487420e84c5068510762a0966485f30be4adb96850c1e04fcba68a20868730b49f7959b0c1e5a1cba68b9485f31a24b2642e382f6009402f86290b820fcc017870e82f705ec02f802507ee5d9433c86290d36009cb1696890ce60b8c30085710a0d0b8e015855b0d060d0c171417b804e1a6c012805f0c5205ec06e84cd0aa2599420e854082f7009c34d802500be00ac2a885fb0e360be49a885f502f65d8416e830106e24cb48ce83b682f7529434d8551030e053c9ee816903b205ec37285f708fe56dc58846e5954e2a9437289f68beb009c34d85510bf60be4012805f0e364d440a7802b0ab618a42fa976105ba0c041b889f124aa) (ReplayFast.packedGroup 6 0x1d36945883d0f3a2b24b8e8ac08e93088414b4711815a5422384c709004a188cb0e900f07b20f945b947098c461a7601285f507b204cc1eb8e1a87b30f6432b865529a1193e5358a7707be2972319cb871cbd17d67ac86550cc256b22e9c13f1ccd16f62d0886c8b6715c474445458ae23922208c6930821035e2ce80d68a7f37c4353453baeae17d2292c2d30e111446112878287e31a443a443138626265a01ec44d0079008e1f88022876f17641a443a5804a0e921d8c51f1db50e961d2802d07622d9c17c838b076d0ec601683b1201e0e2c4bf43b199863c541c583b088fb088c93543b79d8e2dea1d8cec719e50e9623e83b70e5e0e9429f928b10661fe4344802d0d36530428883b10a7614943a642018a8a080229fc3b708fa1cbc1db87c10e8e0e9423e862b060200b434d95bf0a7e02dc2a88d291b6209746c5453f8d121a6c5998b6b0a4b388c3cb43a588fa0edc31583a488fb0edc01681bf0f82149423e807f298214fa23ec07f08f9149613a838d2ce6231c8de85248a7f4a2c41987750d12144429f874d2ea62a8a29fc92104462674aa68ac08a772484111955918151446601892116b511f6a8f929d147a2b0c4d18c1288b314ac2a28a8488af3bb42c043b7805a115c1db8959004a40848078b2888af00b41db895917062f7c10f960b0a5633ca1dbc02d004a5094b0e43b18d3614fc10043ab87ca16ca1d2c18d0f7202dc2bb86712b3a0de428842ef963e2c8a05bc3732abd00b6b468003ad12000c1fd80b72e76486433d86730d0600bc2b9802d1d65000eb23869b00060d3401283aa84ff0c4478d836284af15c4a0940b7816e2c0cb2380b71606000c012869b04fe095c1eb847c84af1fa434e883b0fe20ec441e879d107220243da883305de33346648c4d132a266464086330b26115c20687b70b0e0e7cb0085d308b2075412b884a85df38246869167194509fe01287e90d3a20f43ce883122e220e440480b71606000c1db8597074a5874177827f07ae055470d43a5816e2c0c34d847d074a02dc1fe85bc876f0e9400180250fd21a744189171107a1e7441c8809016e2c0c31485bf214a14ec2de961d05df193c1db82ef0b964bbc4a5464f98925c7460545bd816e0fd431485bc8a7718a42df83d7000600943f4869d016e2c0c327961d04ff20f43ce883b0fe220e43da861f1f5609fc17791670a7509fe723827e8c9f18a42df80b707ea0e9485285bd8f320db448d8277006a15c4327453b907a1e74b8e8c2685df5c7417743b78c3e3a5413f43a5800600943f4869d106620f43ce883b0fe220e440480b716060edc2de83a52a2511f62aa893c874b14ec1d2847d25422efa1d2ce470749193e0c98e8888fb18845dc95fb17790edeb0e83b3adfe2e7c5d243b199765bcc64943a58c4e5bcc5d642f38d5e1ac467e40b78fd2009434f8833016e14dc29583a4816f1fa4012869f10761fc441982f3016e0e94afc9710874b329c9688cd485e71fa4012869f016e0bcc41987d72d16473a179c2f30c3e506457242f395762bfa177cc050c3e3072157c61f18ed09fe62f861f1885054660b861f180502de9fd95130d62472455d8b14801703bc9094003ad1a000c581800a80d719e471c8f4080173f440058373000601ac05b83a507524e7c1b986290e365a2490c827f27863a7c08f954480d702dc005800306e618a4b9d871b2d12486403589750cf619cc9e183b106920544aa240b78016065c00180250d361544120839b0c521c6cb44921912ea4384850906327860bbc783400b8006002c66283f725c6186c05b838d185a16547ff8ab1004a0aba005c003160602dc00583a5071a0e4400180250c5238ec18093b305e5002e05b800307220e4c31496892432194c4ba8f3708d2002a05bc003160602dc19fc69b04810abe51087592c3902de157859525c63ffc30d80b70e222ac2157c003004a18a4b9d8e3b243201ac33d87c1055e349c1d9406b8c525cec90c897500d50bce0a7897708fa3d2a001d64701ee5a3400141538246054a178c31106d60e34a2b911d067d0abe1578ac48007009400182f105e61a6c1d5c55522210abeacd8689055d0bce31483ab1f250abe90582ae85e3000c18082f3004a30b43f4869d10661dd4ad482af855e0bc2179c00328ae522c10cd6831d59000eb46800283bf3f2470d40d78626086205bc69906220e34a2b9673223a077c84b40038d36000c7ed82f3016e18b41b882bd076e214c00f8ead248e2184b8040b78c5a0dc415e80b70ce6035c430970127b1181e2c0914d1a410bce31483b30c0e009434d8ab505e5181e13e91832ddd16f63738fc0876f3a8c8de927b0c9d0bce2aa87e91db20bca1d9c36b071a59cc1db81d726223a8c8de864e85e730b494982f193be2e44ba58a2e855f2e4431086272e162d8a001c00301ef1a6c2a34003800618b41b882b5057a0abc1c680b70ce6035c3d388c680071a6c00182f10a9a03da178c36b071a0eca001c00306220dac1c694572ce63edca5283490ce616f4b418f3b04f50abe90c88531d460a0213fc6070b7503de90c827f0c5203da001c6290d36155c1cd921904fe000ca8385c081ef0e6c55a8003829e009476c847d00063cf47a28f4703fe0b0407b82f30eda492c4a892a2816f515c13b862d05e20dac49f838d06221a0c15783491d66)) (q (ReplayFast.packedGroup 6 0x49f43bc87fd169e17cc43e85ac847f0d3c0df8c9310ee32342c78c8f0c6218745a782230be616b440988271d0a1fdc40082690bda200c3ce87ab0ba2492c11f823d28ae4a8c9508c34837f17f442e8c9319160ddc3178c8f04ae324434480250bc6210434f821b06f220cc40a95df04d206fc61a837f17ee25c61888d9684af21746458c8f0c3a17f43158d050d0231dc36d91e1169e088c6fa882f17ee095c64145fd969e2eb442e8c8b192625c461a85fd138e26022fec5fd130348146484971975a2174645822519260bb478e8bf714b602ac49fcad9027224eeafa83a290bb165442e8bad0c5a3ffc92a85b9043608b463b8971122a2fdc935861f191d245634c868302f60c449d2485d850623da3dfd45d22f50dde1bb8b4e8bc7323c2c8861d1096324a1bbc5e31916323c2c8861d0446324c4258c910d021a641bb9205186a22343df85e50bce30cc2cd91b910ba3cbc07780dd122a21ca446c2eb05da19343158bac90970094aee47bf8bc6324c6458223191e187434c9205265e30d43548f1d064a0ca45fb87bf2762192c1b0862b22391efe28f8d050f6f13147ef43778bc6324c6458223191e187434c82310eda5d843158c35201e3244326864b0d520bac6e1936f1e3a0ddc2f38bf70652365a2f1c6990b2a238c2f1842324591dbe10f893b25a65c2a3aad06520a6391482d880d20891d3e3ce971c8d3b08b45d8463d994a30f41bf8bfe8acb08b4115803489f3158c11344f78e9e02021dbc6730cf60edcb1444dd8e6a2f2226bca211a310f663148d530c9654a425e95fd2b09059e0b38e50858712ac16143b1968e2ce41bf8b8c8583231c1b8870e850357c4ac285972c1211c2138c483124a0f04a0e41c785ca385c19282c88387071c0e18121130108d658d888d043e2e8a0a4c4d7178d051e01280238d32008a05cc05d00ae42a2011c72f0b42509401180b9028e1ac41ec83b12b51051e807899681731684a1285648047008c1b981b30d3602461a690008047051c0a486850b421a6c05c84f905020b041a680230f7e08d46af85c3209a024410a87b68123445c88184a9216a4d0c0ff902104e1008e34d85a1017213e4160834d0d0a05240a3828107ae04cc2ba863f0f7e191470082350046413485a90cb1cee0a140ff80fb04ba45f43aa40238292466404880d500450b060a386850edd02e62d0869b01720b041d2872f04610b062ba850109ba0524342834d1242092c8218ea68173168405c82c109ee15d482144f7829213dc0a386851d020c2428f8133241a1a8a160c69d074902e63428149028e13dc14085a10d361dbc05c4281927e212a05cc34d0c7a18fc27b85750d0a168461380330eda0a0416080d92e0602e42d08645216a413486590e9163656ec142837f1ef10b060a485750d0a4664322966f085a39dc87890b5209a432c01f82c1050a38d2613c4f70aea410c0a486850ea63ada3b7c3a529961dba610c0ab04f9305e1118ed68a8315042384c07804a578a5dfc0ab2d512e1e5c38433089a38aa5dec26d12761d7caef460b87ca182a5ddc21f2b612ee610d926a974b28c41368a4293cf0154a14933b28de557a161c0fb0586279a465c7130f52145425588cb09dd2e7e5cf904f219a097473c4b9f973e3994130903a852b0bb414a4b9f84be098c71e4b87a00a11047144b5faa625822594d53924f5042e31587470216024a1afcca90aaa0d7a26fc5731d71006626f801908d6140a591d2571461248633a8920963f41ec2559082962b02949a189ea960f507c95282b88a6b30f462b8c6d18c214d463a4aff85da1bea573c27701ad01ae1fb806b0b712b96a59972106c12b2e3168599045616fa564c679214a137a387c70f11052b16314868327452b0e4bc889092cb087c4b248f78d3223da55fc5290c4e1324436460d8c1a45724eec13913b92af626d8685252e4fb255ac387243e16e20b1c31102c60d8a558c3d7267d2a8e5c685f31a1d28be5e68143157928a611296ba9347088c4cb499d81d605a24cbc2251649265650883e5142525fe6de91dd02d10596188838d02ca59ca4bbc6c107750496092967492b3529475c49518d661ac452049218cf219f4815491b87fe0942436c6af20611f5677a894a8a6b14d4347840d0af21f52273c4e70cba197c7e585b090a73aec688484b86223a02288c26d0a220d6a3e0c7f11f451edeb9395cb06811ed607580ed0c811e5e1c695648f07119c888476f8ede1db601995fe84031a6c10047598b421d3611883a48e131cec0d0469daec208c22f5c02d0d3a17ac6618025074a00b434e85eb188a2b9c344961d1596580430d8c0706221d645dd82ed16bd17ae384869d005a00943a6868d252619843588b070bd62a323a6c02d0d3a1c24012961d19e51c26313861f005a0e2c01683a50d3a319c30d874d0e122c1a3a6c69d005a3c345e84709804a2b2c61083110eb113c61f284f08d3b17d434e874d06221c2401283a5005a186c30e942518922bac666875986da1a249458a292c0220cc1bc82eb0e6a552415e8179157d1d36384874d201e1d64359802525261a345ae475998161ac4b208c048e9b1c2430e8ccd0e1200941d2874d004a4a2c41e879d0d121d64b8e830b0bd629223accf0d180917d638480250eb21ac430e8fc72b52403c2fa84e916b51d6657594191959) (q (ReplayFast.packedGroup 6 0x2c3c020810f210a0094101907d01ce17242f38913193909be7f381d902d2007457b4125885a00247f392c11e7e3b74a528fcd033201140ec816900522c3c020810f210a0094101907d01ce17242f38217274e0492101c485003500267f392c11e7e3b74a528fcd033207640b48117002a41e4004845d08be080c8404009a6f2469c841800920f9080e0b88e4e81cf0b6c25e9322808b043c00a90790472393c02280b388a64212022c045032e3b74087801520f208e4727803920da02cc8128e6326564aac69c40b3808a065c76e810f002a41e411c8e4f007241b407c805d11e21bac37b875d015e41a414192b8809b047c6ff4045a10a043c00a90790472393c8368edd01f23f9caf5804508a623c455086f10de61dc43e9918d2106128426580ad03e60e6c17b4045885a41b400a90791dba02642628fe7021e393caf58039008a463422e8b1f03e207240ed8d23058a41da022ce4f1fce010e8408e5302e24b0479f401b81f223b40584015821e005421684470126393a00acedd091a3f9c00a801b008a037c9c68043276901167f38b0f091a03e4022828311da4f1a022cfe7161e123407c8045032e23b49b940459fce2c3c24680f909961f3c3e986f726e63f9c8c883af1b224e3483b8e4f00c60264979908d039207647e6870b1ca606641698f3f210e36dc3224043a0ee028c05293c11f9a41a41a9892e80370054727906d1dba006c24686f90fa220a4059882305060a1c8128a5b210d006e8368b051c9d005676e848d008a2bdc00d801d009e01348128f3f210a16a44ee820320da390c05980430df200540734203891a0114101826f20f61e9423283ef09d24202137cfe70df24dcc0cb819904de3f32101c48d008a3f9c20583bf04060fac2e487a11d521ea4841878d0a2a2d3e9618f7296371c7c0bb4b0f894612848438ea921052bde08791988c73123431c4ad98e8e3b724eec093021f043c7f380dd245118262e18445804a1822087c9dd20fe037406c80db210612847f381091d1e043c7278edd20da2b6422289dd20fe03cc97088f095b32b6483d80d901b603744ee907f21063f9c7478edd0b0642042468af695b3036406d80dd21063f9c7478edd163641f458780d901b603747f38e8f1dba043c8368ad901b2036c06e89dd20fe3f9c7478edd0212393c250844501e623b44144b1b93ba41fc7f3810f20da036406d80dd1d1e3b740848e4f09420f0c2428b1b1b9e1bd43cf847a9637036c56c4b0f93ba41fc06e848d2bfa41e2582c6ed11e323c44504ad985060a2c143902527e641a2222c9dd20fe037421684452102110c21b907926ce41ea222c9dd20fe037456c9085088a2bde9ed907895b3277483f907b08724212557ce4f20f62a4e220908494b74fd483449dd82223f9a4e3cfcd294a3dca4cbcd5d0d890a561b78311031a38641b3837904d20a524c0c025204122361a68b9490fb0094ace485d845608b4759439d954a04e45094217842e31b41ce8c2910fa2c3c446889919c621744eb8179127f552c1bc969326152266342888d073a39bc614488d970a2f8410b8c6d05da0e8c5f0821f042e31b4176887d161e1e543b08eb5198d21f61ce8c2910fa5124680487d873a30a47348ce31a161ac430e96bd1525216e35986b70f1249ac10d918526ea0bac1348612873b343c1ce927d0efa216a1cec21718da0dfc1ce93750f12216a1cec21b073a0bac134828517c2184c43e439d842e31b41bf839d0f3a1acc42e86b690b7085c636885b0b9633da43ec21718da0dfc5878893152521de13a82b88cc73cdc16e431f863e569c3bd85b108fb1f74331421788fa217410b963318512176663861f1a1511f666381332286338c70d89b5042e30a42aa8b8507ee3404311847c842f2a4c1c6821719ee343c335967302f206a458789dd1f4506a605588c70352227210bd457071a52cc10b485186fe0a52413c6e72521204e5b2821f1781200e25084a7229d1fde2bc92ad1295021e537808715191e5e8e787d709aa1abc5e4861b29791dbe25a8f2c8dc719e433d81308c2718ac70545fd813a4e222d5c4851ded07b62d581ed01e1085e10b87968bef2abc2d645e38aaa5d942a845ad9702087c5ee42b3843600b2157d72f0dc509de35b8af7252508fe3ba87d704ed07e60fc85ca842f0dac1d641bf8c42548a001c2af15b2085c61a81bf191a2d3c1598c91160a20cc39a800317ee59cc52d81790709000e64982b3192208fc6458b4f037e32342fb92bf0436000a159c217240a30d2157c217186a08fc64592050a8d085e10b8c9284ef0c743338d5a84af0bb43b74217837e323412b82171922009463b81bf10ee1a7c41992d1191d085e11f8c8b042e2fdc13b82af06f218a40df869712262d3c52d82b3075a0dbc49f43ad86223edc13f43778c520db492a85ac85670c440df82eb05da22343298bad096e0db41d642af837e21dc7944277837e21dc15982770d96215440a81bf191a323c2c982af0c2509de1bc821b042e2fdc0df823f19160ddc4288bad0c5a0db413b85ad005a32422d6c69712ea09fa1bbc21706ee2fda159c21717ee06fc43b823f191609a415994f306ef0de41888d9711310ace134821b05d60a145d6862d0565085e0df887706fe085c0df8c8d04af18c4647423f847e088c5a7423f847e2fdc0df8c8d0b1e) (ReplayFast.packedGroup 6 0x36026804901ce06ac83c80af001a00246c88fe7036a06cc02992150d5a42046c8938b116a3d52029d38b10d20a0445a8052811731742f98c5a80a7265450b4049835641e4057842d001a043c83e8049023e022c7279085034a0534029805904de3b720d2c1ab20f2043c024808b1c9e00fc83e80af085a00240cb81a51dba22b407a8487271d06960d88fe680933dcc83e8049034a4202137d025117e16a47614049835641e402680af085a002443484611c9e41ec252826f008617b465f8edd0f5e22d445f91b500924982137c04d015e118483d85152106080e25a92291fcd069628f800d034907067278009010a22b445a88bf24c23b720d5c04d015e003423381c0809306ac02441c1a10206963568240809b01340d280af10be3f9a0d2cfe7034a211c841415f8f521c4c209801302bd0696026819ba10202fe2c1907e80b7160c841404d9fce41fc057842d001a002408780bf20f2016c235845d1c9e41ec026918d029a464c84181171ee6145470e84ee809b393c00481970362069476e8fcd115a1ba43938dff009a045c7b981cb02fd02fe05f92151c9d02fe006814f0012065c0d880be81cf00340a740bfa7223b72057c0af001a571484040af801a153a01cd1e30335003605f907b01ce0f14057907f001a420401c858322aa420a073c00d127902fe0069081015e41fc21b8039017e000a01cc00d210202bc83f893d07ee039c22f81c1007210842c18fe72452420a01cd0852102002438c8f21007203b484192770a1a3dca0e0c6ab1e422b0a073d085001a4204004907b017e1ab40128a86817f142c287908325963dca006c4ff20f202bc83f84e50012003421680bf20f60efc0e082031c9e00fc07392d48407043c96f41c189fe41e42468edd017a3f9a05fc54b09fe41e484280bf090657c483e40bf80120094538400d89fe41e4057907f09ca002408780bf20f600348d38e4f20fa111c01f817da5aa120c1e080e6817f13fc83c84fd015e41fc21780be81cf55bc37540bf8012043c52b8555091a3b740299387081202fa057c10f01ce02bcb7c8890815f02bc49e80af20f2039c83e83c109ca0024434854b1c9e421401e902520fa00246c8802514e2121c4f38edc81cf5824073908110d2393c00484e5015e41e408784b109a24214230907b077e00f4812805905024dc2073c0af0a3e24f2057c10f0f22039c23484ff015d05b61d38548815f421401280090d5a02bc3238125916a2872073c10f0f2213fc26884b7015f421435685e70b92009444c40498ed63f32022c43f0a1e010e3e688ac80732a0c2f78a8680133f9c0248e4f0086011476e80491c9e03d40318099001241fc7f3810f007207c48c681c903b6076484190771ee602bc216846108ce41ec58f90790a2a0efc209926324ce0b4c16290870c8e41b2057cfe7021e002483f8039259e07c201cc00920fe01247279085007211342209079084641ea01cc0391fce002483f80af0cda421c842802b008a3b740248e4f01ea018c04c800920fe3f9c2f385c916a622d49c690770a4a420c44482fd1d1902be004907f1fce12dc93d4039808a3b740248e4f0072002483f8fe7021e10b42308467210a00ac26680af0c8e019c83688b520ee0b144a28283050e0a2c8348bbf204902be004907f20f241ec842842d032e011476e80491c9e00e407a90870eb61eac3d986f70de602c405788a1090e0a0c45d907d050208ccb044049801241fc4d98fe70092485479f4049a1023f9c0b68f73233e15cc0998fe7210205b47b9919f021e07647368045294a0712022cfe7008a06c479f81b70372002483f810f1b22039c727817100764204336907b0092134425884b7271641f4843908520da171440640499fce01140dc81b11e7e039c727816b1ee605c4840800920fe24ac09290830cda0764050908502fa01241d4937f210e1724ae49077117e4c1a0bec00920fe3f9c02281b11e7e039c7278171210219b483d846720f20efc842842d037205ac7b98125163e069c7e6820303b200ec04d811b014241b445a80fb084a1c149ea82bf1d561722073cfe7008a069c0d88f3f036e06e4004907f2a560404236908102da3dcc1fc81c0808b3f9c08781f10e8e393c7f381d91ee605ac022400980121d1c7f3810f01ce07c40ec8f7303b607cc0048e4f02d63cfc0be922281cf00247f381b11e7e039c727816b1ee606e409281d9031605a2092c1d90249080e7f381d9039e420c092d2c702562562073c7470011011605e8f3e802b3a643284009802a41e400480e701da080c7278e5327b63b747f380e703ba420c10180091ee6005483c8e4f1ca605ac79f84ff03b641dc022806501f202646c89085024a053c0d981b50c89080e00a9079021e08e2073c0091ee6011400a90791dba3f9c07390811ca605b47278f3f24de4214216845f04064edc83b4203a0f6143c015806501f202640e8858321063aa484385c90e02498c20c4125a10e172429240e7808a3f9c9da80451fce00247b98d91021e005483c922b1c9e05ac79f938d20ee07440328edd01f207c40cb81a5076a3f3408e80e72106128491f906905aa0a8461040e781f20264087959f20f6127c91f906905aa34bc13c908720fa0b4c370947c8013011413781250012131472d8fe725823cfc76e94a51f9a06640ec81690052)))) (q (q (ReplayFast.packedGroup 6 0x72c02680fd01fe393c8369197053e0aac8409069204a143c00081ff002d01360e5800d1e7e046402687150e5205fa026c1cb098a003479f907b1fce0024b96850f2102465c7278e5b0076020402686e88093043c1584041887a421200dc11b1f99005637987d3124900167f3800d1e7e001483c8047003600240878d9100ca3b7400a84b10cda49ec83d842d08da01a4727908500820afc04a90872b9217243ad84ad11824f3c0628048812b12c4321930103550126727800924c61ecc93386f301f60214836937f1175010600d8015096249ec216866d20f6001483c80a7001a3cfc004810f04f2218c9919083163e3f347b98515023601042774015800a41e40538009021e41fc04a8e4f01fa02bc024907b097225e484280b11ee6005407881c9295d00560878009014e41fc04a804920f612e44bc908501623dcc00290791c9e4b5437680eb20fe393c07e8063021e005483b81d12dee2c3c74d8d7720d10056173801481634c8ca7d811e809300240029079012a393c96a86ed01fa018c0328edd01623dcc961804903b200747e6809b0166073c84184bb245102ce24f80a7021e499c15f80f1097a421c2fe82c720d2526c83640b1893e02bc004800520f2025472792d50dd21c4c37680fd00c6043c27790830ac609e47e682bf0136072c93340af801a3cfc08b8119169d025656c8065801a006c0028f3f00ca3f340cc80131366029c0da4065800a41e40068f3f001201247b981190ac6420c032809520f62c7c27785150e3a1ecc9be84332109025669e801a80cb006c0248f730ac6420c0e9800d1e7e04640328099000a41e40238009021e41fc00980f9032e0254250907b0972469c6dc842d08ca0afc91281c0812b10bc24f805389de1454020c71d0f664df2002c01b001a3cfc00480051dba0a0483d804120fe004c07c81991fce3f348cb8e4f1cb613dc37480491ee6232c0594049824e4b0a020c0cb003500161e3801b001a3cfc004810f00ae491c0cb80411c9e00ec024842d08ce41fc07e80810dd648cc002840709ca051408c811b138d001608793c324aa0014afe8057021e491c25d818a8093015c087924727860f1c2008e110805010602b810f232a006e00680411dba0124025809500a641e422f801a80a702c40cb80531f9a02bc84181cf001a3cfc08d908100124d6c386872702fd02c60208edd0092012c0879246812b010476e80490096043c92380af2106420483d8049001a3cfc0298fcd023600240cb814d20f2069405f4049815e420c0208edd210211e46c88e4f0092025407d907f20da3f9caf8937f20f610fc05881b9036e4e2a058c50b001a3cfc00488610bd641e4274816d0d9d02be05780212d2102be2cf90790abe003479f80531f9a046c0208edd210200240878d91248e065c9ad870d0e4e3f9c0dc83d502fe072c0e68f73066e41da029c0b300a6066a04ace4f01fa0122029c0411dba043c2588053032e06aa029c05303ae3f9a029c55d001a26d408780411dba420479f8053248e51dc4309351003a41e42f5819509d22be41b6932080a7010476e81a71fcd01067f39081014e00240208e4f015e41ec21f88ad00a611e40208095016502be23c8041012a420c72781830161010602083cd230e010425c9081001a3cfc83f8013032e06647e6919f1ee602bc059c563210502be07c84a10a1a09ba02dc10f13e901064ee9081001a3cfc004842d00b613140d29079210a13a40208f73233e1ab428480e6808341ec1df800d1e7e13a40348041013200240878d930232143c057908303ba02ccaa18417019e1724b9680171a5e1c5438e830d20d21e8c3f381ff07da144c2a440b389d201043d587a307d212448fd40af8da246dc367405ba102003479f907f002606647e6856300b5025672780f50093420483e80bf001a3cfc727803b0012043c25884d1085a020437487a913a2420483c86cf2be241ea00dc3c710f1004e83f80f9001a3cfc02080090092420400d9079088613a49b986390df2004c064401b8092420483f800d1e7e010404a907d090a127400d844f21090256024908120fe016c7f380950306043c05780b1814e0024456856300a7014c7e640958092420483f800d1e7e010483d8437093e006c242907d078e5a4483f805b21010126024907f01f2003479f8041016641ec23291a720fa121405886f50f3e025423291a720fa41fc8929078816741fc0068f3f0082127c0599079091a10bc00d40b380920256087846b0129012683f800d1e7e01040048e4f272241e405988ad00921ba4242907d014e0a0483d81b32106158c7e680531fcd06ce00488cb1fce3dcc961812703650a0622e91a6816741fc0598e4e84df02640068f3f0012043c08c81d324a60afc6dc8fe680a7003479f81990236014a0dac00d1e7e3f340cc8e4f01ea046c00490792722105483f90811a7a541445680538dd21bac39386f702fe003479f8199021e073c0e6908320ee12ec74e8e9900a506ce2469079001a3cfc7e681990012043c26482391c9e211414181d9001a043c0b48e6d03e200742b9933c8363043c15896f9278906ae2829246819712c408780ca834b0f1c028846910f1053636796a526b504962328092823f37ec012812481cf009453e40af93ea393a029d0690eba41b2026c0092671012645680f5271d) (q (ReplayFast.packedGroup 6 0x7065a881c119360dfcb408baf18f2216a0e0cc9b15b6070461b837f112629720e0d205037f326c64c8025257e086c2f58c9b1932009495f821b037e0e9461b41bf9936326434480250d3e20f43ce88330f024afc10d837f23da4a7c157826905d6184c5d741b7a8d645ea0dacd9703670a6c3268fcf0ca5042eba2810a83630de44b8406b8c5201ac2a341ab87e654420d3c36d05f621da0d2d69d04fd066e52e82211449065634b86a682ff088c176863504cd05f61b883010dca0b720b6cc1f18c209ac67f41619f222c020afc34d068902be8089009086a38ca048c54b0122057c057816d0c561a140b0416d8a96024410d8b03029a2a3a0b0c571282649ac52140af8122152c0578a96828b1abcb5340af8a9602440b08b23151e057c0a286b10b222ac450480af1c3604cc15183210a8a1dec0bc870882c3057c2a580910a3e2c0cbac83f7152e1ac43db804282bf02442a58147952e187c53841458a96024444d8145151e051c3118a70828f1cbc0a3414d844628720a3c54b0122226c0a28b2324d639a452141258b224cfa048c0250a96051c0928e6903e60242092c125028e2c0c10d97590a3e1a8c4198775085a49f4351883b0fe220e440488331466290443a8a3f10e228ec2c392d10d1610442c5963d282215ec6b64147824a2c0c10d97650b3219cc33d97590a3e1a8c419877524fa051c52092d1146d051e1b5838d15ca09fa092c51f0d4620cc0928a6b25a22a320a2c62900d5049628f86a3024a051c4198145029a29bc5ed8a98829b0dbc18888330d621874433883122e220cc40a8a6d28be29ca0a2c95110ce29bc5368a370c3a1632092c6a310661fe42f5821b2ab20b3c4338a6e823f0aa4326411b8e9e1ada08ccbcd145e2622087c1930a89040e0a189888203040425384af226d040689984a9228d03be71788a681cf5cd42dd40dd9da2192a065c26d10a103262c981be818b1a3ca7940bf8d1e1a4c67f40b38b2e16fa058cf052e620c1a057ca71137a282204ac6890d3e20cc3ba8085ae9200b2037cb9d17d20dfc5d3401380262d1a032d5bb1706087c5ef405b8a4252fa02ac9d50bf5014e07680dd01c639ca026c0ed01ba03bc0718f66809704040e14049aa56070a023c36b04ea0e3c1b2404582f20de4aa54043a8964c4c31495852d620f442a040418e4a124c13096c8807b19e42da8506803757447b240178c5e2f6200ad45510021df418d86610c29004e4ec8b88801b07346bb400981be078c3718034800b036c16d8d1680033f9c00b801520f20004021845b20fe001483e84851dba1e9c1e2805700120104727842d001a3cfc01d80fd01021bac91981970f1e3f3408d814509ca004a00bc0090082393c021842d001a3cfc01d8001002a41e422d907f01fa020437987d3000a24d483e4015802a4204021842d001a3cfc0208e4f00763f9c002907d001236441e084e902fa41fc842803d204a006c37588ad010a070476e88b500aa005a00dc00d1e7e005484084e900120104727800520fa0f04021803b085a421401e90251fce043c3d1923307d2121c76e9351032e069c00d935a802b010c21680411c9e0004002907d0012118422e907f002a41e2021c04320fe01240004043800a41f402190790082393c00492d50dd21e7c892404380020f148dc84bf2866487c0028d9100865294490856e8087000425f90830082393c211907f01fa421c24d85c3001a3cfc01d800520fa027c0048f7303a60114021906d058e22d45e140458082393c07e9087000a41f404f90692a060b3431b95328087421c00084bf2106010472780fd0b86018c7f3800520fa027c08780430a4a41da021c0ed01de0ea49cd8e15053a0a7cb0c8b068083000402d80432102010483f800520fa003479f9079008e110c2748ff6808700040878124808326cc8c4800108c612cc7f380411ee6076419e4041801a3cfc840907909d2001483e83c1008e0004231810f210a1124a958edd090e0fa43d087130da25be484140019fce00040ec810f03e23f9c00081d91b22529449084de8027040c2034001a0f63f9c0878f730082000428a850f210642048c681970e8e3b744d9801280030004002907d20f6010c38a87bb0f59010e7b9800d1e7e00240b040419ee641ec002907d001a3cfc0048e4f0076010455780450bd9010672780011ee641ec28a90831526003479f803b000a41f483d84a50012080c83f80fd25c2020200ad2d501fa0052000c00d1e7e3dcc08c800520fa41ec2528fe70012000483f804120f2121c76e80432a0a014c84181dd229901163d787b3236a1bcc702972c8087003479f8119000a41f42528fe70012012c936878f2346065c7e69081039610c4287935b02be1c32020cf73000241fc83d810f009a3b740218e4f08d25be484181d31fce010c72791972102143c0068f3f000a41f4004972d0e3a1ecc02085ec8087001483e8009008601148404043800a41f4004846703622a4c021404d9ee6000483f800520fa41ec2528fe7001a3cfc0048d9110c25ba40d381b91f9a072c026906d2312393c01d80fb00ca4204233927b096e10242f390850a8e01ba032c43f0a1e02040af86e8809b218402b8017855a4c02000c00d1e7e0464002907d20f60f0c0348fe7013e0024087848509063b7483c80570f4e4f0c3c781971f9a) (ReplayFast.packedGroup 6 0x44e1ba86bf035d025605d8697012a28dc0bd8a37147e291408986311481044e05d81130a3e291410e84c5099200143538a3b14721f541eb83e5147a010cb44421d948a044c28f87f71475044eab580ba812b28f41468a450d5e02544fc8a36812b02ec04a8113147a14fc002821d147e17e4146421d822628f451b817bad1a291410d82211481044e089821d0009044e05d8095266205ec51f4095947628e40898a3d1482254451b861f0a42135490889fb012a2912110c0950441044e1468a390be628fc51d80bb265e147c26a89512cc628da05dca431f3602ec51e8a3b0c0a20cc3eb81131472154451d84d509d60f5c0128a37005a148c14f8004822728ec05d8a3d0122290c016821b0c0a20cc3ba87c68177290c05d80911476181441980bb136a04cc1569592812302442aa40bb94761a3451c83bd0d4220cc3eb80bb146d025631480951486056414a862f0c623d8c3258a3f0226584c3c888e2852b187c1008a3a844318a404a86b10442290c4fd8a3725a2187c69f8a390a7e001451d85291791088604a86b12daa29c493e87750f2a5c749028a48812b009414a861f012a08842f582a1146d088604a82950c3e18741108775004a289c2f58a6b110a280410d822b2516506418d883114ce0c248b88ac928c629b4158c7c5055f15dc6924095852a187c30e809501564b745354095852a187c30e802514d6025451b42a184364afa14acfc504431a240129616843b17fc14641b184460c8415b847d0ef5066e36f91e6800b0014530417b8be60a32065d18524d61adc175821b0f1259a415a4005854234140bd862f000a18ac06581bf14ca18743188a5f265e192c28f87b6819705ec31782a1245a29943188a5f11c6108cb09400582f618bc1508881019606fc314800481970a849028a65144a0a341108a47019628d4055821c819718840654005a45a193453286310362297c768923b2e721a542ca800482f70a340bd81bf14ca0a54523819b146a2edc001419b83360a841b6817b052a291c31581bf0c3a341419d86b704d20c441d0815913fd0a560bd81bf051a088c30e829524d628d214ac1650541066e0d8828d02f6066c51281bf0c3a291c1768bbd146a0a5410ec28d148e0bb468289ff0df6295a0bdc00302f6289453286211a0a0d0a0d8d205054105ee15092050542495431488810362087499795110436147c1eb92dd13fe575c0bd8a5883634b745328a5f0d1e49543148975051a291c3d881f31c1e22c418b8a3505d606cc0d894f2855b088c14642a194c62994012928b10664b4452b429d827e0e72146c2a1053a147c508932f1432285413c828d142d0a7650f8a1504f2285c5088623297d09e650a8a1f054215e413c869514320a7450d4279854209e48f342a19d622874155883305422842155c0250d450a869688a1a853f238cac28597268a1d1c0278f07233212342679158853b18a413c91e7143e19cc3e285b910aa21641eb87d70fe20a74bb281cd142214a4488429d94260a6e26a9590851b286c3118a1f050318c4100427f8c36233213cc51f0c52481413c827f05022d244668b730dfe508a140c62905022dcc50f8b8b16ce187cb5e42818dde2ae2057cb87015d09fe13c854b039a287c5b38b8b05f25c8a13cc6290d0215e414088e32d1a1a542ca805d051a5d64b1684f509f607343d8841d04f209fc92e864a851b0a0447183d70c52147c5e487d7239e581447388e32d1a01742ca86950c521a0422e8229062626ba140c579240a18a428f8697050258145e487d7051a0f5c23391cf0ca62cfc1758836851b1a442bc86290b8216e4021867b0b3213144ba83f10fee16141bc862f0fde0d2432687e302ae52946e1851b238e135471342818af24814314854b039a2ad43d8828104a24b3c1289271229a2e1c1b442818c52152c3d88ab5039a58b42bc84f509f609fc967914d13a2224213fc6290c961834b4884c31e9d09e633f91a9062a3a948d880d509a1059e271816681f303e4a3e426f8c4e4a3a133c2e30ed908a62ce8f18817f1a2c05f421d8b2a3ffa101c6990a750806357834283ff080455441f1864a3eda0e8cacb0451073e145828d1d9d073600181cf1656283c0e6905f169907360018a0f0a5a07340e4857503a22cec1b98b5926c2186ca5f41d1839e2cac00181f916b1073e00181c902ca2cec0e783792d6e2d620e7ce19039b000c7508d05039a53e42968a0e839b07240e88b3b16b2000c0fc8b2b0d2e0734340861b039e06fc2e0960523ce13eca0986e683a32d6455081c9141e000c09c8fa30fda1dd40b2927f1655073e3118b4a839b0734550821b03922d640e7834b141e2cec09c832104d61dec3ba8b2b0e761e541cf8379043a552a0e7c1cf169a072434b8abc839f2d640e68aa10436050c19087750f2a1dec39d81c91a0a0d2c59d819d03460e7cb8e8d3f02f20a3c1bc8b2b2a962c720e6c9130393072410d8b4b16aa187c5ab80251a0a09da0e4cb4b16ae341401681bf16b2070443388328383009494541bf837e30dc0e08baf16a221ac1768d05161906fe0e0886b037e2fe464d8d0502ca301c64c41c1837e2fe4188836d1936070464a868f18f2325c318859303920de41b0826917b1072664d8d05242d07067208c790c56341440f932f0a3e326c5e48002837f06fc0e09205186d))) (q (ReplayFast.packedGroup 6 0x187c54b409f829e07cc19d409d8d5e046a04dca310c462e94b59930881331abc57f409794e22a3c54b8099012e29f204cca8f152e187435886b70efa024426d8571136a24f42d98f39026604840a5818d0685025e0a6882e808f3f240a74039808e02644c68039004a370404b89a50d4620cc39a878127d6231426d80e1055502660238039004a027ca204097808600e2023c039008e026404d809d13da0704419878106b22504188873513921a0c0128097005a4fac462818d1c3200bc0558fd3065a217204cc039004a026404fc817106a095204cc03901322304358809f13a626140e0861f2521027e2ca968d049a02d401c8025013e027492083d9218102d6314859501ce238cb46868300721a640128097013e027418883cb135e234c10490c08133027c04e85930c3209bc30b4047816a00e402381c112f645b447c4047808e00e404c8025035223ac05b802c835300e4012898111c223446e0807f11c902660238039074a009405b823106021db401c8025013a5d841638099062e23bc5964099813e026469a8f02816f027c04c86830e3618a405b935107b23c0a05ac047106606a43b08099013a02d403f82a5121a50941498296854b20543b08099013a51041c840b5902a1e0439a80b528820a941b487810f860bfca17892c85ff027c04c89c0854b026c04c8659118a503c4d240b5812e026c04f8099013a0e844cf940f117a15cc0c680b52a3a34c43dc86711ae235ac25d882d120a0e5415282fe874350bc49c4391904224621b4d42f126106a61b4838d2ce61a0c01c81a9071e00b41b0d4571b860d849f9438f8d0659cc1c681a90c520c0446381d72622194a1b4c68310661cd404d8099071e18a41c88371016e3e4c1b44391807200b447e87610132027410d82970c4e24b21c7c3b910650da6498940f11490aaea17894084f3009412ac0430d45011e01c804710660954295895c84ab0aac01c404792aa4b444b34039808e0efc01c887b027200e4023825512ae236443d83bf072224041c7809b0132068439b87390e421d9413c83a712c214fc54e895284f300e402383ba84ab011c01c887b077e026c04c813b03421cdc3ec94df12b900e601c83bf07220e3c9f587370e764784390879b10de0e8c34b88d12cf627f201cc03904360e3c34b83bf07220da4023809d074218a4b46973b2d12479c0f985991a8648acae7897504aa09e409c8f22874300e41128293843e23aa01cc3bf0136026414983a1027200e2149c293071e1a5c1df809b05d60bb4a2591e7098a09e428f81392b990a4e1df8099013a0a4ca268766877f0e441b48099013a228c1e088b3078a227c10f82930ec647841df8320878b0da402388a90722228c176889e87830da446783690722228c1c788b9115e2afc0ca88aa8777259c023861f12a90e461c883bb129a0db41e093eb078a1cdc4d887d90286508c4df43c5816a3e4a1e0c3690722233a1dfc13f10c90eee1b48391119e1ccc9f54391808e026c04e8391077e0eec4a0896707820d621ddc391078a50bc1df86af0776187c49643c587220efc1e0d44d0f0d0efe1b4809b013e027445288c5077e18ac3c288192882186445e88c125c6086c9fb43bf86d2011c04d809d114a0d64454439186da0e3c1b48391118a4c843158571134a4fac39a89b7073b14845e4439186d20db4357838f013e02741c883bb117222bc2bc93210c5645a41ce88c10a422f243eb95d90bc20f5c47188bc877750ac9f5439186d2186c30f8f93115e25f44c193eb0a4213721c7c36911924fac39e899113d21ac430f86b686d30da41c8969326820da41c789471c320de4023839f12d10e3e1b4838e875f00bc73d438f813602744c8838f27f90da6023836901560eba1dac69707590ebe1da8369013602741dd83af06b21e043ca971c875f026c04e83af12450eee1b488fd0132027446a82ed043e2cbc95043b586d22404493809b013a0ed21dcc781285d0ed69fb821f11b10ebeaad88f8875307a444a43a1912e0e8444743a7813202743a443a181320274a20875f1041011e9028046873b15cc2b888b284df187c4cc404784de23242b989e9008e251ca1787851032510455389cc808f09bc464857306e6026c04f80ab031a011c2f8889d0ad619c46b88eed09762252137c9f30d5e026c04c839d123a0e8435b884928a21cf43e489ab034209bc5b043a1923a189c4c8439d93e61abc1ce807f13550e7604d809928a20e464c8838f8c3e27a2137c3d7013e09bc4c843698ae610221b2c00f03d90d861c78ea32ac10d161c883b8868749fc04a433fa58a0af219ec74b15190b06315830105810cee4ea8f2683d71adc8f9877d06160c8459c821f1739003e0f5800e863f4ac41dd4317840e354218ac40f0a1e3bf476f825b1bf10c362b08f392c8a140a183c5290a5a001217ec5f30d0d0bde111862307ca0c7a171c5430a72321a16ac74726920af2169d55728f50b46240848e859b2c440a18ce4858f1d1c027851c854333cc60d837f18b5010e22c86b105420cfc0128bcb005a086c13b964707ee147c016869b0c361884bab8a2b2eca08b42cb8043268a133c8cc42a188b21874012961d1e650a7e1d191f123f50a562c782d084ab0a5412a82531cc10a5683582611c95088635b933f043b1df437e41af827e26220bdc52910d9) (q (ReplayFast.packedGroup 6 0x454a063c021094e12ac25780c71f5e3eec69e8fa4818f008425380c71f520a0c2bb8d55094e191c7c38fad04c609ba063c0210956031c06786471f09033e14180ce818f25e401080c701a20a0c2e185df01d200ec0a38fb91eee04440c180830dd2490c3a0814d05c23e0a0a6c74104863b847c141479a7a0082088c25b04c6191c7b840e9850634f47888f571d82191c7c5828705163e0c9fa8f6e8043008425384ab094212bc06380d1050603a47d88fa71f6a3e741e681111e1e25e40a3803f1f32117427f9750828f3ecc6b385c30bb617542ef81231eea096c0d492430dd2020c2268dff1f31044625084af1f6a12ac7ce84a71f4e3ecc06380d1050600ec4bc85c30bbe3dd48d3825b035210b46dd40e9850603a425584a12272129c8a583cd095e456c88380c7234e25e4195896f085a170c88f909922b2096ca528fd90e8a091486193f520b903a625384a109360a0c0748111234e46e40e090fe82230a0c07484ab094212bc24d90f5227e5ad46ed832f06560c9c1999531022254a4a1e4111a236422c98d90b9294a05347eb40e98956128424d80e9022243d4b5a81470656529488d8fd7065e4c6c84590b9029b1d1412d913c828f54a412a823b2c350446074842d094e128406380d108ba044487f910b21da0f344bc803f12de170c000825b01061ba492182430e8207f485893f52095044622e842d094e128406380d10936094c2e185df2be2449c4019093007e096c6b1808281d312ac25084af09360442010c4ab094212bc24d802101d204464458d41227d03a601080e9022212bc1cd892b203d04461cd84ab095e24ac08884612025044625384ab095e15dc0888101a20a04046f293bc822312bc25591a7073624ac80940e9804212bc7dd84ab095e3e942538d3d1f5d00860a384a7095615dc0a68247004204447d480e91f3d04460888f851a7a3e1a088c28302223554137c26f1d7e5ba47cb84611f5a0a4e22681cc84df0a0c14582871ed64fd47bf4111850609bc067c0cf1efa4fd40038f6905163af2067c283050e0a1475e8f8d1ed10086123814d094e12ac2bb80cf02220a4c1418021044e460a149c39b12563fea010c02113ca09be1e6826e80430e6c4958283266e00847fc826f88c250ca088d0f701d24402067c247029a129c24d80cf0302436413790bf014a0b841498111202d0a4e991901684df0a0c14382851e0209867c69058830312ac25380e9050644c486981811df60a2c143905127ea42ea0c0c283000d033e123814d028e0e6c25384ab1256033c0c095292015060623085d5070d033e1cd892b094e033c2308e57234e0c9c2ed8d7d1e5d033e1cd892b09563fd40c0892b065612ac801849b050652947e1832f26363fa47f88287019e3b2c0cb947683030cbcb0d40cf819e0d4c97e81810e85091e0a68147094e12ac25080d1093615dc1308247052643d413796b4852725e412990fe848f031c068849b048e44bc6f185db0baa36f40ec9014848f091c89c8de70bb6175480c81d91b79091e12390f504df376ca94900d04224b0a123c5c30bbe176c2ea93db234e10b4137803f01061ba43789243101e091c222909a84df37446de81d9200d09861418f891f623e9c7ce8fb312f2170c2ef8f750352490c37493d127b63e620d4c2430e8207f47c093f51ed905360a3839b094e12ac25080c701a2126c323814d03523e9c7ce83cd27b625bc8d389791f323dd421685c3007e020c374924304861d040fe8f811b863db20d4c647094e12ac25080c7093606a487a90ff234e25e49ed842d21da442c01f80830de2203c30441a9850606a2129c979085607066f193ac83530b6c32384a70956128491d91e91afe40341299014829b191c0a384a122b2191c25084ab2272129c8a5849b079a009441f857d1719051e1cd84a70956128414182ed028e05340d486472476070487a8f9d227a096c12ac32f2115070625384a10382200c12d925d212507060e0825b22163ecc6f48253864e05a44bc812b277507060e08f6d1eea177ca5641c1a4ba25e46cc85db0baa36f20d4c1a921a2497486e825b20dd06a60d48f8b1f0e3e1423094531f1e177c12d8f70835306a486490e104b60cbc83841a9873624ac7fa8461234e431c6d793bc829b129c25584a1095e053486f90e321b634f486b414d89561284257849b27fe48ec0a6825b03523ed4886832f213906a67128f7b21464ee4848414da2be3ef48b193b92291051e03984ab094212bc10d8261028e43949ff923b06621284257849b1c4a457a0a3c25304c2086c039814721ba21cc13090e1139e43520a3c6472136497489e40e9879a34d2072c02513a902de72c8e870b9a3a5a05acaed197232bc0748c0c813b48749ee82d0813703941904097896a3efa048c09701360244529889b00d601fc5048a9714620244529809d04d2515c5d2409d94e22a5c358809d0209026e04d89d514fa2a5c3588a710c3e1b6c3ec80b4813729f454b809114a60dcc05b8a31015602541858a710ae62a9c5478b2307ca144404d948902f245ba05bd2dd151e051c5388a7d152e1ac436d87d90bc22a1a05ad423150d02460488a9a813b087c50e40918d5e29c40488a310c4e1adc3ce92a11439024604e80bb012e226c1d78a71152e187c1cd834d013e24fc2b88d2501220c3204eca71013a) (ReplayFast.packedGroup 6 0x5d8427182e105d2106c2b74205a5ba231c8de927b05b907f6b939241043107be09c927f0ef615c426d873b0fe2256a0f2c1e5042e32d413c883325a233d20f2ccf5196a187c35881e519da07f4669853f03de000a0feccb503fa33d430f96bd150507f63588cf483df525c54141e583de07f40f28cd283fb2ddc67c86af032a000c2ff89f919690796541813f03ca2dda0f7c21704f220cc3fc802516ee088caac8cf483cb044465a412b804a04aa074c22501d1070662c81e50382314c62a8c5912e61a3c0f78e7483cb15e462741cb906609e20e0cc5518b21abc0e58beb0382315c0128c07257e187410d81e4839731640f7820518a216440e581fd0421072e0e58b3e8423212c62b4205967e072c07b8c5683df187c62041c198b24cbc28f8beb03de2e843158205038249f2102c21b2d1a26e20fec223167d07be310926b043608940f2d68d18a1072e62c86af03962e84055821f0c42145cad841cb8c563164997851f189e2f249688c4083831dd45e48c4e81bb037432640b387ea02ca0dbc02d008611fa06ac0d51cd5060e314816a83031dbc73940f781de1a0c2ca8699062219fc0c081830f3203dc5644181830223dc07786830b2a1a64188867f030218b4a1b40f784562b9a077c0ef030203da0aecc0315762b02077d38303065a34115859502ba06a413c88330eea49f4341869906360c8418480ef135d06a60c088f704f220cc3ba8595005a086c93e81a90d061a641158ac92a8219fa0d4c02526d2250c49780431ce1060e47b8181aeb2060c0c0802d0436000434c827910661dd40d481ab0636198413c88330766207a0d5c311071a0dac0d241a984f220cc3ba821b24fa0ef413c88330eea086c93e869b063602ec32d8d4d04360c6c330927d1726304460186272c81060e13c88330eea1654016821b24fa1f5c102899b07ae010c0c18799126e473c49941838c5a16540d5802d0456057434184e11d6d06061cd92af000105aeba297410b7d0576116802c82a708c42f5412b84ee1954330925a82531a0c0a940398072149208cc0391b11045e01c870481fb00e436a40d38072034a07cc0390fe5028601c9280804f00e493940118072489a000c59500025612006d1650121000634c86a907e6003401583fb1d4a1a643418595000208a4012968d0fc2518c2db802702520fdc2a840018842003401586990d061654012845d0d565a343f083f307f63a94a3181291d3e36fc008834105ce58340f280f106f200041fb85650b6e0f5c10d842d0b42170c9fc95690e36180c2c096932e06202caa380132486046412c81b6801b1654b9d859501fa586c87d812b01f210b42e180771cee003425b88e307ee119c3c195fd0d56440c4f087b30de6045c05089bb135a3bdc29388ac822f03f487d842d0b8604ac00684b711c657f488189e10f5e46d41fd83f30b2a586c03b8e7704521a0c34c8e9f022e3ada006c59501fa586c03b90fb045204ac23a800d08e103f62ca80fd08ba561207ec0f9025657c4881815d22161a642ca86830bbe213c35580fd067202842d5899281fb238c2e1845f1cee10b409585df0002057488580fd048a41341fb91110d56165412682731eaa4fcc45a90b526fe51ac77b92430dd222b20aec59502b904ae07c85950d3247146df812b02bb116cac2412ba216107c2ca85e52be2057422e845f025505768818595133643c488e8483268653ec665412b8b2a1a0c355847707f62c5475b8e9f025304ac0918249012103e60c081290b2a00b4114961b21f6010c8889585001b01dc73b84670b6e442c0069103097a4fe2006c0fd093e01a421685c313c20f0c3d587af24c61eec37b91b501f20c441898215066a028c85a90e9001a3f4a07cc5950d061a64a3181171d3e028477b847b1b9e02b407c4117822e04ac09781231f2a3f4c7a581cb02d60572094c421083e04a48858043085a1684888845d08ca43c473b8481007e03f4138910283031654016842d0b421a6488b85e5238a01dc210841f025239dc88584a30086444422e899b21e24474240803f268607bc881412988c204a20a6c2230399051e4878091004a04a6021911082230f94111862305ee199433385b12c6213c2083cc6b14163162080c9d11e9103a63128614819f089427340c7ad821782038d2550c524ecc74182fb0c9900a609f823e80433b8c27982892071001e01080c7019e191c07484ab094e00a469e8071066612ac25380291a7a01c419784ab094e00a469e8071050604040038107022217a410887b502d1044625584a72a5200a2083cd3b1b4a0a1c6d6410185c209ec0198d3480e30a0c862807127ea001c778904880e3431414190af13ca0a147c69048805301cc01490f3084611844e790eb116a0a4c88140298202433c0888029003a045c094812b024e3f541998dd9050619fc8ed90b7050e3be408396e900e24cb4890819722324e1489a872b0dda4f42088c1012586402a080c4611ec24ef2074c4a70506060486c80e91e02405c06890bf050a0982074c28305160a1c82c93f5217d03460ec8eae819f12bc2558021018e15dc25380cf01a20f3436b40d18042031c06882830aee12bc25584a7019e001c77f90bd050e0a2486b84af0956415432486d72c5e08ca068c577095e12ac25380cf09360a0c24080330062267413d40cf8202))))) (q (q (q (ReplayFast.packedGroup 6 0x18602b8279106616846828f4280af015c03080ab00ae2ecc03681bf044a18949358bfe80db151c030cadf00ae2ecc0e6821f00c230f40368bff24d6189c63f406d80ae2ecc6829457054e31fa030c0571766073410f8ca515be026463f405798fe01840368547037e188c02b406d80c231fc56f8bff06163414650861f037a1adc6528c890e9e01fc61e405797fe015c935406180da06342b980610ad501b6650801d037e31fc30f8d0515be1b6c3ec860b19123494030c31100c231fc1b6857700da0d8c4168ca102f22b7c30f8d0513ae1f2ca7c93e9191101b61bc821080c318ac1b68eed0602181a02bc2230391014e0058cd080433b8c0108d9f1dd101462b884db243a4f7404e8f250a89011e0f98d32801748140054031918602da005c031001618a4023872d1bc223dca88968d07f608ba023c00b0c52011c47b95110b2a0182023c697001618a410580312476011c9ee816906920b64a3c953701b9011e34b91e70062002cb9c8629008e3d347a440478c5217042338f48806355ac00586290ca6193425b820b0062119c2e088e30b724f74339820d2e3e1ed40b48975069100c600588f71dc9002e029862d0b2a19e40be868325ba014400e80712cb6002401880a3279a011c0c78e9300160eda028c0530ce619ec33c86830d8601442b38b5f00a61654316922d256a12f4320405380ae18b42dd80530552266c03680e70d061a5cb02867f2c5a0354752406d8cea066a02bc62d0b76014c154865317ae266a029c62d01ce49540be805300ae1a5c8f3812903e6153c036802b29c63cd2036c6830ab626ba02bc62d1f25014e3168158808f165c92a862d0aca00d405c85c0807300b410d812b005a086c00e827910761fc44189171004a014c0d480430fd234b402380392bf20792023d6f1181d00e601c95f9183900e630f88dd0af23012000c01d02fa000410c8057042a011c01c877680030074000804700da49ac01cc21b160600e2036cc2f183e3b5410040579856187c6064047803a05f4000804680a730b413c802d1066086c3ba881f004a49f4190896d02a2187c29b815c808f30b410b80bf016a011c0298c2b1daa5c3c30f8e7480a7014c10c861f06fe33ec58992d719cd014e40f96330f2a5c744794047985a30bc10a8b17134233aa01cc17d069a0d7a000c009003a49540be862d069a16540738699049a03bcb4688e30b861a0c000841d0a8e01dc023803921d20cd41cc80df135d00e673b8063222a18f41d8807b0072445c92e860121f6274421f88912565011e101809e80633b24b17856e8013007492a805303ce078c07680df00a200c431680572a4205642ac8009045a01b405889f1008e04c2036c6830b2a1a544d74057803a014c07685770c5a01b402180ef1e92131402b406d80a6037c1d7817d003a495407581e903ce03b4018862d00da038c12787b5042e0d248fe86730b76266c10d886126ae27448c48f4f1c6215c405889f102ce04cc0808c2f042a49aa080cc2d016a0c84ad8816d0eea081424483151791038e92a862d0d06038a036c05301be4954018862d0d0601b4071c59501ce1a644d7406d80a618b40768f4880a718b42c0914d00a5015e8ea8278809b12d4026400983ce036492a862d1ffe1704854859701724f640dd800880a305f431686c300a25a347ff85c10cf2015c07684b5009a181a02bc1011e9d014631682a90ca6193425a80510b2a5bd2028c62d0552194c25a86c3133627447a78df7045a495427040319bee18b433d80e7133605f434185a3006208e40288057069a156c752962d2c09015e33d86770d52178c0a340518cf619dc642401d80a237dc00e80570cf60c644f8806c80af0db492a8457097e130c8e28ae48063077420d914d24590076028836d24aa18b42d180571bee27c400e8031063200bc92382371dda069c0c0405786da014402b81270c5a02c40718120824f253c2f384c308ad048602885a32df218b405880ed1ce502c62d196f91e91015e1b6862d097e160422b80df0cee19ec18c89f11336107455a405180a2266c02b806d01621a6420e40b180ae01444cd862d02fa1a0c18880b1024258b41e483cb09160cdc19685470a9a05ac0af4121872e0c443cc862d01ce266c2dd836d02fa1a0c2b281b32382062409781270242122c68981b503ea009402185e3222106d618195370c1e0ae20d9c62d036616ea0afc1f3028d02c6188862d00a206d42dd406d86da4954036831115c901b631680e7133649543cc891480c31d5c34a932f27b617a202bc0510c5a039c11392550f3227c40c9806080a3057c33d80512a920db4a54819313e1014633d859502be19cc2cb86830cf2365c13a821300ae0ddc02840578d3a00b2028c17d084e0db492a862d0b4201b411685c107ae01441fe80570a6a1534ae382bd05d602c41198825098a237a119c0030af23292058d1611d223884058406d86da01b41a4415f844e0db433d94a90b2a19cc33c925502fa18b47c9856f032652944f8960502bd08a6358861f2c410866625861f18e10856667861f1a2107d698c81f50019084661e8ca52d6e000a102cb650c3e2e220fec8831d06007c923833e82fb0dc4a6992dd040a3e840be83930cc505f6316817d25ba0dc41028fa100fe0e3c0fe420586e24b7416088c729a608144f883d905ba) (ReplayFast.packedGroup 6 0xec2368652807702fc01d800700c21a0c35e86810d72362c2fb87470579001602e803b000e018435d86830d7a1a0434286b92e8a54ac02482bd13aa038c002405daa76001a01dc0df000e00ec08480610d061af434086b905aa1d341a6403b8d0a18bc01d857700c60094abe805d0dfd018e012805d01c61aec35e86b9132d00ee01d805d8d0a001c35d86bd00d900ee003803b01c602e4236846300ba018c6f78ded1bbe142c09e40638d0a1a04072405d8d0a1a0c3408d57030e01ec7458a2080771a14001852f00763d84ade8de68077001c08684b709a1001e338805d0172001c01d866b0e0e453202ec007017212d403a403b80c21ae4326803b0172133c00384b50d7619c4172806300ba029410780970bb9017600382e50c5e15dc03086830d7a1a0435c809d056a017401580250db217dc6b9405d9b1a1a0c340805d0bed018e17383a880bb55f4032403b817e00ec7b08d288077001c01d84bf0d7619bc01fd1a71e9d00ee00186830d0a0ffc7ad912a800f235c00380d50d061a141ff800301320212003c6810d0a1544003803b01aa11cc03086810d0a01747aa80771b0e098c6c6403b807e001c21680df01aa018c03086830d0a37ac6d88dc91bba03ec16281d5095603e437484731bda4ca413182c3010604646cd803b0a2a5b7c1978d4480af018435c864c807f1a1405c84cd099e018434086b9007e37b41ed864d00ce361201fc0b9099a133c03086b90056193403380bf1b01001e21680d50172018435c845b0c9a001c01f82e700ae35949ac8dd51b56374c0e9802b0a1a03ec1318f371a56078408e8d6e80af0de403086b90c9a18bc34186810d0a015c6f68def1ad201ec0ff850d07ca335c4208a2080af018435c864d099a133c01580671aea098c6c086850d023d5201fc0d500c21a04342803f1b52372402b8dcc807f018405c845b01aa1a04342803f26b236ac02b8dd2807f0354003809f03aa10b403180610d061a04342803f016e37b46b48db50a1a05bc03d81ff01f60b141f2808119b21ba42be80f8816f0354003809f00c21a0c3408685016e35846d8850d00f607fc1f2802519ad02de06a866f085a1aec13193d10de2203c30489790acd027e34280610d0236cc6f58def00af098c7aa400780c202e422d84cf01be035419580071b6637546f78dcb01f6098c16293d10de21dc417a839b2742360a003c0b901aa133c030845b099a001c6e38da91af2373407d826327a207648ce802b0de207dc0f6877107360afc17a40078172035426780610d7219340ab842d03aa039c01f80571b6237b407d8263058a2514003811680af018435c80b90c9a133c06a86bb0d7a1a1402b8d851b6a07648ce80d103ee53d46d3839b11f645d46ce405781aa00fc03086b901721934267842d005603ac6ba80d111f6015c6d08d8f017a027c05b934e81d700fc0ea80fb04c60b1408b86810d0a15f426b40e788b601849ac8dab1af600ac0ec80d111f607dc6d18d95073645d2071c685029d037e05f88da81ab1a0434280bf0aa234a205fc6810d0a090205cc0611ebd027603086830d7a1ae4103809c816f018407d80f51a6d027e030825b04b2347a02bc0610d02353c0b88056813b154c118405d80ba1a0c3428d14813311542258dd6810b374c2268dec80f756fc66f40778d061a043428f551216088cadf8cf080db1d1c0e140618d0201dc95b806d00c101de03080251b0901b60128dc480c31a043418061030a17da030c1850d021a0c3428231048215446c54057804a0242002c5f71a95000e042806d00ae01ec61c816517f60c2c03b8003000a01847778add02720c7464f87c10ef501b603d8057240a30fc03681bf013e000a03dc085013a01b40df809900f501e626d807880f701b40df8085016e02745fd80771a0a39a40e68add000a088c03d409d80ae002c04e8057265e001428f8c79000602dc0308d050d6e56c40a2879d027230041658ae0813b018410d92e3013902de1858077010a018402b800b037e07346fa800504461de43ba88190f2a5c741d18c9f05d64cbc326851f194618bc0f7861d0b2255d43088ae107ae11e40d68f92816b1874b5e40b18c4a28a203bc0771cba015a03bc057016200140e6834b010a321c61c82e3027e00a438f879502ee0e8c13180768163244c02b409f80c2015c997851f187618740a2409d829a06fa04cc62318f501de02b81cd001601dc0df408580ae002c0df81cd0be601de6828c790c7501b6005805680c31b0435f805700c201dc04295bb176a01b461f8c811946073412b8c01000a02ac570871102724f92042c06d010a30c404280771752089463e861b1a0a47d45f980ab15aa56c409c8004810b01dc60b85a1046201b435f861b1a0a20ac36d95b124d61d948f0813306361994184933f07ae0f9404c80850c925ce404e82990df61234243905709023fcc0198bf50da62b5a04ec0771c362eaa04cc3e507ae01dc03681cd1c362eac17681c0810b186c02b80852082026481f84871da60a64a3b80ab171d0266340869716bd021635f861b098a120c2468651207e0a6425e8ff3175501ee09c95b080ef1b0402b80718d7e4c82036d20500ad0186a9081be80af015c0308d05104e09e2030c05700c206fc682801d04f220cc3ba881f00da187c016974917e501b600e808517f9)) (q (ReplayFast.packedGroup 6 0x53405d81ad0402162493483a2805f006c0a8812b0302061440f8795254200ba011c0230fc901ee011807a81df008c077408580460212000c023000107260118ef2801b008c006409180460242009c0230025071e01181ea82c3008c0b0405580460152037c02300dd070e0118a2e837f008c10b41bd804617da0ddc023076106de0118812836b008cb8a41b380462a8a0d6c02310a506a601185bc834f008c6a3419b80462fc20c8c02313a9063e0118b188313008c479418780465c220c2c0232d250606011956882e3008c4c9416f804625aa0b6c02313dd05ae0118cd682d3008c60f416780462fba0b2c0231781057e0118cb882bb008c66541598046312a0abc0231559054e0118aec82a3008c638414d804633ea0a3c023171904f601188f4826f008c5e6413180462e9a095c02317c904a60118be8824f008c63a41238046333a090c023185d04760118cfe8233008c6754117804630aa087c023181904360118c188213008c4a4410580462b42080c023158d03fe0118b3881fb008c58b40fb80462d9207cc02317a903de0118b7881c3008c59340bb8046344203cc023168d01460118b008077008c5b8403980462be2016c0231351006e011802d00722c4c673801b2d2605f403d8ccb110e599a01cc02301de006a016c07f0037008c5f2801b00f608945f8802d24d630aa00dc02319f600e468889eb00d618a400d9569028900e6011802d1856008c0488b13061604e418e877b0fe234447d18cfa805f008c5c4402d80462f940558b1328ae09a45c480232d26087c0828cca804b221c011c023004a5ccc0be827910661dd4016821b06c249f46168b91103d0096011803b004a00bc13c88330eea00e4028402f804a00ec011801d005e47bc0a189df0c42189c575402f8046007401d802f2d090096011944900461a6c01d827910661dd4012807906ea010c016974902a101e6483806b2d090146016974917210096272869b004a2232021d63f00d500ee0db8022805f008c016803b04564a5ca6c85710d3600bc1fb81d100d653642b88ae903be0a8c087402f804600b401d869b0072536426d802f2cde0fd42b2403b8046536434d806b004600b402892972572515c90e85450322136c2b888d31a4a3d3c8a684c32e8d008e01d80230086009467785790679010e012928b10761fc441980432bf2008c9688cb280bb341c5ef8c2504ae31aa01dc02304f220cc78a8d072576330a011c0bb09b600ec2f580e100f204cc02e827910661dd40118623044649fc55c9641166101e605d8043007617ac13c88330ff2009401186231e820f5c39f86570cba4fba02ec0f7004500ee0118623004a09e441987f9043652da011c023007617ac0128279043620cc3fc9559189202ec03f805c807702ec397805c804703e40118025181e02ec2d08cbb0a560c44346869f10661fe403c85eb043600ec47440f9804632ec346834716cd008e07c8025251620c48b888330ff202ec07d861d2ab2086c2f58023299230146048f1281f732dc2e58c0a81f3009405d80f901f621f42bb889081f70174021928b10761fc441987f906f2552c07d9559043606342f540fbabf232da07cc05d01f20de427c954a81f321f42bb822681ef009468d40bb804a09e441987f901fa086caac80f901f603dc62480fd01f617d413c883304361dd434d80ff07a649f405d40ff84f220f43ce82ca81f7009413c88330ff203f410d955901f503f602e85eb01bf0dd406f40f9874a09e4419821b004a1fe4aac80f901f732b4167886681f3086c0128279106634741f287f92ab2564c09f8a6e80bb1d6407c81cb04f2260407d80fd0c3a2f9c02e8b9a81fb072c07c8c2d103d03ee07c8c2d0e06207a07cc0ab0b42054a07bc623075503d61ef800280f701ec611809101ee03e458440d381f60a44767407b81ee01ec6348b090122221c09c8c63159e067203dc0f51a120d3c07b8b09139603f41c1838119e2221c2bc86910d5e207ca5f91fb1cea1adc3ca851f00f6128c3be83a3136a04dc07f813301a6270c3e540fd873e1e4c8b8876881eb0e6c611891f01ea03de07b80ef832e03ba07bc0f70156308a07dc28f03461cdc39d91e10f360c840e783a281f30c2c09c831d0ef61fc43ee873b070a05e46788f170a5a5b3c1ab40f797e216b493540f59612224c54740ef9632037e31580de81db0a7448440eb8c560262073c2510005039607e87aa8117317c0738c5b18861ac402b8b41011627e202bc5910d62188c02b869501d6039499f40eb87ca0f840e086a70005039e005805798c2293402b80e718b5015e075805712be1a6c03540eb81ee39f434d81c10a6604fc159964c81cf009462f827910661fe4aac80e584462d0202bcacd0bd6086c02b4005800a071a071c00512fd037e002955e81ab001426040d1800a0b2205fc0050bb102f60028122817300149c940b7800a547204fc005079d027600283ca813300143624097800a19fa042c30b185d020e192894e810314b4a5f4077860a5cf203ad29f050a0d52036c37f0195019e10f82ed0f7e4612031c6230d5e4cfc10e8f0a80c30f8c001405d8e9e20f202bc6dd04f1013e002881a80930f8c1ff8f5080770e2c66195591999001e07f858a800b015c00386830d7a1ae4002804f04624f4c1048f5c800b001400380610d72) (q (ReplayFast.packedGroup 6 0x5ec074804f00f6000403f802d02f601240ef40598246045c0af404f8012000403f804e80ab000403f8180801f000403f80090252003c027d75911ed003e000807f00f61abc0cd86db037a15c426d95b8801b012498b4009801e013c000800d0012535c9ee805900d6052a004c04f00022c0c31480b3084e003409981dd037e00b400480f900aa057a004c14d195200240db855520a100260368129001202642c287ed0fde1dd43f18519063901b601680558c4e2eea016c0e1028e03dc07d81b50c4e045a006c02d009e000431481dd00aa0f5c1fb8547039e0ff4105973b0b3201dc4ba808f1cd622fc693800c805b013c000862900aa0fdc45b8183016e003602780010c5201541fb854700ee39ac00086292c5a15c426d802d158a02e49e6800c80ab386c000404f8002061403f819b003606fc03d804f037e17cc0d9828101ed011601a8193005900262bc80f880030004004800f00aa06a40368045021901b6036813f012101b602a81a9034e0004007806c80ab053c02a81910aa20904798406d8012071a02ac001001e1144000800f0012064402a855104823564b1081c880770c7c4394025834e46aa000c02500da00ec00080090d66210c3bf94c90f2a0c2c9358079023201d409b4079801249ac35988490fba210c3bf94c90f2a0c2c14d811d00ea03e2036c009120606a40868157024100ee0048001007606bc048403b8026069c0048119030e03c2012c1270d5e07040008009011613547264001804a00ec09880130382002400081588077009409386af001200ec0d4816723565c2c03c403b804a049c35781c10012062442487dd2846022a012c025035201b4086811906160dfc084803b026d042608c837f0012216a01dc963007501b601281a900120504315837500da000631583d707ca01ec2e08bb902120002036c1a7024601b40874141804a00240d481a707ae0504a80926b010a055e02d81688283086cb4481bc804b0024012816b031605040c695b101a6087c0ab418d8d5e19840b8814701fa14844b24141801206b43578140831704a40e18ec501f105060a0805100b603f20b8c6af023905ae012813700120464357881f0f2a4a8401d40258012004c0d380250232046c08640258026069c00486db0fb200940e8942302d1009600496330026069c3158009035a050c1bf818f019500260c0801b004a187c0b88001801200040c58e7a8283050c0694045834249aa020c17908f215b201cc1790aee0d5a016c56d2d2215a200ec59107ca0102009c02303c2007403d801b0c3a0614009818d005a19f4aa48179007201ec30e86b70e7a078c022402d803a061401181e1031a01ec00d861d005a00e601c805b00a100b603d801b03c6022c00d861d0d6e1cf42c8802d0aee089c2b78179008b4c940b5402d802647ec0168143008900b635b873d0f3a0a0c01683112a9601141d1930b1b2e05e40a082c5070609a40cf89db2871078e03d861d0d6e1e7442191710af2252c31794f9053e14ca0f0c023024e063407e801d00f6006c30e8185008a06b60d68118824b006c0c2812483bf01ec7e3801a83bb069c05bc571016d073e0da81ce83b306f48d741d3931603820e8c101028604320dcc0fb021e074493540a7814e15b20d4c0ab031b007403d801b0b2215cc0c6836f0352004c1b1867d0ada11e424a41138226193a0d6c14301f9068609b821f0075000e001900d203606847164003835a06e40018e32835b38ac0d6901083a3088c03d41cf81f60384a86815681d3059409186af01d107362bc83070b0d072e2168412800710e400141b98876000a0d6c45300050686220800280fb01f4001417d8bf2000a0bdc5ff0005058e226800282bb14f400141518a62000a0a6c40d000501ae005806a827b246c001412b875a058a089c5a10c6501163e580452615042e0a18ec4815f054c0ac80d30d5e048a052c37f1126024202bc6971366479a027c07b0b1e06f4b28404987c2000a015c0af0005005e01581090036012403d400180160002009c023003600743588025001e0db4315801300ae0ad415d80a905d6005c1b6801306220d9c02b8113009d0266264800280af003c1bc821b003600740c2802500f6029441780f0802f0de418883670d6e46140bc873d020a06240d04013803a009400b82eb00360de404c800f0d62029403d8013103e46142f98855024e06fc36680568133003c00e807b00361ac41bc809881e34c2c0e040178036007403d861d0d620de400780a5002e000c00e807b07c2006c30e86b106da03c405496ea81e318ac15e821b0b221874358933e814b4c2c0ac40178036007403d85910c3a0b7c0528269072e3cdc00b8650813318ec0094049909a04f2007c07f001e000c0be807b06e202442ab95c7021603bc0c8814f1c1a01f4024803a801f5d8407883010c56194c1b883010c561334b8f88c7001e4c6c387400f86e2026400781b91d5e1ef2078c62b06ba5d8431f94d305ba1334078830106e20e4c1b282e92ce607f208bc17b0005008e157801b005e01ec30e872f0d6220ac3fe86b70e7a008c05dc51f29f1008e00d89b5127a04cc1eb85b3290e05e40ce8022808707e4087402f82fa00041ba8042803704ac017801b02a202ec0a681f9003a045a095c15d00f6006c0c2862302a2207c3f68f0b0f3a) (ReplayFast.packedGroup 6 0x1a5c00040af8d2a0002056c54b000102a60108c4c814f008463340a580422b4a051c0211685026601081c08123008459e408f8042311a045c021188902260108a9e810b00840f940818042292203fc021149d01ee0108a5080f3008452a407780422d1203ac02118c901c60108ba280df0084511406d804231aa035c02118e501660108c6e80ab00845f640178b4e005a029c02515e501460128aa4809f147c0224047804a280a022d1e70001010ea1d800080830084045403d92260002005c00100822dcc146869700161a9c01e8b82808300245c18b6707ca188c0d7828c80732d9c09c862300822dcc5bd852d00721dec48b88488083188c1f28102807b2d9c3118b7b02a2026417c8fde80731cec3f883850072161a01dd7412a36386a016c19500010096000803b16e6002c5b58025051a14b401694be8077010c010800103820bb41758697004a00ec3f691e70a3e162c2c384c50af24d7c3298071179d00ee010800103e6010440f87750d2e002c8f3803d0076147c3f78a770e4227f2021c02103820e8c3ca879b0fe200840f980410eea002401e881e8083053c35786ff1a9100f6012803b14ee3e8c670403b844618745038320804b00940298000805f00040058b6a804b009466c402d8c3a2dba012cb690042000435781c10d2e335430e88490db61adc39191e10f3a0e8c8f38a750a3e27f2011c0610361007609d801c80434814000401b8446174a00cc13f00522c6a00bc5a52ba9004eab5800080234cbc000400f8c4618745b14009801600060048011005e0002004c009001e0564004800f02620004045816f0022189c093806b002e00b2007c0010ae2136c00c80c30012005c0078123002604a408e80fd060e026405680471fbd003e00c80170036060402c86af0d6e1cf40008117001e058402883d716c2068a00dc019002e008c010801a804702640b240218d5e006400b80090002189c0af80af039a04cc3fa8e1b0f3a0f5c011401b8d5e006400b8001103e1fb400d8e1b07ae008400c86b70f3a005c011d2a1039d00860e680f88037006435786b70efa210c8b880110c520004099832104365a3405981bf0002006c1588154802f00042b884db002e0044bb28b030b32165c01e924f008a055200cc0010ae2136c00b806b0021005e05180a6802704a431381228023004402a807b0012005c311819b02be004c0214017802e0024009809100221abc02a80210102013a00bc0110d5e207c3f6801701f23e8c04840178032004600880fd001201ec09186230002008c0948013034e15c426d80171c36140409980bb00721f2a00bc0010012008c09480130242004407e807b0246188c0d384db0ae2015413282eb10921f2439d862b002e0f5c01280a90076067409981fb26be194419f8ee680770154091807b0c46004407e8009004604a400981a710921cec3e48121000215c426d83d7004a4c2c0cc835123e500960cf8041092d008e1418025002301540d48121034e00042ba807b0246188c08e816d10ce1adc3ca87ed0efa008c1be837b07460244296858b000e131c26d8df513160042011c1a9034e01ec091862300434c2c02a401780f6005c0bd81470042008c0af8691060e278a011c02300f6188c0374023802e01ec0bd80fb00f6005c2d3817b005a03da010c023004201b401d815e8047008403b8023035201d2010c07700da01ec091802100df0124092402380ee01b403d8009034e01bc0118225010a540203bc01700f605ec00480130375008e0118055009e01b4016402380460152036c01700f605ec31180fa8047048c1bf810e802f01ec000857109b6005c01181a9033603a4024806d235e008403ac07b0092066c04c800e80db066c03d80010d5e197433081710042207418380990fde162a00bc0170336069c03d80e90092076200bc1a70012015403d80ef00da005c1bf81bb13f2048a036c06d01fd0036311800c802f069c02a807b002e048c311930a802f069c02a807b014a005c0a9862b031e188c065406d834e01ec4fc810e80ab002404581270af2056402a801302ce01ec31186910d5e3c2c8dd877d24fa088c0dd405580f600240ac81270d5e04c402a81a902ce263c7854055801201ec0ac81270012041409886230d5e022c100862f00aa13141128aef0df501560048623011615e435791fa809f04741bf816880770c1ca5f402d8132045a012c0fd0252048c05680210012049c01286fb05da051a012c009000215c426d80c3008d0086094822500f5005e00b80198d5e01ec000857100d9005e357819b00124c2c098400f8d5e045c0b084988013013c000807f037a01d40048055001e1a6400b82eb08de006c0d381b90df645ec1368100802f002434c804f000201fc1188075005a003c01081ab000200b403a804f00f6006c00b80190e2e3a8c01280d913ee18bc71f8890804b46f475180010e2e36e41ab4019800201fc004802d034e01d40278231001e008403d8019004a15c426d81d3007621cc7b1832501a10096000823925be386a00cc04f000201fc004802d002e01d40de823100ee015406d835d099e045413e86bf0112035c00c80252b1101de00093352a0e386a010c2f1068a09f401080c108a225dc1ae40758002013c03d85750352003c0d3800100db136c4c5402d800201fc027807b005a)))) (q (q (ReplayFast.packedGroup 6 0x2ada02ac07d003101360048bdf02162f42023c003011201160018015008a002c0048bdf152233840368065027e0bb449d4045808a011c059828d009e04fc00482ef0059011e0048047002a0114026837f06f2017c09f805480bf386404a4055808e0054022804d06fe0de402a87951c324a845cb40558eea0c8410f8e191ef10136006868f018a1b2c176885510ae28b43ba8807027e0c74190866504be583a023c045001a1a3c00a804706f2002406d807f027e3302023c009002a01c40068e1900aa03240534045808a00be0018015005d011600a8047008a000cb424047800600540048148808b000c04c800d0d1e1abc7ee8009178e304c1b7831100cd00560018045002a18743118cac802b005402385f30d5e18ea023c003008a00545ad80030c4600341008b68802b011400a800316e5005600185f3044600546584045808e04fc0268a73008a088c2f98014809b011c09f8045044617cc3578e032ca629ba00ac6230029011e022804704460bf42f982232b26163c35a8e0700460c841ee83e70ee61dec3ee804d28462a2202ec04309d9013642a88050d1e003436485cf009a017426a9404809b0c3c26c8668808f0114059804f008e17cc11195930222163c02685af07ba0f9ca8b83210ef61f74aa884ed09b232ec02ec855100a003436485cf0ba212ac034823d01ca072a026c7ff10021f743be95e8808f17cc2c78061056d011614680b3009e002c02283e50c46511cabc4045851a002cb708b5c80030004408403f86da027201dc0a304d62cca01bc003004a2bea019c06f044a0882010c00301120082011c17b004500c62bb9546805b588432f866129b900ae0018046803f058c79a4003805a007c01d802b006222448d38002806300ac26d8571006600ac01d857109b600c42cf803680673d3c02684c30ca100c625f803e805721fc015889113a2386a015c891234e00ec009801f09fe00aa00fc101010a02ec07d800520e61cbc065400d8c621abc31780770166011428f800d003e0de4018862b0c96131471b403180122dfc59286252615007e317863100ee003400f800916fe170c357803105d600cc59b929f0f3a3c2c5b14033801202cc188834900660db409540338182038a018c62f0c6201dc006801f00122dfc05985c30c9a3d8c784862b00f6268c018837f02562cda018d04f0b8e409a00fc00916fe170c02e805f003e19347b1862b0122268c3bb8b36803f170ca59800916fe163c16b824f003e00cc0188b371b2e23fc36080dc80630bac34785c30d5e0c2c94f87952d72020a006c0b3008a147c00486310d5e027c0be803100fa2a340068a6e806318bc31880770b8602cc022851f013e02340be800901423a1c018814d00ba017ca598cef1cf205fc1bf8bd31b2e3072046c0930ea20234855409f801200b404f85f3015a2a3204fc09f151a29ec53782951509027e04f80ad99ba5b84677409f8d5e18ec3118cb72dc232b203dc009046218ac08f80ea80ef01ec318807680f718c403d809f008205340be85c30c5e01f400980a11d0e26cc3a886508143395c2148eeb0ca218ac061409f8c6202cc004802d008a0264020851f013e55443ed87d70ffa2f2430d89c5014d027e00486af00fe02042f989f8807b069401e409d81fe00f2048c1f10079020e05f803c80bf0ca401e405d864a00f201ac0b7007900860128ab2800b00f400880050172076c0eb80e1098a002428f866d01065d6c06680bd284a30b47ef4005807a001407d80bd29462832002c03d01f602f4a51935f007a03ec05e94a30ca600f40428021015e001401a8325013e027401bc47101cd00d62cd8011017602bc2f49229083e0f34448854e800b00f430d8011010a008406b80bd001208c407d94a3015e0014439828d006a02ac01b80ad0ea650f201ac0850042001430d8035007a004405e8009046203eca518085004221cc14680bb01ee00dc05680f123725d6a01bc00b0d5e207c3ca8091073e5af44944035817a02ac04240218e8e485406c81d70389001605e8085015600f4125808501ae03ec05e94a3015e001401a86510bae0172002c03d064a02f400880fb294602ec0578021015a035407384f50009008601e80bd01f6528c328803d017a3fac192832f0652177c0688e130c3602f400880bb01f60214004851f0b86120409e803d185a134c01b94a308e248a41eb8df302f236e40798021108652f4a5f877f178a30441ad8cd4804330b4118800b00ca00845cf8755080a0754b5a80a10f160e243fd805e800b001432840bd81be021204dc6af2c4204fc02d8a6880bb02f402e933c8123026406d96ba81130224076814f010a002414182311a923c7c0698e54811303b404c8089051a087c04d8040811302640768089043e0c843bd87dd2aa20102044c09901120104aa887df0e7a0c8c04840ed81d2281c31086b1164203b2067c625019d025eaa885d300321f7c12e962680bb04bc096809680af009457a400180ae0002010c02100b9037601080dc8203008459440ff876a000207ec021020d03ee010921a81f30084150404d8042013207bc0212c5503c60108ecc81df008438140e98042145a070c0211255036e010823481b300849bb40d78042410a065c02123d1030e01097388183008491d40bb804254e205cc02124e102de35280008167) (q (ReplayFast.packedGroup 5 0x186c3f582eb22e21cc201dc009006a003c01e806d0076009201ec009001e00e401b800d044600b40028e1f01be08c201cc019006b0024009801d15222a2402382ad00672a640638a72803b0074017800900b6186c1ce8a4b0fae021a017c00915022a14156882f14d1007600480350082011403285790d221abc156926b2a0205148dd809506121b0431583790079003e004828d0016006402e8033001e52fa000c009000200740084001801a000401686af007e00e4111817b0c2a188c0294001801a00bc0308001152a0ab40318a6c800300bc030800102ba04fc06f80ab02b6003459a8b9902f6568a017c00d151600bc5be400380060b4a034c0030599012e001804a80cf000c8e440658006261a02fc00319a101760018b6880b3000c66a40578006304202ac0030131014e0018caa80a3000c02b404d80062bc2024c00314f1011e0018a7e808b000c53a4041800629da01fc00319b500e60018b6c8067000c5b5402d80063392015c00319d100960018ce08043000c66c401f8006305200ec0030a9d0006001801f07fe053c000802500c2000c0128143010a3caa000c003003e0ffc001801d15c600ac0108051009218ac0bd807d000239fa00ec003029e00b400e828c805b018409f8f5302f62aac0d7401f8006053ca8f8053001a007c0168a6b15160044546851f045100b6001814f2a3e014c1ff800d005e3cac0028b7c803f000c006811301ea32f40ae8019000a007a011c003029e3cd200ec00302f6008cb2a8a06802b000c00a8099001a0104019801d01de00b404783e5007d00b600180990022147c074802c803b00cc02080150c56011401f80110a3e000c0208099239e1f5c5e480a5015201ac03c801d007100ce06f8032808b000c020801501320f9407e852117921f5caa880808067000c0208015013203bc01983e501fa148404d403f8006026400680590a421e5a019c0ab185a000c04c81af0065005603f8003001a01d40538099015e013c09f822901150036001800d0132011400a8009016601fc036862b009e00a40018099073a0102006c04501be000c01f8009001a00540298b0b2dc22bf201fc009001a011400a80df140900be0ae8054801b000c0068009032e0094017801501662a44027803b812e33ca006c003032e00940a1800d0eea1f5c18e866700b90036006868f0f2a2154365837f0006065c01780450b8602cc0a7804f06f200ec01f80948077000c0cb8025028600641d1807305d602144d3402f808a00542e1802f0016002405180b3051a013c09f803b06da0c4404880290e3e1e540b992db073d01160018045002a00240298047009a) (ReplayFast.packedGroup 4 0x92007c0430012019402394bf0089002e03980038012002c00a80030d5e004c00780110a3e00f402c861d0b2253e4586930b1fbe046c17583790d8e131402b8bd926be516a005c0030d5e004c00780110a3e001400596bd2dc204fc05880170c3a008c06f8bd280170074001c0130042000c54c802b0036002a001c009002a004c00186b10c3a207c3ca83a30016098cb2a402180262a240108cfd05e602d200ec00f0022147c00e40138012003c78a80110a3e00540098025152233ccb5e827f2aa1004e0078013051a002401896e116e9004e0048015001e004428f8003003a00c401480130f2a098c1d1403180120054008851f007a017a009c009001e004428f801d000a04fc01487950046004c1bc80310ba6386407c403180120054001825d0745004e004839f0029003e006800f00260794b70801f8a5a015402881f927ce007c1bc8e18802700340f2800f0092148400e8012801f00340078031005a00d403481e509aa13b43ef877d0642088c0054035801e00c401680df17c6033c1f28cc880630024681400f801e0792001c0430005003e28f80110a4200b2001c009002a0004004803b0d5e00d40078039001a00f402f81e50446001470f87771c660164133800300ae18744698dfd29f200c409c804c807b15e4a5f8587106e))) (q (ReplayFast.packedGroup 2 0x16c5258a8c800b0004001c53900310006006800f000200b400f81e480030004001801300aa0014008846d00ce001c01b802b0c3a2c3417580df0ae64d7c02540078016003c00980670022147c02a803d00b21874a7c881f161a4c2c2be857f0e3e1fb4162800702ee05d409a802680270024006803f0062) (q (ReplayFast.packedGroup 1 0x1454840018006000400282ad00662a22001c0b3009e000c00286af000200bc26a805b2cc61874537400580160012001c00b0002000c00480011502) (ReplayFast.packedGroup 0 0x80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36424 : (runProg 6 (evenMask 217) (s36424,get4 s36424 0) p36424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h102 h107 h109 h112 h116 h117 h120 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,(R (R (R Z7451 u16 16) u28 28) u116 116),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R (R Z4740 u76 76) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u102 102),(R Z5531 u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2686,Z6736,Z2686,Z2686⟩⟩,⟨⟨Z163,(R Z4004 u76 76),(R Z7593 u28 28),Z163⟩,⟨(R Z1075 u117 117),(R (R Z4870 u76 76) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5662 u102 102) u127 127),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6864,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4203,(R Z7755 u28 28),(R u71 Z361 71)⟩,⟨(R u120 Z1223 120),(R Z5027 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2183,Z5855,Z2183,Z2183⟩,⟨Z3382,Z7023,Z3382,Z3382⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4518 u102 102) u107 107),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1562,(R Z5181 u84 84),Z1562,Z1562⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6334 u16 16),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3591,Z7233,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3821,(R (R Z7486 u16 16) u116 116),(R u65 Z23 65)⟩,⟨Z877,(R Z4770 u76 76),Z877,Z877⟩,⟨Z1797,(R Z5573 u117 117),Z1797,Z1797⟩,⟨(R u62 Z2781 62),(R Z6780 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4052 u84 84),(R Z7628 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R Z4909 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R Z5703 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6888,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4250 u127 127),Z7797,(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5063 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2243 48),(R Z5990 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3434,(R Z7069 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4568,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5237,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2560,Z6450,Z2560,Z2560⟩,⟨Z3632,Z7275,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7517,(R u1 Z40 1)⟩,⟨(R Z938 u27 27),(R (R Z4822 u76 76) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1828,(R Z5598 u102 102),Z1828,Z1828⟩,⟨(R (R Z2877 u117 117) u127 127),Z6800,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4103,(R Z7676 u116 116),(R Z297 u102 102)⟩,⟨(R u7 Z1132 7),(R Z4968 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5741 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),Z6913,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4407 u117 117),Z7827,(R u26 Z457 26)⟩,⟨(R u91 Z1389 91),(R (R Z5118 u84 84) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u48 Z2259 48),(R Z6094 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3498,Z7104,Z3498,Z3498⟩⟩,⟨⟨Z701,Z4675,Z701,Z701⟩,⟨(R u1 Z1666 1),(R Z5266 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u116 116),(R Z6555 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3670,(R Z7295 u16 16),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R Z3971 u127 127),Z7561,Z88⟩,⟨Z986,(R (R Z4845 u76 76) u117 117),Z986,Z986⟩,⟨Z1849,(R Z5623 u107 107),Z1849,Z1849⟩,⟨(R u57 Z2944 57),(R Z6827 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4147 u84 84) u102 102),(R Z7728 u116 116),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5001 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5778 u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3328,Z6965,Z3328,Z3328⟩⟩,⟨⟨(R Z517 u27 27),Z4447,(R Z7849 u116 116),(R Z517 u27 27)⟩,⟨(R Z1495 u125 125),(R (R Z5143 u84 84) u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2334 109),Z6190,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3528,(R Z7195 u16 16),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z745 71),(R Z4706 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z5305,Z1724,Z1724⟩,⟨Z2659,Z6650,Z2659,Z2659⟩,⟨Z3716,(R Z7405 u16 16),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R (R Z7466 u16 16) u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4749 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u102 102),(R Z5537 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2691 u56 56),Z6742,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z180,(R Z4012 u76 76),Z7612,Z180⟩,⟨Z1082,(R (R (R Z4875 u76 76) u107 107) u127 127),Z1082,Z1082⟩,⟨Z1934,Z5670,Z1934,Z1934⟩,⟨(R u57 Z3019 57),Z6868,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4216,(R Z7760 u28 28),(R u71 Z365 71)⟩,⟨Z1235,Z5045,Z1235,Z1235⟩,⟨Z2188,(R Z5862 u127 127),Z2188,Z2188⟩,⟨Z3388,Z7037,Z3388,Z3388⟩⟩,⟨⟨Z631,(R Z4535 u102 102),Z631,Z631⟩,⟨(R Z1578 u27 27),(R (R Z5188 u84 84) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R Z6362 u28 28),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3596,Z7243,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7496,(R u65 Z28 65)⟩,⟨Z887,(R Z4774 u76 76),Z887,Z887⟩,⟨(R Z1816 u107 107),Z5579,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6785 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z247,Z4071,(R Z7633 u28 28),Z247⟩,⟨Z1113,(R Z4915 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1993 7),(R Z5711 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6892,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4372,(R Z7810 u116 116),(R u65 Z427 65)⟩,⟨(R u91 Z1372 91),(R (R Z5072 u84 84) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u48 Z2247 48),Z6014,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3443,(R Z7073 u16 16),Z3443,Z3443⟩⟩,⟨⟨Z682,Z4581,Z682,Z682⟩,⟨Z1640,(R Z5247 u102 102),Z1640,Z1640⟩,⟨Z2576,Z6498,Z2576,Z2576⟩,⟨Z3642,Z7279,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R Z7524 u28 28),(R u1 Z45 1)⟩,⟨(R Z943 u27 27),(R (R Z4827 u76 76) u102 102),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1832,(R (R Z5604 u102 102) u117 117),Z1832,Z1832⟩,⟨(R u120 Z2920 120),Z6805,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4115,(R Z7693 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z4980 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2041 48),(R (R Z5746 u102 102) u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3232 u64 64),(R Z6934 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z484,Z4416,(R Z7832 u116 116),Z484⟩,⟨(R u91 Z1393 91),(R (R Z5126 u84 84) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2266,(R Z6111 u16 16),Z2266,Z2266⟩,⟨Z3505,(R Z7133 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z4679 u117 117),Z705,Z705⟩,⟨(R u65 Z1694 65),Z5272,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6586,Z2623,Z2623⟩,⟨Z3677,Z7309,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3978 u76 76) u84 84),(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R (R Z4850 u76 76) u102 102) u107 107),Z1023,Z1023⟩,⟨Z1857,Z5641,Z1857,Z1857⟩,⟨(R (R u57 Z2948 57) u58 58),Z6833,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4154 u84 84) u107 107),(R (R Z7739 u28 28) u116 116),(R u71 Z329 71)⟩,⟨Z1177,(R Z5007 u102 102),Z1177,Z1177⟩,⟨Z2151,(R (R Z5785 u117 117) u127 127),Z2151,Z2151⟩,⟨Z3351,(R Z6982 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4463,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),(R (R Z5148 u84 84) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6226 u116 116),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3534,Z7208,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),(R Z4715 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R Z5312 u127 127),Z1734,Z1734⟩,⟨(R Z2663 u116 116),(R Z6682 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R Z7416 u16 16),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R (R Z7472 u16 16) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R Z5542 u107 107),Z1782,Z1782⟩,⟨Z2740,(R Z6754 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4028 u76 76),Z7617,(R (R Z191 u76 76) u84 84)⟩,⟨Z1095,(R (R Z4893 u76 76) u127 127),Z1095,Z1095⟩,⟨Z1943,(R Z5678 u107 107),Z1943,Z1943⟩,⟨(R u57 Z3030 57),Z6878,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4233,(R (R Z7764 u28 28) u116 116),(R u71 Z369 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5050 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2202,(R (R Z5871 u117 117) u127 127),Z2202,Z2202⟩,⟨Z3415,Z7049,Z3415,Z3415⟩⟩,⟨⟨(R u109 Z641 109),(R Z4547 u102 102),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u91 Z1584 91),(R Z5224 u102 102),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2512 57),(R Z6410 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z7253 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7502 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4782 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1820,(R Z5587 u102 102),Z1820,Z1820⟩,⟨Z2836,(R Z6790 u16 16),Z2836,Z2836⟩⟩,⟨⟨Z269,(R Z4080 u102 102),(R Z7647 u28 28),Z269⟩,⟨Z1121,(R Z4926 u102 102),Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R (R Z5716 u102 102) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6896,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z436,Z4383,Z7819,Z436⟩,⟨(R u91 Z1376 91),(R (R Z5106 u84 84) u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2251,Z6038,Z2251,Z2251⟩,⟨Z3449,(R Z7078 u16 16),Z3449,Z3449⟩⟩,⟨⟨Z689,(R Z4587 u127 127),Z689,Z689⟩,⟨Z1649,(R Z5254 u117 117),Z1649,Z1649⟩,⟨(R Z2585 u58 58),Z6518,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3649,Z7283,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7548,(R u65 Z65 65)⟩,⟨Z971,(R (R Z4834 u76 76) u117 117),Z971,Z971⟩,⟨Z1836,Z5611,Z1836,Z1836⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6809,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4123 u84 84),Z7713,(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z4989,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5755 u107 107),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3317,Z6947,Z3317,Z3317⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4422,Z7836,(R (R Z490 u76 76) u90 90)⟩,⟨Z1459,(R Z5132 u84 84),Z1459,Z1459⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6130 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3512,Z7148,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z722 7),(R Z4690 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z5279 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,Z6610,Z2635,Z2635⟩,⟨Z3691,(R Z7355 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3993 u76 76),Z7584,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R (R Z4857 u76 76) u102 102),Z1046,Z1046⟩,⟨(R Z1867 u116 116),(R Z5648 u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2953 121),(R Z6843 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4176 u84 84) u117 117),(R (R Z7746 u28 28) u116 116),(R u71 Z333 71)⟩,⟨(R Z1205 u56 56),(R Z5012 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5805 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3357,(R Z6994 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z561,(R Z4480 u107 107),Z561,Z561⟩,⟨(R u126 Z1541 126),(R Z5155 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6270,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3550,Z7216,Z3550,Z3550⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4730 u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1740,(R Z5520 u127 127),Z1740,Z1740⟩,⟨Z2669,Z6713,Z2669,Z2669⟩,⟨Z3762,(R Z7427 u16 16),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R Z7479 u16 16),(R u65 Z19 65)⟩,⟨Z859,(R (R Z4763 u76 76) u84 84),Z859,Z859⟩,⟨Z1790,Z5549,Z1790,Z1790⟩,⟨Z2745,(R Z6762 u116 116),Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4042 u76 76),Z7623,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z4900 u76 76) u117 117) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1950 u46 46),Z5696,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6884,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4239 u117 117),Z7776,(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5059 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,(R Z5970 u16 16),Z2210,Z2210⟩,⟨Z3427,Z7061,Z3427,Z3427⟩⟩,⟨⟨Z657,(R (R Z4551 u102 102) u127 127),Z657,Z657⟩,⟨(R Z1603 u127 127),Z5230,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2542 121),Z6430,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,Z7267,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R Z7512 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4816 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1824,Z5593,Z1824,Z1824⟩,⟨(R Z2849 u56 56),Z6795,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z287,(R Z4087 u107 107),Z7668,Z287⟩,⟨Z1126,Z4932,Z1126,Z1126⟩,⟨(R u71 Z2016 71),(R (R Z5723 u102 102) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),Z6900,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z452 26),Z4399,Z7823,(R u26 Z452 26)⟩,⟨(R u91 Z1381 91),(R Z5113 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2255 48),(R Z6062 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3455,Z7089,Z3455,Z3455⟩⟩,⟨⟨Z693,(R Z4614 u107 107),Z693,Z693⟩,⟨(R Z1657 u128 128),(R (R Z5259 u102 102) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2607 u116 116),(R Z6542 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3661,(R Z7288 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,Z7553,(R u65 Z69 65)⟩,⟨Z977,(R Z4839 u76 76),Z977,Z977⟩,⟨Z1842,(R Z5616 u127 127),Z1842,Z1842⟩,⟨(R u57 Z2940 57),(R Z6816 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),Z7719,(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z4993 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R (R Z5760 u107 107) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3322,Z6955,Z3322,Z3322⟩⟩,⟨⟨Z497,Z4432,(R Z7844 u116 116),Z497⟩,⟨(R Z1471 u30 30),(R (R Z5137 u84 84) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 Z2322 109),Z6155,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3522,(R Z7156 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z736 71),(R Z4695 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1713,Z5298,Z1713,Z1713⟩,⟨Z2655,Z6630,Z2655,Z2655⟩,⟨Z3710,Z7388,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z159,(R Z3998 u76 76),(R Z7589 u28 28),Z159⟩,⟨Z1070,(R Z4863 u76 76),Z1070,Z1070⟩,⟨Z1871,(R Z5657 u102 102),Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z6854 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4187 u84 84) u127 127),(R Z7751 u28 28),(R u7 Z338 7)⟩,⟨Z1210,Z5019,Z1210,Z1210⟩,⟨Z2171,(R (R Z5810 u107 107) u127 127),Z2171,Z2171⟩,⟨Z3375,Z7016,Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4510 u127 127),Z599,Z599⟩,⟨Z1553,(R (R Z5163 u84 84) u107 107),Z1553,Z1553⟩,⟨(R u48 Z2407 48),(R Z6314 u16 16),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3568,Z7224,Z3568,Z3568⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4734 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1753,Z5526,Z1753,Z1753⟩,⟨Z2676,Z6724,Z2676,Z2676⟩,⟨Z3776,(R (R Z7446 u16 16) u28 28),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R Z7454 u16 16),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R Z4741 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1761 u102 102),(R Z5532 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2687 u56 56),(R Z6738 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z164,(R (R Z4006 u76 76) u102 102),(R Z7594 u28 28),Z164⟩,⟨Z1076,(R (R Z4871 u76 76) u107 107),Z1076,Z1076⟩,⟨Z1925,(R Z5663 u107 107),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6865,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4206,(R (R Z7757 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),(R (R Z5028 u107 107) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2185,(R Z5856 u127 127),Z2185,Z2185⟩,⟨Z3384,(R Z7025 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4519 u102 102) u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1563,(R (R Z5182 u84 84) u127 127),Z1563,Z1563⟩,⟨(R u48 Z2459 48),(R Z6338 u16 16),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3593,Z7234,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,Z7490,(R u65 Z25 65)⟩,⟨(R u26 Z879 26),(R Z4771 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1813 u107 107),Z5575,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2789 62),(R Z6782 u16 16),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4055,Z7629,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R (R Z4910 u84 84) u102 102),Z1107,Z1107⟩,⟨(R u7 Z1987 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6889,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4251 u127 127),Z7798,(R u65 Z421 65)⟩,⟨(R u91 Z1368 91),(R Z5067 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2244,Z5994,Z2244,Z2244⟩,⟨Z3437,(R Z7070 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4570,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5241,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6462,Z2570,Z2570⟩,⟨Z3633,(R Z7276 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7518,(R u1 Z41 1)⟩,⟨Z940,(R Z4824 u76 76),Z940,Z940⟩,⟨Z1829,(R (R Z5599 u102 102) u107 107),Z1829,Z1829⟩,⟨(R u120 Z2907 120),Z6801,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4104,Z7678,(R Z298 u102 102)⟩,⟨(R u7 Z1135 7),Z4973,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R (R Z5742 u102 102) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),(R Z6915 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4408 u117 117),(R Z7828 u116 116),(R u26 Z459 26)⟩,⟨(R u91 Z1390 91),(R Z5121 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u48 Z2260 48),Z6098,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3500,Z7113,Z3500,Z3500⟩⟩,⟨⟨Z702,Z4676,Z702,Z702⟩,⟨(R u1 Z1672 1),(R (R Z5267 u102 102) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6558 u28 28),Z2613,Z2613⟩,⟨Z3672,(R Z7300 u16 16),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3974 u76 76),(R Z7562 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R Z4847 u76 76),Z989,Z989⟩,⟨Z1851,(R (R Z5624 u107 107) u127 127),Z1851,Z1851⟩,⟨(R u57 Z2945 57),(R Z6829 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4150 u84 84),Z7729,(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5002 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5781,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3333,(R Z6972 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z518 u27 27),Z4448,(R Z7851 u116 116),(R Z518 u27 27)⟩,⟨(R Z1496 u125 125),(R (R (R Z5144 u84 84) u102 102) u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2336 109),(R Z6194 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3530,(R Z7198 u16 16),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z746 71),(R Z4707 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R Z5306 u127 127),Z1726,Z1726⟩,⟨(R Z2660 u116 116),Z6654,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3719,(R (R Z7409 u16 16) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R Z7468 u16 16),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z4750 u76 76) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R (R Z5538 u102 102) u117 117),Z1765,Z1765⟩,⟨(R Z2692 u56 56),Z6743,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4014 u76 76) u107 107),Z7613,(R (R Z188 u76 76) u84 84)⟩,⟨Z1088,(R Z4889 u76 76),Z1088,Z1088⟩,⟨Z1936,(R Z5674 u107 107),Z1936,Z1936⟩,⟨(R u57 Z3020 57),Z6874,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4220 u107 107),(R (R Z7761 u28 28) u116 116),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5046 u127 127),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2194,(R Z5864 u117 117),Z2194,Z2194⟩,⟨Z3390,(R Z7038 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4537 u102 102) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1579 u27 27),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),Z6386,(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3609,Z7244,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R Z7499 u116 116),(R u65 Z29 65)⟩,⟨Z897,(R (R Z4775 u76 76) u107 107),Z897,Z897⟩,⟨(R Z1817 u107 107),(R Z5582 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6786 u16 16),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z265,Z4075,Z7639,Z265⟩,⟨Z1114,(R (R Z4917 u84 84) u117 117),Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R Z5712 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3121 u116 116),Z6893,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4376,(R Z7813 u116 116),(R u65 Z428 65)⟩,⟨(R u91 Z1373 91),(R Z5103 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u48 Z2248 48),(R Z6022 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3445,(R Z7074 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z683,Z4583,Z683,Z683⟩,⟨Z1643,Z5248,Z1643,Z1643⟩,⟨(R Z2581 u58 58),Z6502,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3644,Z7280,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R Z7526 u28 28),(R u65 Z62 65)⟩,⟨(R u91 Z958 91),(R Z4828 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1833,(R Z5606 u102 102),Z1833,Z1833⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6806,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4116,(R (R Z7695 u28 28) u116 116),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z4981,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),(R (R Z5748 u102 102) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3233 u64 64),(R Z6939 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4418 u127 127),Z7833,(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1427 91),(R (R Z5127 u84 84) u102 102),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2282,Z6114,Z2282,Z2282⟩,⟨Z3506,(R (R Z7135 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),Z4685,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5273 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2625,Z6590,Z2625,Z2625⟩,⟨Z3679,Z7314,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3980 u76 76) u84 84),(R Z7576 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,(R (R Z4853 u76 76) u102 102),Z1030,Z1030⟩,⟨Z1859,(R Z5642 u127 127),Z1859,Z1859⟩,⟨(R u121 Z2949 121),Z6836,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4167 u84 84),(R Z7742 u28 28),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5008 u102 102) u117 117),Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5788 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3352,Z6986,Z3352,Z3352⟩⟩,⟨⟨Z548,Z4464,Z548,Z548⟩,⟨(R u126 Z1530 126),(R Z5151 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6246,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3545,Z7209,Z3545,Z3545⟩⟩,⟨⟨Z787,(R Z4716 u117 117),Z787,Z787⟩,⟨Z1735,Z5511,Z1735,Z1735⟩,⟨(R Z2664 u116 116),Z6690,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3758,(R Z7417 u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R Z7473 u16 16),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z4758 u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,Z5545,Z1787,Z1787⟩,⟨Z2741,Z6757,Z2741,Z2741⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4030 u76 76),Z7618,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1097 u30 30),(R Z4896 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1945 u46 46),(R (R Z5679 u107 107) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3032 57),(R Z6879 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4235,(R Z7765 u28 28),(R u71 Z370 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5052 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2204,Z5883,Z2204,Z2204⟩,⟨Z3422,Z7050,Z3422,Z3422⟩⟩,⟨⟨(R u109 Z644 109),(R Z4548 u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u91 Z1585 91),Z5225,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2518 57),(R Z6411 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7254 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,Z7503,(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R Z4813 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1821,Z5588,Z1821,Z1821⟩,⟨Z2837,(R (R Z6791 u16 16) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z270,Z4083,(R Z7648 u28 28),Z270⟩,⟨Z1123,Z4927,Z1123,Z1123⟩,⟨(R u71 Z2010 71),(R (R Z5719 u102 102) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6897,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z440,Z4384,Z7820,Z440⟩,⟨(R u91 Z1377 91),(R Z5109 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2252,(R Z6043 u16 16),Z2252,Z2252⟩,⟨Z3451,(R Z7079 u16 16),Z3451,Z3451⟩⟩,⟨⟨Z690,(R Z4598 u107 107),Z690,Z690⟩,⟨(R Z1654 u128 128),Z5256,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2586 u58 58),Z6522,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3651,(R Z7285 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7549,(R u65 Z66 65)⟩,⟨Z973,(R Z4836 u76 76),Z973,Z973⟩,⟨Z1837,Z5612,Z1837,Z1837⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6811,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4124 u84 84),Z7714,(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z4990 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5756 u107 107),Z2083,Z2083⟩,⟨Z3318,Z6948,Z3318,Z3318⟩⟩,⟨⟨(R Z491 u90 90),Z4423,Z7837,(R Z491 u90 90)⟩,⟨Z1461,(R Z5133 u84 84),Z1461,Z1461⟩,⟨(R (R Z2292 u76 76) u107 107),Z6134,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3517,(R Z7150 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R Z4691 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R Z5281 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,Z6614,Z2637,Z2637⟩,⟨Z3696,(R (R Z7360 u28 28) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R Z3994 u76 76),Z7585,Z141⟩,⟨Z1049,(R (R (R Z4858 u76 76) u102 102) u127 127),Z1049,Z1049⟩,⟨(R Z1868 u116 116),(R (R Z5649 u117 117) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2955 121),(R Z6844 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4182 u84 84),(R Z7748 u28 28),Z334⟩,⟨(R Z1206 u56 56),Z5015,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5806 u107 107) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3359,(R Z6996 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4490,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u126 Z1542 126),(R (R Z5156 u84 84) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6294 u16 16),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3563,(R Z7217 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4731 u127 127),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1741,(R Z5521 u102 102),Z1741,Z1741⟩,⟨Z2670,Z6714,Z2670,Z2670⟩,⟨Z3763,(R Z7428 u16 16),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,(R (R Z7481 u16 16) u116 116),(R u65 Z20 65)⟩,⟨Z864,(R (R (R Z4764 u76 76) u84 84) u117 117),Z864,Z864⟩,⟨Z1791,(R Z5553 u107 107),Z1791,Z1791⟩,⟨Z2772,(R Z6764 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4044 u76 76),(R Z7625 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z4903 u76 76) u127 127),Z1103,Z1103⟩,⟨Z1977,(R Z5697 u127 127),Z1977,Z1977⟩,⟨Z3071,Z6885,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R Z4240 u117 117),Z7777,(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5060 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2212,Z5974,Z2212,Z2212⟩,⟨Z3428,Z7062,Z3428,Z3428⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4554 u107 107),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1606,(R Z5231 u117 117),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6434,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,Z7272,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,Z7513,(R u1 Z37 1)⟩,⟨Z917,(R (R Z4817 u76 76) u107 107),Z917,Z917⟩,⟨Z1825,(R Z5594 u117 117),Z1825,Z1825⟩,⟨(R Z2850 u56 56),(R Z6796 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z294,(R Z4088 u107 107),Z7669,Z294⟩,⟨Z1127,(R Z4933 u117 117),Z1127,Z1127⟩,⟨(R u71 Z2018 71),(R (R (R Z5724 u102 102) u107 107) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),Z6904,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z453,Z4400,Z7824,Z453⟩,⟨(R u91 Z1384 91),(R Z5115 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2256,Z6074,Z2256,Z2256⟩,⟨Z3456,Z7090,Z3456,Z3456⟩⟩,⟨⟨Z696,(R Z4616 u107 107),Z696,Z696⟩,⟨(R Z1658 u128 128),(R Z5262 u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2608 u116 116),(R Z6546 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3663,Z7289,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,Z7554,(R u65 Z70 65)⟩,⟨Z980,(R (R Z4840 u76 76) u107 107),Z980,Z980⟩,⟨Z1845,(R Z5619 u107 107),Z1845,Z1845⟩,⟨(R u57 Z2941 57),Z6817,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4140 u84 84),Z7722,(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z4996,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5774,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3323,(R Z6957 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z500,(R Z4434 u107 107),Z7845,Z500⟩,⟨(R Z1472 u30 30),(R (R Z5138 u84 84) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u109 Z2323 109),Z6158,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3524,(R Z7165 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z739 71),Z4702,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1714,(R Z5299 u117 117),Z1714,Z1714⟩,⟨Z2656,Z6634,Z2656,Z2656⟩,⟨Z3712,(R Z7398 u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z160,(R Z3999 u76 76),(R Z7590 u28 28),Z160⟩,⟨(R Z1072 u117 117),(R (R Z4864 u76 76) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1893 u45 45),(R Z5658 u102 102),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2962 121),Z6856,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4188 u84 84) u127 127),(R (R Z7752 u28 28) u116 116),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),(R Z5020 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,(R (R Z5812 u107 107) u117 117),Z2173,Z2173⟩,⟨Z3376,Z7018,Z3376,Z3376⟩⟩,⟨⟨Z602,(R Z4511 u127 127),Z602,Z602⟩,⟨Z1555,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1555,Z1555⟩,⟨(R u48 Z2408 48),(R Z6318 u16 16),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3569,Z7226,Z3569,Z3569⟩⟩,⟨⟨Z811,(R Z4737 u76 76),Z811,Z811⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨Z2680,Z6732,Z2680,Z2680⟩,⟨Z3778,(R (R Z7447 u16 16) u28 28),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R Z7461 u16 16),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z4745 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1762,(R (R Z5533 u102 102) u107 107),Z1762,Z1762⟩,⟨(R Z2689 u56 56),Z6739,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z165,(R (R Z4008 u76 76) u102 102),(R (R Z7595 u28 28) u116 116),Z165⟩,⟨Z1077,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1077,Z1077⟩,⟨Z1928,Z5666,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6866,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4211 u102 102),(R Z7758 u28 28),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),Z5042,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2186,(R Z5858 u117 117),Z2186,Z2186⟩,⟨Z3385,Z7031,Z3385,Z3385⟩⟩,⟨⟨Z626,(R Z4531 u102 102),Z626,Z626⟩,⟨Z1569,(R Z5185 u84 84),Z1569,Z1569⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R Z6342 u16 16) u116 116),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3594,Z7241,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R Z7491 u28 28),(R u65 Z26 65)⟩,⟨(R u26 Z882 26),(R Z4772 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1814,(R Z5576 u127 127),Z1814,Z1814⟩,⟨(R u62 Z2790 62),(R (R Z6783 u16 16) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4067,(R Z7630 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z4911 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5707 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,Z6890,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z422 65),(R Z4252 u127 127),(R Z7801 u116 116),(R u65 Z422 65)⟩,⟨(R u91 Z1369 91),(R (R Z5069 u84 84) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2245,Z5998,Z2245,Z2245⟩,⟨Z3439,(R Z7071 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z679,(R Z4575 u117 117),Z679,Z679⟩,⟨Z1637,(R Z5243 u117 117),Z1637,Z1637⟩,⟨Z2572,Z6466,Z2572,Z2572⟩,⟨Z3635,Z7277,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,Z7519,(R u1 Z42 1)⟩,⟨(R Z941 u27 27),(R (R Z4825 u76 76) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1830,(R Z5602 u102 102),Z1830,Z1830⟩,⟨(R u120 Z2908 120),Z6803,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4107 u117 117),(R Z7690 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z4975 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R (R Z5743 u102 102) u117 117),Z2030,Z2030⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z6932 u16 16),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z462,Z4414,(R Z7830 u116 116),Z462⟩,⟨(R u91 Z1391 91),(R (R Z5123 u84 84) u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u48 Z2261 48),Z6102,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3501,Z7114,Z3501,Z3501⟩⟩,⟨⟨Z703,(R Z4677 u117 117),Z703,Z703⟩,⟨(R u65 Z1689 65),(R Z5268 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R (R Z6562 u28 28) u116 116),Z2619,Z2619⟩,⟨Z3674,(R Z7303 u16 16),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3975 u76 76),(R Z7564 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z991 u28 28),(R (R Z4848 u76 76) u127 127),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1853,Z5638,Z1853,Z1853⟩,⟨(R u57 Z2946 57),Z6830,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4151 u84 84),(R Z7732 u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5003 u102 102) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z5782 u127 127),Z2136,Z2136⟩,⟨Z3337,Z6978,Z3337,Z3337⟩⟩,⟨⟨(R Z519 u27 27),Z4452,(R Z7852 u116 116),(R Z519 u27 27)⟩,⟨(R Z1497 u125 125),(R (R Z5146 u84 84) u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2339 109),Z6202,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3531,(R Z7199 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R Z4708 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z5308 u117 117),Z1729,Z1729⟩,⟨(R Z2661 u116 116),Z6670,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3725,(R Z7412 u16 16),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,(R Z7469 u16 16),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z4754 u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z5540 u102 102),Z1773,Z1773⟩,⟨Z2729,Z6744,Z2729,Z2729⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4016 u76 76) u107 107),Z7615,(R Z189 u76 76)⟩,⟨Z1089,(R (R Z4890 u76 76) u117 117),Z1089,Z1089⟩,⟨Z1937,(R Z5675 u107 107),Z1937,Z1937⟩,⟨(R u57 Z3021 57),Z6875,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4231,(R Z7762 u28 28),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5047 u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2196,(R (R Z5865 u117 117) u127 127),Z2196,Z2196⟩,⟨Z3412,(R Z7043 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4539 u102 102) u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u91 Z1580 91),(R (R Z5192 u84 84) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2507,(R Z6394 u116 116),Z2507,Z2507⟩,⟨Z3610,Z7245,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7500,(R u65 Z30 65)⟩,⟨Z909,(R Z4778 u76 76),Z909,Z909⟩,⟨Z1818,(R (R Z5583 u117 117) u127 127),Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z6788 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z267,Z4076,(R Z7641 u116 116),Z267⟩,⟨Z1118,(R Z4919 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R (R Z5713 u102 102) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6894,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4379 u102 102),(R Z7815 u116 116),(R u65 Z430 65)⟩,⟨(R u91 Z1374 91),(R (R Z5104 u84 84) u102 102),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u48 Z2249 48),Z6030,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3446,(R Z7075 u16 16),Z3446,Z3446⟩⟩,⟨⟨Z684,Z4584,Z684,Z684⟩,⟨Z1644,(R Z5249 u107 107),Z1644,Z1644⟩,⟨(R Z2582 u58 58),Z6506,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3645,(R Z7281 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R (R Z7529 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R u91 Z961 91),(R (R Z4829 u76 76) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1834,(R (R Z5607 u102 102) u127 127),Z1834,Z1834⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6807,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4118 u127 127),(R Z7703 u116 116),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R Z4982 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2062 120),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3234 u64 64),(R Z6940 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4419 u127 127),Z7834,(R Z488 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5128 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6115,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3508,Z7146,Z3508,Z3508⟩⟩,⟨⟨(R u7 Z719 7),Z4687,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z6594 u116 116),Z2632,Z2632⟩,⟨Z3689,(R Z7322 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3982 u76 76),(R Z7578 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z4854 u76 76) u102 102),Z1032,Z1032⟩,⟨Z1862,Z5645,Z1862,Z1862⟩,⟨(R u121 Z2951 121),(R Z6837 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4168 u84 84),(R Z7743 u28 28),(R u71 Z331 71)⟩,⟨Z1193,(R Z5010 u102 102),Z1193,Z1193⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5802 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3353,Z6988,Z3353,Z3353⟩⟩,⟨⟨Z550,(R Z4466 u127 127),Z550,Z550⟩,⟨(R u126 Z1535 126),(R Z5152 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6254 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3546,Z7210,Z3546,Z3546⟩⟩,⟨⟨Z798,(R (R Z4719 u117 117) u127 127),Z798,Z798⟩,⟨Z1736,Z5515,Z1736,Z1736⟩,⟨Z2665,(R Z6694 u116 116),Z2665,Z2665⟩,⟨Z3759,(R Z7420 u16 16),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R Z7474 u16 16),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5546,Z1788,Z1788⟩,⟨Z2743,Z6759,Z2743,Z2743⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4032 u76 76),(R Z7621 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z4897 u76 76) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1948 u46 46),Z5693,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z3046 121),(R Z6881 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z386,Z4236,(R (R Z7766 u28 28) u116 116),Z386⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5053 u117 117) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,Z5954,Z2207,Z2207⟩,⟨Z3424,(R Z7053 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z646,(R (R Z4549 u102 102) u127 127),Z646,Z646⟩,⟨(R u91 Z1590 91),(R Z5226 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2535 121),Z6418,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R (R Z7255 u28 28) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7508,(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4814 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,(R Z5589 u107 107),Z1822,Z1822⟩,⟨Z2840,Z6793,Z2840,Z2840⟩⟩,⟨⟨Z284,Z4084,(R (R Z7650 u28 28) u116 116),Z284⟩,⟨Z1124,(R Z4928 u107 107),Z1124,Z1124⟩,⟨(R u71 Z2012 71),(R (R Z5720 u102 102) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3181 62),Z6898,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4386 u107 107),(R Z7821 u116 116),(R u26 Z443 26)⟩,⟨(R u91 Z1378 91),(R Z5110 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u48 Z2253 48),Z6054,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3452,(R (R Z7080 u16 16) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z691,(R Z4603 u107 107),Z691,Z691⟩,⟨(R Z1655 u128 128),(R Z5257 u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2596,(R Z6526 u116 116),Z2596,Z2596⟩,⟨Z3656,Z7286,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7551,(R u65 Z67 65)⟩,⟨Z974,(R (R Z4837 u76 76) u127 127),Z974,Z974⟩,⟨Z1838,(R Z5613 u117 117),Z1838,Z1838⟩,⟨(R u57 Z2938 57),Z6813,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4135 u84 84),(R Z7716 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z4991 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R (R Z5757 u107 107) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z6949 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4427 u102 102),Z7839,(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R (R Z5134 u84 84) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6142,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3519,Z7153,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R Z4692 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5283 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6618,Z2651,Z2651⟩,⟨Z3707,Z7377,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z155,(R Z3995 u76 76),(R Z7586 u116 116),Z155⟩,⟨Z1051,(R (R Z4859 u76 76) u107 107),Z1051,Z1051⟩,⟨(R Z1869 u116 116),(R Z5652 u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2956 121),(R Z6845 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4184 u84 84),(R Z7749 u28 28),(R u7 Z335 7)⟩,⟨(R Z1207 u56 56),Z5016,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2164,(R (R Z5807 u107 107) u117 117),Z2164,Z2164⟩,⟨Z3372,(R Z6997 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4499 u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u126 Z1546 126),(R (R Z5159 u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),(R Z6306 u16 16),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,Z7222,Z3564,Z3564⟩⟩,⟨⟨(R Z808 u112 112),(R Z4732 u127 127),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1746,Z5522,Z1746,Z1746⟩,⟨Z2674,(R Z6716 u16 16),Z2674,Z2674⟩,⟨Z3764,(R Z7437 u16 16),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R Z7483 u16 16),(R u65 Z21 65)⟩,⟨(R u26 Z873 26),(R (R Z4766 u76 76) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1792,(R (R Z5555 u107 107) u117 117),Z1792,Z1792⟩,⟨(R u62 Z2777 62),Z6765,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4046 u76 76) u127 127),Z7626,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R Z4904 u84 84),Z1104,Z1104⟩,⟨(R u7 Z1981 7),Z5700,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6886 u16 16),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R Z7780 u116 116),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5061 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,Z5982,Z2213,Z2213⟩,⟨Z3430,Z7063,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4556 u107 107),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5233,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6442 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,Z7273,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z7515,(R u1 Z38 1)⟩,⟨Z921,(R Z4820 u76 76),Z921,Z921⟩,⟨Z1826,Z5596,Z1826,Z1826⟩,⟨(R u120 Z2857 120),Z6797,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4099,Z7672,(R Z295 u102 102)⟩,⟨Z1128,Z4935,Z1128,Z1128⟩,⟨(R u71 Z2019 71),(R Z5738 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),Z6910,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u26 Z454 26),Z4403,(R Z7825 u116 116),(R u26 Z454 26)⟩,⟨(R u91 Z1386 91),(R (R Z5116 u84 84) u102 102),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2257,Z6078,Z2257,Z2257⟩,⟨Z3458,Z7091,Z3458,Z3458⟩⟩,⟨⟨Z699,(R (R Z4618 u107 107) u127 127),Z699,Z699⟩,⟨Z1659,(R Z5263 u102 102),Z1659,Z1659⟩,⟨(R Z2610 u116 116),(R Z6550 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3665,(R Z7292 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3931 u102 102),Z7557,(R u65 Z71 65)⟩,⟨Z982,(R Z4843 u76 76),Z982,Z982⟩,⟨Z1846,(R Z5620 u107 107),Z1846,Z1846⟩,⟨(R u57 Z2942 57),Z6820,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4142 u84 84),(R Z7725 u116 116),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z4997,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5775 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,(R Z6961 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z514 u27 27),(R Z4435 u107 107),(R Z7846 u116 116),(R Z514 u27 27)⟩,⟨Z1475,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1475,Z1475⟩,⟨(R u109 Z2330 109),(R Z6162 u116 116),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3525,Z7167,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z740 71),Z4703,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1720,Z5301,Z1720,Z1720⟩,⟨Z2657,Z6638,Z2657,Z2657⟩,⟨Z3713,(R Z7399 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z161,(R Z4000 u76 76),(R Z7591 u28 28),Z161⟩,⟨(R Z1073 u117 117),(R Z4866 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1894,(R (R Z5659 u102 102) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z6858,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4199,(R Z7753 u28 28),(R u7 Z341 7)⟩,⟨(R u120 Z1217 120),(R Z5023 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2175,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2175,Z2175⟩,⟨Z3378,(R Z7020 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z620,(R Z4515 u102 102),Z620,Z620⟩,⟨Z1556,(R Z5178 u84 84),Z1556,Z1556⟩,⟨(R u48 Z2409 48),(R Z6326 u16 16),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3570,Z7231,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),(R Z4738 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5528 u117 117),Z1758,Z1758⟩,⟨Z2681,(R Z6733 u16 16),Z2681,Z2681⟩,⟨Z3780,(R (R Z7449 u16 16) u28 28),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R Z7463 u16 16),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z4747 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u102 102),(R Z5536 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2690,Z6741,Z2690,Z2690⟩⟩,⟨⟨Z166,(R Z4010 u76 76),(R Z7596 u28 28),Z166⟩,⟨Z1079,(R (R Z4874 u76 76) u107 107),Z1079,Z1079⟩,⟨Z1931,Z5667,Z1931,Z1931⟩,⟨Z3018,(R Z6867 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),(R Z4212 u102 102),(R Z7759 u28 28),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R Z5043 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,(R (R Z5859 u117 117) u127 127),Z2187,Z2187⟩,⟨Z3386,(R Z7032 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u109 Z629 109),(R Z4532 u102 102),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1574 u27 27),(R (R Z5186 u84 84) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),Z6358,(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3595,Z7242,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,Z7492,(R u65 Z27 65)⟩,⟨(R u26 Z884 26),(R (R Z4773 u76 76) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1815 u107 107),(R Z5577 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2792 62),(R Z6784 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4068,(R Z7632 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R (R Z4912 u84 84) u107 107),Z1109,Z1109⟩,⟨(R u7 Z1992 7),(R (R Z5708 u102 102) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6891 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4371,Z7803,(R u65 Z424 65)⟩,⟨(R u91 Z1370 91),(R Z5071 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2246,Z6010,Z2246,Z2246⟩,⟨Z3441,(R (R Z7072 u16 16) u28 28),Z3441,Z3441⟩⟩,⟨⟨Z680,(R Z4576 u117 117),Z680,Z680⟩,⟨Z1638,Z5245,Z1638,Z1638⟩,⟨Z2573,(R Z6486 u116 116),Z2573,Z2573⟩,⟨Z3641,Z7278,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7520 u116 116),(R u1 Z44 1)⟩,⟨(R Z942 u27 27),(R Z4826 u76 76),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1831,(R Z5603 u102 102),Z1831,Z1831⟩,⟨(R u120 Z2914 120),(R Z6804 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4114,(R Z7691 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z4977,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2032 48),(R Z5745 u102 102),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3231,(R Z6933 u16 16),Z3231,Z3231⟩⟩,⟨⟨Z473,Z4415,Z7831,Z473⟩,⟨(R u91 Z1392 91),(R Z5125 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2262,(R Z6110 u16 16),Z2262,Z2262⟩,⟨Z3503,Z7124,Z3503,Z3503⟩⟩,⟨⟨Z704,(R Z4678 u117 117),Z704,Z704⟩,⟨(R u65 Z1692 65),Z5271,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6570,Z2620,Z2620⟩,⟨Z3675,Z7308,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3976 u76 76),(R Z7566 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z4849 u76 76) u102 102),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1855,(R Z5639 u117 117),Z1855,Z1855⟩,⟨(R u57 Z2947 57),Z6832,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4152 u84 84),(R Z7737 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5006 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R Z5784 u117 117),Z2145,Z2145⟩,⟨Z3341,(R Z6980 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z531 91),(R Z4455 u117 117),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1498 u125 125),(R (R (R Z5147 u84 84) u102 102) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6214,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3533,Z7204,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z749 71),(R Z4714 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,(R (R Z5309 u117 117) u127 127),Z1732,Z1732⟩,⟨(R Z2662 u116 116),Z6674,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3732,(R (R Z7413 u16 16) u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R Z7471 u16 16),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z4756 u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,(R (R Z5541 u102 102) u127 127),Z1779,Z1779⟩,⟨Z2735,(R Z6746 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R Z190 u84 84),(R Z4027 u76 76),(R Z7616 u116 116),(R Z190 u84 84)⟩,⟨Z1092,(R Z4892 u76 76),Z1092,Z1092⟩,⟨Z1940,(R (R Z5676 u107 107) u117 117),Z1940,Z1940⟩,⟨(R u57 Z3029 57),(R Z6876 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4232,(R Z7763 u28 28),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5049,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2198,(R Z5868 u127 127),Z2198,Z2198⟩,⟨Z3413,Z7048,Z3413,Z3413⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4540 u102 102) u117 117),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1581,Z5223,Z1581,Z1581⟩,⟨(R u57 Z2509 57),Z6406,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7246 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7501,(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4780 u76 76) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,(R Z5586 u127 127),Z1819,Z1819⟩,⟨Z2825,(R Z6789 u16 16),Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4079 u102 102),(R Z7645 u28 28),Z268⟩,⟨Z1119,(R (R Z4920 u84 84) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R Z5715 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6895,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4380 u102 102),Z7818,(R u65 Z431 65)⟩,⟨(R u91 Z1375 91),(R Z5105 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2250,Z6031,Z2250,Z2250⟩,⟨Z3447,(R Z7076 u16 16),Z3447,Z3447⟩⟩,⟨⟨Z687,(R Z4586 u127 127),Z687,Z687⟩,⟨Z1646,Z5252,Z1646,Z1646⟩,⟨(R Z2584 u58 58),Z6510,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3647,Z7282,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R Z7537 u116 116),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4832 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,(R Z5608 u107 107),Z1835,Z1835⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6808 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4119 u127 127),Z7712,(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z4987 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2075 120),(R (R Z5752 u102 102) u127 127),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3235 u64 64),(R Z6942 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4420 u127 127),(R Z7835 u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5129 u84 84) u107 107),Z1447,Z1447⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6126,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3509,Z7147,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z720 7),Z4688,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5276 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6602,Z2634,Z2634⟩,⟨Z3690,Z7326,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3983 u76 76),Z7583,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R (R Z4855 u76 76) u102 102) u117 117),Z1044,Z1044⟩,⟨(R Z1865 u116 116),(R Z5646 u127 127),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2952 121),(R Z6841 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4172 u84 84),(R Z7744 u28 28),(R u71 Z332 71)⟩,⟨Z1203,(R (R Z5011 u102 102) u127 127),Z1203,Z1203⟩,⟨(R Z2160 u58 58),(R (R Z5803 u107 107) u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3355,(R Z6990 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z555,(R Z4478 u107 107),Z555,Z555⟩,⟨(R u126 Z1536 126),(R (R Z5153 u84 84) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6262,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3547,Z7211,Z3547,Z3547⟩⟩,⟨⟨(R Z805 u76 76),(R Z4729 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1738,Z5519,Z1738,Z1738⟩,⟨Z2668,(R Z6702 u116 116),Z2668,Z2668⟩,⟨Z3760,(R (R Z7421 u16 16) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R Z7475 u16 16),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z4762 u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,(R Z5547 u117 117),Z1789,Z1789⟩,⟨Z2744,Z6761,Z2744,Z2744⟩⟩,⟨⟨Z194,(R (R Z4035 u76 76) u117 117),Z7622,Z194⟩,⟨(R Z1101 u30 30),(R (R Z4899 u76 76) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1949 u46 46),(R Z5694 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6883 u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z387,(R Z4237 u117 117),(R (R Z7768 u28 28) u116 116),Z387⟩,⟨(R u121 Z1279 121),(R Z5056 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,Z5966,Z2209,Z2209⟩,⟨Z3425,Z7059,Z3425,Z3425⟩⟩,⟨⟨Z652,(R (R Z4550 u102 102) u127 127),Z652,Z652⟩,⟨(R u91 Z1591 91),Z5229,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2541 121),Z6422,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z7266,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7510 u116 116),Z35⟩,⟨(R Z915 u90 90),(R (R Z4815 u76 76) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1823,Z5592,Z1823,Z1823⟩,⟨(R Z2848 u56 56),Z6794,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z285,(R Z4086 u107 107),Z7667,Z285⟩,⟨Z1125,Z4931,Z1125,Z1125⟩,⟨(R u71 Z2013 71),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6899 u116 116),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4388 u107 107),Z7822,(R u26 Z446 26)⟩,⟨(R u91 Z1379 91),(R (R Z5111 u84 84) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u48 Z2254 48),Z6058,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3454,(R Z7081 u16 16),Z3454,Z3454⟩⟩,⟨⟨Z692,(R (R Z4607 u107 107) u117 117),Z692,Z692⟩,⟨(R Z1656 u128 128),(R Z5258 u102 102),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2605,(R Z6538 u28 28),Z2605,Z2605⟩,⟨Z3658,Z7287,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7552,(R u65 Z68 65)⟩,⟨Z976,(R (R Z4838 u76 76) u102 102),Z976,Z976⟩,⟨Z1839,Z5615,Z1839,Z1839⟩,⟨(R u57 Z2939 57),Z6815,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4136 u84 84),Z7717,(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z4992,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R Z5759 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩,⟨⟨Z493,Z4431,(R Z7842 u116 116),Z493⟩,⟨(R Z1470 u30 30),(R Z5136 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6154,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3521,Z7155,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z733 71),(R Z4694 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R (R Z5284 u107 107) u127 127),Z1712,Z1712⟩,⟨Z2652,(R Z6622 u116 116),Z2652,Z2652⟩,⟨Z3708,Z7378,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z158,(R Z3996 u76 76),(R Z7588 u28 28),Z158⟩,⟨Z1054,(R Z4862 u76 76),Z1054,Z1054⟩,⟨(R Z1870 u116 116),(R (R Z5654 u102 102) u107 107),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2957 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4186 u84 84) u127 127),(R Z7750 u28 28),(R u7 Z337 7)⟩,⟨(R Z1208 u56 56),(R Z5017 u117 117),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2166,(R Z5809 u107 107),Z2166,Z2166⟩,⟨Z3373,(R (R Z6999 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4506,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1547 u90 90),(R (R Z5160 u84 84) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2401,(R (R Z6310 u16 16) u28 28),Z2401,Z2401⟩,⟨Z3566,Z7223,Z3566,Z3566⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4733 u76 76) u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1752,(R Z5523 u107 107),Z1752,Z1752⟩,⟨Z2675,Z6722,Z2675,Z2675⟩,⟨Z3775,(R (R Z7442 u16 16) u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R Z7485 u16 16),(R u65 Z22 65)⟩,⟨(R u26 Z875 26),(R (R (R Z4767 u76 76) u84 84) u127 127),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1794,(R Z5557 u107 107),Z1794,Z1794⟩,⟨(R u62 Z2780 62),(R Z6779 u16 16),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4051 u84 84),Z7627,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z4908 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5701 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6887,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,Z7787,(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5062 u84 84) u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2242,Z5986,Z2242,Z2242⟩,⟨Z3433,(R Z7068 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4567,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5236 u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6446,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3620,Z7274,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7516,(R u1 Z39 1)⟩,⟨Z924,(R Z4821 u76 76),Z924,Z924⟩,⟨Z1827,(R Z5597 u127 127),Z1827,Z1827⟩,⟨(R u120 Z2858 120),Z6799,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4100,Z7674,(R Z296 u102 102)⟩,⟨Z1129,(R Z4936 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R (R Z5739 u102 102) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),Z6911,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u26 Z456 26),Z4404,Z7826,(R u26 Z456 26)⟩,⟨(R u91 Z1388 91),(R Z5117 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2258,Z6082,Z2258,Z2258⟩,⟨Z3491,(R Z7097 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z700,(R (R Z4619 u107 107) u127 127),Z700,Z700⟩,⟨(R u1 Z1663 1),(R (R Z5264 u102 102) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6554 u28 28),Z2611,Z2611⟩,⟨Z3666,(R Z7294 u16 16),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z87,Z3967,(R Z7559 u116 116),Z87⟩,⟨Z983,(R Z4844 u76 76),Z983,Z983⟩,⟨Z1848,(R (R Z5621 u107 107) u117 117),Z1848,Z1848⟩,⟨(R u57 Z2943 57),Z6822,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4146 u84 84) u102 102),Z7726,(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5000,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5777,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,Z6964,Z3326,Z3326⟩⟩,⟨⟨Z515,(R Z4436 u107 107),(R Z7848 u116 116),Z515⟩,⟨Z1487,(R (R Z5142 u84 84) u102 102),Z1487,Z1487⟩,⟨(R u109 Z2332 109),Z6166,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3527,(R (R Z7192 u16 16) u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z742 71),Z4704,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R Z5302 u127 127),Z1723,Z1723⟩,⟨Z2658,(R Z6646 u116 116),Z2658,Z2658⟩,⟨Z3715,(R Z7404 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z162,(R Z4002 u76 76),(R Z7592 u28 28),Z162⟩,⟨(R Z1074 u117 117),(R (R Z4867 u76 76) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1897 u45 45),(R Z5661 u102 102),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6861 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4200,(R Z7754 u28 28),(R u7 Z344 7)⟩,⟨Z1222,(R (R Z5025 u107 107) u117 117),Z1222,Z1222⟩,⟨Z2177,(R (R Z5816 u107 107) u127 127),Z2177,Z2177⟩,⟨Z3380,Z7021,Z3380,Z3380⟩⟩,⟨⟨(R Z621 u45 45),(R Z4516 u102 102),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1557,(R (R Z5179 u84 84) u117 117),Z1557,Z1557⟩,⟨(R u48 Z2411 48),(R Z6330 u16 16),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3589,Z7232,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R Z4739 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u102 102),Z5530,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2682,Z6735,Z2682,Z2682⟩,⟨Z3782,(R (R Z7450 u16 16) u28 28),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36424 ok36424)
