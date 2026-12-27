import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s18274 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116998269160849472) (lf 90117) (lf 90117)) (node (lf 11879620745) (lf 7674728330355460833316) (lf 11879620745) (lf 11879620745)) (lf 1843353) (lf 837753097467297816)) (node (node (lf 81000833945388945089052676) (lf 666607513789169672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1482805) (lf 66527500755045) (lf 1116976278525476888)) (node (node (lf 86321931657363) (lf 6051207673089068548108) (lf 86321931657363) (lf 86321931657363)) (lf 13356277955) (lf 16712122552) (lf 136347495530540)) (node (node (lf 10537353364) (lf 936831191234117654) (lf 10537353364) (lf 10537353364)) (lf 6375989323) (lf 3277151) (lf 6711476278))) (node (node (node (lf 1335443) (lf 136347495727176) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 7674728333653995716650) (lf 26941055131685) (lf 26941055131685)) (lf 69825498701903) (lf 9150395792063801491480)) (node (node (lf 1302673) (lf 882780298318970888) (lf 1302673) (lf 1302673)) (lf 106115288703129) (lf 16040878251) (lf 954848888547098652)) (node (node (lf 7822230218758660702340) (lf 1071933684510359564) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 14228693186) (lf 3211535) (lf 98963563135028)) (node (node (lf 12819095707) (lf 7305793441184017317910) (lf 12819095707) (lf 12819095707)) (lf 53331750412361) (lf 83571944226840) (lf 119853479051318))) (node (node (node (lf 13221568645) (lf 136347898544204) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 936859785516154954) (lf 7449468967) (lf 7449468967)) (lf 15101321425) (lf 9150422813661565763608)) (node (node (lf 5435957257) (lf 7674701293364533772296) (lf 5435957257) (lf 5435957257)) (lf 102816283967642) (lf 62129856913457) (lf 954848891365916700)) (node (node (lf 17593863946260) (lf 7305604288900155785236) (lf 17593863946260) (lf 17593863946260)) (lf 44535120453701) (lf 3178785) (lf 98963563282484)) (node (node (lf 2617548835) (lf 891797395594592282) (lf 2617548835) (lf 2617548835)) (lf 14698586323) (lf 1035933474257109003) (lf 102261292859450))) (node (node (node (lf 1122313) (lf 1117015860944076896) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681342992) (lf 891820485338775620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 61029942616103) (lf 1116976278525280280)) (node (node (lf 5570224147) (lf 5682263784414951669772) (lf 5570224147) (lf 5570224147)) (lf 105015844126878) (lf 1728691) (lf 1116991671687872556)) (node (node (lf 120407194837147) (lf 882786897804951572) (lf 120407194837147) (lf 120407194837147)) (lf 14698504387) (lf 3244337) (lf 9150620987438333214772)) (node (node (lf 98967120789636) (lf 936856480001851424) (lf 98967120789636) (lf 98967120789636)) (lf 1827015) (lf 126450683117579) (lf 105561572573248)))) (node (node (node (node (lf 155659) (lf 116554944118856) (lf 155659) (lf 155659)) (node (lf 101166882275492) (lf 936838889426518052) (lf 101166882275492) (lf 101166882275492)) (lf 136354475966616) (lf 1008889885857513496)) (node (node (lf 9664831620) (lf 8191020976244990836744) (lf 9664831620) (lf 9664831620)) (lf 101716973740197) (lf 66527500755017) (lf 83571340345368)) (node (node (lf 117110136283283) (lf 7305586270103599759372) (lf 117110136283283) (lf 117110136283283)) (lf 13624729795) (lf 3187075) (lf 1117012562409111596)) (node (node (lf 1302559) (lf 6272631657866327261206) (lf 1302559) (lf 1302559)) (lf 7449862223) (lf 3285391) (lf 116553870311478))) (node (node (node (lf 1089541) (lf 136347495825480) (lf 1089541) (lf 1089541)) (node (lf 26391299309604) (lf 882809992917844030) (lf 26391299309604) (lf 26391299309604)) (lf 15101321435) (lf 83567715991576)) (node (node (lf 1433735) (lf 7305658325498614562824) (lf 1433735) (lf 1433735)) (lf 12953526425) (lf 1957999) (lf 837755301054070812)) (node (node (lf 10256524826167014998022) (lf 7231979437793722482700) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 116561454579844) (lf 3326223) (lf 837768494254080052)) (node (node (lf 14966841503) (lf 7674737329858134196246) (lf 14966841503) (lf 14966841503)) (lf 62128917192777) (lf 116553870049291) (lf 126450683117622))) (node (node (node (lf 11074183301) (lf 1008922873220038740) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 1071971072872398928) (lf 12819243183) (lf 12819243183)) (lf 15504007363) (lf 864774698050256920)) (node (node (lf 9731940489) (lf 8191237149027105013768) (lf 9731940489) (lf 9731940489)) (lf 69823350956091) (lf 62129386946608) (lf 8486511165991677591580)) (node (node (lf 12416393367) (lf 891794094777696276) (lf 12416393367) (lf 12416393367)) (lf 44535120453641) (lf 3162407) (lf 1116991671688069172)) (node (node (lf 11476967587) (lf 107764488110112) (lf 11476967587) (lf 11476967587)) (lf 1728707) (lf 9060515912) (lf 954865381221695546))) (node (node (node (lf 9740205143287027277830) (lf 1117019159478976612) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12953460881) (lf 936857581124190278) (lf 12953460881) (lf 12953460881)) (lf 131407143526567) (lf 9150539907251877609496)) (node (node (lf 14161191059) (lf 6272559594774731063308) (lf 14161191059) (lf 14161191059)) (lf 4362584096) (lf 8121147495) (lf 116553870131244)) (node (node (lf 837756402579759250) (lf 7674755343157132083220) (lf 837756402579759250) (lf 837756402579759250)) (lf 42336231399437) (lf 3162439) (lf 102259413696566)) (node (node (lf 10847144912193109417990) (lf 108858631045152) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1630359) (lf 126452293746699) (lf 954868681635692608)))) (node (node (node (node (lf 548883) (lf 116556688949320) (lf 548883) (lf 548883)) (node (lf 101166882259080) (lf 101166210678822) (lf 101166882259080) (lf 101166882259080)) (lf 51683154083866) (lf 810731499434704920)) (node (node (lf 385041) (lf 7674521149379438624776) (lf 385041) (lf 385041)) (lf 101167217918116) (lf 66528037642313) (lf 7084360458003596869660)) (node (node (lf 117110136316053) (lf 7231817308207136849932) (lf 117110136316053) (lf 117110136316053)) (lf 15235375299) (lf 3211529) (lf 136347898544172)) (node (node (lf 6375612447) (lf 882806692101259286) (lf 6375612447) (lf 6375612447)) (lf 16040730831) (lf 3187075) (lf 981901273039798326))) (node (node (node (lf 4630585349) (lf 1117009263874179148) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 104465953521726) (lf 1433647) (lf 1433647)) (lf 14967070927) (lf 83570400346136)) (node (node (lf 1695919) (lf 882806691161735176) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 69826438291503) (lf 9150449837458353291292)) (node (node (lf 10671562903) (lf 7674737324360576057356) (lf 10671562903) (lf 10671562903)) (lf 98531217785703672605851654) (lf 3277079) (lf 8043645206227906461748)) (node (node (lf 53328528777241) (lf 999881587628425238) (lf 53328528777241) (lf 53328528777241)) (lf 15034097870) (lf 98965106786356) (lf 126452293746742))) (node (node (node (lf 73735) (lf 1117009263874408532) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 882809987549134910) (lf 16040452267) (lf 16040452267)) (lf 57731139264581) (lf 864774699795087384)) (node (node (lf 14026940553) (lf 8191246156226359771144) (lf 14026940553) (lf 14026940553)) (lf 34638576148527) (lf 811059) (lf 85770363502620)) (node (node (lf 12416393353) (lf 6272631656766815633428) (lf 12416393353) (lf 12416393353)) (lf 57729259970569) (lf 3309863) (lf 954862085505450036)) (node (node (lf 12013887651) (lf 12348882976) (lf 12013887651) (lf 12013887651)) (lf 5704925252) (lf 136348502523976) (lf 1116994970223149114))) (node (node (node (lf 684626317392527492) (lf 1117019159479058534) (lf 684626317392527492) (lf 684626317392527492)) (lf 3959857203) (lf 131407143297191) (lf 8486484142194890063896)) (node (node (lf 12013756563) (lf 7231790286609372577804) (lf 12013756563) (lf 12013756563)) (lf 106115624272048) (lf 16712130791) (lf 864793387331960876)) (node (node (lf 1286173) (lf 693636808134836246) (lf 1286173) (lf 1286173)) (lf 42336164282380) (lf 3293511) (lf 102262098051126)) (node (node (lf 1035923583015338118) (lf 1071971067906097184) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14966907031) (lf 702645109585575960) (lf 1008911876358930496)))) (node (node (node (node (lf 1335429) (lf 123152013983816) (lf 1335429) (lf 1335429)) (node (lf 10994520702000933650442) (lf 7674728331454972461094) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 120410617757850) (lf 8043591147639215128600)) (node (node (lf 647199) (lf 7674539163777948139528) (lf 647199) (lf 647199)) (lf 34638307581975) (lf 1958091) (lf 9150395794262824747036)) (node (node (lf 117110136283269) (lf 891789696731185164) (lf 117110136283269) (lf 117110136283269)) (lf 55530505183301) (lf 3326217) (lf 954862082686631988)) (node (node (lf 4228112407) (lf 1071957876451164182) (lf 4228112407) (lf 4228112407)) (lf 14966972615) (lf 83571943997464) (lf 116555749425206))) (node (node (node (lf 4630814725) (lf 1117015860944044108) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 936857586492899398) (lf 7449485359) (lf 7449485359)) (lf 53332689952801) (lf 837753098406936600)) (node (node (lf 2214731789) (lf 101164197412872) (lf 2214731789) (lf 2214731789)) (lf 105015911276699) (lf 16040911055) (lf 954848888547278876)) (node (node (lf 18143619768341) (lf 7674521155976508391444) (lf 18143619768341) (lf 18143619768341)) (lf 13893165251) (lf 3195163) (lf 9150449850652492824628)) (node (node (lf 53330676293649) (lf 891797393312579610) (lf 53330676293649) (lf 53330676293649)) (lf 15034097808) (lf 1035926877187244043) (lf 7822284280641524072506))) (node (node (node (lf 1122439) (lf 119854284439642) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 936853183077679166) (lf 1450033) (lf 1450033)) (lf 55531914428452) (lf 1116976278525247512)) (node (node (lf 1543675923) (lf 8191291192222633558024) (lf 1543675923) (lf 1543675923)) (lf 105565935583406) (lf 2023635) (lf 98960878764076)) (node (node (lf 85231410240267290920763402) (lf 7231979442191768993812) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12175202411205714526218) (lf 3260715) (lf 9150593965840568942644)) (node (node (lf 55528894341157) (lf 909831583300042784) (lf 55528894341157) (lf 55528894341157)) (lf 117112082825364) (lf 119855223881735) (lf 1116994970625966138))) (node (node (node (lf 614411) (lf 630578716770140168) (lf 614411) (lf 614411)) (lf 12148170899) (lf 1071983720075411622) (lf 1008889886931681304)) (node (node (lf 29139004497941) (lf 8191020978444014092300) (lf 29139004497941) (lf 29139004497941)) (lf 1597507) (lf 8121139304) (lf 1116998268757737516)) (node (node (lf 18143888187405) (lf 101165136347158) (lf 18143888187405) (lf 18143888187405)) (lf 5436465223) (lf 3342667) (lf 105559827677238)) (node (node (lf 12416589991) (lf 101166076461092) (lf 12416589991) (lf 12416589991)) (lf 1843413) (lf 702645112269930520) (lf 1116998268758032448))))) (node (node (node (node (node (lf 155653) (lf 119852807848008) (lf 155653) (lf 155653)) (node (lf 12416491657) (lf 882795693897973796) (lf 12416491657) (lf 12416491657)) (lf 2039961) (lf 864774695634173976)) (node (node (lf 86321394720901) (lf 828743704423596040) (lf 86321394720901) (lf 86321394720901)) (lf 3557179428) (lf 57731273498697) (lf 83571340247064)) (node (node (lf 99516071190675) (lf 6272568601973985820684) (lf 99516071190675) (lf 99516071190675)) (lf 13624713411) (lf 69826438225983) (lf 8456339500)) (node (node (lf 10537353356) (lf 999881586956828694) (lf 10537353356) (lf 10537353356)) (lf 7449731147) (lf 3318163) (lf 7516782646))) (node (node (node (lf 1597587) (lf 8456536136) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 8191291210914331230250) (lf 26941055131661) (lf 26941055131661)) (lf 69825498701855) (lf 810731504266543128)) (node (node (lf 1433745) (lf 891787497707929608) (lf 1433745) (lf 1433745)) (lf 136902151184565) (lf 16040681643) (lf 85768618295324)) (node (node (lf 7822230220957885309060) (lf 738667311682322444) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 116561454579844) (lf 3244303) (lf 1116991671687888948)) (node (node (lf 14966579355) (lf 7674728322658879438870) (lf 14966579355) (lf 14966579355)) (lf 53331750395977) (lf 1116976279532273688) (lf 119855223881782))) (node (node (node (lf 10000375941) (lf 981901275455766612) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 111063023288394) (lf 7449600047) (lf 7449600047)) (lf 15101313232) (lf 837753102030815256)) (node (node (lf 3288604689) (lf 855758702970912776) (lf 3288604689) (lf 3288604689)) (lf 855786745484361882) (lf 62129856716849) (lf 981870487385358364)) (node (node (lf 17593863929864) (lf 101165002129428) (lf 17593863929864) (lf 17593863929864)) (lf 57729259987013) (lf 3244321) (lf 1116991671688036404)) (node (node (lf 2885984291) (lf 8191291202118238208026) (lf 2885984291) (lf 2885984291)) (lf 14295916739) (lf 9060319304) (lf 102262098165818))) (node (node (node (lf 9739988966106397196292) (lf 9150621011627589025888) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124826914795126800) (lf 8191291225207982391364) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 57731273252903) (lf 8043735262827291246616)) (node (node (lf 10134659219) (lf 666609712812425228) (lf 10134659219) (lf 10134659219)) (lf 1581121) (lf 135255098540210) (lf 102258474139692)) (node (node (lf 102814874558611) (lf 7674737328758622568468) (lf 102814874558611) (lf 102814874558611)) (lf 119860593516738) (lf 3309873) (lf 1116991671688364084)) (node (node (lf 56628540203047) (lf 999906875724562464) (lf 56628540203047) (lf 56628540203047)) (lf 2023647) (lf 7517011979) (lf 954868679756578880)))) (node (node (node (node (lf 286731) (lf 1035944469373550664) (lf 286731) (lf 286731)) (node (lf 96768164659336) (lf 891813892429758502) (lf 96768164659336) (lf 96768164659336)) (lf 1794139) (lf 83569594957848)) (node (node (lf 10470162573) (lf 666607518621007880) (lf 10470162573) (lf 10470162573)) (lf 101716973740181) (lf 66528037642341) (lf 1116976278928293912)) (node (node (lf 86321931657349) (lf 675616916899020812) (lf 86321931657349) (lf 86321931657349)) (lf 14161600707) (lf 3252619) (lf 1117015860944044076)) (node (node (lf 2214846491) (lf 6493992586751244533782) (lf 2214846491) (lf 2214846491)) (lf 14027448523) (lf 3309935) (lf 6711509046))) (node (node (node (lf 872488965) (lf 8456634440) (lf 872488965) (lf 872488965)) (node (lf 26391299309580) (lf 909831590682116158) (lf 26391299309580) (lf 26391299309580)) (lf 123710025195727) (lf 954846689523843096)) (node (node (lf 1695879) (lf 7305676339897124077576) (lf 1695879) (lf 1695879)) (lf 16711688377) (lf 69826572574823) (lf 7822284264148849655836)) (node (node (lf 10256632915856673923078) (lf 855760901994168332) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 14228693124) (lf 3162391) (lf 837768495193604148)) (node (node (lf 35736342749209) (lf 8191246163922941165590) (lf 35736342749209) (lf 35736342749209)) (lf 53331750363153) (lf 123151745122315) (lf 136347495727158))) (node (node (node (lf 13221666949) (lf 116555749556308) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 130854232637544) (lf 16040468655) (lf 16040468655)) (lf 15504007331) (lf 8486367048604578218008)) (node (node (lf 11879456909) (lf 882780300735184904) (lf 11879456909) (lf 11879456909)) (lf 35738356211759) (lf 974947) (lf 9150593952646429409308)) (node (node (lf 101715094446217) (lf 936830091722489876) (lf 101715094446217) (lf 101715094446217)) (lf 57729259986953) (lf 3211559) (lf 8265096207105371308084)) (node (node (lf 11476983971) (lf 108863999754272) (lf 11476983971) (lf 11476983971)) (lf 1728659) (lf 6711476235) (lf 1116994970222952506))) (node (node (node (lf 9731907717) (lf 136347495825508) (lf 9731907717) (lf 9731907717)) (node (lf 105564995960976) (lf 999907975907491910) (lf 105564995960976) (lf 105564995960976)) (lf 127008828350631) (lf 954846692342661144)) (node (node (lf 10403111059) (lf 6493920523659648335884) (lf 10403111059) (lf 10403111059)) (lf 4362469408) (lf 8121147447) (lf 119852807667756)) (node (node (lf 981871590655615122) (lf 8191291198819703324692) (lf 981871590655615122) (lf 981871590655615122)) (lf 44535388872717) (lf 3211591) (lf 954865381221548086)) (node (node (lf 88859811120685952352403462) (lf 1071967769371164704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 2023575) (lf 6641530511643681980440) (lf 954868682575216704)))) (node (node (node (node (lf 548899) (lf 119853479051336) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1071957877524906022) (lf 1400875) (lf 1400875)) (lf 122610245001371) (lf 810731500642664472)) (node (node (lf 647185) (lf 675614717875765256) (lf 647185) (lf 647185)) (lf 101167217918100) (lf 13282160193960349040712) (lf 7822230220953321111580)) (node (node (lf 99516339626117) (lf 7305604284502109274124) (lf 99516339626117) (lf 99516339626117)) (lf 8338874188302428700867) (lf 3227913) (lf 837768490630168628)) (node (node (lf 2080595991) (lf 909828289865531414) (lf 2080595991) (lf 2080595991)) (lf 13893198023) (lf 3219847) (lf 1008922871206674486))) (node (node (node (lf 1409392645) (lf 116556688949324) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 891820490707484740) (lf 3288719403) (lf 3288719403)) (lf 14967070879) (lf 1116976278525100056)) (node (node (lf 927837191354318982) (lf 891813890416492552) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638576050203) (lf 13503521126143398363182) (lf 864776898818342940)) (node (node (lf 10671546515) (lf 891789699013197836) (lf 10671546515) (lf 10671546515)) (lf 12027736542807803314182) (lf 3293463) (lf 8265006135112823734324)) (node (node (lf 53330676293661) (lf 101165404782618) (lf 53330676293661) (lf 53330676293661)) (lf 123159329751184) (lf 98960878764043) (lf 136347495825462))) (node (node (node (lf 188423) (lf 116556689178708) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 7674737351848366751806) (lf 12819226791) (lf 12819226791)) (lf 57731139018789) (lf 83569595187224)) (node (node (lf 14027202705) (lf 891787499989942280) (lf 14027202705) (lf 14027202705)) (lf 69823216705591) (lf 679987) (lf 1116978477548830748)) (node (node (lf 828746454143238280) (lf 6493992585651732906004) (lf 828746454143238280) (lf 828746454143238280)) (lf 57729796874249) (lf 3326247) (lf 9150566944242804670516)) (node (node (lf 15235113123) (lf 130854232637472) (lf 15235113123) (lf 15235113123)) (lf 5704925204) (lf 9060515916) (lf 102263037919290))) (node (node (node (lf 106507) (lf 136347898544240) (lf 106507) (lf 106507)) (lf 3959873587) (lf 135805189808295) (lf 981868290106933272)) (node (node (lf 14161240211) (lf 7305577262904345001996) (lf 14161240211) (lf 14161240211)) (lf 12953567416) (lf 2040055) (lf 102263037575212)) (node (node (lf 18143888236565) (lf 828747003898052630) (lf 18143888236565) (lf 18143888236565)) (lf 43985633050636) (lf 3342663) (lf 1116994970222805046)) (node (node (lf 11879637157) (lf 765702103586127908) (lf 11879637157) (lf 11879637157)) (lf 16577716375) (lf 7822122132363240767512) (lf 9150593972437638709312)))) (node (node (node (node (lf 1597573) (lf 1117015860944044104) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 8191291208715307974694) (lf 12550791339) (lf 12550791339)) (lf 999919527894007962) (lf 8264952076524132401176)) (node (node (lf 647215) (lf 693629116385280008) (lf 647215) (lf 647215)) (lf 531458844581576742) (lf 1958059) (lf 810733703289798684)) (node (node (lf 6641530511650192507012) (lf 909804095509102604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 55531042054213) (lf 3195149) (lf 981883680853508148)) (node (node (lf 6375596055) (lf 7453340372176197894166) (lf 6375596055) (lf 6375596055)) (lf 16040714439) (lf 83571944030232) (lf 1117009263874179126))) (node (node (node (lf 9463472261) (lf 7517012044) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 999907981276201030) (lf 3154468903) (lf 3154468903)) (lf 6510329936) (lf 7822257240352062128152)) (node (node (lf 3288473613) (lf 1071957875511640072) (lf 3288473613) (lf 3288473613)) (lf 105015911211163) (lf 16040911023) (lf 1116978477548535836)) (node (node (lf 13745439023113) (lf 675621314945531924) (lf 13745439023113) (lf 13745439023113)) (lf 15503777987) (lf 3244315) (lf 864790092957876276)) (node (node (lf 87045020344130017658339344) (lf 855785094605422618) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1728595) (lf 98963563118603) (lf 864793389747929146))) (node (node (node (lf 1237127) (lf 1117012562409193562) (lf 1237127) (lf 1237127)) (node (lf 62126769446959) (lf 999903577860980798) (lf 62126769446959) (lf 62126769446959)) (lf 57181383196708) (lf 83571340017688)) (node (node (lf 1812111379) (lf 936823496263729160) (lf 1812111379) (lf 1812111379)) (lf 105565935583390) (lf 2023603) (lf 954862082686615596)) (node (node (lf 85232590831888008332066826) (lf 7674701299961603538964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12175256455500754599946) (lf 3309867) (lf 1008905281033994292)) (node (node (lf 10773132750418740527108) (lf 936853181466918944) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1827027) (lf 123154362826848) (lf 954868679756546112))) (node (node (node (lf 1155085) (lf 7305541231908302716936) (lf 1155085) (lf 1155085)) (lf 12550824099) (lf 1108012517094375590) (lf 9150593950447406153752)) (node (node (lf 46731190542357) (lf 666609717644263436) (lf 46731190542357) (lf 46731190542357)) (lf 4765294659) (lf 991350) (lf 105561572507692)) (node (node (lf 15944663597068) (lf 855766396733489174) (lf 15944663597068) (lf 15944663597068)) (lf 6376005711) (lf 3211601) (lf 1035933474257109046)) (node (node (lf 11879637129) (lf 7231979450987862016036) (lf 11879637129) (lf 11879637129)) (lf 2040021) (lf 9150287705672744402968) (lf 105561572802624))))) (node (node (node (node (node (lf 286725) (lf 6711509064) (lf 286725) (lf 286725)) (node (lf 12416589961) (lf 7674737337554715590692) (lf 12416589961) (lf 12416589961)) (lf 16711950549) (lf 83567715909656)) (node (node (lf 85771571798148) (lf 7305577260705321746440) (lf 85771571798148) (lf 85771571798148)) (lf 3557179412) (lf 66528037642343) (lf 9150620972045170425880)) (node (node (lf 99516339626131) (lf 6493929530858903093260) (lf 99516339626131) (lf 99516339626131)) (lf 14161584323) (lf 69826908110910) (lf 1117009263874179116)) (node (node (lf 86321998758028) (lf 82470351667222) (lf 86321998758028) (lf 86321998758028)) (lf 6375989319) (lf 3342687) (lf 136347495497782))) (node (node (node (lf 1597603) (lf 126451354222664) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 855780693203468336) (lf 24741897609229) (lf 24741897609229)) (lf 12913153249393756454942) (lf 837753097467379736)) (node (node (lf 1695889) (lf 936823494652723208) (lf 1695889) (lf 1695889)) (lf 12416622745) (lf 15235375275) (lf 85770363125788)) (node (node (lf 1237015) (lf 765688909446594572) (lf 1237015) (lf 1237015)) (lf 13222035588) (lf 3260687) (lf 98964502659124)) (node (node (lf 12819095703) (lf 8191237156723686408214) (lf 12819095703) (lf 12819095703)) (lf 62127843418185) (lf 83571944439832) (lf 123152819290166))) (node (node (node (lf 11074117765) (lf 1008922871475208276) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 1071967774337515594) (lf 11879702699) (lf 11879702699)) (lf 6913040483) (lf 7822284261949826400280)) (node (node (lf 5436088337) (lf 7305793433487435923464) (lf 5436088337) (lf 5436088337)) (lf 1564735) (lf 62129454063665) (lf 8486484144393913319452)) (node (node (lf 101715094462601) (lf 855765297221861396) (lf 101715094462601) (lf 101715094462601)) (lf 40136939708425) (lf 3277089) (lf 98964502806580)) (node (node (lf 2886000675) (lf 101166075904032) (lf 2886000675) (lf 2886000675)) (lf 14295916691) (lf 116557292929096) (lf 1116994970222919738))) (node (node (node (lf 79791760533807327459983364) (lf 1117015860944175200) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11216124835161333678096) (lf 936856481612562500) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 61029808136231) (lf 8265096191712208519192)) (node (node (lf 10403094675) (lf 6051198665889813790732) (lf 10403094675) (lf 10403094675)) (lf 35738356162593) (lf 2023543) (lf 105557411676204)) (node (node (lf 120407060603027) (lf 8191246162823429537812) (lf 120407060603027) (lf 120407060603027)) (lf 44535388921925) (lf 3350935) (lf 98964503134260)) (node (node (lf 10846928735012479320070) (lf 107759119400992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1826967) (lf 126451354222603) (lf 8265096213702441074752)))) (node (node (node (node (lf 548875) (lf 116555749425224) (lf 548875) (lf 548875)) (node (lf 101166211170440) (lf 909828290939273254) (lf 101166211170440) (lf 101166211170440)) (lf 52232909840411) (lf 1116976278525018136)) (node (node (lf 10470137988) (lf 828744803935240200) (lf 10470137988) (lf 10470137988)) (lf 99517816152213) (lf 62129454227529) (lf 1116978477548273692)) (node (node (lf 99516339658901) (lf 8781325796003048243212) (lf 99516339658901) (lf 99516339658901)) (lf 15235342531) (lf 3318163) (lf 1117019159478976556)) (node (node (lf 2214846487) (lf 6494019608349008805910) (lf 2214846487) (lf 2214846487)) (lf 14027448519) (lf 3342703) (lf 126450682921014))) (node (node (node (lf 1409359877) (lf 136347898544200) (lf 1409359877) (lf 1409359877)) (node (lf 24741830492172) (lf 936853188446388286) (lf 24741830492172) (lf 24741830492172)) (lf 15101321423) (lf 981868287690719256)) (node (node (lf 1433759) (lf 7305703361494888349704) (lf 1433759) (lf 1433759)) (lf 16711622809) (lf 69826572574799) (lf 864776897073512476)) (node (node (lf 10256632915856606773254) (lf 7674728317161321299980) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1630279) (lf 3211543) (lf 864790089333997620)) (node (node (lf 18143888220177) (lf 891795196571336726) (lf 18143888220177) (lf 18143888220177)) (lf 101553310987325458780586000) (lf 126450682658827) (lf 8456536118))) (node (node (node (lf 13221798021) (lf 1117009263874310228) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 7305793463174249873470) (lf 11745452199) (lf 11745452199)) (lf 1859779) (lf 864774698855563288)) (node (node (lf 14026940557) (lf 7453376393276635529224) (lf 14026940557) (lf 14026940557)) (lf 69823350956087) (lf 974931) (lf 1008892086894460956)) (node (node (lf 10268876937) (lf 999880487445200916) (lf 10268876937) (lf 10268876937)) (lf 57729796874309) (lf 3227943) (lf 954862084565925940)) (node (node (lf 12013854883) (lf 111063023042592) (lf 12013854883) (lf 12013854883)) (lf 14698569923) (lf 126452897726536) (lf 954865384040333370))) (node (node (node (lf 10268778629) (lf 8456634468) (lf 10268778629) (lf 10268778629)) (lf 1466419) (lf 135805726941383) (lf 8265123213309972791320)) (node (node (lf 12013723795) (lf 828743704692031500) (lf 12013723795) (lf 12013723795)) (lf 106115691389105) (lf 8523800679) (lf 136347495350316)) (node (node (lf 981886983818403986) (lf 936830093333495828) (lf 981886983818403986) (lf 981886983818403986)) (lf 43985633099844) (lf 3227975) (lf 102261292744758)) (node (node (lf 15503515811) (lf 999913472794427424) (lf 15503515811) (lf 15503515811)) (lf 14967005383) (lf 702645108377616408) (lf 981890278594658368)))) (node (node (node (node (lf 1106053) (lf 1117012562409111624) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 7231979452087373643814) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122060489244874) (lf 810731500911099928)) (node (node (lf 385035) (lf 693629111553441800) (lf 385035) (lf 385035)) (lf 99517749035156) (lf 13282196226605860044872) (lf 8264952078723155656732)) (node (node (lf 117108525670533) (lf 855760899175350284) (lf 117108525670533) (lf 117108525670533)) (lf 1613893) (lf 3260681) (lf 864790088797044788)) (node (node (lf 4228112411) (lf 936849887629803542) (lf 4228112411) (lf 4228112411)) (lf 14966972619) (lf 83571943850008) (lf 116554944118838))) (node (node (node (lf 2483134469) (lf 1117012562409111628) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 936856486981271620) (lf 3288719399) (lf 3288719399)) (lf 1008928926708908190) (lf 83571339870232)) (node (node (lf 1187857) (lf 909828288926007304) (lf 1187857) (lf 1187857)) (lf 34088820293674) (lf 13503584177088541343790) (lf 85768618442780)) (node (node (lf 711652314142883974) (lf 936825695286984716) (lf 711652314142883974) (lf 711652314142883974)) (lf 12027736546106405347334) (lf 3326231) (lf 864790091213045812)) (node (node (lf 35736342700049) (lf 855768595756744730) (lf 35736342700049) (lf 35736342700049)) (lf 14027440272) (lf 98961147199499) (lf 136347898544182))) (node (node (node (lf 319495) (lf 1008926170010091610) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 891817186803892286) (lf 16040452263) (lf 16040452263)) (lf 57181383442500) (lf 1035911484024619032)) (node (node (lf 936845489248239752) (lf 7674755336560062316552) (lf 936845489248239752) (lf 936845489248239752)) (lf 106115691405471) (lf 64877763379250) (lf 98959670804524)) (node (node (lf 1269787) (lf 6494019607249497178132) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 3162411) (lf 981883683269722164)) (node (node (lf 8338730055520019054755) (lf 882809985133166624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5704810516) (lf 6711509003) (lf 1035930177333149754))) (node (node (node (lf 221195) (lf 5460866824533992112136) (lf 221195) (lf 221195)) (lf 12550840499) (lf 1108016365720846534) (lf 1008889886126374936)) (node (node (lf 7748434236364146507923) (lf 7453151215494289850380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953567408) (lf 2023655) (lf 105557948629036)) (node (node (lf 18143888236557) (lf 7010456384819777716246) (lf 18143888236557) (lf 18143888236557)) (lf 1695823) (lf 3162443) (lf 105557948629046)) (node (node (lf 12416508069) (lf 792723701350400036) (lf 12416508069) (lf 12416508069)) (lf 16577519767) (lf 702645111464624152) (lf 1008911878103760960)))) (node (node (node (node (lf 1204359) (lf 126450683117640) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 792726999885283370) (lf 12550758563) (lf 12550758563)) (lf 1826911) (lf 810731502521712664)) (node (node (lf 81605370723245044590002182) (lf 101164196823048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 531458844581576726) (lf 1663147) (lf 837755296490635292)) (node (node (lf 7822122132367603810436) (lf 936825693675978764) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 55531042086981) (lf 3244301) (lf 1008905279020384308)) (node (node (lf 6375858207) (lf 7674701301061115166742) (lf 6375858207) (lf 6375858207)) (lf 16040845519) (lf 954846692946640920) (lf 116556688949302))) (node (node (node (lf 10000343173) (lf 136347495727180) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 108864000032838) (lf 4228243499) (lf 4228243499)) (lf 6510329888) (lf 837753100285984792)) (node (node (lf 2214731785) (lf 7231979435594699227144) (lf 2214731785) (lf 2214731785)) (lf 104466155454634) (lf 131407076245678) (lf 954848890426392604)) (node (node (lf 18143619768329) (lf 7010456383720266088468) (lf 18143619768329) (lf 18143619768329)) (lf 15503843527) (lf 3277083) (lf 98961147363380)) (node (node (lf 87046200935750735069642768) (lf 7674701303260138422298) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6107603027) (lf 9060286518) (lf 8486367067296275890234))) (node (node (node (lf 1368199) (lf 1117012562812010586) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 7674737355146901635140) (lf 62126769446957) (lf 62126769446957)) (lf 1892455) (lf 1008889885857775640)) (node (node (lf 5570207763) (lf 999873891047030792) (lf 5570207763) (lf 5570207763)) (lf 864796144299262110) (lf 1859795) (lf 1008905279020367916)) (node (node (lf 85232590957989897410068490) (lf 855765300040679444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 13893198019) (lf 3178801) (lf 1116991671688265780)) (node (node (lf 12148056227) (lf 104460584468512) (lf 12148056227) (lf 12148056227)) (lf 1728711) (lf 123152013983755) (lf 105559827742784))) (node (node (node (lf 42334217805837) (lf 630578721601978376) (lf 42334217805837) (lf 42334217805837)) (lf 12550824083) (lf 1108016365720617126) (lf 1008889887871205400)) (node (node (lf 46732801155093) (lf 8781316788803793485836) (lf 46732801155093) (lf 46732801155093)) (lf 5033730115) (lf 991336) (lf 136347495497772)) (node (node (lf 86322065875085) (lf 891795194289324054) (lf 86322065875085) (lf 86322065875085)) (lf 7449747535) (lf 3244369) (lf 1116998268757737526)) (node (node (lf 12416508041) (lf 855774096133701668) (lf 12416508041) (lf 12416508041)) (lf 1745049) (lf 702645113209454616) (lf 1035933475868033088))))) (node (node (node (node (node (lf 548869) (lf 136347495530568) (lf 548869) (lf 548869)) (node (lf 828759099600830600) (lf 8191246171619522560036) (lf 828759099600830600) (lf 828759099600830600)) (lf 15101239449) (lf 981868287690637336)) (node (node (lf 85771571798148) (lf 7674512142180183867400) (lf 85771571798148) (lf 85771571798148)) (lf 3557064724) (lf 62129454243913) (lf 1116976278525575192)) (node (node (lf 117108525670547) (lf 7010438364923710062604) (lf 117108525670547) (lf 117108525670547)) (lf 15235326147) (lf 69826907979838) (lf 1008926169741606956)) (node (node (lf 10537304204) (lf 1071939182068498454) (lf 10537304204) (lf 10537304204)) (lf 7449731143) (lf 3309929) (lf 8456306742))) (node (node (node (lf 873787397950718084) (lf 1117019159478976584) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26941055082509) (lf 882802290967740464) (lf 26941055082509) (lf 26941055082509)) (lf 12913288357382577569822) (lf 864774695634255896)) (node (node (lf 1302663) (lf 74773770272776) (lf 1302663) (lf 1302663)) (lf 16711622837) (lf 130857051963562) (lf 7084387479601361141788)) (node (node (lf 84022336846697872777953286) (lf 792710507210866700) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 116561454579844) (lf 3293455) (lf 7084387492795500675124)) (node (node (lf 14966579351) (lf 882787997316579350) (lf 14966579351) (lf 14966579351)) (lf 62128917192781) (lf 5100634123) (lf 1117015860944044086))) (node (node (node (lf 13221601413) (lf 9150593983432754987092) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 114361558171728) (lf 11879702695) (lf 11879702695)) (lf 1892579) (lf 8043645190834743672856)) (node (node (lf 5436219409) (lf 7674728314962298044424) (lf 5436219409) (lf 5436219409)) (lf 35738356244535) (lf 62129789796400) (lf 1008892085149630492)) (node (node (lf 10268893321) (lf 882786895388737556) (lf 10268893321) (lf 10268893321)) (lf 57729796874311) (lf 3227941) (lf 98963563315252)) (node (node (lf 11208532131) (lf 104465953177632) (lf 11208532131) (lf 11208532131)) (lf 1794259) (lf 123154362794056) (lf 102263037689914))) (node (node (node (lf 9740205138888510980100) (lf 126451354222692) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460911) (lf 999906876395864132) (lf 12953460911) (lf 12953460911)) (lf 131407143526599) (lf 954846691403137048)) (node (node (lf 12013707411) (lf 6124985642184786214924) (lf 12013707411) (lf 12013707411)) (lf 4362584112) (lf 8523817079) (lf 4832280620)) (node (node (lf 120409073885339) (lf 891794097059708948) (lf 120409073885339) (lf 120409073885339)) (lf 44535388921869) (lf 3178821) (lf 1116991672091082804)) (node (node (lf 10847144907794593103878) (lf 936857579513495584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 2023623) (lf 1117019159478976523) (lf 954868680830386240)))) (node (node (node (node (lf 286739) (lf 1117009263874179144) (lf 286739) (lf 286739)) (node (lf 101166882275464) (lf 936849888703545382) (lf 101166882275464) (lf 101166882275464)) (lf 51683154083914) (lf 83571339788312)) (node (node (lf 253969) (lf 7305586267904576503816) (lf 253969) (lf 253969)) (lf 101716973625493) (lf 66527500738633) (lf 810733698457960476)) (node (node (lf 99516071190661) (lf 7010456379322219577356) (lf 99516071190661) (lf 99516071190661)) (lf 14161633475) (lf 3178761) (lf 136347495825452)) (node (node (lf 4228128799) (lf 855785094336987158) (lf 4228128799) (lf 4228128799)) (lf 14966989007) (lf 3252619) (lf 136347495530550))) (node (node (node (lf 2483101701) (lf 981901273039798348) (lf 2483101701) (lf 2483101701)) (node (lf 26391299260428) (lf 999903583229689918) (lf 26391299260428) (lf 26391299260428)) (lf 15101321375) (lf 83569595039768)) (node (node (lf 1695903) (lf 855785093397463048) (lf 1695903) (lf 1695903)) (lf 1116998273120764056) (lf 69826438291535) (lf 8486367050803601473564)) (node (node (lf 10268893331) (lf 882782499758440460) (lf 10268893331) (lf 10268893331)) (lf 12027628456416746422278) (lf 3227927) (lf 7822284277342989189172)) (node (node (lf 35736342732825) (lf 936831192845123606) (lf 35736342732825) (lf 35736342732825)) (lf 101553901350691461298454544) (lf 7516553227) (lf 1117019159478976566))) (node (node (node (lf 7231862348606289805445) (lf 116556689080404) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226795) (lf 7674728344649111994430) (lf 12819226795) (lf 12819226795)) (lf 1859747) (lf 9150449835259330035736)) (node (node (lf 11879456905) (lf 7674737322161552801800) (lf 11879456905) (lf 11879456905)) (lf 69823350956063) (lf 811091) (lf 1116978477548732444)) (node (node (lf 12416393365) (lf 81370840039444) (lf 12416393365) (lf 12416393365)) (lf 44535120437257) (lf 3260711) (lf 9150539922645040398388)) (node (node (lf 15235080355) (lf 114361557975072) (lf 15235080355) (lf 15235080355)) (lf 14698569875) (lf 9060614216) (lf 102262098395194))) (node (node (node (lf 10268844169) (lf 136347898544228) (lf 10268844169) (lf 10268844169)) (lf 3691421747) (lf 135805726941351) (lf 981868288362102808)) (node (node (lf 14161207443) (lf 7010429357724455305228) (lf 14161207443) (lf 14161207443)) (lf 106115624272048) (lf 8523800631) (lf 8456159276)) (node (node (lf 981886983952621714) (lf 999880488116797460) (lf 981886983952621714) (lf 981886983952621714)) (lf 43985633099788) (lf 3260743) (lf 1035930175722176566)) (node (node (lf 15503581351) (lf 114356189265952) (lf 15503581351) (lf 15503581351)) (lf 16577716423) (lf 7084252369413516525592) (lf 981890280339488832)))) (node (node (node (node (lf 1204357) (lf 119855223881800) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 855775195645329446) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 122060489244826) (lf 7822230218754297856024)) (node (node (lf 385055) (lf 7305604282303086018568) (lf 385055) (lf 385055)) (lf 101167217803412) (lf 1958115) (lf 810733702350274588)) (node (node (lf 117110136348821) (lf 882782497342226444) (lf 117110136348821) (lf 117110136348821)) (lf 46734412161093) (lf 3293449) (lf 98960878780468)) (node (node (lf 6375596059) (lf 101165136936982) (lf 6375596059) (lf 6375596059)) (lf 16040714443) (lf 864774700399067160) (lf 1035944469373550646))) (node (node (node (lf 4630683653) (lf 123152013983820) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 107764488405060) (lf 4228259887) (lf 4228259887)) (lf 1843297) (lf 7084387477402337886232)) (node (node (lf 1140957193) (lf 936849886690279432) (lf 1140957193) (lf 1140957193)) (lf 34088820293658) (lf 110621361578709332299202606) (lf 1116978477548503068)) (node (node (lf 1253401) (lf 828744804740546580) (lf 1253401) (lf 1253401)) (lf 12027736546106338197510) (lf 3162395) (lf 864790092018352180)) (node (node (lf 53330676293657) (lf 882790193923620890) (lf 53330676293657) (lf 53330676293657)) (lf 123159329751184) (lf 981883680853491719) (lf 864793387868880954))) (node (node (node (lf 581639) (lf 1008926171754922074) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 8191291221909447508030) (lf 16040583343) (lf 16040583343)) (lf 57181383442468) (lf 83570400493592)) (node (node (lf 1204243) (lf 909801898499457032) (lf 1204243) (lf 1204243)) (lf 864796144299262110) (lf 2023651) (lf 864790088797028396)) (node (node (lf 50031738724379) (lf 855785094202769428) (lf 50031738724379) (lf 50031738724379)) (lf 99739700883462732043010058) (lf 3195179) (lf 1008905280094470196)) (node (node (lf 1351717) (lf 891817184522125344) (lf 1351717) (lf 1351717)) (lf 14295802005) (lf 116554944118795) (lf 1116994970223247418))) (node (node (node (lf 352267) (lf 5682227753418909384712) (lf 352267) (lf 352267)) (lf 12148170915) (lf 1108016365720846502) (lf 8486511163792654336024)) (node (node (lf 1220629) (lf 7674512144379207122956) (lf 1220629) (lf 1220629)) (lf 12953518256) (lf 8121139304) (lf 954868679756480556)) (node (node (lf 15944730714125) (lf 7453178242589612261398) (lf 15944730714125) (lf 15944730714125)) (lf 5436465227) (lf 3195211) (lf 954868679756480566)) (node (node (lf 11208532105) (lf 936849888569327652) (lf 11208532105) (lf 11208532105)) (lf 1108007568218308758) (lf 8486204919017992585240) (lf 105560633278528)))) (node (node (node (node (lf 1597575) (lf 7517012040) (lf 1597575) (lf 1597575)) (node (lf 102266259726498) (lf 7231979454286396899370) (lf 102266259726498) (lf 102266259726498)) (lf 69825498701915) (lf 810731503327019032)) (node (node (lf 1187975) (lf 855758700152094728) (lf 1187975) (lf 1187975)) (lf 12953526453) (lf 16040878283) (lf 864776894657511452)) (node (node (lf 7822230220957885309074) (lf 76972793528332) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 97926681079912863791333380) (lf 3162383) (lf 98962757828660)) (node (node (lf 10671579287) (lf 855766399552307222) (lf 10671579287) (lf 10671579287)) (lf 1712209) (lf 1008889888475185176) (lf 1008926169741606966))) (node (node (node (lf 11074084997) (lf 136347495825484) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 1071965575314260038) (lf 4228243495) (lf 4228243495)) (lf 6510215200) (lf 837753101091291160)) (node (node (lf 3288473609) (lf 7305766411889671651336) (lf 3288473609) (lf 3288473609)) (lf 104466155454618) (lf 62129856913489) (lf 9150539909450900865052)) (node (node (lf 18143619751945) (lf 7231817312605183361044) (lf 18143619751945) (lf 18143619751945)) (lf 1035941177349128326) (lf 3326235) (lf 98962757976116)) (node (node (lf 87046201075363972919787536) (lf 882790196339834906) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1745107) (lf 105562176553024) (lf 9150449853951027707962))) (node (node (node (lf 1630343) (lf 123152819322976) (lf 1630343) (lf 1630343)) (node (lf 62126769446929) (lf 8191246189211708604484) (lf 62126769446929) (lf 62126769446929)) (lf 61029942616135) (lf 83570400526360)) (node (node (lf 1812127763) (lf 5534689831825006821388) (lf 1812127763) (lf 1812127763)) (lf 105565935485086) (lf 1859763) (lf 98962757812268)) (node (node (lf 102815008792731) (lf 7305793440084505690132) (lf 102815008792731) (lf 102815008792731)) (lf 14698537163) (lf 3211569) (lf 98964503035956)) (node (node (lf 12148056197) (lf 891820483057057824) (lf 12148056197) (lf 12148056197)) (lf 1728663) (lf 1117015861950873696) (lf 1116998268757803072))) (node (node (node (lf 80999653353768227677749252) (lf 5682263782215928414216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 837768498751226002) (lf 62129454243941) (lf 83570400722968)) (node (node (lf 46732801187861) (lf 675616912067182604) (lf 46732801187861) (lf 46732801187861)) (lf 5033746499) (lf 16712130745) (lf 8456306732)) (node (node (lf 86321998758028) (lf 909809593067241494) (lf 86321998758028) (lf 86321998758028)) (lf 5302214727) (lf 3342673) (lf 116553870278710)) (node (node (lf 12416589989) (lf 7305793448880598712356) (lf 12416589989) (lf 12416589989)) (lf 2040033) (lf 83566507950104) (lf 1116998268758130752))))))
set_option maxRecDepth 524288 in
private def p18274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc6124826a8a430c3418584e2847b01dc11e82b30a412af655e81e696df0e3419f4b6d80be02ca5b5c1a702692d3e11d81c500ee0154293855b169d2da612481a9166d2d9e0d48a8a96cb047409180e705212d8e17d832e96c300ac0ba8ab496bf079c009833096bb0e745a94b5b846a118426084b29517095c5454b59888e11ea0f4c53103d12bde57b81bc96af00941924b5584e60ada54dc23508c2130454d81e696a7095c25e4b5182522c2c0ad4b4f84322d3615882d68a7b056429e82189697144c033403f807e2cfa071c0e302692bc612b8b34842f08cc578821696932a440944b4785620b8c16b4b4580c615562878ad10b210c1e03b822103861552182c307060a138a5a1c063157e2b2a56fc25705bd00d605d8035044e2b7a5a0c3a506d92cee18b83d09657153c548812c964704f45654ae795ce0cc258fc0df02592c760cb8ac48aab08cc2aa4adf80e62b7a55bc055156d2b4e02a8ad2963300f459f4b1780f22c7a589c2351631142602b850895830dec5604ae1846e2b82586c07916552c261c48b1695cb08fc5914ae387022b8a378c05f167516460c68b128b1f0634586458d86f22c722c5c23b15c9019e028806680c70144031406580a201920acc07502b1079602a81e4842f01dc10b415b80ea056a0aec07502b90cce02b83328663015c198407f80e601fa1acc07906b10cbe02b832e866f015c19b433580ae0cd20f5c05503d507a602a81e8825b014c096412980a604a2095c0530255049e029812686af01e41ab408180e6020210cc07704310d6e03c835a8a8f163c2a345898b221bc22bac5910ae915962b2858c8b0b15942c2457f8aca15fa2c1c5830b15161e2c185868b0316242c045458b12151255ac0bd00a22ad2565c0df00a62b2a53cc05d14f107c602e81f0867f017c19f413580b604d2538c05d14e115562aa8216956b2c24031455f889a009a2acc23701860b9413045578abe155a038c03b00b20324038452b8b2214ac589453d8ab214f22bcc5650af114de2c885368a43148410c4a7f808229fa04ec09d09862ad20f3c05503cd2cfe02c80708a4b149404e4b3d80aa0a645694b3b81a62ce61c680b2966f034c353c38f01651a7634e82cd0d4d2cd61cd80b29667099c0594b31819e02ca597c0770a152cb62b4850e8ad714e42b5408b819a022a595c2ff06b52b4e569809c9653034c59345938ad615de2c98576964f0914059451f80a2027428f85910a1e019c0028ab68adb09241704523813a147c29185910b1e143c2b68065000e0cba592c05d048e02ca591c19500ea2c8a022c0450119154614c85509647037c590c2990a152c7e05f837f15d52c6e1bb805105fe2c6a58ec05116370d241984b19817e0e142318aea8a5314a404e4b178a06109a58ac09d0a3e164428780669627014409e812895d70d2c37dc05115d51bc628f809c8dcb1bc437d82d30dc92ad655a8264956f2adc0f34b0f80a22c3a588c5130ac101a60288068961f00bc0314b0d827a02f411a855095c30b941324ac188720eba2a8c05115c2160c2a881e5001e00145604ae180a2145c2998ae095a72b4c0f44b0b95b614ea2adc5830ab515ce2b2857296132bdc0dd421580ee08522acc5890ab12bbe0658aee960f0ef41e945278a4e027254bc139050909c613882848aab155454b8260960b0b341734b0384e60b4c15b4b0184e20ada57fc39101652bf61ce843495f7016c0d281348a430274290855695f316442aa454d8b1e153257bc5430a27163c2894af5827a06ea285c0530a152bce13882828a5f06a41fb450b813a148c285852f02592bc62ab855f04c5146e2c9851a95df01140424ae580ee01540e28ae5042e152c56bc5930aad2b4e56b854c8a930154572450d808e0222284c5490aa21424286850f0ae22b4a576c52301392bae04e851f0a461424285850f0ada2b4e569806695d3163c2b64ae78aa2160c2b84ae5838a079a571c2ff066d2b860318003024d2b7e03f82610a36157e2c9855e95bb0e2c0594ad995b2027256acad501392b6e2c7852e95b314bc56bc58f0a452b562928a91024d158e286856295a7001c1984ad18b2214aa562c05315892ace031809d1566143a567c5890a792b3612982e0957b2af42a44acb8326049a564c5910a9114e62c985388ad316442b44ac7813a14e4290c5930a412b1606f8ac3813a148c285852f025114c629885890a9d2b060938063157f14ac55ec5910a1d2aee2868550957303140dd4ab78aa202742868526956b1574559c5910a3d2ac605080a305c12abe276850485b7139c27c42d985b602b416c41cf892213da0e6c1cd039e138a556c3a908752aae13482f69553139c2834aa789de141a552c1b705d1044613a811105252a8e07980f109c50ee6127821e87630ec405283b8853713bc166829a9543005c0118322953f0fc41f680f495070c245414a9d853e0a4254dc2631533152454bc5910ab92a5605080a508692a4e2b78a918b1214c2547c27505212a36055802695170e740594a8981c60472543c38f076d2a1612584bc95070e4c1b14a7d860629f2540c38d00be0c0419f4a7f80b203440384a7d87160d8a53dc1cb043d29e62388a7094ef13ac27d4a7587860f140134a7384ba132215ac273058e0ad2538c1cb049a07c2537c25d045129b61d283a91071) (ReplayFast.packedGroup 6 0xd241a5896d12de11041db45558aaa2c3a612c3ff0b29222602c8c251111176e24785da984b016461384411849309e02c894d184b305c4434c23886e0b7421d4c218686231a60fc5a3183b11f427e4551847e15422d0c5a10b2a016c43f814f18420d1460e8c1f13c930862ca805f00b626b44f48c1f827a22a22d0c05f0b2a016c1a8834b183e21fc0a789a1027a168260fc59500be21fc4ef4c1d90fe269a2d0c5a308fb123c2d0447988fa135c23c49c980562aca4c8c991027a2722609cc1318370d441a28a3c982728cc1a58a3696a328e4595c345146926e6006833686af017c4a68a3885bb017c02c835705ba244e45988ad86a628f21d5c3ab137205dc48c43ab82f205cc48942dd85ba0d3c1ab859500be016c1d588ad10fe2b164d0813d13bd22b61d582dd06a60d5c02f805b115a04ec4d648ad86ae0b741a988ab80be259a1d5c2dd06ae0eac455835300be016c4d68967005a03645a289e891570b741a98595029e22a627e85a28b370a6411f8ad885bb0d5c02c805f11a22b141d083ab0b3604dc0a788851146016402f805b111e063406c805d115202ac05480a7158608ec11f8235115622fc45682ed086a0b7420582bb16a2225a562c05900be02ac053807900ea233444b8895882610d22cdc05f06ae0164451859500be0d5c02c805b111e0e8c469834d118a21fc44281390b3522060e08c0486af0d241a383a10746016445c8347069201642ca8341119621fc4458b2b182a02ac0538435181a04e41a3834900b216541a088cb10fe222c60a8b2b06ae303243fc14f07ae10221abc18d081603645a88129113614b4209857711ae0bfc1ab487983262b1243bc3bd07a1171e2df888110ea05d443f45bf8b7e21e40bb88948b7f05e40b988768b4b302c459459592f216942ca813707f6304c2e385bf0879304e09b801d002a304c6068c150272305c09082a71833017c02c88b3068e22e260bc05f00b2222c1a388849707004c0028b82982b017c02d805911260d1c4474c1380be016c1a98349135a04f44f44c0d80be016445383471145302e1a4834f14652cae02f8059165629ac1a988d096570d241a388dc92f313cc5f545c381fa0f522d2c5950b8616924a1c139111924de4a1813d027e24da4a1c943027625e24d8cb2b03d5260e4488139110d170e1fd83e30a0225341558137003e005419189831362278460685c30b8926c609b805f00b604f460585be9307017c02c88a511b6233c46383430b7d16961fd85a4929b02ac04f83b68b4b13cc280859500b202ac04f85a5076e23622d2c2ab026e007400a894d0b2e16924a6c05f00b626c44d58983069616fa2d2c13b027a25322cbc2a7024116562018bdd0b4a13fc5f585970b2a30461668aa6981f059c0c045bf8b8e16640db85be927304f409f8938981b27841a889ee981726a44d7c34b135d302628a856f06920cbc0038064980f128c2528474980b08d455b45098a12079a601c1c1180309040f34b4b875a2d2c2be4a8d951a0cfa5ffc39b067d2ff625c844708e92fee206815c963f064c58f4bf980a6066c293431187920c442714bf7847607aa5fac19902592d460c980df02e604e45a84945928a12ca5f9c1af05d12fc626683d297df0c64247845497db115c26584f897d70aac2804be983060604021808897cf120c5f2c44508a92f8e13c81090529103e20f840e97c30b341744bdf808e023255ecabd00cd2f76279850097b708ec2c44b6183162d825ecc3a708752f5e18e83d097ab13ac27c4bd384de03e41424bd184de0a125c2c383096e25162c18526921f0dfc5c241d3921e074c4a281771229243e48789b4927b107c208490f927a05e448741d382e605d447741d183a2074c2714bcf80ee08cc2934bcd86fe0bfc19b85938b260d6a5e5c38305fe119419b4bc980f20e042c44bc7847e06745764bc5821e0a5a412c0430b810d8e5c78362839309140e4821e903f123c2458824890b12142448481103d2f0e245845a8ba70fdc1dd83d08b872f0c2e1831b0ba52f0e18e83170b912f061b3836511e12efe12e82e696ff2dfc1974bbd86c6129a5ddc37906922ee65968334976f00ac5dac36701012ece23881f082b3064c06f81589763093c0594baf81b2037c4704ac380a62b0a5d6c04d004d155e11982610aae08525d5c38708be0cc25d4c4c304c92e9e1c98ba695b3063456c812a972b068415d8b948bd30aec1dc45e780fa0dca2f2c2c504260af22f0c3f90645170606580888b730e7454245ad821a0a4a091c0e502d1047e0918017023d0a8e12782de845717842d685e50bd2179c0398077045a08ac0ec825904ba16e42e082a305ed2e9e184833e974b01cc03b8ba383b208b2195c4d108b10c86190801b06552e860668088973f09bc1414b9d883e10f21b8c07900e60c741b84b9b87820f625ccc26f059a0a722f4c5e9172f139c27d4b95849e0b725c9c1b7087d2e460b38b8f878e105a5c6c11705292e2e03c8073074e0dba5c4c0550ae22ba455d8aed0016079a5c3c079070616225c2c2ff06962e0e1988b2d965a019a549c05315c62a4c0964b81806202fc1a8806696ff2cb4032443188620f1c20a4b7d814a111c5a94b7b897e117c2594b7983320a640934b77878e10a420a42178442070c10b4b7581620ed22afc44f0abd2dce233846d09c5)) (q (ReplayFast.packedGroup 6 0xd2c45545e3832e2fea240c481103d17760628ac08baf030c57045d586fe2c322e5c19d161116ee02b8ae289ff068c27f45b3834621fa2d7c1a5159916ae12a8bb28b5306a456f45a7849a29ea1b7c36f0bc616cc2d781d900e601dc11685ae86e31194284436f8b66169c1b78b8b0b550dbe2d985a707f216a41b8807900e60dbc2e5437186e2169a2d4c07300ee16a45d185d68b5701cc03b85ab174617722dac1670b39169e2ea8ba50b4d16ce2da807900e616cc2dd836f874a0dba291c523000200345bf48a389be11ea450c13d0aa1225605f850891232afc032455984421562284cb830a11223e1ce81a9086920760e28bf68bc30c742f345df891a121c24888688ba70d240de45a38e7e202407f86b48b4311fc246848b104d121641084851039167e02c80c9151516761e084168247068c09145958896009a18fc2c105c100e601c834d08a60c7a27fc39511290c8e27a847485bb069416f414f838e07c2055cb0b02b9021e13784d480ff1194600401f82f201fa00ac5a100b6005402c801f182a224200fc087002a016c1a489ae802b021c00f834506920d2c00a85a114c9007e00a814f010e016400f81391141007e00a8087003e01644a68962803f02ac00f83ff0b45007e0558c1c802b00540a7801f05ba04ec02c85a111490b7616e83fb115a0b7427f83150156017c02d859d07fe165420e85d285bb02ac60f401f8156053c09c8c1f07f6177a00ac0ab029e007c00a832302720b742f0859e8647021c1a48c0c815702ac00f801507fa0c8a43fc41302d511f60c6887e815711f44b080ab013e10041db447d911e11f4055809f003e00541d98407064511f623e808706960d144f2447d829e04dc23e488f810e053c09b847d06920d2c4f7447d81b211f243fc0c3158521ee0cd812880ff089c03f459784ba0baa0dec597069e0d445344087810e017c0de89e900be0d4c2d089e686af0ba413041bd90f60b74043835306ae053c05e802d037a21fa16ec43705b921fe02f805b135921ee2d08087029e016c02f89a901b204fc23ec0bd005a2d121abc5a1029e027c02f801502e205e41ab808512610d5e0a78171010e0d4c0bc805f06ae24ca0dec18d08f9021e02f8059029e228c43f895f086e016402f805b111e063406c813902522b6c2a1809f002a03140de817102f2021c43d487f80b2017c02d888f029e228c0c680d9027204a456d8543129a233c06282dd037a05c40bc835710f50b7621c82dc86af027c00a8084829f02ac04f8357076e21fc0a7896180be01644b189611189258e45588cb0682236a4b0c8cf069a234a450c8a100b20d0c453495f8b42233a1abc357083a168422148ab868e3082454c3411195163e14c858e88fb04f457b8062829f11f41a888a912be053c455495f90fe25820a7c47d00620d441a788a906ae017c02d801d002a053c4d68a690336253421b89e9017a04f403185150a8a06f40b883f9023911f6454887f00be11f42cbca5d06a6298223ec94d00be21fc4548a3312be053c02d89a1003a00544ef813d12c611f42d184050b2d258e43f88a900be2982454c8a906960d1443f805b13ca04f44d3496180be304a454c87f00be304c43f8345069622a40a78960915321fc1a28349069602ac04f88a9076e2992454c3ff115121fe055809f003e005443f832307ae259c1a4834b12c625b24b3c059003e005419183d70156027c60b888712c717841d948858aee0d6243fc05f00b2168443f896312ce22122c2c529084b1614212496589560b3455748ad8b4201644568965134622da4b2c8ad06923062456c05900be22cc4568a38922702fc11a88c98b122b0c287800300c522260e28ab68bb707641434549847615222d0c0ab013e0ed21abc3571112017c02c801f002a16842ed844111a223741a189131191176e44485a10bb625944d2834100b221fc46549a58bb6168402c888911b6259602c83470686231c43fc3d70bbd176e2d0888900be016400f8015119e176c1a689131189176e2d0805900be234a2d0c3571112308c2d083f9068a0d441a7831500be176c2208a6a8bb7017c02d801d002a2d444d4814f024204744f3828f02e202f409e818d0bb628122d0c3571112308c02f887f088216840a789651472268e1a58a4692cb017c1a488ac8b430d5c611888910fe110402f801f002a16844898c0b146916864448357184621fc22089650b420fe405e805f00b6007400a8121023a0a3c0b885df13460d244d089a513fd268e05e805b134628044d2c18d0bb5259602f801f002a244c4ef834913c121fe00f801510fe244c4f1487f8b42017c02d801d002a02f443f8a5f147626ac1eb814f031a048408e828f02e2176c503487f86960fe453385df803e005419345db95ee2c3a2d0c01f002a244c02f805b0b420d2456245a18b42268c09e89e08b4311044d2813d13c50d5e1ab8c23111216842ca85df0156027c02c887f0bb6232c1a083b711b521fe2ef805910fe176c45c45a180be007c00a85a11826244e1eb832686af0d5c444805f122616846094913984616542ef805f00b2176c469435791120d5c2ca805f00b221fc48943578b2a222443f83569113017c02c8889110a25944b1896786a6259a4b2c889184625924b7c3bf07b1259602f896512ce11042ca85db0bbd2226055809f1112) (ReplayFast.packedGroup 6 0x1ee60fa88ec8efb23ec22f877d11c905260a488ec8f63238c0c588e10f5b0524627477b80fe23ca0a2c14511d91de623282fb070e0cda3b7c9ab0ff11db63bd87d5058e1ec2379c7ad0ff60b1c3e946ef8dde1de416987ba8ddf0b34164876c8dcb1dec16682c90edd0f761f383dd09c51b8e37286e30dde0b1c37941cd87da0fbc0e646518c4a1ee432847b5829e0842312c6250c691dce3b987b4910b02f457a47eb8fd6089411089048fd72404111898a86d71a6c335436987ea138a1b2c36512d20da447b436586d60d9447a457b910a15ea312c6250c4d1a6e4f38b090d3505a607881688ed30b343b447cd8f3a1f3416387ea956b06dc4d148a9869222a24c7c3bf1695254e112822312a525064e3813d131d06f61a581bc87570eac4a048a389b6228a2ddc8e508a623c22b5c5bb0ad6178a315c41918d21052308c191156917b6308862b01fe17b25d4c0cd07160ed25abc1f1040d2c4631081d90d0126de35f80fd0d310276063809c922f13bc1698504922328444cb82991461048e20c81230829098600c8b5682430b04145827d024100d61728237006903261308b0e807700ec06447fd934e1a2a3fac4630fe91ef627a8ba918c6009a3bdc7fd0f7a0b4c3bd4371870e0dc20bbc91102ee05cc48b4911922205e44db494191e625240ba894082b7037c0ad41d183a2087a130cb1104c125d60c7897498db0bfc1bf833098d7028405783b48d93005c3644c69834605a204ec2390139155e0e182210aad0c1e47588e5060e23a2364c023064909fe012802304fe0c12357c13911d917de36485f7036e1aba633c03d02411fd65c483310e070034366c013156d19f633e87f50ca206c4359467d8e061b340d7867c8e0706dc0d985fc83c31c0c380404d809a0782632cc49004e040c1494c6388920cec23d4c6186c2105262fc04d1731225611a8894962b014458a4c5d81b6062c0ad4a8781a211045434ae7817e019a175c0c705d503861c381c115cd036607080d907a52e161a28a64806704ec09c88a6803f00cc00f494d847225322cfc1a90b3d166e02a859a96ff01e45c24ad580a62b521b1c30306c52c7603a8b1c965b2cb41974ae788ca2b9c03f40058a9e1454031800503cd258609e896106922a442c8801100062dfa62dc07510f12a860258aa10239316607d83d289b3136426d80f4825f2e3c013810102c60f2c09740c98192022229cc5390a21315e23784e28c4b0b243124801882a106421881a301651ed63da880097470f9c2904943804e058c5d1493787920c4a097c12f01e9220e49b889d1286220a62ac22105cd26be27a89ae8dc70b3416486e28e4b0b1c3924c3d82ca30f2629c245043d296e4ee8a590872296a628c2750525313e0cf80eb02692e6618180268fb313bc5cc47b58fb20b1c3da48ad879603d20b0c161082d1df601788ac8ee71dcc3be476985921da2626c34706a622ca625c105004d312613b8279004d139e27384fa988f0fac1ef84e2922701544894c4584aa07c23bec7bf05a61df2621c117052d310608682968f730b1c321452380ae148a3bbc7b905a61dda3b9c2cd05921dca61fc0e701d2138a11ec1c5047930f61e784168e4f1c5416987268e8f1d1c1d1874088ef13d423b4c3b8146028416f4c39841e00fc1044871890621c261bc4e709ed1c0e5cb8702986b3064148431187920c441894c2d863a30b2619c429172130c638781d90ec530be1668bbe985b0c6c4034c2b863a0c6c4014c2994ee309e5cb87ac98470cec23a4c218112060a60fc4f509c6165622485949753112c5d44c1d891e13f25f3c1d9050e0a0c07b84d117ce0f6260cc1dd03be009a60bcad90f0d30561e484491695304e2778b7a981b2b643cf4c0982aa0602600c1b717c11046266841097f703f42694bf783b22e7c31a4be7862a11625e3c0190042048259ac05f1669176e07e85da978703f45e84bbb8302060c021812085430a842d647a394ee1e8a0c2c2a70a01011e023818485470b0415182be9767091415e4ba983da11ea5d2c1b705d51e5e27584e90f2d166600a8598968b2e3c15e44e789ce2d1239ec3a707521cf25d1c2bf171f09ec13e8026971709b41414b8389a20a0a5bdc41f0a0d10f60db843c96a30e8c21d4b4b89ea138a26ac3fd0d01114622884d486570cac1414b4589d213ac3d84b0b84da0af2584c0fb0c452bde26d84df08e92b8e2c3857095c32f443d54adf836606bc30d4ad983b22e7a116c07d04592b360d98be0958b05545c7436d87460db2560c31707a919d60d981af0ce9259e4b386ac955f02bc16f4a9394d62a2e00a8a7b94ee16f2535c0150ba1299e011801b024129861e48026864713741914a5f94ee1eb252ec4ef059a141251dcb970ec9216658388589467111423f8454940f13c423a4a0589e6138a4ffc72d059a1c5a4f3c0ff01fa17f24f1c13507ed277e013827d135f0f2c27149ad81fe03f42f7493d877a24f24d5c2c90fa126a636980ff10a1269e2558aae934b014c56c49a385920ba22d8c0150b61268618d8bc292cf06c432445c5802a17122f5c1b70bd51ffe0d987fe89a70f4c269828492c703045a5423d832a08f200fc0c3003d25860608c0892bf0c645f3494d818e2ea2498c055178d22b60608bba9157066c549487f870e2dea2e9c0d116310e7e1cf85d2903f))) (q (q (ReplayFast.packedGroup 6 0xe611a88e301860e6c0c68055028a117419f8ba707c20be418088f511f223c45e48bc10ace00e447d4145846a030c0c681c103ce2aec1f088f906f62fe4444801180f2243c474400d91ce0704479807f0a9e154c55d8a910ae60e1c120846500aa238c19b800d0022051447c8a8711ee078c4828526828b04dc43d814482a3092c57f4145828a237a05fcabb103902560a883ad10ea025463588f7014202fc09b8b3f008223c41a688fa817f31ac47b83ad10ea238c21c837b03c602fc47380550312147c46f81a5033e23bc470823f00ea14942a2859b037d147e63588f706f6238c0f1896111e602fc473851f034223bc11f82990af611745d388f500f2269228fc3ad10ea02fc473851f046a26aa28fc8e118d623dc1bd81e318b50eb604a8c6b11ee0c2e1a988fa812b31ac47b809506f6054647c896102630f8447940958a3e21d40a8851f10ea31ac47b88e3100623bc0d488f90872078c0988095017e239c0c480a1007e2cfc4728041038223c455b824111fa0eb4185480398d623dc0f1813112c223cc2bd8c788b370b944d5457b817e239c63588f703c602540c4823f1679025663588f703c602fc4738075012a23840cf81a111be07ac477451f91c631ac47b81e3017e239c28f807500020024470819f0342237c477813d11222de228fc8e318d623dc0f18131017e239c0c488a10a3e23e411f8235087223bc57880690a2a151417381be83c70314471413188ba078c0988874875b02fc473823b06cb128c474430b98d623dc47a836505fa15ec1d6413191c625844798c6b11ee02fc47380af01420cfc5d3801b06020c2c47a8b3f00f22f0409b813111be166c47781a10352238420d88f9081a200a0f1c45d12c223cc0c480af03c60cfc5d3830111ea23c403c8b6283c702fc473823f03c623bc5788abf16452d8e0188b1492c302fc473896111be0694477823f18d623dc47180c516c621d41a483790a12119447e80af015a321a5b1c0bf11ce015463588f712c2237c47180c506f2067c470807503120694477823f15da2ba40508147167e0104478834116c5258663588f711c603141bc80bf11ce01540c48c8911de06844708075191625844c5caed15d22b8c19a4961817e239c11a88eb18d623dc4718379018a25844c54c8b817e2af44734c8998d623dc4718379018a02fc473823f157a07aa4c5c98b10e9321e22e84bc990b23d422e8ba699072a442c84c81817a238a55fcabf00d131e61f488de95e30694471813d11bd228605f88e70312069c0d488df114223ba487c4a311e9228645088e2817f238c63c80bf031204f405e88df11da06940cf81a703ea07e447788e111f223ec47288eb046e01d401783e911e60d2c1c28b1490ff030c47140bf91da07f448780bf15a206240d281a111be2ebc09440bf8a1e02fc63c414f84722bc205fc8fb16b602b405f8069161e0d2c47288f3029e11c447e83e910fe237a591c1a50342238c59188de98ff16042b74c7d870e0e244798c7b87c223e263bc3e911e521fe63b88e310fe04f463cc1e910e931de0f48875121e31d609e88e2921f243c4714b5b965a23aa487c90f11f521fe0f481a911f20e240d088e110ea02f443f8c5a921f2cb44874b2396462382487cb5b11fa23ac064c87511de0b9411b80bd0f72239401780c9044223a453c8a7111e61174251890f11e92d6e43a80bd11de2cb447584c10bae15843dc8513161e2392596c1f911d92bc6260826490ff21d40488243047223bc47581a50342238c46f8baf027a07cc2aa88e48847017c0598bb10462094c12488e911ce23ac0e2887f03ce154c2b28b5a875f09041ba8399071a0e4c25b88f911ee23d41a980c106ee108c1d744938696026c048823105fe124c22e814f11ca00bc59644938122243c0178c6e85970e9c0df82cb05cd0bee47882fb092516ee0fd85bb11d507a60fe88ec825707a40954a9986a226c619f830111e121fe231846111e62bc447e40c791fa130c1be80c708ba08c41f488df00a606640f588e7049a23a443f8bce83d7066402982990ff62bb4285854d001e07aa3fdc009001626c2131c4c3018e08c4129824f11ce23a43fd88e50a922a641314c0580ee07146024b1f8462091c12488e711de071414c81eb0a622c7a1dbc8fd0162028c1be8387071223dc47988f90676111c5de8429076d31ce5a381be98e30bb42d44b47826e04f409a88de842b08cc11080c9168e0852637c8ed03ea2392634c46111f52eb63e988e49663003c0f34b2980b22cc2584c349088223da57ac235047623ac59488e8860b0c145d64905831a2412571c34711f52af623188fa9553003c0f249e78182019a4d5c8eb131708144764969818e13141d745bb859e23ea131c22104c5124e22f88f10b760d0c5d58ae30925222603b8888929b23a45ca88e0920b0f9446f47fb920a1fea4a2c01300fd05460a888ec920b031c120834906e124062608461046a240400581e70aa615942594901846a01544a2487f8b0612ca3fdc8750fa7080c47647bb91be0fc447c45878002002c55e437780f20ddc28f44958f6223b2167c7bb129a117c1a3823906f20b3c19885710b0621fa167c4c30472031c22f834706f2015c00683350ae22ba42c385830afa2bb424a84b7075e0b3c2118aa88f77117c1a383790ac22ba419a477d8efa) (ReplayFast.packedGroup 6 0xe641c9838d11f223d447b819b00f2078c285406580fe237c0378023002e025419f845d01de23dc032887508d203444718b3f031a07bc09b812b11cd019603288eb00460f2c19f807f11be035c1f088f9033604b45488c7510fe117403f88df00de001447383ad08e203c447e88e10712316a032c0ef11ee008c19f801d012a019406986f102a22c9c1db40ef98f6078c011833f08ba0f2c03f88df00de035c0cd837b0a1601d43fd88e111ce03c41d6406580fe237c06b802300ca091c124824511ce23bc474833f08ba2fd4298881c80cb01fc46f806f01ae007404a80b30de22ca405a88f710ea238c09e818d024e2b5454880010a2a0c2c03240ed965a239a075c53b0a9a0714048c29903c901fe03780d701d603b407788e100ea02440d6807f11fa092c12b825104aa23ac47788e911ce21fc1598055047a23cc1f888f90ace23d42f18381158d08f6048807f11fa0954473825111d20714037823d157a079a11ec09100fe23f412a88e701d6238412b88ef04a223a415981c500de0fca03fc09100fe23ac122824711d2239c11e854b058611742a442c3847a152c048807f11d6091c473824511d207143bd809100fe23ac12388e701d6238412488ef048a23a415980ed05862a7c47c88fb0a0611843ea423d81d62384048807f11d60924477824511d20acc12388e7038a01bc1b2407f847a23cc03f88e7012202c401181ef067d08f603f88e7047a21d402880eb11c2024412988ef10fe06b403a806f070e149c2b182f905ca238a17cc87f029e23ea11ec0eb11c2024403f88e704a623bc12688e9056623bc47182e510fe155c0fb88e480ff21fc1f288f9071206b402a80eb11c201d4037851e8027004c03f41ad81d623840cb835a8123238c18f88fd075e03ac470818b0122239c18f88fd18d20244473806f003a02540d680b3016a0be4479823d11ea03bc076888911d212941b442f9863e23f400e8095035a02cc05a809111ce03ac470807500de11941c388e303162e24212401380260cda11ec31f11fa0e0c00e8095035a02cc05a823d11de0244473805501d6238403a80ed00de035c17c88f3153e0b8447c82b1032e2b1c2f1431f835a12f404a80eb01da03bc11e88ef063e23d45b982f911e50c7e251831e85f3007404a81ad016602d411e88ef0122239c07588e100de035c1bf82f906b70f9447c42f980aa01d40cb8525159e0be217ec5250b02109a0d6c2fd012203ac07781e30aca23dc1c7838b083606b4198cc8110e906b647081e311ee0e2c47a838f11f210341c688fd02fe11e447180c311d6239c0f188f7071a23cc23286c5035a0804338800d11c90bf624a83750122239c02a80eb11c201d403780170a4e2bb42948abb15d215e41fa88fd05fa0e4c1c588f311ee11944a280a50b1a21d40a38b3e85fb03ac470807500de0dd404888e700aa14a42bc83f511ea23f41ba807500de0154294857915da2ba4293858305fa103447c8399071e23cc47b846505fe12cc19883a506b10bf61ba8023002e0d6c17e832511e10fd61ba839b073a0e5c47988f911ea103458643f38a960d9656b8218847b14d41b2856501d6238404888e701da03bc2a7805507e6138c250823c86cb14d42b280eb11c201d403781950122239c02a80ed01de153c294857906ca2b3c06b88f90af623d420685e3056623a425084e306b60bfc1fa88f28af7238402a84a3047b08f4474454f8a9e23e41c2838111e623d42b3c49f06d1153e1f888f30a9e0dfc47a454f893e0fcc2714365804603b4077853501d623840ca807500de024447380550aca14941ba854f0ace23cc1bf88f5097a11742a483648acf2dcc5ff4565803a025405a81e301660e4447b453581d6238404888e7003a025447e8535016a078c05988f7071a0e3c1c588f311f223d42068bcb18fe172a29ac8fd01d623840ca809111ce015403a806f075e147e5768ae907d223cc23284258d9a0cda1d7c0ed01d60e241c388f9153e23ca048c0ef01da00840f8809111e60eb6235847309c5024607780ed004207c41d788fd08ba03ac470806f075a07a443a8091070e078c47b838b071e23d447c88fb05fe10341a58593066102460f4809110e90eb607780ed004207c41d788fd003a025405983ad10ea16ec06888f6875b007404a80b3016a03bc076802103e203ac470806f01230ebc47e838708ba01d447d834b092a1bea037c02104620eb421288fd03e201bc46f80ed01de0eba037c231003a025421288fd00420eb40f884b9016623ec28f88f3012e035c048806f10ea31d4094406f83fa07ec068806f11c623ac47b86af098a0d1c32b40918462007404a842511fa00841d681f1097202cc47d845d0a3e23cc04d80910a6a2a442b985150a7e0d1c19a453f91ee03444718875027a0d2c034451f875a147c21288fc8a3f00842d54425884a0eb2234c01d01a22ce2212c23916b50ee60f883af88d2315a1d6c8e7047623a411f88ef075a0aec011801d002e2e3c12088fd004212841d788f90796277c1f980f4875f239c11d88e9048223f425188f5047e23bc1d682bb11c20ac400e88e306fa23dc04d809701ae10e420685e3084a14fa1d6c8e7047e23bc11d88e900420ee21bec24111fa02541c88af485f3178c0dfc2b105c1067e230824103ce154c2bf8565075d05161be824315d9)) (q (ReplayFast.packedGroup 6 0x11c40e681f080df02540098baf11c206fc0324053802604f404980990136004404a858f11de16a417082e30562014c5d788e100ca10dc6398b5d0a8a117400240658132223c20580ab0b21014e00882b9003a23d41bf88f307da0fbc24b84e2803b061c2d9401384aa095c473858f11dd004603288f300262384008838506fe0de447c88f511ee110427f401180a6004447c80eb003a239c03288f300fe237c03788e3031a03ba047c18d11c5014e00e88e700ca23cc03f88df00de014c04780f311fa11940f588ef0492093c47588e904c6152447b85530ae62f2c3bc88f514fa23c2047c0b1003a239c00888f900ca23cc03f88df01ae023c0f1887f11ee23ac095824b048a04b447e88e90a66119405f40f3803a239c03f88df00de035c12b825111de23a40cc8299165d014e00e88e7002223e400988e100fe237c03780d7082623d403c805301e623f412b88ef03322c82079c01311c2004447c841311ea102c00e88e700ca23cc2328bcc80a702c400888f900fe237c06b808f03c621fc47b88eb025604b4296857701e5007600e824d11d201dc037824711d621fc03f88df00a6094c477819915da2b6c06b88e31586164435781fd10e903ce00988e100ca23cc20584130baa23d200ec01311c203cc0788021003a0ee447e401d803a03d443a80650efa23ca07ac0650b7623ca00ec01111f203ac03f88df003a025447b838f11c602cc0c680d110ea04f400888f90026238403288f300fe237c03780d71586148c03c834511ea23c42098a7c81d7007404a80b503c602cc1c788f680230044473807f11be066c03288f300de2cb447588ed10fe07f40fa80eb10ea239401780670a32049c58a857308ba26e2075c1fd11f60d2c43a401191c603d4475806511e6004447e846500fe237c03788ed01d602f40ae40eb833603aa008c011047a238a008c077002108f607a88eb0496159403f88df033601bc06b8ac3027a1abc0aec20510e904a623280ea81eb21fc03f88df03360194479806f01df2af4075cb890e060cda009c0ef11de004c47580eb003a025403f81550046005c1708b8f115903be00980ef11d5004e00988fd00fe237c03a806511e601bc00e80950496159407a80b31652034c43a88e311ee04f41bc887881eb004c47e807f11be064c03a806511e6014c0378375072e0e4429488f511ee15cc17f8ae3065d03be075887f01de239c03f88df15ca0194479807f11be007404a837506f202cc47b80d110ea163c47140eb90fe004c47e80ef11ce01fc46f819300ca23cc03780d7012a095c12888ef11d20a6415980eb025205741c28379081623e447b844115f9004e07788e700fe237c0c9806511e601bc2328387002603d4475887f05860a6411e88ee81eb004c03288f301de239c232807f11be091458f88e88027019447980ef11ce119403f88df01ae007404a8013016a078c43f80f5016623dc4758299071e0e2c47788ed11f223d41768b4d0ad5004e03288f3070e03bc473846500fe237c0c9807500a601bc2938529157615cc00942c380ca23cc1c3807f11be064c037807501de239c2328ad281eb0194479807f11be035c00e8095016a078c05988f7071e0e2c47c88ab11e903be01080ef01ea21fc47581ad848e07c207ac0ef01ea01fc46f819300ea0194479806f035a23f447681fd11f621d422f8aea835b03bc0108c4481eb01944798021070e311447e40ef82aa01fc03280ef058623dc0aa80f504a606b403f88df0326019447980d7003a02541c888fb0166238c29f80d10a1e14ac43a42c382aa03d412981ad08ba01fc46f819300ea0194479805300de0de44c541ad80ca01fc2b280ee81eb03d447d412980fe237c03a819301ae01bc28540f582aa0194479807f11be007404a80ef04aa03d41ba8379016623dc06980d111c623ac43a813d019103d603f806502aa03bc12a856508ba01fc46f819300ea0194479806f11da07f4575887481df136457b847509ba03d2032c07f11be014c037806501de117409481ad11ce11c447e88fb0586238403a819305ae149c2b1858305f223bc59688eb0982053c16684b685f303bc0d688e703de11cc2358023002e0074010809513be0b8216bc0ef035a239c0f7801d012a02d40f180b3071a23da161c0f101e60eb20d6c07f11be06b40cd8c7a835b008c00e801700fe237c032829911de01bc077845d025208f404a88ed035a23ac17682d7171e1bc447b81e3111223a45ca88ac835b01fc46f81ad10ea03bc22e806f01ae21fc471813d1692001211ec249049e23ac474887f111106b6032807f11be08f40f2809501de04a403f88df11c606340d6846911ee078c22e88ed040a080c47588e511f62204480807511fa23842368467154506b622e824903de093c47588e711d221fc6024129825221d4032807f11be06b411ec8ef053207960f488e6835b04a443a837501de007404a81ad01662ec412b83b6835b03441f088f706f623e2094c07f11be31d4049809901de117403f88df00de035c0948a91000a239c2388c7d11f904ae03f88df003a025409540ef804603bc19f412b96d2034c4778b250532239a093c06f14e223a403b8b1481df01fc46f806f01ae005c052837507320e4c1c688f911ea23dc0cd807903c62b0c09b8b3f18ea21d2032c07f11be01bc06b806506ea) (ReplayFast.packedGroup 6 0x21d4477819911c604f40328b5b000e02d4006887500a2004c46f88ef03320024576854d15b6004447382990122003c5fa40118026237c4778199001a21d40288007016a00242c4850f001623c40188029005e23940e380070146027c0068875002207c422e802717320c0447a88f3162e23ea018c01311be23bc0cc800d10ea014400380b50012004404a80391565002e006887500620162004c8ef0026237c000800b0012239402c850f159202443dc88e680b3001c05a800d10ea004404a803900c50026471800d10ea002400988df000e02d409e855480a730ec4774013802202540a48134800f001c479805300260e6402c88f88027019c47780530026001c479805f012a01fc46f819b11f22d9c04988fc80cf014c00380bf11e5014e04c88f70026001c479805300ce239c11a800d10ea21fc04e88f100620d3c58a858700f2321204ec00711e60c0404e88e9013223dc00388f300be014c04a80c9067e2ec405988ef04a2031a064c00d10ea0144029887f00ce239c11a800711e60e4c47a839911f22f242ae809911ee0e6c47e84c304ca0b8c058809501920b7c47740c980a6019c473823510fe003443a8051000e23cc1c988f5073223e45e4855d013223dc1cd88fd0986175c471409d813223dc009800711e6014c03388e7046a003443a887f00a2025403b81c511122f3c576845d0ab6160c28980c911e20c045ff833f11fa02c4261809d043212d417182c9169e23ba064c031069e279a04cc013000e23cc02f805300ce239c11a800d10ea21fc0288095071a026447d80b304a223a403b80c915da2224289845d17022a0447840c98132001c479805f071a025405982570191026647d809911ea01e447e800711e60e34009805300ce239c11a800d10ea21fc02880950982118421188ef01922dfc5c38ad3059a15740a740c991de02fe0cc819d0f75026600388f3174e1174033800711e6014c47e809911de004c473823510fe07ac63c4099800e23cc1c68013012a024e21188fa802701fc46f800711e6017c029800d10ea025463e88fd012623e41bd838111ee23d456e801311c5024e003813080ff31dc003c07f0132001a03fc00d10ea014c43f806711ce08d455e809311f5001e05f805b00fe0dfc1c288f5000e23e203fc05300ce239c11a887f01dd001e03f88f7071e003443a809515ba001c58483b2800f014c03388e7046a003443a887f06e223f447d825108c623a42a48553159215cc2878333000e2b9a05fc07f11ee014c03388e7046a003443a887f11be02fc22e80c911fa23ec049838500390326029806711ce08d443f80c8817f014c03388e7046a21fc05f88fd01930e1c09440bf91be01fc47b805300ce239c006887511f6118c1a5822b112a2c4c00ec01d11f101fe029806711ce08d4006887510fe0d241bc8abd0a11019e033824d11d2095447e805310fe23ec26087b9042e2392033c05d012a019c47b8add11ea02fc03f88f2817f019c47b805d012a2ce203fc06711ee017404a807f0d4e23e203fc06711ee017447d8053001a21d404a80b3072223f422f8239162e016602c88ec80cf01740298259012a23ec059807f11f6019c19e88f280cf014c16784b911f901663d8819b11bd014e47588fb01da014c04a846108c623f4479824b1669014e006887500a6017402f8c8111ce23cc1a588ed03fe23940e0802f00ce143c2b48ac903ce026c19a405380a623f40068095017e0324473847900b22c9c05988e90662092403b854911de15341f08c7d126223e2064c0bf001a21d404a8b25067a23cc0f988e51902032205fc0bf01d903260068875069600bc1ba8bb8817f014c47e800d10ea02541208059164e23a419885491592143c05f88f3070e024a05fc00d10ea2a64006887500ce00c44d840598482003443a809501620dd402c809311e61bc41cc839311ee23e447a84bf06a60ddc0cf8197033a071447088ef11d20aec0e481c111c9024e1a5850880b300341984053801a21d404a8053049623dc05981e306a60e6c1cb88f311ea2c6c2b98519001a21d4008809500d200e65a388e2801b26ac3e9809311fa016401c88f701a20254006838d016623940f288fb098208c443f88e308c207040f38a9b0a9a08842b088e90bae093c477409380b200e447b80d1012a00341c680b310fe0964471825104ae23bc17287d3060d003601c88f701a2238c02c809511e6024c00688fd072202cc12a825104ae239c47488ef0a9215342b0855917590036479803911ee23ec26087d311ca0bec53f81e90019024e06888fb00b20254231845f11ce23f412a8afe8073079447d803911be024c63b823506f20d1c23189690afa2ba42a68b5e807308d443f88fb11c6063401c88f306f20d1c3fa403991c6063447d887f015623b4480820311fa00e447240ab86f631ea049c8e308720d6a03fc8eb098a21fc0f881c70396239410b88e880df0d2c5d5405381a6054200ec8e310ea04f4029801d11d623b40378c7111dd01be049809900ba01962a888e680a70254029824b166d0076009813d01260264008809500ba017c47388f30b1e0dfc00a88ef11ea01a42d4851505c600741708545175e23841588c73086e0192029c8e310ea23ac02988e700de21d409e80c911f501be471887500a6239c009844100de13fc47a837f11e6)))) (q (q (q (ReplayFast.packedGroup 6 0xbda131c447131d091e56c86fc82f70b4c609409594ee2e5c3c3405f80be014c3c2882d0f8a05ec40a82d3154e107404a8b5482f71f1416984ef07f22dec40d409582aa167202fc05f00a620b43c287c505a605ea029c05314ee0252120cba9030d017e02f84fd101e20541de8262812b09043c0405f812a091c5cb880f10421e1440a827309de0ef402f409590460254415405389f20b6c02941e5897212ec059406783ca1dd40f280670f6d07960f282c70ed21e1a19bc3bf064d0cd608b8c5084ff09fc1924333841a08240678b3e8663313c0c04247848e1f120d0c1a103010c1e615881283cf09a41834015802a079a031c01500c502ae00a80aa81d300540744059802a0162197c0150b290c9e00a8c1e8073005401c431f802a2b72182c01506090c2e00a8c5e860f005459942fb802a1ef217cc01516890bb600a8c6485cb00544a1412f802a04ba16fc01517310b5e00a8c48859f005460c42cb802a2e3a161c01517610ad600a8b66856700545b440b3802a02ca013c015004d099600a8a7484c708ac1e8425190521f7c5df86fc849f31ac221424d83b20262123c7c109161f0a064c0c9160109063c1848b0f0908f6201865284770c745194233819a0ed2115c80f185a20820eac01503aa31840134223802a157a110c10303eb005461a40a7802a077460c844d03e9024600a81131895005600a8a9305562f745494075822e0f6202dc07900ea25da00ac05b002a029c1538090814f016c05382af0b620fec2e280150b7a029c5e1859881530b1c62a82b4814f016c00a8a8b055a174202fc45107a1017608b83d909c20a4a02dca930152029c16f80150b92016c00a85ce80b7017400a85bd0b9a11fc02d405d80be01742788b5880b7017402d89108433087416040478096011a10bc2a9155504ae09588db170a29a2095c39f0256234a10ac7d7091a1f120ffc85b083e21820fac4e303ab0f3c1e6802681e70c645a0402d81e614e40164195832a064c0c68199136906560ea818b032a25ea0eac97512e106760ea819d0d5107ae00885f901fe187a0f4c9530001018e16c8b8f054500b601680bd027e018a0f3c4e107860f1460c8b8c83cb1da43e340d5891e03520abc1571605078e34d836b0d8203e43a841d58d3a06760ce86b305a61a7a0e6c48d0da5072e3108b970c4507260e489b701f603e43a741c98cd217ec07f8620838f0b34164871283871c9439541bf89be11da0cfc2c716a9067616482c70d49065e4a78033130905ee5538b0302c31074562415d8fee1f3c55a886c82a319e432681b30bf1053e43287ff0da5052e214844282931bbc379413185922c02078c0f102d904ae1a388a882530634442401d89ea0072093c0d3000903d627a8c6281e705cc62e40ef8f6a083a076c14b0ba503ae56d854d15522de2074c1a11761035e2d28a3881ab13dc2658bee819303dc60440c7891a29ca05fc09b14e20af205ac941115d01ce0398051016e2722055c80106be02cc04fc43302c101fe1eb807e80f701ec3f58902813b08740ea409b84a607c204ccb8308ad025e18d83d48127024c5b382570352060c17082b916ba13d45be83db09c50256246848b1059024e20e8c251525024653d8a6a811f03e407e86aa80ff012c533832680f701ec3f58989044e263200cc01900420472033c2c705a61f82032c1830086060202cc0e914c1014e27587868073312427140038006177c018848f0912219a018c5df10d6177c438402f829a174a00ec4491845004e011801b0235004600880fb01fa1a5a008c6bd01f21d32006c70f0e160e9c3804007800e249c49182211249002e247845a8013189432882cd05a618da003c007143a08944fa4007844e088c4f94005849609aa001c485090216844144001800a239c596800511ce003443a800111d608e4119800311fa23a447988fb14e2124c2378c0711e900164768001047623a411f88ef048223f4003809f06fa23dc11a88eb0026237c006887511c604f404d8097016a0bb400288e5005e2c3c28a85190a8a15fc47d835318e22e5447c88e1087217745a182cb12c50016000823503fe23aa001c001046623a411c88fd046a29e4473400180020034018800701aa001447a88e3003a23cc00988df10ea002447380030a1e2b445648ba708ba2cc42c840058026237c006838307020042001c8e30012239c00988df001a21d409e8031000e0354000801d11e602d4031800b000623c4540845d19060012004cc6f0026237c0068875027a00c44758007016a028c04a8b0f0a1e145c57c8563007223a42ac800911dd00e628b8563006223ac000801d11e6001c05a8a7911fa23ec260814f0bae0b8c02940318002001c06988f7003a02ac479401d8026237c0068379070e0e1447b8011803a23f2000c01311be003443a8c750001003e13a82948013070c10a400180120004473800f00ee01d447488e1039617a2000c01311be003443a8c750026237c00380b5001a21d4028801105c6000428785150a8a238c0c688850b1201d40bd4001800e02d4006887500c600e400080308023002400988df0022023c01840398026023c46f4031806223ac00988df001a244c43a4031801223b4176800f002301dc03a894c801f004c46f800711c6063405a800d10ea014446440098026237c00380b5001a) (ReplayFast.packedGroup 6 0x7d4058833f01af035c03380b483eb09ac5ab41e583ca11dc0fa821085c304d4150c0ad04d60842127c291052e039c547827706f6048c12780a30142029410f8135053f10d426f84db07020c2419d84bd094d093e14b8423052209dc1bd829702320a4413b824f06760a7a127ca8f052e0fec1eb824f00bd0a7e2428332849f0ec406b412386c2048a11dc23b10c9092622684a6814f077c0ee80a707c6075211dc8471072218411d8862845b2164425420986be10c20dec8b913a204f44cb417585f621ba04dc5ff0c021824303817b0c1d00fe01f8b3f007a0a5a024c29f0092026c10082f6819f02544148827134e20b204dc29100920a5c01e82d704ee136c2708a8f019e0824177809b04a616bc170833b0a5d033e0248297007a033c0a68b3e809305d414f82f3049e012414f817505ee0bcc124840107f20e3c5558023079202cc09a842d0672110c1fb831f09ae0c8449b417582ea0a7c17b4175845a05d4024829f05422f742044175837a05d2167c36b109506f6146804903be06f2116c049053e045c02e83b3037b17040c34175853e012414884db18863104280840880930a7c17b8049053e0b3c1798c51037a0eb2024c2cf07f20c841678401053e0b3c217832707f2099c024828d15de075c1ff82e308360474072841306e20b541608003042608b422582f108921144232887d114e05d444d4413859e0a7c19383ff00be06f4209444b8de2104a217c29f05ee0a7c167842f064d085610a87d0885f099c2448c6b085e110a193c29f05e50bee367885b0fa2055c3d542f188ce22e2167c29f17ba0a7c1788267059e0c9c22582fb03ba077c235846d88120f7418682ec88d70a7c146840908d30fa40a9444b864e0a7c22581dd03be109c186846904ea0f72234c327053e112c0ee81df084e0c041d8846a88970b3c178826705f70a7c17d432787620c9c190812b012a12042344327859e0ec414f83fd00060c9c149842b012a1204523442b891604aa193c29f076209d423642fb8522083413b81f0859f0a7c17d833b059e0c9c0ee81df05da1022193c29f052e0a4416b810f08110b3e215898f04f209dc16742fb86e20ec417d830b8642112a17dc2f1053e10ac4c7827904ee0b3c00d830b03e60bea185c29f06e20ec414b83d708dd0bc6178829f01de083c12982ee85e30bc41d8829f06e20c2c14b829303be0c8402f82d70676035a185c30b00920a340ee8059064e040c204430b853e0842178c3b1053e125414b8c5103ba017c239829703be0a4c16b833b04f2137c26d81dd18a20ff400e812b061605a4178888f15f60e0224ac495053e0a3410844958212046414f8291066e0774239448b87ae2a8223fc40d11ad065e0cb813f027a24ea23dc3dd02550d1623d847f068a0d3c529447b949e22f41a48a4c86d3111c1b443ab89ea111c1ee847a82ef0eac2e3834502ee00042458175127d0da64d78369004d124e2fd8b970bf9122e4a383451291122654782e0849f06a41274485835a0842240c829100e0e9c40d40338066224a23fc8bf06822302116c0950dfa201c11686b688f30ecc181842688e7083c04d82ee87470e8c33c83a50cb911c6343848d0d0111be06b805e88db0df402f442785ae109a1d1c3a30752197a235c41300bd11a641086b7101e1bf42f0880688c7025432c446188d211842318a3e88d3282c22f8a1288af195c32a865b0956115a233cc1b132111961a8834513d227045b0893288af18e431489170cb50f0e1e1878a88a317e42fa85fb134217ca225c12b00bd11264f289bf125e2d8446544398046006c08e41bd849231ac170412b837a04aa1d6c3ad0885104e209843906a60d34458443991720d3c51b4423807e2cfc08c829686fb0df421c40d781ae108c59588b6887322e45238349147910ce26f83128857137c224844b084f0dec1494425874620fa211cc0b068222c220dc291052601245444413948e22dc1a88a348097012c14b43d186360e4e1e884cf08a90616278818483d70e4c27b416385ca058c01341a185b6190a047c9ad011e19120b1c1630342018a008c1eb0022199a1faca970fb10fce1d4883680eb005403a43ef95be0fba1f8c3f10cea259c3f8422184ea08821b6c31706d902ae1e380aa87e31ab42fa81b70d8d0fbe2f5869487db28dc51e8341148d012e0258b6487b72954461834514a10f2e0ef8bc487870c6c3c443b986360c643e443b784ea314408483368767077c0258296859f0dec1678296875f0b6c27b84cd09d618d43ce8c590d4907d60f7826a80430a9416b82ed004207d21d6c1a90ad90886152822118a100b64dd8a2b115e28bc4e38957081a00b21cfc6e50ed90e4e26684eb09d21e5c3c68bd70f510e3e1c981df03ba0e3a1cbc09f078e30f44f1439385220a5c08982d6871f024416b8292871709245d941bd837a207c462834d119d0df662688b7069628e20b4c3bf082a10641be843302d10e1e53b848f184d0dae18b883a865f0a9413a8a8f18a207740ef8103065e0daa1c2c3ab06960d1c2df8886870717dc0d781b30ced005e00b808884ab095461c4381877e0fda04fc3c7013d048e1e0812286fb0f04271437b82320424013437988560d7c20a4377820e009a1b8c29f18a209d454e81dd03be111c1b5c05916950da61e4832686cb039408e435b8552)) (q (ReplayFast.packedGroup 6 0x88c00e85ad0092005419a83ff019e000c19080a70ba60f741f640a7809203bc13580d308f5002e00a83ff0042029c14882930092045c0eb82d9003a000c02f800b1461035650f89fb044a24a2053c021071e006c26d8015021a03546208021003a0e3c00d8277014d03561468279030e060404480a102dd029e06a8333014e00fa05ac0b504a1007600e829100bb07740ef8368803b00841c78015067600741fc832109320172086cb7708520e3c1848401072d012e0b383cd06c2106200ac01504ea00841c7844d066a16b4025840881af02c4557404b87922812016cb5304ae2aba00ac021002a0e3a011c14917ca0e7a00ac0d700460084016801b004a0054124821f18a629c40518c390112012a06bc33b0045017627084328047006c00a80230492169c012821f0042028c0448c531872012e086818680470ec400a844d01ae281c010830300ba0d8401183b100920b6401d804b015a044407b8186815b02b40c28a4d069a294a056ca55037a2962011c05d0046012409580ad022205bc07b8180822306b408840d786060c3c010805d07620c2c204814d0b5a136c06b401580420e3c00a80250b5600840ba801b07360cec0f28a85080613cc044803f0a4207541034175804205d4086801b002a0cec0f28089030d05d6010801506020174204402d86120e3a00ac015005a00840ba83fb0641079605180a5097905d60fa82910526077c082822302ea0e3a00ac021002a16b401681e503e907de01d818683eb137c2708313071d07961fe832083ab0a340c3401580420e3c0ea80210812045c00a82930662136c1fb839d0b7212f4051825483ab006c011802108120ec4621833700be228c0fb837c805b00b42018049004200b462081d70b5a136c086838f06060174187801b05b2017c00580d7068a073e5d0818681af00ec0a3817f09fe0fda005c1490ee6040c18d800a805b127c010838f005a0c0c02e8409060605d2016c02d004213fc1c7804906c2060457e8a95051a035c01f8210805b136c010838f061e006c01183f7189e04d40508c20804300b42008020835b11341e983d5160e0eec1898361060d00860168403004105d627983108223202c40688110fb625943bf4021876200840168221004a09d40ba8111079631440248321019e0534236812a819f02d40674175805a0cbc0104169918629641a48a54812f052404b810282a3073c0ea884c8247000c0918a5f10dd048e16d82fa82071f343bb82c9059a1daa010c02d0802008206ac211035a0832025c067006305241cf804b02a100860108403005900860168123020607740ef805f01aa07941d8832100921dcc16c802d045a040c02487730246077c16c802d09c209e4146816902ea07d401081cf03ee03d40188a5083cb113417640d58246012408181d703ca017c19083b101aa111c00181ea81ab012416c802d01aa08b614983dd029a0d1206ac103008a048c02481df05b200b42708279051a05a407880d503a61b0c36386a318261b420fac4690689079602f8149091e2fb20eac317063620f20e7c319063620c20b4c62b06c20082087ca6d0901040e0168123052e03dc081810f052209dc0a6816900921dcc16c805f052e05341488277021e0c841d8834507c2073c19d82ec839f0ec40188a5b047505a61d8804905b2017c1908169039e0d141f081d4839f03540a4416981aa08b424881cf05b62fc442740d5891e03541e882db1065048e1fe802c81a31a1c3fe8684810b06c40d787f280d719ec0d9864e805b021401f80a1009201ac09180d1187600b41ff8168837b0d045284185868e0d0c527416982d209d4628816b86ca0a8a0b4c05f064205a45168a31069a28a208ec16b08e1039e35b80b517e61f7a042c08504ea314454781df03ba0124091811d01ca0a8c1b480ad815a035c07740b580a61f7c3c282cd1059021601683ff016a0a4c13c829703ba077c0138123005a012402f80e706420212073c29309b6138414b82d91106002407380f1008a074c24940e788522ddc18483f6810b313c1f481350142021463580e6816b02d41ff802c82a3111422a895f06360ee43c482c70fc502d609181510092017c07b82d902d202d40c28669158219820c2c4fd02d71244247867e82d3052460e877282a3012420d80e3051a0284150412387f200b2053c0a303e100b65ee802c80970e7c2418148805b1024024804b03ba077c2138023005a09d4091803f0142029a091c049009607740ef802d04ea0edc21380bf0046083c06b80a7814e031a06bc0ad014209aa063c16b054500b6213802303ae035c14984db011a00b4063809b110600fc05180a1014a087c14f40c7889a0d840b4409b80120b640b6809b03a617bc2f885f90bea0e8c063402d884e02341d88023026a313c5b580a108460fa416c83fb00be039c16f802d01ce0c540a4819d070a116a073c2d902ee06741a240d7884e1134132828d02460da427184f300be000c1f580d7037a00fc06880a3014a087c25e8249150611e41f640d785b200244ee867d02a2269c1c1864a8097093c025829716ca00f400d8049151e0b64148827709be039c0f280a1014a04d41d88185067e035c00482f081af0ec416c80d6830b061420441e585b20ec417082a105de00240f281f501620cfc178c34508ad0bbe1d882d903ca) (ReplayFast.packedGroup 6 0x279401a8a26801313ec0a840078012014c0028075002a012400582a70042033c001800f03ba077c144801902c60b6401880d116de001a00cc44d08f62e8c1208936801f033c001800f05b200c40688007071a025a00ac00500160a9c024811701360c84002811700160a2c15380210006012400a82d9006203440038b6f061a03ba00ac1050226045c005828b051e0a94024822308f6013c1058a71017e0af40908025005a035c0b38bbc800b002c153802100060024152804905020014067801500e2081410181fd001e014c16c801913fa25744958a25142e294401b82270176070411a81db0a8e14742b0801f06ad0056024800b054e0084067801500a6002200ac015000a002c153802100120a94024808b000601140078022802b008400582a70092033c002800b054e008400482a50092000c017801d04ea31ac1518c4f0066139c00a401d85b200e4068801d033a0f645cd8177078a05b201cc2d900062e9c1fc8b77003a294401f8122805f0fe4095800307d200cc0f5801480470b64003801987f20072003c8c314a20d3c52c400580160a9c0108009054a01241458005007a2cfc05080a5019e122c001800707f205ac0174007867e0fe421c400580160a2c14782a7004200241528049000a07e400380430119001e5388003000e033c2458a71003210ac01182bd0dc6034200cc3f90872006419f80b103e1001600582a700420a3c105828b054a012406780050856034c5ba826a800b00140528ba3067d00165d3800504d602c41228249067d008600582a5007207f4010807101ce061a010c00b007207f410182a500120a9c02480e7001e0a5427084db037e228c25d81d1004201041808324804301c422e805f05b20fe400e8021014e2852029c3f9064100e600483f9064200e2027c0d316e22ecc135403980a6002c15380490136024402e8039009e07740ef828906d1013e14a809709b60e345fe4039888e012423d812b09c2136c13b8289067600e402780830146082c00281be81470cf419d844703de169c2d580ab1779025e0e78233009d02460058053012e0a2c1478447009213d427183c9014607b404840a38416049c23b409780160a2c02482a7012e026e04a80b480a700241fc83210196012406382d900160a9c15280530136007404d80a302a20352051c11d01462942065c049018e002c15382a500a60a2c04d801d1542111c07740c780ba01240658275088e13d44d784e3078e31ac06340cb80160a9413a8aa100920a9c029809b012f111c23d405380120fe419080970092002c153805300120a9402e82d9003a034419d80f109c209dc14480cb0116013c16b40cb80920b6400582a5003a034419d84f5088e03cc0fc8477049609ac065804f007103ce068833b067a111c10585ab0b4e052c5de40f185b2034422383dc80bb09d402e800e812f002c145826300160a2c07b8049088e0a9c02980f1058a025c15e84f507ba126c23a40f180160a9c152804900a6111c1458aa101df11ec1ee802301a1039e14583aa81ab256445e813f13a9028e340831b0cd1026e0738462804730ec06b83b48013002c15282a70092002401182030006102404d80d508120efc14a8be309b6137c13b83d900822cfc16f80a303ca074425340d580be0b6401e828b01da04241eb822307ba0354056409b881209d40078be3007a2cfc61d82bd07ae09d4111821d093a0f7449b837a8047002c153800900060124152809b0812045c03a831501e20b6402f83b1004603ba078c00b054e0024001804901360a942048117066201d413a800f04c21b2418284e509f600cc00a409b80160a9c004800300920a94086809b05b2017c07883b101de139c3b940ef82d20fa407740f18516046408483d7076204ac1f383dd0a42113c546409b821a012400582a5054e002400182750136003c0ef80f1002a00cc6278c47054604cc11140f180160a9c0048003186d026e13a8003023204241eb809b04460ec41ee812b090220a43ef8a730df901ae03585fa8137014c11183b107ba10aa004c00b054e0a94004820303fa10245f1809b052a138413b80f5004e01041ec409b88122f8c01e828b066d002600582a700920a9408681490136045c198805f04c60ec4136818102aa00240788773056e0852004c2d901de0024019c1970066222a078c11d0922123c0ae885e81df2964461895d133e04ec1d1409b80920524086800b054e0a941df84f500be111c131826d04f20a2c4b78bdf013608243158355093211d41f0836302aa03bc3b981110206053c15b80f30f9503be1c384fc8137017c16c80f1013603bc1c3877303a6073408840ef85b203bc46189dd027e25720a4c27504c60432088c3f105d21fe2086c00b054e0a94204410385d20adc3df40ef89fa1dca068c0d107b5035661b877281a3034445e834b149903461a88343117d00be16c80f7012e02b401783da803b0674081801d012d029e06a858b143d00fe18c83b906360f0c35c883302ae20ba010c15100420b3c24883ae80430c642478bd509fa1e3a00ec0fb0011005606886330d160b34327400b81de00840058c51020a2a3c0ef822304ea16b40248015066a00741ff80cf0006029c01f8c3b1461029e547832104ea077405f820f0716029a077c00b04ea0b1415e821b004231440828a8f03be))) (q (q (ReplayFast.packedGroup 6 0x2de041847c816b220c0a9807481671cf43a34069902e01a43d180b280d301a43d1885c80d319cc04184f300061d542ec8beb07fe1fbc42b81b707f6210c07e8141174a2a940348b93087a066c11b83a105f902ce201885c8127057c0498181104a060a053c3f9014e214405980fd080201d2059c04900be2f443d940758006016c03a8b9f0c6501f63a4869900fa1b82058c1070596086401340af81fa015a055c0fb00b5020e001836e8017002c041406b8f56218442d886f02f61f42002c00500d5013602686e080e717b403986a101fa1a3a00bcc4f01c604d400b817e814f000c02f401f8c7a18fc05583fb014e007c31d40ad80060aba055c63d0c8202ac0d086408157123c053c00300b618a40298ad90c0901de1668b0505d2097c053405580aa01da04ac19302b5017e51d876280a71e04055809500a6017c3ee8095015a1ad4055841d00921cfc41185b50b3a1f040aa82d31601014e02983f9103102b602f87dd009202b439f409580be1f74024873f1012025441084031786194a056c09510422f4c11e40ab80be1f7404a882101560b1415582f281572a9c411401d803a10ea02fc0ab1032025441088230f02017c00180ad0d6a304420e8b9100a502b639f817117a20fec2d140ab812a0ffc410405f8f82208c16480910f0213bc139805f10320b9c17485050a0e097c12d81b7095a0a7458e8b5480bf0ffc02f40a784de29746088b9f05360e240c88880814b02940538732814b02943ac82ab014a2f743ac40a78eb61b743ab8c2f0e3902965cb875a8147076412e822f050e05e42cb409d811e1a42042c0850dd9026e001805b83960fec0e583ff00b5025e001874281270b5417a4085810a1eaa040c0030e4101ce07d80f90e3101be0388b1902fd01a60dc82eb087d010e02180e502fa046a02dc61b0c2e1854309831716760db45a8887707760d5420e84150c31015e02d80570f26000c3a5826f00b62124166840305d20fd4332405b908e0094422405792f21f92028c9a90ec500ae1098b0a80471c3400187610f5e2b64434400993fe1d12000c0010011008601083e10552008c015837c80470aa4011802b85660bca011c02300560aa444e89cf0122274425f805713a5008e01582a9004601441f088b280a3008c154809100a2015e179859f01250146154826904ce01441cc82f303522db2028ca39147a12fc51f4023804600ac154826905fe014402b832d00b607ec100846113f228440708a4a80b722ec22f88b880af09a4154802300a200ac09b817105c631b42b785710a8a2aec02d8ab9031a015c1f2888c80af024402b81471331016e45b8a4903f608045078c0313ed015e25f809680a30ad417940238056026c154813702e209a41718051132622d4520818d03f603140dd8091148628342a184bf0046291415a8a2a80a300ac04d82a9028e22d2015c3e500c20aa41348153021600ac05e80b70182022448e402b855201840a98057013604dc0b8826900d2143c28885690a360144015805b02fa079c15a8073073227340378bb7139d01be48c82ff00de247a015c13700d214542a282a902e20b8c0dd8129031625cc09b80690a2a15140b882e302520144288851b0a1e15a4154806102a6015c04d826902fa079c15a8399132600ac486890905fe01bc485402b805602041b3899480a304dc03485150a8a144428d850f0ad20aa4030815300ae026c0b8826904ce0b8c0598399073a01440ca817d013a04a40c7890713362edc4ce409d80e602740cc897f13022edc47f409d93b2275c17f806f13b90146154826700ae09a4059839d07320dd409b80690a2a1514288851b0a1e15d40308153013605c417181bb00b605f4039805113b2275c4ed891505fe0d9c1ac407393d624840158bb513e10146028824300e62e1c48d405b855209a403081530216308202bc09b055204dc0b882e3015e06240d481a3034e0f8404e80690a2a15140dd89c705c601a428a85450376143c2b4851300a2099c02b897f00b626044be814518da321c4c3405785c601a428a85450376143c29b8ad10a26272c4e689b300ae2b2c1688158813b02f406089ce81370e540f381a300ca09a46104097828e265a027c04f0dc1024604880951051024604884030cad02463c180030e822f0c1fd880c811b2efc2f2822880f31c5c0ec86e680af015c03c837f15d9022e0c3818301ca319a042c1d900061c8a03bc07717b5020e4a588a50276260203acb110c19007600e83a71009017620f843a80b31cd40db861c80a7208c20f8812809f1c1407f868c800300040f4822712a9013634680f90c19011e08a804707b101160878865084a20a201fc1650202060201ec1e705e900e60648270805f00bc1724037989e04d413e82be806b13d419183f680631dd456c86f4804b009427e402f843a0be2016c26100990096247809480470a6411f80ea804305340fb401f891a0f4200ec3a507e500660a8822a802b1dbc437400f8e0a20c403e86be801724e44c1400983d22542002c085000a06dc3654007913e04ec4bd40058c9e02143584003800a002c1538021054a01240038071040a080c0fe818700e20a2c08b8113020a03b404d8b3f064230ec111800300620f7405640038226041411181170642026c0b88003013a0f74056805909c61394004892f1406) (ReplayFast.packedGroup 6 0xa400e802100060294077805f006a02dc20f8bd88043008400e84088053005405d8026804300741718171026e0aa41fe80210052042c03680b5064201141d8801907ca27845318611118d008601083c9089a0aa400a82f70126085c179825903ce2fa416282bb05720d741248c1509c612a401184e50075008600e83fd055204dc171802702e204bc017821d05aa021c19482f70042079c1ba8045076200644f08a63144224b40c88225017206ec500854103e6015450c4087842e022200ec01d0006021c0138015011a0146063805100bd02360778103173e03c2043c003016e005401381d9018a0322035c0910131017656c809e80a303ac12e8b0501d1013e12e808c808f03bc0818282807b2f9c02f80eb0252097404884c8804f02c406980150006026c013802b01b1009e00e803d004e078400a80e3063a21da01ec0dd001a00d402e80d2806b044c01e8047022600d406183770301009e08980268097055449e8112807700ec22e85a1098e00ee28280ca804f00d4061818100ca0b2c01382c1007e043c08b84a507c630fa01ac111022a045a00ec401001d005e1ef8068801f000c1ff83f9001e0074077801701cd00761fc83ff00ea00d407880e5003a170a01ac00f17a1005e00e83d4801f0ffc00183f9002e03d41ad825900a2003c03580ff01da021c26480910029003e1fc80170006013c01a805104b203cc0078087020a132201ac00307f2005c1ad80f4802f03dc0c3804b088603341ff840100760ed463580a700ea0e341c88017006a008c06780328097008400180f70302061c1fc8c4f07fe01d401d8441001604a407e80f3010e012a094c05f010e03ba093c8dd08fe226a091c09101f10476077824d03c101ae077809b00d6017c04385e707f203bc00e80e6823704340344009868e002208cc40b086901a620b8068822f1064034411586c201a2089c16700d104461e68068821f0f3c034410d878e01a2084c3a90011041e5568008820b0dcc11784530029034656c80d0820703bc0ec81e082030a0c05b4025849a0056012801480fb009403e40a7804a029a026c0250099003e012800e816b009405a4075804a01d2042c025010900160128004809f00940274051804a0142011c025004503e60128c30808b00940224019804a006207ac02503910036012800c81e7009441840f1804a1e3a077c0250e9103b601286ba81d7009439c40e9804a1c8a073c0250e9d0396012879a81c7009438240e1804a1c3a06ec0250e15036601286f881a7009438840d1804a1e9a065c02510e503260128840817b00943eb40b7804a1d9a058c0250dd9027e01287b281370094370406b804a1a62025c02510a100fe61e8068807b0f04034403984ba2c1438c401d862e002200ac01d0006005200ec0030eba00f403a801d0f562f0c01c401d90de21840ff801d10d500f6200886f0f5613bc034803d0ff221bc4308b7b058a026a01ec0bd019621ba00ac0150d9e1d7401e807501f22b8201ec0150d9e1d7405b813709a900e61fc884c802b00f4001875d10de00fc3e88015007100fe01e87f91866032201ec003007e0b8c200803c807f218403587d102ce012c061809f007e0194013409f80ea03441e0809f0fa2059c0238181009602c204fc06b10c100f63fc875d0f5609bc03a809f17860a1442680f70782303c5cd818706f200f4558850c80d721bc3d584ef05a610dc1588b0300d6058428340a981522bca064c7ab000613bc064886116f60324171806918220f1c20e80d3082d0356607806881a721843fc875d02aa034c034816702621f42069c41f08222dea068c84d00062fec3ae40cb90d601dc3d540c9859a1eaa05ec0030eb902de42680ff15c1026e15482f2804b009461440698192100c04d80690fda0354004809b00d202fc18d86470006170c398409b819213cc5f580c880d3000c03480b70e3501a605b80cb0136034405b8069059a13bc00185b705d2141c5828505036a06ac11c80bc81a3032c03482cd016e2a9404d40b78196034406980b70bb607645cf879101ab0fec06440b781a202dc0348c010f41033e2438008816f02dc06a80d910a902de0678069016e1e7a06ac0d501a2034c0ec80d915b20a1c07e879081b3101406440d5981a034e067870700d2034460086ea81a319bc30381d9173e18b205bc26f059a034460086630fb20a6c17382e9182208d421080d9016d034602b8bc30cd9033e1ff80c88197100c064c069172e032205ec389017903260018753106a216c38480c783b2031614184d1012e116205dc1d90655025e18c8008812312340044087874a002203cc31b001100ae01580ba80cf000c3af4063835203a4031405381fa050a018c353001100ae2768445010e29745e882cd0fb20ba458280dd096212bc09c80b680130244001809700561cb400486d88057014c0158c170dfd00ae0488097050200c403b86e700f22efc5378283058a00ac03340318062025e4bc8096816702cc052409780a6009404b400980122efa04bc097018a1f7c048882d0f0a01de4b28076818b014c0248743048e1e12061c27b04310086010835a818310fc05240bb94ba30441c482cd04de0b9c1748b9f0536030c0c880ba817f000c39787db0fd21f9c246824d0ded020e1ff805680ef020c03b40bd8106161205dc0831101)) (q (ReplayFast.packedGroup 5 0x8400180468003003400d803d0052000400582ad189d002e0108c3b05b20ac416e82530462035c0d282c3002e10dc20f8119138627b44b58a1b1446062c0b980db038a14f2000c03d0006006c021800d00520ab4010805b172a00a4005843f036e01c410182050dae000409c807a8033008400d8003007a00640168044808700b401080030086011e00c801b007a011602d80450d2206c407d894a808b000c01e843707de10fa021c01b030100fe022800c8037003401480030082008400d80f7000600f4014813714ce047c02482d91876035c089806517760484031803e8037000c0238137023e03dc01e80290092013401d802f133a006c02189db011604f4460401b8006013401d8029008e04dc08f803d01ee0124017899d02e226f40c980df012a14ec56d812d09de006c283404d8006011c09b811f007a03dc0248bc714ce0b94089806480932c1c38c80351825011e0068003008b00a4020c2ad00b500f60018025014900ee01081c70e4d00d601080bf059a1c62017c7ad002f0f9400b401980321a4a014cbdd0019008e1d880b313dd006601180190f29008e01180290cd600b6201800c805300340418021159a02fa011c021017e06bc5f08137004500961ff800c80330034041800d0032100c011c0030ea2078c5e8879c8033000c01080bf03662f8401080bf0f321c6405186e8801f107420f800e8013049c01180090031008e46888cd081a225a010c9790019007605780a4803300a444c40158bfe0764317400d800a000c00a800d0032039a00ac01d001a01ac00a401d802a076400680e3002701e4009401b883a046a00cc0150032004e0488392801f044c034400587f600540028091001b000c010805e800b0fe400183fb000a00541d88045005a006c1fd811d002900161fd801300060014007800d00060fec0098005001e0094052810900bd003e203800e800b0ff41fd8015002600741fc80ad0046001408480f9138900761fd8013002a00741fc8023021203e402f8af30179004e00983f90761008e05280d101b9006e04b8a6480270ff4017801b14120fec00a8a47015a012401a809714ca004c00e827f01f213d4519802280270fec00a8a09006a025c5328a47015a0124009896d17be0214026893515b201f201ac3fb148e02b40248103002900be50483fb002a0ff403a8a47015a01240178a65012e040a017c07f064a25b402088db027e27ba014c8d5081a2362013c109087d0086070805d002900760018027002a0074014801500320084268845902461152014c3bf007900860238051016e0764080401d8006009c00a801d012e03c456c80ee803b) (q (ReplayFast.packedGroup 4 0x6dc00d8091007d001e00280a5026e002c00780f70022001c038817f02aa004c3b2874d0036012c0cf8728802300140528137004e0042003c0a50016003c01380f7026e1d942778507083a107c08680d500d200d4627800680171c840058bbf0da9004e05281090181003e01880050006003c00980370db600e43a840138006003c009806700321c7c61786de8063000c012800f014a1d9400d81b717c20202007c005001e134c01b400f800a010c02481b71346011c5e88281026e1e643b8843d173a014c0868061001e050421f811f024a00c40194049808e00945e887a4808f0014012804709a6015a023cbd1008b00140db859717f61ba2021c00517a2134c3ce40419716013a01ec72100360b343b2402183c601cc166803d004202ac01b403b8076070c00b40218042027201fc02100b100f6010808e806f008405f403580420b62017c0210c9100a6010864c8037008439b401980421cd200bc0210e75003601086268017008438a40098042180a000c00d007a000c00d8001007610ec20f80d50015000600680090002006c001802912b62674020813913b5002600c80010036000c01e8017005e00d401d80d5077a00fc09b8c4f006e012420780a1034e0d544f6813f07d201bc004402f87ca295a00bc029083e00ba005c029055a) (ReplayFast.packedGroup 3 0x1680010006016c002802f001207645cf800c800b0014000800300b6001c00f800b001e2fdc341400f80ee0054020400b8c16183c01585fe800f016c579801500ee02a430740058002000c02d86890c6219fc01580288003000c002800f0002001c012801d000a003c07e8037036e009c4294007800a001c000800f01fa00dc0128aa50039001e0028001001e03f401b82cd0f32009400280fd006e011400e4001800200f400380250025001e0028025014a000409b800f004200ec07b81b701aa005c052841f020e006a000c025014a001c00081b70045000600280a50036005c08483b10001001e0528137000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18274 : (runProg 6 (evenMask 217) (s18274,get4 s18274 0) p18274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h80 h84 h91 h94 h100 h107 h108 h110 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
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
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s18274 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5652 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1008 84),Z7541,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u108 (R u107 Z2275 107) 108),(R Z4770 u86 86)⟩,⟨⟨Z269,(R Z6733 u80 80),Z269,Z269⟩,Z1288,Z2668,(R Z4892 u114 114)⟩,⟨⟨Z467,Z6903,Z467,Z467⟩,(R u65 Z1689 65),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z5266 u86 86) u102 102)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z7197 u80 80),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R u7 Z1992 7),Z3754,(R (R (R Z5448 u91 91) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5696 u100 100) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z7662,Z1077,Z1077⟩,Z2409,Z4797⟩,⟨⟨(R u71 Z320 71),(R Z6785 u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1432,(R u117 Z2758 117),(R Z4956 u91 91)⟩,⟨⟨Z490,(R Z6945 u80 80),Z490,Z490⟩,(R (R (R Z1759 u100 100) u102 102) u114 114),Z3384,(R (R Z5324 u91 91) u120 120)⟩,⟨⟨(R u71 Z745 71),Z7265,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2035,(R Z4026 u114 114),(R (R Z5482 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5752 u102 102) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R Z7754 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 Z2485 108),Z4824⟩,⟨⟨(R u7 Z341 7),Z6851,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1498 u94 94) u125 125),Z2885,(R Z5020 u127 127)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z7061,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1819,Z3469,(R (R Z5360 u100 100) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z7381 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2115 121),Z4451,(R (R Z5526 u100 100) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5841 u114 114),Z141,Z141⟩,⟨(R Z1203 u20 20),(R Z7801 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2620,(R Z4857 u102 102)⟩,⟨⟨(R u1 Z402 1),Z6885,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1605 u91 91) u127 127),(R u121 Z2963 121),(R Z5206 u86 86)⟩,⟨⟨Z629,(R Z7150 u116 116),Z629,Z629⟩,(R u117 Z1914 117),Z3547,Z5410⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z7463 u80 80),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R u108 (R u107 Z2220 107) 108),(R Z4675 u114 114),(R (R Z5597 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5666 u100 100) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z7559 u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u108 (R Z2294 u100 100) 108),(R Z4777 u86 86)⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z6745,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z1316,Z2674,(R (R Z4902 u120 120) u127 127)⟩,⟨⟨Z476,Z6910,Z476,Z476⟩,(R u65 Z1698 65),Z3318,(R Z5290 u86 86)⟩,⟨⟨Z705,Z7203,Z705,Z705⟩,(R u7 Z1997 7),Z3823,(R (R Z5454 u91 91) u102 102)⟩⟩,⟨⟨⟨Z35,(R (R Z5705 u100 100) u120 120),Z35,Z35⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7733 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u107 Z2428 107),(R (R Z4801 u91 91) u100 100)⟩,⟨⟨(R u71 Z328 71),Z6811,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1437 84),Z2825,(R Z4978 u127 127)⟩,⟨⟨(R Z515 u43 43),Z7001,(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1763 u102 102) u114 114),Z3390,(R Z5337 u120 120)⟩,⟨⟨(R u71 Z751 71),Z7273,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2047,(R Z4215 u86 86),(R (R Z5494 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5773 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z7762 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2547 121),(R Z4832 u114 114)⟩,⟨⟨(R u71 Z361 71),Z6860,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1557,(R (R (R Z2904 u54 54) u64 64) u184 184),Z5037⟩,⟨⟨(R u108 Z582 108),(R Z7075 u80 80),(R u108 Z582 108),(R u108 Z582 108)⟩,Z1825,Z3498,(R Z5371 u102 102)⟩,⟨⟨(R u65 Z843 65),(R (R Z7445 u28 28) u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 (R u107 Z2123 107) 121),(R (R Z4490 u100 100) u114 114),(R Z5532 u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5855 u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1225 84),(R Z7825 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2652,Z4866⟩,⟨⟨(R u65 Z422 65),Z6889,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z3020 57),(R (R Z5212 u86 86) u91 91)⟩,⟨⟨(R Z646 u69 69),Z7158,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1931,Z3642,(R (R Z5419 u91 91) u100 100)⟩,⟨⟨(R Z942 u20 20),(R (R Z7472 u80 80) u116 116),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u108 (R u107 Z2224 107) 108),(R Z4707 u127 127),(R Z5614 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5671 u100 100) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z7595 u28 28) u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4784 u91 91)⟩,⟨⟨(R u7 Z305 7),Z6759,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1336 u94 94) u122 122),Z2683,Z4939⟩,⟨⟨Z482,Z6924,Z482,Z482⟩,(R u65 Z1704 65),Z3352,(R (R Z5312 u86 86) u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z7249 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2013 71),Z3866,(R Z5465 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5715 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z7739 u28 28) u116 116),Z1129,Z1129⟩,(R u107 Z2438 107),(R (R Z4810 u91 91) u120 120)⟩,⟨⟨(R u71 Z332 71),(R Z6840 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1447,Z2843,Z4989⟩,⟨⟨(R u107 Z526 107),Z7017,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1788,Z3427,Z5344⟩,⟨⟨Z771,(R Z7290 u116 116),Z771,Z771⟩,(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z4266 u100 100),(R (R Z5502 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5786 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R Z7774 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2563,(R Z4837 u127 127)⟩,⟨⟨(R u71 Z367 71),Z6866,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1564,(R u57 Z2946 57),(R (R Z5046 u114 114) u127 127)⟩,⟨⟨(R u108 Z592 108),Z7083,(R u108 Z592 108),(R u108 Z592 108)⟩,Z1834,Z3505,(R Z5381 u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z4506 u100 100),(R Z5575 u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5866 u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u57 Z1242 57),Z2658,Z4878⟩,⟨⟨(R u65 Z430 65),Z6893,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1654 u94 94) u128 128),(R u121 Z3046 121),(R Z5222 u86 86)⟩,⟨⟨Z652,(R Z7173 u80 80),Z652,Z652⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3649,(R (R Z5428 u91 91) u120 120)⟩,⟨⟨(R Z969 u91 91),(R Z7482 u80 80),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u107 Z2233 107),(R Z4739 u100 100),(R Z5632 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5687 u100 100) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u53 53),Z7607,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R (R Z2346 u110 110) u125 125),Z4791⟩,⟨⟨(R u7 Z315 7),Z6774,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1358,(R u118 (R u117 Z2748 117) 118),Z4950⟩,⟨⟨Z486,(R Z6939 u80 80),Z486,Z486⟩,Z1724,Z3359,(R Z5317 u91 91)⟩,⟨⟨(R u7 Z722 7),(R Z7256 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2021 71),(R Z4002 u100 100),(R (R Z5470 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5736 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z7749 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2463,(R Z4814 u100 100)⟩,⟨⟨(R u7 Z336 7),(R (R Z6846 u28 28) u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1485,(R u117 Z2863 117),(R Z5002 u102 102)⟩,⟨⟨Z547,Z7048,Z547,Z547⟩,(R u107 Z1802 107),Z3443,Z5350⟩,⟨⟨Z778,(R Z7300 u80 80),Z778,Z778⟩,(R (R (R Z2082 u100 100) u102 102) u120 120),Z4295,Z5511⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5825 u114 114) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R Z7789 u116 116),Z1182,Z1182⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4847 u100 100)⟩,⟨⟨(R u1 Z389 1),Z6875,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1601 u91 91) u127 127),(R u121 Z2956 121),(R (R Z5196 u86 86) u100 100)⟩,⟨⟨Z620,Z7137,Z620,Z620⟩,(R Z1894 u53 53),Z3522,Z5401⟩,⟨⟨Z882,(R Z7455 u80 80),Z882,Z882⟩,(R (R Z2187 u110 110) u122 122),(R Z4645 u127 127),(R Z5586 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6716 u80 80),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u121 Z1271 121),(R Z2662 u116 116),(R Z4886 u120 120)⟩,⟨⟨Z452,Z6898,Z452,Z452⟩,Z1659,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5245 u86 86)⟩,⟨⟨Z663,(R (R Z7192 u28 28) u80 80),Z663,Z663⟩,(R u7 Z1984 7),Z3670,(R (R Z5437 u91 91) u114 114)⟩,⟨⟨(R u84 Z1001 84),(R (R Z7529 u28 28) u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u108 (R u107 Z2269 107) 108),(R Z4748 u120 120),(R Z5641 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5655 u100 100) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1010 84),(R Z7544 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u108 (R u107 Z2278 107) 108),(R Z4771 u86 86)⟩,⟨⟨Z284,(R Z6738 u28 28),Z284,Z284⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2669,(R (R Z4893 u114 114) u127 127)⟩,⟨⟨Z469,Z6905,Z469,Z469⟩,(R u65 Z1692 65),Z3231,(R (R (R Z5267 u86 86) u102 102) u127 127)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z7199 u80 80),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R u7 Z1993 7),Z3756,(R (R (R Z5451 u91 91) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z7679,Z1079,Z1079⟩,Z2411,(R Z4798 u127 127)⟩,⟨⟨(R u71 Z321 71),(R Z6786 u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1433,(R u117 Z2761 117),(R (R Z4960 u91 91) u114 114)⟩,⟨⟨Z492,(R Z6957 u116 116),Z492,Z492⟩,(R (R Z1760 u100 100) u102 102),Z3385,(R Z5325 u91 91)⟩,⟨⟨(R u71 Z746 71),Z7267,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2041,Z4042,(R (R Z5487 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5767 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R (R Z7757 u28 28) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z4825 u127 127)⟩,⟨⟨(R u7 Z342 7),(R Z6854 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1499 u125 125),Z2888,(R Z5030 u114 114)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z7072 u28 28) u80 80),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1821,Z3471,(R Z5361 u100 100)⟩,⟨⟨(R u1 Z817 1),Z7389,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2117 121),(R (R Z4470 u100 100) u102 102),(R (R Z5529 u100 100) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5845,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1205 u20 20),Z7809,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2623,Z4860⟩,⟨⟨(R u65 Z415 65),(R Z6886 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1606,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5208 u86 86) u91 91)⟩,⟨⟨Z631,Z7153,Z631,Z631⟩,(R (R Z1919 u69 69) u102 102),Z3550,(R Z5415 u120 120)⟩,⟨⟨Z935,(R Z7465 u80 80),Z935,Z935⟩,(R u108 (R u107 Z2221 107) 108),(R (R Z4683 u114 114) u120 120),(R Z5598 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5667 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z7590 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2295,(R (R Z4778 u86 86) u114 114)⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R Z6746 u116 116),(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,Z1317,Z2677,(R Z4903 u127 127)⟩,⟨⟨Z477,(R Z6915 u116 116),Z477,Z477⟩,(R u65 Z1700 65),Z3322,(R Z5296 u86 86)⟩,⟨⟨(R u7 Z707 7),Z7204,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2007 71),Z3824,(R (R (R Z5458 u91 91) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5706 u100 100) u120 120) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z7735 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2429,(R Z4803 u91 91)⟩,⟨⟨(R u71 Z329 71),Z6822,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u84 Z1438 84),Z2830,Z4981⟩,⟨⟨(R Z518 u43 43),(R Z7007 u116 116),(R Z518 u43 43),(R Z518 u43 43)⟩,(R (R (R Z1764 u100 100) u102 102) u114 114),Z3422,(R Z5339 u127 127)⟩,⟨⟨Z764,Z7275,Z764,Z764⟩,Z2048,(R Z4227 u86 86),(R (R Z5497 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5776 u114 114) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R (R Z7768 u28 28) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2548 121),Z4833⟩,⟨⟨(R u71 Z363 71),(R Z6861 u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1558,(R u57 Z2939 57),Z5040⟩,⟨⟨Z586,(R Z7077 u80 80),Z586,Z586⟩,Z1828,Z3500,Z5375⟩,⟨⟨(R u65 Z849 65),(R (R Z7446 u28 28) u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 (R u107 Z2125 107) 121),(R (R Z4491 u100 100) u114 114),(R Z5540 u102 102)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5860 u114 114) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z7830 u116 116),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,Z2655,(R Z4867 u127 127)⟩,⟨⟨(R u65 Z424 65),Z6890,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z3022 57),(R (R Z5214 u86 86) u91 91)⟩,⟨⟨(R Z647 u69 69),Z7164,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1937,Z3644,(R Z5421 u91 91)⟩,⟨⟨Z943,(R Z7478 u80 80),Z943,Z943⟩,(R u108 (R u107 Z2225 107) 108),Z4735,(R Z5616 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5681 u100 100) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z7596 u28 28),Z1023,Z1023⟩,Z2336,(R Z4787 u100 100)⟩,⟨⟨(R u7 Z306 7),(R Z6762 u116 116),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1337 u94 94) u122 122),(R Z2689 u20 20),Z4942⟩,⟨⟨Z483,Z6925,Z483,Z483⟩,Z1706,Z3353,(R Z5313 u91 91)⟩,⟨⟨(R u7 Z716 7),(R Z7251 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2016 71),Z3868,(R Z5466 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5716 u102 102) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R Z7741 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2440 107),(R Z4811 u91 91)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z6841 u28 28),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1461,(R Z2848 u53 53),(R Z4990 u127 127)⟩,⟨⟨(R u107 Z532 107),(R Z7020 u116 116),(R u107 Z532 107),(R u107 Z532 107)⟩,(R Z1789 u43 43),Z3428,Z5345⟩,⟨⟨Z774,(R (R Z7297 u28 28) u80 80),Z774,Z774⟩,(R (R Z2078 u100 100) u102 102),(R Z4267 u100 100),(R (R Z5506 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5787 u120 120) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),Z7777,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2576,(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R u71 Z370 71),(R Z6867 u116 116),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1566,(R u57 Z2947 57),(R Z5054 u120 120)⟩,⟨⟨(R Z593 u80 80),Z7084,(R Z593 u80 80),(R Z593 u80 80)⟩,Z1837,Z3506,Z5395⟩,⟨⟨(R u65 Z856 65),(R (R Z7452 u28 28) u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R Z4530 u102 102) u114 114),(R (R Z5576 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5872 u120 120) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u57 Z1248 57),Z2659,(R Z4882 u127 127)⟩,⟨⟨(R u65 Z431 65),Z6894,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u121 (R u107 Z3047 107) 121),(R (R Z5234 u86 86) u127 127)⟩,⟨⟨Z653,(R Z7178 u28 28),Z653,Z653⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3651,(R Z5429 u91 91)⟩,⟨⟨(R u84 Z997 84),(R Z7510 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u107 Z2234 107),Z4741,Z5636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5691 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),Z7624,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2347 u125 125),Z4792⟩,⟨⟨(R u7 Z316 7),(R Z6777 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1363 u28 28) u155 155),(R u118 (R u117 Z2749 117) 118),(R Z4951 u127 127)⟩,⟨⟨Z487,(R Z6940 u80 80),Z487,Z487⟩,Z1726,Z3373,(R Z5319 u91 91)⟩,⟨⟨(R u7 Z723 7),Z7259,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2022 71),(R Z4006 u102 102),(R Z5471 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5740 u102 102) u114 114) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z7751 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z4816⟩,⟨⟨(R u7 Z337 7),(R Z6847 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1487,(R u117 Z2864 117),(R Z5010 u102 102)⟩,⟨⟨Z548,(R Z7051 u116 116),Z548,Z548⟩,(R u107 Z1805 107),Z3445,(R Z5351 u127 127)⟩,⟨⟨Z779,(R Z7353 u28 28),Z779,Z779⟩,Z2083,(R Z4303 u120 120),(R Z5515 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5826 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1191,(R Z7794 u116 116),Z1191,Z1191⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4848 u100 100) u127 127)⟩,⟨⟨(R u1 Z392 1),(R Z6876 u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1602 u91 91) u127 127),(R u121 Z2957 121),(R Z5198 u86 86)⟩,⟨⟨Z621,Z7140,Z621,Z621⟩,(R Z1897 u53 53),Z3524,(R Z5402 u127 127)⟩,⟨⟨(R Z885 u20 20),(R Z7456 u80 80),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u108 (R u107 Z2216 107) 108),(R Z4650 u114 114),(R Z5588 u100 100)⟩⟩,⟨⟨⟨Z247,Z6724,Z247,Z247⟩,(R u121 Z1279 121),(R Z2663 u116 116),Z4887⟩,⟨⟨Z453,(R Z6899 u116 116),Z453,Z453⟩,(R u1 Z1663 1),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z5246 u86 86) u127 127)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z7193 u80 80),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u7 Z1986 7),Z3690,(R Z5438 u91 91)⟩,⟨⟨(R u84 Z1002 84),Z7531,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u108 (R u107 Z2271 107) 108),Z4749,(R (R Z5642 u114 114) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1013 84),Z7547,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u108 Z2280 108),(R (R Z4772 u86 86) u100 100)⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z6741,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2671,Z4896⟩,⟨⟨Z472,Z6906,Z472,Z472⟩,(R u65 Z1694 65),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5275 u86 86)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z7200 u80 80) u116 116),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u7 Z1995 7),Z3757,(R (R Z5452 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5699 u100 100) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z7703 u116 116),Z1082,Z1082⟩,(R Z2423 u43 43),(R Z4799 u91 91)⟩,⟨⟨(R u71 Z322 71),(R Z6788 u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1434 84),(R u117 Z2764 117),(R (R Z4965 u91 91) u127 127)⟩,⟨⟨Z493,(R Z6980 u116 116),Z493,Z493⟩,(R (R (R Z1761 u100 100) u102 102) u114 114),Z3386,(R (R Z5326 u91 91) u127 127)⟩,⟨⟨(R u71 Z748 71),Z7269,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2042,(R Z4046 u127 127),(R (R Z5491 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5768 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z7758 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2509 57),Z4828⟩,⟨⟨(R u7 Z343 7),Z6856,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1553,Z2897,Z5031⟩,⟨⟨Z580,(R Z7073 u80 80),Z580,Z580⟩,Z1822,Z3472,(R (R Z5362 u100 100) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z7401 u28 28) u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2119 121),(R Z4474 u100 100),(R Z5530 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z5850 u120 120),Z163,Z163⟩,⟨(R Z1207 u20 20),(R Z7810 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2632,Z4861⟩,⟨⟨(R u65 Z418 65),Z6887,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1614,Z3018,(R (R Z5209 u86 86) u91 91)⟩,⟨⟨Z632,Z7155,Z632,Z632⟩,Z1925,Z3613,(R (R Z5416 u120 120) u127 127)⟩,⟨⟨(R Z938 u20 20),(R (R Z7466 u80 80) u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u108 (R u107 Z2222 107) 108),(R Z4699 u120 120),Z5610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5669 u100 100) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z7591 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2310,(R Z4782 u86 86)⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z6754 u28 28),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z1322,Z2678,(R Z4935 u86 86)⟩,⟨⟨Z478,Z6916,Z478,Z478⟩,(R u65 Z1701 65),Z3326,(R Z5305 u86 86)⟩,⟨⟨(R u7 Z710 7),Z7227,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2010 71),Z3825,(R (R Z5459 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5707 u100 100) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7736 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u107 Z2432 107),(R Z4805 u91 91)⟩,⟨⟨(R u71 Z330 71),Z6832,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1440 84),Z2833,(R Z4985 u114 114)⟩,⟨⟨(R Z519 u43 43),Z7011,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1765,Z3424,(R Z5340 u100 100)⟩,⟨⟨Z769,(R Z7276 u116 116),Z769,Z769⟩,Z2052,(R Z4235 u86 86),(R (R (R Z5498 u91 91) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5777 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),Z7769,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 (R u117 Z2550 117) 121),(R Z4835 u120 120)⟩,⟨⟨(R u71 Z364 71),Z6863,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1560,(R u57 Z2940 57),(R Z5041 u127 127)⟩,⟨⟨(R u108 Z587 108),(R Z7079 u80 80),(R u108 Z587 108),(R u108 Z587 108)⟩,Z1830,Z3501,(R Z5379 u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R Z7447 u28 28) u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2126 121),(R Z4494 u100 100),(R Z5550 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z5861 u114 114) u120 120) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1235,Z2656,Z4876⟩,⟨⟨(R u65 Z427 65),(R Z6891 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1637,(R u57 Z3029 57),(R (R Z5220 u86 86) u91 91)⟩,⟨⟨(R Z650 u69 69),(R Z7165 u116 116),(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3645,(R (R Z5425 u91 91) u114 114)⟩,⟨⟨(R u84 Z947 84),(R Z7480 u80 80),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u107 Z2226 107),(R Z4736 u91 91),(R Z5626 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5685 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,Z7597,Z1044,Z1044⟩,(R (R Z2342 u110 110) u125 125),(R Z4788 u102 102)⟩,⟨⟨(R u7 Z309 7),(R Z6764 u80 80),(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R Z1339 u94 94) u122 122),(R Z2691 u20 20),Z4945⟩,⟨⟨Z484,(R Z6937 u80 80),Z484,Z484⟩,Z1712,Z3355,(R Z5314 u91 91)⟩,⟨⟨(R u7 Z719 7),(R Z7252 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2018 71),(R Z3990 u91 91),(R (R Z5467 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5730 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z7743 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2451 u127 127),(R (R Z4812 u91 91) u127 127)⟩,⟨⟨Z334,(R Z6842 u28 28),Z334,Z334⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z2849 u53 53),(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R Z540 u91 91),(R Z7029 u116 116),(R Z540 u91 91),(R Z540 u91 91)⟩,(R Z1790 u43 43),Z3430,(R Z5346 u114 114)⟩,⟨⟨Z775,(R Z7298 u80 80),Z775,Z775⟩,(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z4271 u102 102),(R (R Z5508 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5817 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R Z7780 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4844 u100 100)⟩,⟨⟨(R Z386 u80 80),Z6869,(R Z386 u80 80),(R Z386 u80 80)⟩,Z1582,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5193 u86 86) u91 91)⟩,⟨⟨Z599,Z7107,Z599,Z599⟩,Z1871,Z3517,(R Z5396 u127 127)⟩,⟨⟨Z859,(R Z7453 u80 80),Z859,Z859⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R Z4531 u102 102) u114 114),(R Z5580 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6713,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 Z1268 121),(R Z2660 u116 116),(R Z4883 u114 114)⟩,⟨⟨Z436,Z6895,Z436,Z436⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u121 (R u107 Z3058 107) 121),(R (R Z5235 u86 86) u100 100)⟩,⟨⟨Z654,Z7179,Z654,Z654⟩,Z1977,Z3661,(R (R Z5431 u91 91) u100 100)⟩,⟨⟨(R u84 Z998 84),(R Z7520 u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u107 Z2235 107),(R Z4745 u114 114),(R Z5637 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5693 u100 100) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R Z7641 u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2401,(R Z4793 u114 114)⟩,⟨⟨(R u7 Z317 7),(R (R Z6783 u28 28) u80 80),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1364 u28 28) u155 155),(R u118 (R u117 Z2755 117) 118),(R Z4952 u91 91)⟩,⟨⟨Z488,(R Z6941 u80 80),Z488,Z488⟩,Z1729,Z3375,(R Z5320 u91 91)⟩,⟨⟨(R u7 Z725 7),Z7260,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2023 71),Z4010,(R (R Z5472 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5741 u102 102) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R (R Z7752 u28 28) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z4820 u114 114)⟩,⟨⟨(R u7 Z339 7),Z6848,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1495 u94 94) u125 125),(R (R Z2876 u120 120) u127 127),(R Z5018 u120 120)⟩,⟨⟨Z551,Z7059,Z551,Z551⟩,(R u107 Z1808 107),Z3446,(R (R Z5352 u100 100) u102 102)⟩,⟨⟨Z780,Z7365,Z780,Z780⟩,(R u57 Z2089 57),(R (R Z4322 u91 91) u100 100),Z5516⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5837 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1197,Z7798,Z1197,Z1197⟩,Z2613,(R Z4852 u102 102)⟩,⟨⟨(R u1 Z396 1),(R Z6881 u116 116),(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1603 u127 127),(R u121 Z2961 121),(R Z5201 u86 86)⟩,⟨⟨Z625,(R Z7143 u116 116),Z625,Z625⟩,(R u117 Z1909 117),Z3545,(R Z5406 u114 114)⟩,⟨⟨(R u84 Z892 84),(R (R Z7459 u80 80) u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u108 (R u107 Z2217 107) 108),(R Z4651 u114 114),(R (R Z5592 u100 100) u114 114)⟩⟩,⟨⟨⟨Z267,(R Z6729 u116 116),Z267,Z267⟩,(R u121 Z1280 121),(R Z2664 u116 116),(R Z4888 u127 127)⟩,⟨⟨Z456,Z6900,Z456,Z456⟩,(R u1 Z1666 1),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z5256 u86 86) u100 100)⟩,⟨⟨Z683,(R Z7195 u80 80),Z683,Z683⟩,(R u7 Z1987 7),Z3691,(R Z5441 u91 91)⟩,⟨⟨(R u84 Z1004 84),(R Z7537 u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u108 (R u107 Z2272 107) 108),(R Z4750 u127 127),(R Z5646 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5661 u100 100) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1017 84),Z7549,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u108 Z2281 108),(R Z4776 u86 86)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z6743,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2672,(R Z4901 u120 120)⟩,⟨⟨Z473,Z6908,Z473,Z473⟩,(R u65 Z1695 65),(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5285 u86 86)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z7201 u80 80),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R u7 Z1996 7),Z3799,(R (R (R Z5453 u91 91) u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5700 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1088,(R Z7710 u116 116),Z1088,Z1088⟩,(R Z2427 u43 43),(R Z4800 u91 91)⟩,⟨⟨(R u71 Z327 71),(R (R Z6791 u80 80) u116 116),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1435 84),(R (R u117 Z2771 117) u125 125),Z4966⟩,⟨⟨Z514,(R Z6990 u116 116),Z514,Z514⟩,(R (R Z1762 u100 100) u114 114),Z3388,Z5327⟩,⟨⟨(R u71 Z749 71),(R Z7270 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2044,(R (R Z4211 u86 86) u102 102),(R Z5492 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5772,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R (R Z7761 u28 28) u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 (R u117 Z2544 117) 121),Z4830⟩,⟨⟨(R u7 Z344 7),Z6858,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1554,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5036 u114 114)⟩,⟨⟨(R u108 Z581 108),(R Z7074 u80 80),(R u108 Z581 108),(R u108 Z581 108)⟩,Z1824,Z3491,(R (R Z5370 u102 102) u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R Z7444 u28 28) u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 (R u107 Z2121 107) 121),(R Z4486 u100 100),(R (R Z5531 u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5854 u114 114) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1213 84),(R Z7815 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2651,(R Z4865 u120 120)⟩,⟨⟨(R u65 Z421 65),Z6888,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z3019 57),(R (R (R Z5210 u86 86) u91 91) u100 100)⟩,⟨⟨Z635,(R Z7156 u116 116),Z635,Z635⟩,Z1928,Z3632,(R Z5417 u127 127)⟩,⟨⟨(R Z940 u20 20),(R Z7469 u80 80),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u108 (R u107 Z2223 107) 108),Z4703,(R Z5611 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5670 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z7592 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4783 u86 86) u127 127)⟩,⟨⟨(R u7 Z304 7),Z6757,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1328,Z2680,(R Z4937 u91 91)⟩,⟨⟨Z480,Z6923,Z480,Z480⟩,(R u65 Z1703 65),Z3351,(R (R Z5310 u86 86) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z7248 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2012 71),Z3854,(R (R Z5462 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5709 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z7738 u28 28),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u107 Z2434 107),(R (R Z4807 u91 91) u114 114)⟩,⟨⟨(R u71 Z331 71),(R Z6839 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1443 u91 91),Z2842,Z4986⟩,⟨⟨(R u107 Z523 107),(R Z7014 u116 116),(R u107 Z523 107),(R u107 Z523 107)⟩,(R Z1787 u43 43),Z3425,Z5342⟩,⟨⟨Z770,(R Z7285 u116 116),Z770,Z770⟩,Z2055,(R (R Z4243 u86 86) u120 120),(R Z5501 u91 91)⟩⟩,⟨⟨⟨Z87,(R (R Z5778 u114 114) u127 127),Z87,Z87⟩,⟨(R u71 Z1169 71),Z7771,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 (R u117 Z2551 117) 121),Z4836⟩,⟨⟨(R u71 Z366 71),Z6864,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1563,(R u57 Z2945 57),(R Z5045 u114 114)⟩,⟨⟨(R u108 Z588 108),(R (R Z7080 u80 80) u116 116),(R u108 Z588 108),(R u108 Z588 108)⟩,Z1831,Z3503,Z5380⟩,⟨⟨(R u65 Z853 65),(R (R Z7448 u28 28) u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2128 121),(R (R Z4502 u100 100) u120 120),(R (R Z5574 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5862 u114 114) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u57 Z1239 57),Z2657,(R Z4877 u114 114)⟩,⟨⟨(R u65 Z428 65),Z6892,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1653 u80 80) u94 94),(R u57 Z3031 57),(R (R (R Z5221 u86 86) u91 91) u127 127)⟩,⟨⟨(R Z651 u69 69),(R Z7170 u116 116),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3647,(R Z5426 u91 91)⟩,⟨⟨(R u84 Z950 84),(R (R Z7481 u80 80) u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u107 Z2232 107),Z4738,(R Z5631 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5686 u100 100) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u53 53),(R Z7603 u116 116),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R (R Z2344 u110 110) u125 125),Z4789⟩,⟨⟨(R u7 Z314 7),Z6772,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1340 u94 94) u122 122),(R u118 (R u117 Z2746 117) 118),(R Z4949 u120 120)⟩,⟨⟨Z485,(R Z6938 u80 80),Z485,Z485⟩,Z1723,Z3357,(R (R Z5315 u91 91) u100 100)⟩,⟨⟨(R u7 Z720 7),(R (R Z7255 u28 28) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2019 71),Z3998,(R Z5468 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5732 u102 102) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R Z7746 u28 28) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2454,Z4813⟩,⟨⟨(R u7 Z335 7),(R Z6843 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2850,(R Z5000 u100 100)⟩,⟨⟨Z546,(R Z7043 u28 28),Z546,Z546⟩,(R Z1791 u43 43),Z3441,(R Z5349 u120 120)⟩,⟨⟨Z777,(R Z7299 u80 80),Z777,Z777⟩,(R (R Z2081 u100 100) u120 120),Z4281,(R Z5509 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5822 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),Z7788,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4846 u100 100) u120 120)⟩,⟨⟨Z387,(R Z6872 u116 116),Z387,Z387⟩,(R Z1600 u91 91),(R u121 Z2955 121),(R Z5195 u86 86)⟩,⟨⟨Z609,(R Z7128 u28 28),Z609,Z609⟩,Z1893,Z3519,(R Z5400 u120 120)⟩,⟨⟨Z864,(R Z7454 u80 80),Z864,Z864⟩,(R u108 Z2177 108),(R Z4567 u114 114),(R Z5584 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6715,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u121 Z1270 121),(R Z2661 u116 116),Z4884⟩,⟨⟨Z440,Z6896,Z440,Z440⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z5237 u86 86)⟩,⟨⟨Z657,Z7182,Z657,Z657⟩,(R u7 Z1981 7),Z3663,(R Z5433 u91 91)⟩,⟨⟨(R u84 Z999 84),(R Z7526 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u107 Z2241 107),Z4746,(R (R Z5640 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1070 u69 69) u86 86),Z7652,(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,Z2404,(R Z4796 u120 120)⟩,⟨⟨(R u71 Z319 71),(R Z6784 u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1431 84),(R u117 Z2757 117),(R Z4953 u91 91)⟩,⟨⟨Z489,(R (R Z6944 u80 80) u116 116),Z489,Z489⟩,Z1735,Z3382,(R (R Z5321 u91 91) u114 114)⟩,⟨⟨(R u71 Z742 71),(R Z7263 u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2030,Z4022,(R Z5481 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5750 u102 102) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R Z7753 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z4823 u120 120)⟩,⟨⟨(R u7 Z340 7),Z6849,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1496 u94 94) u125 125),Z2884,Z5019⟩,⟨⟨Z557,Z7060,Z557,Z557⟩,(R Z1814 u100 100),Z3449,(R (R Z5357 u100 100) u114 114)⟩,⟨⟨Z783,(R Z7375 u116 116),Z783,Z783⟩,(R u121 (R u107 Z2112 107) 121),(R Z4422 u100 100),Z5519⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5840 u114 114) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1202,Z7800,Z1202,Z1202⟩,Z2619,(R (R Z4856 u102 102) u120 120)⟩,⟨⟨(R u1 Z398 1),Z6884,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1604 u91 91) u127 127),(R u121 Z2962 121),(R (R Z5202 u86 86) u114 114)⟩,⟨⟨Z628,Z7145,Z628,Z628⟩,(R u117 Z1911 117),Z3546,(R (R Z5407 u114 114) u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z7461 u80 80),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u108 (R u107 Z2219 107) 108),Z4666,(R Z5596 u100 100)⟩⟩,⟨⟨⟨Z268,Z6732,Z268,Z268⟩,(R Z1282 u91 91),Z2667,(R (R Z4891 u114 114) u120 120)⟩,⟨⟨Z459,(R Z6902 u80 80),Z459,Z459⟩,(R u1 Z1672 1),(R u108 Z3107 108),(R (R (R Z5257 u86 86) u100 100) u127 127)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z7196 u80 80),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R u7 Z1990 7),Z3696,(R (R Z5444 u91 91) u100 100)⟩,⟨⟨(R u84 Z1007 84),Z7539,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u108 (R u107 Z2274 107) 108),(R (R Z4769 u86 86) u91 91),(R Z5650 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18274 ok18274)
